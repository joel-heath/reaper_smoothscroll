#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <commctrl.h>
#include <dwmapi.h>
#include <mmsystem.h>
#include <atomic>
#include <thread>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <vector>

#pragma comment(lib, "dwmapi.lib")
#pragma comment(lib, "winmm.lib")
#pragma comment(lib, "user32.lib")
#pragma comment(lib, "gdi32.lib")
#pragma comment(lib, "comctl32.lib")

#define REAPER_PLUGIN_VERSION 0x20E

struct reaper_plugin_info_t
{
    int caller_version;
    HWND hwnd_main;
    int (*Register)(const char* name, void* infostruct);
    void* (*GetFunc)(const char* name);
};

struct custom_action_register_t
{
    int uniqueSectionId;
    const char* idStr;
    const char* name;
    void* extra;
};

struct KbdSectionInfo;

// REAPER API function pointers
static int (*GetPlayState)() = nullptr;
static double (*GetPlayPosition)() = nullptr;
static double (*GetHZoomLevel)() = nullptr;
static int (*GetToggleCommandState)(int command_id) = nullptr;
static void (*Main_OnCommand)(int command, int flag) = nullptr;
static void (*GetSet_ArrangeView2)(void* proj, bool isSet, int screen_x_start, int screen_x_end, double* start_time, double* end_time) = nullptr;
static double (*Master_GetPlayRate)(void* proj) = nullptr;
static int (*Reaper_GetThemeColor)(const char* ini_key, int flags) = nullptr;
static int (*Reaper_SetThemeColor)(const char* ini_key, int color, int flags) = nullptr;
static const char* (*GetLastColorThemeFile)() = nullptr;
static const char* (*GetExtState)(const char* section, const char* key) = nullptr;
static void (*SetExtState)(const char* section, const char* key, const char* val, bool persist) = nullptr;
static bool (*AddExtensionsMainMenu)() = nullptr;
static HWND(*MIDIEditor_GetActive)() = nullptr;

// Extension state
static HINSTANCE g_hInst = nullptr;
static HWND g_hwndMain = nullptr;
static HWND g_msgHwnd = nullptr;
static HWND g_settingsHwnd = nullptr;
static HWND g_offsetSlider = nullptr;
static HWND g_offsetLabel = nullptr;
static HWND g_anchorSlider = nullptr;
static HWND g_anchorLabel = nullptr;
static HWND g_widthSlider = nullptr;
static HWND g_widthLabel = nullptr;
static HWND g_scrollCheckbox = nullptr;

static HWND g_subclassedArrange = nullptr;
static WNDPROC g_origArrangeProc = nullptr;
static std::vector<HWND> g_subclassedMidiHwnds;
static HWND g_lastSeenMidiEditor = nullptr;
static uint32_t g_midiScanCounter = 0;
static std::atomic<bool> g_running{ false };
static std::atomic<bool> g_tickInFlight{ false };
static std::thread g_vblankThread;

// Registered Action IDs
static int g_cmdOpenSettings = 0;
static int g_cmdToggleScroll = 0;

// Live user-configurable parameters (persisted via REAPER ExtState)
static std::atomic<double> g_visualOffsetMs{ 0.0 };  // + = earlier, - = later
static std::atomic<double> g_anchorRatio{ 0.50 };    // 0.50 = centre of arrange view
static std::atomic<bool> g_scrollEnabled{ true };    // true = continuous scroll, false = stationary view + smooth playhead

// High-precision clock & cached viewport state
static LARGE_INTEGER g_qpcFreq{};
static LARGE_INTEGER g_lastFrameTime{};
static LARGE_INTEGER g_lastRawPosQpc{};
static double g_lastRawPos = -1.0;
static bool g_wasPlaying = false;
static bool g_nativeCursorHidden = false;   // Logical state: true while playback hides arrange's native playhead
static bool g_appliedCursorHidden = false;  // Actual playcursor_drawmode currently applied in REAPER
static int g_savedDrawMode = 0x28000; // Default fallback: Normal 0.50 (163840)

static double g_smoothPlayPos = 0.0;
static double g_viewStart = 0.0;
static double g_cachedZoom = 0.0;
static int g_cachedWidth = 0;
static double g_cachedSpan = 0.0;
static int64_t g_lastScrollPx = -1;     // scroll position (px) we last requested
static int64_t g_actualScrollPx = 0;    // scroll position (px) REAPER actually applied
static int g_currentPlayheadX = -1;

// Look-ahead panning: when the user moves the view away during playback we stop following
// and wait for the playhead to "catch up" with the anchor before resuming the scroll.
static bool g_followPaused = false;
static double g_prevFreePlayheadPx = 0.0;

// REAPER quantises the arrange scroll to whole pixels. Requesting exactly px/zoom can land on
// px-1 due to floating-point error (px/zoom*zoom == px-0.0000001), producing 0px / 2px jumps
// and back-and-forth jitter at some zoom levels. Biasing the request by a fraction of a pixel
// makes floor- and round-based quantisation both land on the intended pixel.
static constexpr double SCROLL_REQ_BIAS_PX = 0.25;
static constexpr int PLAYHEAD_WIDTH_MIN = 1;
static constexpr int PLAYHEAD_WIDTH_MAX = 8;
static std::atomic<int> g_playheadWidth{ 2 }; // REAPER's native play cursor is 2px wide

// Reusable vertical DIB strip (playhead width x height) for per-pixel LICE blend modes
static HDC g_memDC = nullptr;
static HBITMAP g_dibBitmap = nullptr;
static HGDIOBJ g_oldBitmap = nullptr;
static uint32_t* g_dibPixels = nullptr;
static int g_dibWidth = 0;
static int g_dibHeight = 0;

// IAT Hook for GDI32!BitBlt
using BitBlt_t = BOOL(WINAPI*)(HDC, int, int, int, int, HDC, int, int, DWORD);
static BitBlt_t Real_BitBlt = &BitBlt;
static void** g_iatBitBltSlot = nullptr;

constexpr UINT WM_SMOOTH_TICK = WM_APP + 0x240;
constexpr UINT_PTR MIDI_SUBCLASS_ID = 0x5253534D; // "RSSM"
constexpr int ACTION_AUTO_SCROLL = 40036;
constexpr int ACTION_CONT_SCROLL = 41817;
constexpr int BLENDMODE_HIDE_CURSOR = 131072; // 0x20000 = Normal 0.00 (invisible)

constexpr int IDC_SLIDER_OFFSET = 2001;
constexpr int IDC_SLIDER_ANCHOR = 2002;
constexpr int IDC_CHECK_SCROLL = 2003;
constexpr int IDC_BTN_RESET = 2004;
constexpr int IDC_SLIDER_WIDTH = 2005;
constexpr int OFFSET_MIN_MS = -150;
constexpr int OFFSET_MAX_MS = 150;

static void LoadSettings()
{
    if (!GetExtState)
    {
        return;
    }

    const char* offsetStr = GetExtState("ReaperSmoothScroll", "VisualOffsetMs_v2");
    if (offsetStr && offsetStr[0])
    {
        const double val = std::max(static_cast<double>(OFFSET_MIN_MS), std::min(static_cast<double>(OFFSET_MAX_MS), std::atof(offsetStr)));
        g_visualOffsetMs.store(val, std::memory_order_relaxed);
    }

    const char* anchorStr = GetExtState("ReaperSmoothScroll", "AnchorRatio");
    if (anchorStr && anchorStr[0])
    {
        const double val = std::max(0.10, std::min(0.90, std::atof(anchorStr)));
        g_anchorRatio.store(val, std::memory_order_relaxed);
    }

    const char* scrollStr = GetExtState("ReaperSmoothScroll", "ScrollEnabled");
    if (scrollStr && scrollStr[0])
    {
        g_scrollEnabled.store(std::atoi(scrollStr) != 0, std::memory_order_relaxed);
    }

    const char* widthStr = GetExtState("ReaperSmoothScroll", "PlayheadWidth");
    if (widthStr && widthStr[0])
    {
        const int val = std::max(PLAYHEAD_WIDTH_MIN, std::min(PLAYHEAD_WIDTH_MAX, std::atoi(widthStr)));
        g_playheadWidth.store(val, std::memory_order_relaxed);
    }
}

static void SaveSettings()
{
    if (!SetExtState)
    {
        return;
    }

    char buf[64]{};
    std::snprintf(buf, sizeof(buf), "%.1f", g_visualOffsetMs.load(std::memory_order_relaxed));
    SetExtState("ReaperSmoothScroll", "VisualOffsetMs_v2", buf, true);

    std::snprintf(buf, sizeof(buf), "%.2f", g_anchorRatio.load(std::memory_order_relaxed));
    SetExtState("ReaperSmoothScroll", "AnchorRatio", buf, true);

    SetExtState("ReaperSmoothScroll", "ScrollEnabled", g_scrollEnabled.load(std::memory_order_relaxed) ? "1" : "0", true);

    std::snprintf(buf, sizeof(buf), "%d", g_playheadWidth.load(std::memory_order_relaxed));
    SetExtState("ReaperSmoothScroll", "PlayheadWidth", buf, true);
}

static void CleanupDIB()
{
    if (g_memDC)
    {
        if (g_oldBitmap)
        {
            SelectObject(g_memDC, g_oldBitmap);
            g_oldBitmap = nullptr;
        }
        if (g_dibBitmap)
        {
            DeleteObject(g_dibBitmap);
            g_dibBitmap = nullptr;
        }
        DeleteDC(g_memDC);
        g_memDC = nullptr;
    }
    g_dibPixels = nullptr;
    g_dibWidth = 0;
    g_dibHeight = 0;
}

static bool EnsureDIBStrip(HDC refDC, int width, int height)
{
    if (height <= 0 || width <= 0)
    {
        return false;
    }
    if (g_memDC && g_dibBitmap && g_dibWidth == width && g_dibHeight >= height)
    {
        return true;
    }

    // Grow height generously so partial / varying-height blits don't thrash reallocations
    height = std::max(height, g_dibHeight);

    CleanupDIB();

    g_memDC = CreateCompatibleDC(refDC);
    if (!g_memDC)
    {
        return false;
    }

    BITMAPINFO bmi{};
    bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bmi.bmiHeader.biWidth = width;
    bmi.bmiHeader.biHeight = -height; // Top-down DIB
    bmi.bmiHeader.biPlanes = 1;
    bmi.bmiHeader.biBitCount = 32;
    bmi.bmiHeader.biCompression = BI_RGB;

    void* bits = nullptr;
    g_dibBitmap = CreateDIBSection(refDC, &bmi, DIB_RGB_COLORS, &bits, nullptr, 0);
    if (!g_dibBitmap || !bits)
    {
        CleanupDIB();
        return false;
    }

    g_oldBitmap = SelectObject(g_memDC, g_dibBitmap);
    g_dibPixels = static_cast<uint32_t*>(bits);
    g_dibWidth = width;
    g_dibHeight = height;
    return true;
}

static int QueryUserPlaycursorDrawMode()
{
    if (Reaper_GetThemeColor)
    {
        int mode = Reaper_GetThemeColor("playcursor_drawmode", 0);
        if (mode >= 0 && mode != BLENDMODE_HIDE_CURSOR)
        {
            return mode;
        }
    }

    if (GetLastColorThemeFile)
    {
        const char* themePath = GetLastColorThemeFile();
        if (themePath && themePath[0])
        {
            int diskMode = static_cast<int>(GetPrivateProfileIntA("color theme", "playcursor_drawmode", -1, themePath));
            if (diskMode >= 0 && diskMode != BLENDMODE_HIDE_CURSOR)
            {
                return diskMode;
            }
        }
    }

    return 0x28000; // Default: Normal 0.50 (163840)
}

static void ApplyNativeCursorHiddenState(bool hide)
{
    if (!Reaper_SetThemeColor || g_appliedCursorHidden == hide)
    {
        return;
    }

    if (hide)
    {
        Reaper_SetThemeColor("playcursor_drawmode", BLENDMODE_HIDE_CURSOR, 0);
    }
    else
    {
        Reaper_SetThemeColor("playcursor_drawmode", -1, 0);
    }
    g_appliedCursorHidden = hide;
}

static void SetNativePlayheadHidden(bool hide)
{
    if (!Reaper_SetThemeColor)
    {
        return;
    }

    if (hide && !g_nativeCursorHidden)
    {
        g_savedDrawMode = QueryUserPlaycursorDrawMode();
    }

    g_nativeCursorHidden = hide;
    ApplyNativeCursorHiddenState(hide);
}

// Temporarily overrides playcursor_drawmode for the duration of a window message while playback
// is hiding the native cursor (used to keep the native playhead visible in the MIDI editor and
// guaranteed hidden in the arrange view even during nested repaints).
struct ScopedNativeCursorOverride
{
    bool changed = false;
    bool prevApplied = false;

    explicit ScopedNativeCursorOverride(bool wantHidden)
    {
        if (g_nativeCursorHidden && g_appliedCursorHidden != wantHidden)
        {
            prevApplied = g_appliedCursorHidden;
            ApplyNativeCursorHiddenState(wantHidden);
            changed = true;
        }
    }

    ~ScopedNativeCursorOverride()
    {
        if (changed)
        {
            // If playback stopped during this message, leave the native cursor visible.
            ApplyNativeCursorHiddenState(g_nativeCursorHidden ? prevApplied : false);
        }
    }
};

// Copies a stripW x height column block from hdcSrc into g_memDC and blends the playhead colour
// into it. Caller must have called EnsureDIBStrip() with width >= stripW.
static void PrepareBlendedPlayheadStrip(HDC hdcSrc, int srcX, int srcY, int stripW, int height, int themeCol, int drawMode)
{
    if (!g_memDC || !g_dibPixels || stripW <= 0 || stripW > g_dibWidth || height > g_dibHeight)
    {
        return;
    }

    const int srcR = (themeCol >= 0) ? (themeCol & 0xFF) : 254;
    const int srcG = (themeCol >= 0) ? ((themeCol >> 8) & 0xFF) : 193;
    const int srcB = (themeCol >= 0) ? ((themeCol >> 16) & 0xFF) : 58;

    int blendType = 0;
    int alpha256 = 128;

    if (drawMode >= 0x20000)
    {
        blendType = drawMode & 0xFF;
        const int rawAlpha = (drawMode - 0x20000) >> 8;
        alpha256 = std::max(0, std::min(256, rawAlpha));
    }
    else if (drawMode > 0)
    {
        blendType = drawMode & 0xFF;
        alpha256 = 256;
    }

    Real_BitBlt(g_memDC, 0, 0, stripW, height, hdcSrc, srcX, srcY, SRCCOPY);
    GdiFlush(); // make sure GDI has finished writing the DIB before we touch its pixels

    if (alpha256 <= 0)
    {
        return;
    }

    const int invAlpha256 = 256 - alpha256;
    const int stride = g_dibWidth;

    for (int row = 0; row < height; ++row)
        for (int col = 0; col < stripW; ++col)
        {
            const int i = row * stride + col;
            const uint32_t dst = g_dibPixels[i];
            const int dstR = (dst >> 16) & 0xFF;
            const int dstG = (dst >> 8) & 0xFF;
            const int dstB = dst & 0xFF;

            int blendedR = srcR;
            int blendedG = srcG;
            int blendedB = srcB;

            switch (blendType)
            {
            case 1: // Add
                blendedR = std::min(255, dstR + srcR);
                blendedG = std::min(255, dstG + srcG);
                blendedB = std::min(255, dstB + srcB);
                break;

            case 2: // Dodge
                blendedR = (srcR >= 255) ? 255 : std::min(255, (dstR * 255) / (255 - srcR));
                blendedG = (srcG >= 255) ? 255 : std::min(255, (dstG * 255) / (255 - srcG));
                blendedB = (srcB >= 255) ? 255 : std::min(255, (dstB * 255) / (255 - srcB));
                break;

            case 3: // Multiply
                blendedR = (dstR * srcR) / 255;
                blendedG = (dstG * srcG) / 255;
                blendedB = (dstB * srcB) / 255;
                break;

            case 4: // Overlay
                blendedR = (dstR < 128) ? ((2 * dstR * srcR) / 255) : (255 - (2 * (255 - dstR) * (255 - srcR)) / 255);
                blendedG = (dstG < 128) ? ((2 * dstG * srcG) / 255) : (255 - (2 * (255 - dstG) * (255 - srcG)) / 255);
                blendedB = (dstB < 128) ? ((2 * dstB * srcB) / 255) : (255 - (2 * (255 - dstB) * (255 - srcB)) / 255);
                break;

            default: // 0 = Normal
                break;
            }

            const uint32_t outR = static_cast<uint32_t>((dstR * invAlpha256 + blendedR * alpha256) >> 8);
            const uint32_t outG = static_cast<uint32_t>((dstG * invAlpha256 + blendedG * alpha256) >> 8);
            const uint32_t outB = static_cast<uint32_t>((dstB * invAlpha256 + blendedB * alpha256) >> 8);

            g_dibPixels[i] = (outR << 16) | (outG << 8) | outB;
        }
}

// True for any blit onto the arrange window whose DC uses client coordinates. We deliberately accept
// partial-height / partial-width blits as well as blits outside WM_PAINT: REAPER sometimes paints the
// canvas in several pieces, and its own play-cursor timer re-blits a narrow strip around its (hidden)
// cursor position. At zoom levels where that strip lands on our playhead column, it used to wipe our
// playhead for a frame (visible flicker), because we only composited into one full-height paint blit.
static bool IsArrangeClientBlit(HDC hdcDest)
{
    if (!g_subclassedArrange || WindowFromDC(hdcDest) != g_subclassedArrange)
    {
        return false;
    }

    POINT dcOrg{};
    POINT clientOrg{ 0, 0 };
    if (GetDCOrgEx(hdcDest, &dcOrg) && ClientToScreen(g_subclassedArrange, &clientOrg))
    {
        if (dcOrg.x != clientOrg.x || dcOrg.y != clientOrg.y)
        {
            return false;
        }
    }

    return true;
}

static BOOL WINAPI Hooked_BitBlt(HDC hdcDest, int x, int y, int cx, int cy, HDC hdcSrc, int xSrc, int ySrc, DWORD rop)
{
    const int playheadX = g_currentPlayheadX;
    const int phWidth = g_playheadWidth.load(std::memory_order_relaxed);

    // Cheap rejects first: only while playing, plain copies, and only if the blit covers our columns
    if (g_wasPlaying && playheadX >= 0 && hdcDest && hdcSrc && rop == SRCCOPY && cx > 0 && cy > 0 &&
        playheadX < (x + cx) && (playheadX + phWidth) > x &&
        GetObjectType(hdcSrc) == OBJ_MEMDC && // only fresh off-screen content (never screen-to-screen copies)
        IsArrangeClientBlit(hdcDest))
    {
        // Clip to the client area: REAPER's themed scrollbars live in the non-client area below/right
        // of the canvas but are blitted through a DC with the same origin, so without this the
        // playhead would be painted over the horizontal scrollbar.
        RECT client{};
        GetClientRect(g_subclassedArrange, &client);

        const int stripL = std::max({ playheadX, x, static_cast<int>(client.left) });
        const int stripR = std::min({ playheadX + phWidth, x + cx, static_cast<int>(client.right) });
        const int bandT = std::max(y, static_cast<int>(client.top));
        const int bandB = std::min(y + cy, static_cast<int>(client.bottom));
        const int stripW = stripR - stripL;
        const int bandH = bandB - bandT;

        if (stripW > 0 && bandH > 0 && EnsureDIBStrip(hdcSrc, phWidth, bandH))
        {
            const int srcStripX = xSrc + (stripL - x);
            const int srcBandY = ySrc + (bandT - y);

            const int themeCol = Reaper_GetThemeColor ? Reaper_GetThemeColor("playcursor_color", 0) : -1;
            PrepareBlendedPlayheadStrip(hdcSrc, srcStripX, srcBandY, stripW, bandH, themeCol, g_savedDrawMode);

            // Slice 1: Left of playhead (full blit height)
            const int leftWidth = stripL - x;
            if (leftWidth > 0)
            {
                Real_BitBlt(hdcDest, x, y, leftWidth, cy, hdcSrc, xSrc, ySrc, SRCCOPY);
            }

            // Slice 2a: playhead columns above the client area (untouched source)
            const int aboveH = bandT - y;
            if (aboveH > 0)
            {
                Real_BitBlt(hdcDest, stripL, y, stripW, aboveH, hdcSrc, srcStripX, ySrc, SRCCOPY);
            }

            // Slice 2b: blended playhead columns inside the client area
            Real_BitBlt(hdcDest, stripL, bandT, stripW, bandH, g_memDC, 0, 0, SRCCOPY);

            // Slice 2c: playhead columns below the client area, e.g. the scrollbar (untouched source)
            const int belowH = (y + cy) - bandB;
            if (belowH > 0)
            {
                Real_BitBlt(hdcDest, stripL, bandB, stripW, belowH, hdcSrc, srcStripX, srcBandY + bandH, SRCCOPY);
            }

            // Slice 3: Right of playhead (full blit height)
            const int rightWidth = (x + cx) - stripR;
            if (rightWidth > 0)
            {
                Real_BitBlt(hdcDest, stripR, y, rightWidth, cy, hdcSrc, srcStripX + stripW, ySrc, SRCCOPY);
            }

            return TRUE;
        }
    }

    return Real_BitBlt(hdcDest, x, y, cx, cy, hdcSrc, xSrc, ySrc, rop);
}

static void InstallBitBltHook()
{
    HMODULE hMod = GetModuleHandleW(nullptr);
    if (!hMod)
    {
        return;
    }

    auto* base = reinterpret_cast<uint8_t*>(hMod);
    auto* dos = reinterpret_cast<PIMAGE_DOS_HEADER>(base);
    if (dos->e_magic != IMAGE_DOS_SIGNATURE)
    {
        return;
    }

    auto* nt = reinterpret_cast<PIMAGE_NT_HEADERS>(base + dos->e_lfanew);
    if (nt->Signature != IMAGE_NT_SIGNATURE)
    {
        return;
    }

    const DWORD importRva = nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_IMPORT].VirtualAddress;
    if (!importRva)
    {
        return;
    }

    auto* importDesc = reinterpret_cast<PIMAGE_IMPORT_DESCRIPTOR>(base + importRva);
    for (; importDesc->Name; ++importDesc)
    {
        const char* dllName = reinterpret_cast<const char*>(base + importDesc->Name);
        if (_stricmp(dllName, "GDI32.dll") != 0)
        {
            continue;
        }

        auto* origThunk = reinterpret_cast<PIMAGE_THUNK_DATA>(base + (importDesc->OriginalFirstThunk ? importDesc->OriginalFirstThunk : importDesc->FirstThunk));
        auto* iatThunk = reinterpret_cast<PIMAGE_THUNK_DATA>(base + importDesc->FirstThunk);

        for (; origThunk->u1.AddressOfData; ++origThunk, ++iatThunk)
        {
            if (IMAGE_SNAP_BY_ORDINAL(origThunk->u1.Ordinal))
            {
                continue;
            }

            auto* importByName = reinterpret_cast<PIMAGE_IMPORT_BY_NAME>(base + origThunk->u1.AddressOfData);
            if (std::strcmp(importByName->Name, "BitBlt") == 0)
            {
                DWORD oldProtect = 0;
                if (VirtualProtect(&iatThunk->u1.Function, sizeof(ULONG_PTR), PAGE_READWRITE, &oldProtect))
                {
                    g_iatBitBltSlot = reinterpret_cast<void**>(&iatThunk->u1.Function);
                    Real_BitBlt = reinterpret_cast<BitBlt_t>(iatThunk->u1.Function);
                    iatThunk->u1.Function = reinterpret_cast<ULONG_PTR>(&Hooked_BitBlt);
                    VirtualProtect(&iatThunk->u1.Function, sizeof(ULONG_PTR), oldProtect, &oldProtect);
                }
                return;
            }
        }
    }
}

static void RemoveBitBltHook()
{
    if (g_iatBitBltSlot && Real_BitBlt)
    {
        DWORD oldProtect = 0;
        if (VirtualProtect(g_iatBitBltSlot, sizeof(void*), PAGE_READWRITE, &oldProtect))
        {
            *g_iatBitBltSlot = reinterpret_cast<void*>(Real_BitBlt);
            VirtualProtect(g_iatBitBltSlot, sizeof(void*), oldProtect, &oldProtect);
        }
        g_iatBitBltSlot = nullptr;
    }
}

static LRESULT CALLBACK ArrangeWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam)
{
    if (msg == WM_PAINT && g_wasPlaying)
    {
        // Always repaint the full canvas while playing so the playhead column is refreshed,
        // and guarantee REAPER's native playhead stays hidden even if this paint was triggered
        // synchronously from inside a MIDI editor message.
        ScopedNativeCursorOverride cursorGuard(true);
        InvalidateRect(hwnd, nullptr, FALSE);
        return CallWindowProcW(g_origArrangeProc, hwnd, msg, wParam, lParam);
    }

    return CallWindowProcW(g_origArrangeProc, hwnd, msg, wParam, lParam);
}

static void EnsureArrangeSubclassed(HWND arrangeHwnd)
{
    if (arrangeHwnd && arrangeHwnd != g_subclassedArrange)
    {
        g_origArrangeProc = reinterpret_cast<WNDPROC>(
            SetWindowLongPtrW(arrangeHwnd, GWLP_WNDPROC, reinterpret_cast<LONG_PTR>(ArrangeWndProc))
            );
        g_subclassedArrange = arrangeHwnd;
    }
}

static void RestoreArrangeSubclass()
{
    if (g_subclassedArrange && g_origArrangeProc)
    {
        SetWindowLongPtrW(g_subclassedArrange, GWLP_WNDPROC, reinterpret_cast<LONG_PTR>(g_origArrangeProc));
        g_subclassedArrange = nullptr;
        g_origArrangeProc = nullptr;
    }
}

static LRESULT CALLBACK MidiEditorSubclassProc(HWND hwnd, UINT uMsg, WPARAM wParam, LPARAM lParam, UINT_PTR uIdSubclass, DWORD_PTR /*dwRefData*/)
{
    if (uMsg == WM_NCDESTROY)
    {
        RemoveWindowSubclass(hwnd, MidiEditorSubclassProc, uIdSubclass);
        g_subclassedMidiHwnds.erase(
            std::remove(g_subclassedMidiHwnds.begin(), g_subclassedMidiHwnds.end(), hwnd),
            g_subclassedMidiHwnds.end());
        if (hwnd == g_lastSeenMidiEditor)
        {
            g_lastSeenMidiEditor = nullptr;
        }
        return DefSubclassProc(hwnd, uMsg, wParam, lParam);
    }

    // Skip high-frequency non-drawing query messages to avoid unnecessary theme lookups
    if (uMsg == WM_NCHITTEST || uMsg == WM_SETCURSOR || uMsg == WM_GETTEXT ||
        uMsg == WM_GETTEXTLENGTH || uMsg == WM_GETDLGCODE || uMsg == WM_GETOBJECT)
    {
        return DefSubclassProc(hwnd, uMsg, wParam, lParam);
    }

    ScopedNativeCursorOverride cursorGuard(false);
    return DefSubclassProc(hwnd, uMsg, wParam, lParam);
}

static void SubclassMidiWindow(HWND hwnd)
{
    if (!hwnd || !IsWindow(hwnd))
    {
        return;
    }
    if (hwnd == g_hwndMain || hwnd == g_subclassedArrange || hwnd == g_settingsHwnd || hwnd == g_msgHwnd)
    {
        return;
    }
    if (std::find(g_subclassedMidiHwnds.begin(), g_subclassedMidiHwnds.end(), hwnd) != g_subclassedMidiHwnds.end())
    {
        return;
    }

    if (SetWindowSubclass(hwnd, MidiEditorSubclassProc, MIDI_SUBCLASS_ID, 0))
    {
        g_subclassedMidiHwnds.push_back(hwnd);
    }
}

static void EnsureMidiEditorSubclassed()
{
    if (!MIDIEditor_GetActive)
    {
        return;
    }

    HWND midiHwnd = MIDIEditor_GetActive();
    if (!midiHwnd || !IsWindow(midiHwnd))
    {
        g_lastSeenMidiEditor = nullptr;
        return;
    }

    ++g_midiScanCounter;
    if (midiHwnd != g_lastSeenMidiEditor || (g_midiScanCounter % 60) == 0)
    {
        // Prune any stale handles defensively
        g_subclassedMidiHwnds.erase(
            std::remove_if(g_subclassedMidiHwnds.begin(), g_subclassedMidiHwnds.end(),
                [](HWND h) { return !h || !IsWindow(h); }),
            g_subclassedMidiHwnds.end());

        g_lastSeenMidiEditor = midiHwnd;
        SubclassMidiWindow(midiHwnd);
        EnumChildWindows(midiHwnd, [](HWND child, LPARAM) -> BOOL
            {
                SubclassMidiWindow(child);
                return TRUE;
            }, 0);
    }
}

static void RestoreMidiEditorSubclasses()
{
    for (HWND hwnd : g_subclassedMidiHwnds)
    {
        if (hwnd && IsWindow(hwnd))
        {
            RemoveWindowSubclass(hwnd, MidiEditorSubclassProc, MIDI_SUBCLASS_ID);
        }
    }
    g_subclassedMidiHwnds.clear();
    g_lastSeenMidiEditor = nullptr;
}

static void OnMainThreadVBlank()
{
    if (!g_hwndMain || !GetPlayState || !GetPlayPosition || !GetSet_ArrangeView2 || !GetHZoomLevel)
    {
        return;
    }

    HWND arrangeHwnd = GetDlgItem(g_hwndMain, 1000);
    if (!arrangeHwnd)
    {
        return;
    }

    EnsureArrangeSubclassed(arrangeHwnd);
    EnsureMidiEditorSubclassed();

    const int playState = GetPlayState();
    const bool isPlaying = (playState & 1) != 0 && (playState & 2) == 0;
    if (!isPlaying)
    {
        if (g_wasPlaying)
        {
            g_wasPlaying = false;
            g_lastRawPos = -1.0;
            g_lastScrollPx = -1;
            g_currentPlayheadX = -1;
            g_followPaused = false;
            SetNativePlayheadHidden(false);
            InvalidateRect(arrangeHwnd, nullptr, FALSE);
        }
        return;
    }

    SetNativePlayheadHidden(true);

    if (GetToggleCommandState && Main_OnCommand)
    {
        if (GetToggleCommandState(ACTION_CONT_SCROLL) == 1)
        {
            Main_OnCommand(ACTION_CONT_SCROLL, 0);
        }
        if (GetToggleCommandState(ACTION_AUTO_SCROLL) == 1)
        {
            Main_OnCommand(ACTION_AUTO_SCROLL, 0);
        }
    }

    RECT rc{};
    GetClientRect(arrangeHwnd, &rc);
    const int width = rc.right - rc.left;
    if (width <= 0)
    {
        return;
    }

    LARGE_INTEGER now{};
    QueryPerformanceCounter(&now);

    const double rawPos = GetPlayPosition();
    const double playRate = Master_GetPlayRate ? Master_GetPlayRate(nullptr) : 1.0;
    const double currentZoom = GetHZoomLevel();
    if (currentZoom <= 0.0001)
    {
        return;
    }

    const double leadOffsetSec = (g_visualOffsetMs.load(std::memory_order_relaxed) * 0.001) * playRate;

    if (!g_wasPlaying)
    {
        g_wasPlaying = true;
        g_lastFrameTime = now;
        g_lastRawPos = rawPos;
        g_lastRawPosQpc = now;
        g_smoothPlayPos = rawPos + leadOffsetSec;
        g_lastScrollPx = -1;

        double startTime = 0.0;
        double endTime = 0.0;
        GetSet_ArrangeView2(nullptr, false, 0, 0, &startTime, &endTime);
        g_cachedSpan = endTime - startTime;
        g_viewStart = startTime;
        g_cachedZoom = currentZoom;
        g_cachedWidth = width;

        // If playback starts with the playhead already visible to the left of the anchor, let it
        // glide to the anchor first (no jump), then start scrolling - same as a look-ahead catch-up.
        g_followPaused = false;
        if (g_scrollEnabled.load(std::memory_order_relaxed))
        {
            const double anchorPx = std::round(static_cast<double>(width) * g_anchorRatio.load(std::memory_order_relaxed));
            const double startPx = (g_smoothPlayPos - startTime) * currentZoom;
            if (startPx >= 0.0 && startPx < anchorPx)
            {
                g_followPaused = true;
                g_prevFreePlayheadPx = startPx;
            }
        }
    }

    // Tolerant compare: re-setting the view can nudge REAPER's zoom by a few ULPs, which must not
    // be mistaken for a real zoom change (that would force a full re-scroll every frame).
    const bool zoomChanged = std::abs(currentZoom - g_cachedZoom) > (g_cachedZoom * 1e-9);
    if (zoomChanged || width != g_cachedWidth || g_cachedSpan <= 0.0001)
    {
        double startTime = 0.0;
        double endTime = 0.0;
        GetSet_ArrangeView2(nullptr, false, 0, 0, &startTime, &endTime);
        g_cachedSpan = endTime - startTime;
        g_viewStart = startTime;
        g_cachedZoom = currentZoom;
        g_cachedWidth = width;
        g_lastScrollPx = -1;
    }

    // Track exact QPC timestamp of each fresh GetPlayPosition() tick so we can extrapolate
    // continuously between ticks without ever pulling the playhead back toward stale values
    if (rawPos != g_lastRawPos)
    {
        g_lastRawPos = rawPos;
        g_lastRawPosQpc = now;
    }

    const double elapsedSinceRawTick = static_cast<double>(now.QuadPart - g_lastRawPosQpc.QuadPart) / static_cast<double>(g_qpcFreq.QuadPart);
    const double clampedElapsed = std::min(0.100, std::max(0.0, elapsedSinceRawTick));
    const double trueAudioPosNow = rawPos + (clampedElapsed * playRate) + leadOffsetSec;

    const double frameDelta = static_cast<double>(now.QuadPart - g_lastFrameTime.QuadPart) / static_cast<double>(g_qpcFreq.QuadPart);
    g_lastFrameTime = now;

    // Advance monotonically at 240 Hz and gently phase-lock to the extrapolated audio clock
    const double prevSmoothPos = g_smoothPlayPos;
    g_smoothPlayPos += frameDelta * playRate;

    const double drift = trueAudioPosNow - g_smoothPlayPos;
    if (std::abs(drift) > 0.150 || frameDelta > 0.100)
    {
        // Genuine discontinuity (seek, loop wrap, stall) - snap straight to the audio clock
        g_smoothPlayPos = trueAudioPosNow;
    }
    else
    {
        g_smoothPlayPos += drift * 0.05;
        // Small phase corrections must never move the playhead backwards, otherwise the scroll
        // pixel can flip N -> N-1 -> N (visible back-and-forth at low zoom levels).
        if (playRate >= 0.0 && g_smoothPlayPos < prevSmoothPos)
        {
            g_smoothPlayPos = prevSmoothPos;
        }
    }

    bool viewportShifted = false;

    if (g_scrollEnabled.load(std::memory_order_relaxed))
    {
        const double anchor = g_anchorRatio.load(std::memory_order_relaxed);
        const int anchorPx = static_cast<int>(std::round(static_cast<double>(width) * anchor));
        const int64_t playheadTotalPx = static_cast<int64_t>(std::llround(g_smoothPlayPos * currentZoom));

        // Read REAPER's current view so we can tell if the user has panned it themselves
        double curStart = 0.0;
        double curEnd = 0.0;
        GetSet_ArrangeView2(nullptr, false, 0, 0, &curStart, &curEnd);

        if (!g_followPaused && std::abs(curStart - g_viewStart) * currentZoom > 0.5)
        {
            // View moved without us (scroll wheel, scrollbar, hand-drag, etc.) -> stop following
            g_followPaused = true;
            g_prevFreePlayheadPx = (g_smoothPlayPos - curStart) * currentZoom;
        }

        if (g_followPaused)
        {
            g_viewStart = curStart;
            if (curEnd - curStart > 0.0001)
            {
                g_cachedSpan = curEnd - curStart;
            }

            const double freePx = (g_smoothPlayPos - curStart) * currentZoom;
            g_currentPlayheadX = static_cast<int>(std::round(freePx));

            // Resume when the playhead catches up with the anchor (user looked ahead), or when it
            // runs off the right edge after having been visible (user looked behind).
            const bool caughtUp = (g_prevFreePlayheadPx < anchorPx) && (freePx >= anchorPx);
            const bool ranOffRight = (g_prevFreePlayheadPx >= 0.0 && g_prevFreePlayheadPx < width) && (freePx >= width);
            g_prevFreePlayheadPx = freePx;

            if (caughtUp || ranOffRight)
            {
                g_followPaused = false;
                g_lastScrollPx = -1;
            }
        }

        if (!g_followPaused)
        {
            const int64_t targetScrollPx = std::max<int64_t>(0, playheadTotalPx - static_cast<int64_t>(anchorPx));

            // Only call GetSet_ArrangeView2 when the scroll position actually shifts by >= 1 integer pixel!
            // This prevents flushing REAPER's waveform cache on stationary/sub-pixel frames.
            if (targetScrollPx != g_lastScrollPx)
            {
                g_lastScrollPx = targetScrollPx;

                auto viewStartToPx = [currentZoom](double start) -> int64_t
                    {
                        return static_cast<int64_t>(std::llround(start * currentZoom - SCROLL_REQ_BIAS_PX));
                    };

                double reqStart = (targetScrollPx > 0)
                    ? (static_cast<double>(targetScrollPx) + SCROLL_REQ_BIAS_PX) / currentZoom
                    : 0.0;

                double actualStart = reqStart;
                double actualEnd = reqStart + g_cachedSpan;
                for (int attempt = 0; attempt < 2; ++attempt)
                {
                    double newStart = reqStart;
                    double newEnd = reqStart + g_cachedSpan;
                    GetSet_ArrangeView2(nullptr, true, 0, 0, &newStart, &newEnd);

                    GetSet_ArrangeView2(nullptr, false, 0, 0, &actualStart, &actualEnd);
                    const int64_t gotPx = viewStartToPx(actualStart);
                    if (gotPx == targetScrollPx || targetScrollPx == 0)
                    {
                        break;
                    }
                    // REAPER landed on a different pixel - nudge the request once and retry
                    reqStart += static_cast<double>(targetScrollPx - gotPx) / currentZoom;
                }

                g_viewStart = actualStart;
                g_actualScrollPx = viewStartToPx(actualStart);
                viewportShifted = true;
            }

            // Place the playhead using the same integer pixel grid REAPER drew the content with,
            // so playhead and content always move in lock-step.
            g_currentPlayheadX = static_cast<int>(playheadTotalPx - g_actualScrollPx);
        }
    }
    else
    {
        double startTime = 0.0;
        double endTime = 0.0;
        GetSet_ArrangeView2(nullptr, false, 0, 0, &startTime, &endTime);
        g_viewStart = startTime;
        g_cachedSpan = endTime - startTime;
        g_currentPlayheadX = static_cast<int>(std::round((g_smoothPlayPos - g_viewStart) * currentZoom));
    }

    InvalidateRect(arrangeHwnd, nullptr, FALSE);
    UpdateWindow(arrangeHwnd);

    if (viewportShifted)
    {
        HWND timelineHwnd = GetDlgItem(g_hwndMain, 1005);
        if (timelineHwnd)
        {
            InvalidateRect(timelineHwnd, nullptr, FALSE);
            UpdateWindow(timelineHwnd);
        }
    }
}

// Live non-modal Settings Window
static void UpdateSettingsLabels()
{
    if (g_offsetLabel)
    {
        wchar_t buf[128]{};
        const int ms = static_cast<int>(std::round(g_visualOffsetMs.load(std::memory_order_relaxed)));
        std::swprintf(buf, 128, L"Playhead Visual Offset: %+d ms  (+ = earlier, - = later)", ms);
        SetWindowTextW(g_offsetLabel, buf);
    }
    if (g_anchorLabel)
    {
        wchar_t buf[128]{};
        const int pct = static_cast<int>(std::round(g_anchorRatio.load(std::memory_order_relaxed) * 100.0));
        std::swprintf(buf, 128, L"Scroll Playhead Anchor Position: %d%% of screen width", pct);
        SetWindowTextW(g_anchorLabel, buf);
    }
    if (g_widthLabel)
    {
        wchar_t buf[128]{};
        std::swprintf(buf, 128, L"Playhead Width: %d px  (REAPER native = 2 px)", g_playheadWidth.load(std::memory_order_relaxed));
        SetWindowTextW(g_widthLabel, buf);
    }
}

static LRESULT CALLBACK SettingsWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam)
{
    switch (msg)
    {
    case WM_HSCROLL:
    {
        HWND ctrl = reinterpret_cast<HWND>(lParam);
        if (ctrl == g_offsetSlider)
        {
            const int pos = static_cast<int>(SendMessageW(g_offsetSlider, TBM_GETPOS, 0, 0));
            const int ms = pos + OFFSET_MIN_MS;
            g_visualOffsetMs.store(static_cast<double>(ms), std::memory_order_relaxed);
            UpdateSettingsLabels();
            SaveSettings();
        }
        else if (ctrl == g_anchorSlider)
        {
            const int pct = static_cast<int>(SendMessageW(g_anchorSlider, TBM_GETPOS, 0, 0));
            g_anchorRatio.store(static_cast<double>(pct) * 0.01, std::memory_order_relaxed);
            g_lastScrollPx = -1;
            UpdateSettingsLabels();
            SaveSettings();
        }
        else if (ctrl == g_widthSlider)
        {
            const int w = static_cast<int>(SendMessageW(g_widthSlider, TBM_GETPOS, 0, 0));
            g_playheadWidth.store(std::max(PLAYHEAD_WIDTH_MIN, std::min(PLAYHEAD_WIDTH_MAX, w)), std::memory_order_relaxed);
            UpdateSettingsLabels();
            SaveSettings();
        }
        return 0;
    }

    case WM_COMMAND:
    {
        const int id = LOWORD(wParam);
        if (id == IDC_CHECK_SCROLL)
        {
            const bool checked = (SendMessageW(g_scrollCheckbox, BM_GETCHECK, 0, 0) == BST_CHECKED);
            g_scrollEnabled.store(checked, std::memory_order_relaxed);
            g_lastScrollPx = -1;
            SaveSettings();
        }
        else if (id == IDC_BTN_RESET)
        {
            g_visualOffsetMs.store(0.0, std::memory_order_relaxed);
            g_anchorRatio.store(0.50, std::memory_order_relaxed);
            g_playheadWidth.store(2, std::memory_order_relaxed);
            g_lastScrollPx = -1;
            SendMessageW(g_offsetSlider, TBM_SETPOS, TRUE, 0 - OFFSET_MIN_MS);
            SendMessageW(g_anchorSlider, TBM_SETPOS, TRUE, 50);
            SendMessageW(g_widthSlider, TBM_SETPOS, TRUE, 2);
            UpdateSettingsLabels();
            SaveSettings();
        }
        return 0;
    }

    case WM_CLOSE:
        DestroyWindow(hwnd);
        return 0;

    case WM_DESTROY:
        g_settingsHwnd = nullptr;
        g_offsetSlider = nullptr;
        g_offsetLabel = nullptr;
        g_anchorSlider = nullptr;
        g_anchorLabel = nullptr;
        g_widthSlider = nullptr;
        g_widthLabel = nullptr;
        g_scrollCheckbox = nullptr;
        return 0;
    }

    return DefWindowProcW(hwnd, msg, wParam, lParam);
}

static void OpenSettingsWindow()
{
    if (g_settingsHwnd && IsWindow(g_settingsHwnd))
    {
        ShowWindow(g_settingsHwnd, SW_SHOWNORMAL);
        SetForegroundWindow(g_settingsHwnd);
        return;
    }

    INITCOMMONCONTROLSEX icex{ sizeof(INITCOMMONCONTROLSEX), ICC_BAR_CLASSES | ICC_STANDARD_CLASSES };
    InitCommonControlsEx(&icex);

    WNDCLASSW wc{};
    if (!GetClassInfoW(g_hInst, L"ReaperSmoothScrollSettingsWnd", &wc))
    {
        wc.lpfnWndProc = SettingsWndProc;
        wc.hInstance = g_hInst;
        wc.hCursor = LoadCursor(nullptr, IDC_ARROW);
        wc.hbrBackground = reinterpret_cast<HBRUSH>(COLOR_BTNFACE + 1);
        wc.lpszClassName = L"ReaperSmoothScrollSettingsWnd";
        RegisterClassW(&wc);
    }

    int winX = 200;
    int winY = 200;
    const int winW = 430;
    const int winH = 294;
    if (g_hwndMain && IsWindow(g_hwndMain))
    {
        RECT mainRc{};
        if (GetWindowRect(g_hwndMain, &mainRc))
        {
            winX = mainRc.left + ((mainRc.right - mainRc.left) - winW) / 2;
            winY = mainRc.top + ((mainRc.bottom - mainRc.top) - winH) / 2;
        }
    }

    g_settingsHwnd = CreateWindowExW(
        WS_EX_TOPMOST,
        L"ReaperSmoothScrollSettingsWnd",
        L"SmoothScroll Live Settings",
        WS_POPUP | WS_CAPTION | WS_SYSMENU | WS_VISIBLE,
        winX, winY, winW, winH,
        g_hwndMain, nullptr, g_hInst, nullptr
    );

    if (!g_settingsHwnd)
    {
        return;
    }

    HFONT hFont = static_cast<HFONT>(GetStockObject(DEFAULT_GUI_FONT));

    g_offsetLabel = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | WS_VISIBLE, 16, 14, 390, 20, g_settingsHwnd, nullptr, g_hInst, nullptr);
    SendMessageW(g_offsetLabel, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    g_offsetSlider = CreateWindowExW(0, TRACKBAR_CLASSW, L"", WS_CHILD | WS_VISIBLE | TBS_AUTOTICKS, 12, 36, 394, 32, g_settingsHwnd, reinterpret_cast<HMENU>(IDC_SLIDER_OFFSET), g_hInst, nullptr);
    SendMessageW(g_offsetSlider, TBM_SETRANGE, TRUE, MAKELONG(0, OFFSET_MAX_MS - OFFSET_MIN_MS));
    SendMessageW(g_offsetSlider, TBM_SETTICFREQ, 25, 0);
    const int curOffsetPos = static_cast<int>(std::round(g_visualOffsetMs.load(std::memory_order_relaxed))) - OFFSET_MIN_MS;
    SendMessageW(g_offsetSlider, TBM_SETPOS, TRUE, std::max(0, std::min(OFFSET_MAX_MS - OFFSET_MIN_MS, curOffsetPos)));

    g_anchorLabel = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | WS_VISIBLE, 16, 78, 390, 20, g_settingsHwnd, nullptr, g_hInst, nullptr);
    SendMessageW(g_anchorLabel, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    g_anchorSlider = CreateWindowExW(0, TRACKBAR_CLASSW, L"", WS_CHILD | WS_VISIBLE | TBS_AUTOTICKS, 12, 100, 394, 32, g_settingsHwnd, reinterpret_cast<HMENU>(IDC_SLIDER_ANCHOR), g_hInst, nullptr);
    SendMessageW(g_anchorSlider, TBM_SETRANGE, TRUE, MAKELONG(10, 90));
    SendMessageW(g_anchorSlider, TBM_SETTICFREQ, 10, 0);
    const int curAnchorPct = static_cast<int>(std::round(g_anchorRatio.load(std::memory_order_relaxed) * 100.0));
    SendMessageW(g_anchorSlider, TBM_SETPOS, TRUE, std::max(10, std::min(90, curAnchorPct)));

    g_widthLabel = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | WS_VISIBLE, 16, 142, 390, 20, g_settingsHwnd, nullptr, g_hInst, nullptr);
    SendMessageW(g_widthLabel, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    g_widthSlider = CreateWindowExW(0, TRACKBAR_CLASSW, L"", WS_CHILD | WS_VISIBLE | TBS_AUTOTICKS, 12, 164, 394, 32, g_settingsHwnd, reinterpret_cast<HMENU>(static_cast<INT_PTR>(IDC_SLIDER_WIDTH)), g_hInst, nullptr);
    SendMessageW(g_widthSlider, TBM_SETRANGE, TRUE, MAKELONG(PLAYHEAD_WIDTH_MIN, PLAYHEAD_WIDTH_MAX));
    SendMessageW(g_widthSlider, TBM_SETTICFREQ, 1, 0);
    SendMessageW(g_widthSlider, TBM_SETPOS, TRUE, g_playheadWidth.load(std::memory_order_relaxed));

    g_scrollCheckbox = CreateWindowExW(0, L"BUTTON", L"Enable continuous smooth scrolling during playback", WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX, 16, 208, 280, 24, g_settingsHwnd, reinterpret_cast<HMENU>(IDC_CHECK_SCROLL), g_hInst, nullptr);
    SendMessageW(g_scrollCheckbox, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);
    SendMessageW(g_scrollCheckbox, BM_SETCHECK, g_scrollEnabled.load(std::memory_order_relaxed) ? BST_CHECKED : BST_UNCHECKED, 0);

    HWND hResetBtn = CreateWindowExW(0, L"BUTTON", L"Reset defaults", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 306, 208, 96, 24, g_settingsHwnd, reinterpret_cast<HMENU>(IDC_BTN_RESET), g_hInst, nullptr);
    SendMessageW(hResetBtn, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    UpdateSettingsLabels();
    ShowWindow(g_settingsHwnd, SW_SHOWNORMAL);
    UpdateWindow(g_settingsHwnd);
    SetForegroundWindow(g_settingsHwnd);
}

static bool HandlePluginCommand(int command)
{
    if (command != 0 && command == g_cmdOpenSettings)
    {
        OpenSettingsWindow();
        return true;
    }
    if (command != 0 && command == g_cmdToggleScroll)
    {
        const bool next = !g_scrollEnabled.load(std::memory_order_relaxed);
        g_scrollEnabled.store(next, std::memory_order_relaxed);
        g_lastScrollPx = -1;
        if (g_scrollCheckbox && IsWindow(g_scrollCheckbox))
        {
            SendMessageW(g_scrollCheckbox, BM_SETCHECK, next ? BST_CHECKED : BST_UNCHECKED, 0);
        }
        SaveSettings();
        return true;
    }
    return false;
}

static bool HookCommandProc(int command, int flag)
{
    return HandlePluginCommand(command);
}

static bool HookCommandProc2(KbdSectionInfo* sec, int command, int val, int val2, int relmode, HWND hwnd)
{
    return HandlePluginCommand(command);
}

static int ToggleActionCallback(int command_id)
{
    if (command_id != 0 && command_id == g_cmdToggleScroll)
    {
        return g_scrollEnabled.load(std::memory_order_relaxed) ? 1 : 0;
    }
    return -1;
}

static void InsertIntoExtensionsMenu()
{
    if (!g_hwndMain || !g_cmdOpenSettings)
    {
        return;
    }

    if (AddExtensionsMainMenu)
    {
        AddExtensionsMainMenu();
    }

    HMENU hMainMenu = GetMenu(g_hwndMain);
    if (!hMainMenu)
    {
        return;
    }

    const int count = GetMenuItemCount(hMainMenu);
    for (int i = 0; i < count; ++i)
    {
        wchar_t title[64]{};
        if (GetMenuStringW(hMainMenu, i, title, 64, MF_BYPOSITION) > 0)
        {
            if (wcsstr(title, L"Extensions") != nullptr || wcsstr(title, L"&Extensions") != nullptr)
            {
                HMENU hExtMenu = GetSubMenu(hMainMenu, i);
                if (hExtMenu)
                {
                    AppendMenuW(hExtMenu, MF_STRING, static_cast<UINT_PTR>(g_cmdOpenSettings), L"SmoothScroll Live Settings...");
                    if (g_cmdToggleScroll)
                    {
                        AppendMenuW(hExtMenu, MF_STRING, static_cast<UINT_PTR>(g_cmdToggleScroll), L"SmoothScroll: Toggle Continuous Scroll");
                    }
                }
                break;
            }
        }
    }
}

static LRESULT CALLBACK MsgWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam)
{
    if (msg == WM_SMOOTH_TICK)
    {
        OnMainThreadVBlank();
        g_tickInFlight.store(false, std::memory_order_release);
        return 0;
    }
    return DefWindowProcW(hwnd, msg, wParam, lParam);
}

static void VBlankThreadProc()
{
    timeBeginPeriod(1);
    while (g_running.load(std::memory_order_acquire))
    {
        if (FAILED(DwmFlush()))
        {
            Sleep(4);
        }

        if (!g_tickInFlight.exchange(true, std::memory_order_acq_rel))
        {
            if (g_msgHwnd)
            {
                PostMessageW(g_msgHwnd, WM_SMOOTH_TICK, 0, 0);
            }
            else
            {
                g_tickInFlight.store(false, std::memory_order_release);
            }
        }
    }
    timeEndPeriod(1);
}

extern "C" __declspec(dllexport) int ReaperPluginEntry(HINSTANCE hInstance, reaper_plugin_info_t* rec)
{
    if (!rec)
    {
        g_running.store(false, std::memory_order_release);
        if (g_vblankThread.joinable())
        {
            g_vblankThread.join();
        }
        RemoveBitBltHook();
        RestoreMidiEditorSubclasses();
        RestoreArrangeSubclass();
        SetNativePlayheadHidden(false);
        CleanupDIB();
        if (g_settingsHwnd)
        {
            DestroyWindow(g_settingsHwnd);
            g_settingsHwnd = nullptr;
        }
        if (g_msgHwnd)
        {
            DestroyWindow(g_msgHwnd);
            g_msgHwnd = nullptr;
        }
        return 0;
    }

    if (rec->caller_version != REAPER_PLUGIN_VERSION || !rec->GetFunc)
    {
        return 0;
    }

    g_hInst = hInstance;
    g_hwndMain = rec->hwnd_main;
    *(void**)&GetPlayState = rec->GetFunc("GetPlayState");
    *(void**)&GetPlayPosition = rec->GetFunc("GetPlayPosition");
    *(void**)&GetHZoomLevel = rec->GetFunc("GetHZoomLevel");
    *(void**)&GetToggleCommandState = rec->GetFunc("GetToggleCommandState");
    *(void**)&Main_OnCommand = rec->GetFunc("Main_OnCommand");
    *(void**)&GetSet_ArrangeView2 = rec->GetFunc("GetSet_ArrangeView2");
    *(void**)&Master_GetPlayRate = rec->GetFunc("Master_GetPlayRate");
    *(void**)&Reaper_GetThemeColor = rec->GetFunc("GetThemeColor");
    *(void**)&Reaper_SetThemeColor = rec->GetFunc("SetThemeColor");
    *(void**)&GetLastColorThemeFile = rec->GetFunc("GetLastColorThemeFile");
    *(void**)&GetExtState = rec->GetFunc("GetExtState");
    *(void**)&SetExtState = rec->GetFunc("SetExtState");
    *(void**)&AddExtensionsMainMenu = rec->GetFunc("AddExtensionsMainMenu");
    *(void**)&MIDIEditor_GetActive = rec->GetFunc("MIDIEditor_GetActive");

    LoadSettings();
    QueryPerformanceFrequency(&g_qpcFreq);
    InstallBitBltHook();

    if (rec->Register)
    {
        static custom_action_register_t actSettings{ 0, "SMOOTHSCROLL_SETTINGS", "SmoothScroll: Open live settings window...", nullptr };
        static custom_action_register_t actToggle{ 0, "SMOOTHSCROLL_TOGGLE_SCROLL", "SmoothScroll: Toggle smooth continuous scrolling", nullptr };
        g_cmdOpenSettings = rec->Register("custom_action", &actSettings);
        g_cmdToggleScroll = rec->Register("custom_action", &actToggle);
        rec->Register("hookcommand", reinterpret_cast<void*>(&HookCommandProc));
        rec->Register("hookcommand2", reinterpret_cast<void*>(&HookCommandProc2));
        rec->Register("toggleaction", reinterpret_cast<void*>(&ToggleActionCallback));
    }

    InsertIntoExtensionsMenu();

    WNDCLASSW wc{};
    wc.lpfnWndProc = MsgWndProc;
    wc.hInstance = hInstance;
    wc.lpszClassName = L"ReaperSmoothScrollMsgWnd";
    RegisterClassW(&wc);

    g_msgHwnd = CreateWindowExW(0, wc.lpszClassName, L"", 0, 0, 0, 0, 0, HWND_MESSAGE, nullptr, hInstance, nullptr);

    g_running.store(true, std::memory_order_release);
    g_vblankThread = std::thread(VBlankThreadProc);

    return 1;
}