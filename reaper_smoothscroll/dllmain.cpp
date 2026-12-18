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
#include <climits>
#include <string>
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
static void* (*MIDIEditor_GetTake)(HWND midieditor) = nullptr;
static int (*MIDIEditor_GetMode)(HWND midieditor) = nullptr;
static bool (*MIDIEditor_OnCommand)(HWND midieditor, int command_id) = nullptr;
static int (*MIDIEditor_GetSetting_int)(HWND midieditor, const char* setting_desc) = nullptr;
static int (*GetToggleCommandStateEx)(int section_id, int command_id) = nullptr;
static void* (*GetMediaItemTake_Item)(void* take) = nullptr;
static void* (*GetTake)(void* item, int takeidx) = nullptr;
static int (*CountTakes)(void* item) = nullptr;
static bool (*GetItemStateChunk)(void* item, char* strNeedBig, int strNeedBig_sz, bool isundoOptional) = nullptr;
static double (*MIDI_GetPPQPosFromProjTime)(void* take, double projtime) = nullptr;
static double (*MIDI_GetProjTimeFromPPQPos)(void* take, double ppqpos) = nullptr;
static double (*TimeMap2_timeToQN)(void* proj, double tpos) = nullptr;
static double (*GetMediaItemInfo_Value)(void* item, const char* parmname) = nullptr;
static BOOL(*CoolSB_GetScrollInfo)(HWND hwnd, int nBar, LPSCROLLINFO lpsi) = nullptr;
static int (*CoolSB_SetScrollPos)(HWND hwnd, int nBar, int nPos, BOOL fRedraw) = nullptr;
static int (*CoolSB_SetScrollInfo)(HWND hwnd, int nBar, LPSCROLLINFO lpsi, BOOL fRedraw) = nullptr;
static void (*ShowConsoleMsg)(const char* msg) = nullptr;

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
static HWND g_autoResumeCheckbox = nullptr;
static HWND g_preserveMidiZoomCheckbox = nullptr;

static HWND g_subclassedArrange = nullptr;
static WNDPROC g_origArrangeProc = nullptr;
static std::vector<HWND> g_subclassedMidiHwnds;
static HWND g_lastSeenMidiEditor = nullptr;
static uint32_t g_midiScanCounter = 0;
static std::atomic<bool> g_running{ false };
static std::atomic<bool> g_tickInFlight{ false };
static std::thread g_vblankThread;

// Registered Action IDs (Main section = 0, MIDI Editor section = 32060)
static int g_cmdOpenSettings = 0;
static int g_cmdToggleScroll = 0;
static int g_cmdJumpFollow = 0;
static int g_cmdToggleFollow = 0;
static int g_cmdMidiDiagnostics = 0;
static int g_cmdMidiJumpFollow = 0;
static int g_cmdMidiToggleFollow = 0;
static int g_cmdMidiOpenSettings = 0;

// Live user-configurable parameters (persisted via REAPER ExtState)
static std::atomic<double> g_visualOffsetMs{ 0.0 };  // + = earlier, - = later
static std::atomic<double> g_anchorRatio{ 0.50 };    // 0.50 = centre of arrange view
static std::atomic<bool> g_scrollEnabled{ true };    // true = continuous scroll available, false = stationary view + smooth playhead
static std::atomic<bool> g_autoResumeOnCatchup{ false };     // true = auto-resume following when playhead catches up to anchor
static std::atomic<bool> g_preserveZoomOnMidiOpen{ true };   // true = prevent REAPER from zooming out when opening a MIDI item in Project synced mode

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
static double g_lastAppliedLeadOffsetSec = 0.0;
static double g_viewStart = 0.0;
static double g_cachedZoom = 0.0;
static int g_cachedWidth = 0;
static double g_cachedSpan = 0.0;
static int64_t g_lastScrollPx = -1;     // scroll position (px) we last requested
static int64_t g_actualScrollPx = 0;    // scroll position (px) REAPER actually applied
static int g_currentPlayheadX = -1;
static int g_lastPaintedPlayheadX = -1;

// Follow / free-roam panning state:
// Playback starts detached (viewport stays where you are) unless "Jump to playhead and follow"
// was invoked (e.g. in a composite Play + Follow action). Panning away detaches again.
static bool g_followPaused = true;
static bool g_followRequested = false;  // Latched by Jump/Toggle Follow action (handles composite Play + Follow)
static double g_prevFreePlayheadPx = 0.0;

// MIDI editor open-zoom preservation (for Project synced mode)
static bool g_midiWasVisible = false;
static void* g_lastObservedMidiTake = nullptr;
static bool g_hasPreMidiArrView = false;
static double g_preMidiArrStart = 0.0;
static double g_preMidiArrEnd = 0.0;
static LARGE_INTEGER g_midiOpenRestoreUntilQpc{};
static double g_midiOpenRestoreStart = 0.0;
static double g_midiOpenRestoreEnd = 0.0;

// MIDI Editor smooth scrolling & playhead state
enum class MidiTimebase
{
    ProjectBeats,   // 40459 (PPQ ticks)
    ProjectTime,    // 40460 (seconds)
    ProjectSynced,  // 40461 (seconds, synced to arrange view)
    SourceBeats     // 40470 (PPQ ticks)
};

static bool g_midiActiveSmooth = false;
static bool g_midiCalibrated = false;
static bool g_midiNeedsRecalibrate = false;
static bool g_midiInSelfScroll = false;
static HWND g_midiCachedEditorHwnd = nullptr;
static HWND g_midiViewHwnd = nullptr;
static HWND g_midiPianoHwnd = nullptr;
static int g_midiRulerTopPx = 0;
static bool g_midiRulerTopNeedsDetect = true;
static void* g_midiCachedTake = nullptr;
static MidiTimebase g_midiCachedTimebase = MidiTimebase::ProjectBeats;
static int g_midiCachedWidth = 0;
static int g_midiCachedScrollMin = 0;
static int g_midiCachedScrollMax = 0;
static int g_midiCachedPxPerUnit1024 = -1;
static double g_midiPxPerCoord = 0.0;      // pixels per PPQ tick (beats) or pixels per second (time/synced)
static double g_midiOriginOffsetPx = 0.0;  // scrollPos == coord * pxPerCoord + originOffsetPx
static int g_midiLastReqScrollPx = INT_MIN;
static int g_midiLastActualScrollPx = INT_MIN;
static int g_midiPlayheadX = -1;
static int g_midiLastPaintedPlayheadX = -1;
static bool g_midiFollowPaused = false;
static double g_midiPrevFreePlayheadPx = 0.0;
static LARGE_INTEGER g_midiLastCalQpc{};
static LARGE_INTEGER g_midiLastIdleCheckQpc{};
static std::string g_chunkBuf;
static std::string g_lastCfgEditViewLine;

// Diagnostics counters & ring buffers (zero overhead during normal playback)
static uint64_t g_midiBitBltSeen = 0;
static uint64_t g_midiBitBltDrawn = 0;
static uint32_t g_midiCalCount = 0;
static uint32_t g_arrangeZoomChangedCount = 0;
static uint32_t g_arrangeRetryCount = 0;
static uint32_t g_midiRetryCount = 0;

struct MidiTraceEntry
{
    const char* tag = nullptr;
    int reqPos = 0;
    int posBefore = 0;
    int posAfter = 0;
    int playheadX = 0;
    int nMax = 0;
    int attempts = 0;
    double dtMs = 0.0;
};
static constexpr size_t MIDI_TRACE_CAP = 20;
static MidiTraceEntry g_midiCalTrace[MIDI_TRACE_CAP]{};
static size_t g_midiCalTraceHead = 0;
static size_t g_midiCalTraceCount = 0;

static MidiTraceEntry g_midiScrTrace[MIDI_TRACE_CAP]{};
static size_t g_midiScrTraceHead = 0;
static size_t g_midiScrTraceCount = 0;

struct ArrangeTraceEntry
{
    double dtMs = 0.0;
    double setMs = 0.0;
    double tlMs = 0.0;
    double paintMs = 0.0;
    double midiWorkMs = 0.0;
    int64_t targetPx = 0;
    int64_t gotPx = 0;
    double exactActualPx = 0.0;
    double zoomBefore = 0.0;
    double zoomAfter = 0.0;
    int playheadX = 0;
    int attempts = 0;
};
static constexpr size_t ARR_TRACE_CAP = 20;
static ArrangeTraceEntry g_arrTrace[ARR_TRACE_CAP]{};
static size_t g_arrTraceHead = 0;
static size_t g_arrTraceCount = 0;

static void RecordMidiCalTrace(int reqPos, int posBefore, int posAfter, int playheadX, int nMax)
{
    g_midiCalTrace[g_midiCalTraceHead] = { "CAL", reqPos, posBefore, posAfter, playheadX, nMax, 0, 0.0 };
    g_midiCalTraceHead = (g_midiCalTraceHead + 1) % MIDI_TRACE_CAP;
    if (g_midiCalTraceCount < MIDI_TRACE_CAP)
    {
        ++g_midiCalTraceCount;
    }
}

static void RecordMidiScrTrace(const char* tag, int reqPos, int posBefore, int posAfter, int playheadX, int nMax, int attempts, double dtMs)
{
    g_midiScrTrace[g_midiScrTraceHead] = { tag, reqPos, posBefore, posAfter, playheadX, nMax, attempts, dtMs };
    g_midiScrTraceHead = (g_midiScrTraceHead + 1) % MIDI_TRACE_CAP;
    if (g_midiScrTraceCount < MIDI_TRACE_CAP)
    {
        ++g_midiScrTraceCount;
    }
}

static void RecordArrangeTrace(const ArrangeTraceEntry& e)
{
    g_arrTrace[g_arrTraceHead] = e;
    g_arrTraceHead = (g_arrTraceHead + 1) % ARR_TRACE_CAP;
    if (g_arrTraceCount < ARR_TRACE_CAP)
    {
        ++g_arrTraceCount;
    }
}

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

// IAT Hook for GDI32!BitBlt (supports multiple modules: reaper.exe, reaper_midi.dll, etc.)
using BitBlt_t = BOOL(WINAPI*)(HDC, int, int, int, int, HDC, int, int, DWORD);
static BitBlt_t Real_BitBlt = &BitBlt;
struct PatchedIatSlot
{
    HMODULE mod = nullptr;
    void** slot = nullptr;
    void* original = nullptr;
};
static std::vector<PatchedIatSlot> g_iatBitBltSlots;

constexpr UINT WM_SMOOTH_TICK = WM_APP + 0x240;
constexpr UINT_PTR MIDI_SUBCLASS_ID = 0x5253534D; // "RSSM"
constexpr int ACTION_AUTO_SCROLL = 40036;
constexpr int ACTION_CONT_SCROLL = 41817;
constexpr int MIDI_SECTION_ID = 32060;
constexpr int ACTION_MIDI_TIMEBASE_PROJ_BEATS = 40459;
constexpr int ACTION_MIDI_TIMEBASE_PROJ_TIME = 40460;
constexpr int ACTION_MIDI_TIMEBASE_PROJ_SYNCED = 40461;
constexpr int ACTION_MIDI_TIMEBASE_SRC_BEATS = 40470;
constexpr int ACTION_MIDI_AUTO_SCROLL = 40750;
constexpr int BLENDMODE_HIDE_CURSOR = 131072; // 0x20000 = Normal 0.00 (invisible)

constexpr int IDC_SLIDER_OFFSET = 2001;
constexpr int IDC_SLIDER_ANCHOR = 2002;
constexpr int IDC_CHECK_SCROLL = 2003;
constexpr int IDC_BTN_RESET = 2004;
constexpr int IDC_SLIDER_WIDTH = 2005;
constexpr int IDC_CHECK_AUTORESUME = 2006;
constexpr int IDC_CHECK_PRESERVE_MIDI_ZOOM = 2007;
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

    const char* autoResumeStr = GetExtState("ReaperSmoothScroll", "AutoResumeOnCatchup");
    if (autoResumeStr && autoResumeStr[0])
    {
        g_autoResumeOnCatchup.store(std::atoi(autoResumeStr) != 0, std::memory_order_relaxed);
    }

    const char* preserveZoomStr = GetExtState("ReaperSmoothScroll", "PreserveMidiOpenZoom");
    if (preserveZoomStr && preserveZoomStr[0])
    {
        g_preserveZoomOnMidiOpen.store(std::atoi(preserveZoomStr) != 0, std::memory_order_relaxed);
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

    SetExtState("ReaperSmoothScroll", "AutoResumeOnCatchup", g_autoResumeOnCatchup.load(std::memory_order_relaxed) ? "1" : "0", true);
    SetExtState("ReaperSmoothScroll", "PreserveMidiOpenZoom", g_preserveZoomOnMidiOpen.load(std::memory_order_relaxed) ? "1" : "0", true);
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

// True when hdcDest's origin matches targetHwnd's client origin (accepts partial-height/width blits
// and blits outside WM_PAINT so REAPER's own cursor-timer strips cannot wipe our playhead).
static bool IsClientOriginAligned(HDC hdcDest, HWND targetHwnd)
{
    POINT dcOrg{};
    POINT clientOrg{ 0, 0 };
    if (GetDCOrgEx(hdcDest, &dcOrg) && ClientToScreen(targetHwnd, &clientOrg))
    {
        if (dcOrg.x != clientOrg.x || dcOrg.y != clientOrg.y)
        {
            return false;
        }
    }
    return true;
}

static int ColorManhattanDist(COLORREF a, COLORREF b)
{
    return std::abs(static_cast<int>(GetRValue(a)) - static_cast<int>(GetRValue(b))) +
           std::abs(static_cast<int>(GetGValue(a)) - static_cast<int>(GetGValue(b))) +
           std::abs(static_cast<int>(GetBValue(a)) - static_cast<int>(GetBValue(b)));
}

// Detects the exact pixel Y where the MIDI editor ruler ends and the piano roll grid starts by
// scanning the right side of midipianoview (blank ruler header above -> white piano keys below).
// Automatically adapts to theme, DPI scaling, and optional region/marker lanes in the MIDI ruler.
static int DetectMidiRulerHeightFromDC(HDC hdc, int srcX, int srcY, int w, int h)
{
    if (!hdc || w < 24 || h < 120)
    {
        return -1;
    }

    const int xs[3] = { srcX + w - 4, srcX + w - 8, srcX + w - 16 };
    COLORREF hdr[3]{};
    for (int k = 0; k < 3; ++k)
    {
        hdr[k] = GetPixel(hdc, xs[k], srcY + 6);
        if (hdr[k] == CLR_INVALID)
        {
            return -1;
        }
    }

    auto rowDiffersFromHeader = [&](int y) -> bool
    {
        int hits = 0;
        for (int k = 0; k < 3; ++k)
        {
            const COLORREF c = GetPixel(hdc, xs[k], srcY + y);
            if (c != CLR_INVALID && ColorManhattanDist(c, hdr[k]) >= 45)
            {
                ++hits;
            }
        }
        return hits >= 2;
    };

    const int maxY = std::min(220, h - 10);
    for (int y = 24; y <= maxY; ++y)
    {
        if (!rowDiffersFromHeader(y))
        {
            continue;
        }

        // Require sustained change over the next 8 rows so a 1px ruler lane border never false-triggers
        int sustained = 1;
        for (int dy = 1; dy < 8; ++dy)
        {
            if (rowDiffersFromHeader(y + dy))
            {
                ++sustained;
            }
        }
        if (sustained >= 6)
        {
            return y;
        }
    }

    return -1;
}

static int FallbackMidiRulerHeightPx(HWND midiview)
{
    int dpi = 96;
    if (midiview)
    {
        HDC hdc = GetDC(midiview);
        if (hdc)
        {
            dpi = GetDeviceCaps(hdc, LOGPIXELSY);
            ReleaseDC(midiview, hdc);
        }
    }
    return static_cast<int>(std::round(64.0 * static_cast<double>(dpi) / 96.0));
}

static void RefreshMidiRulerHeight(HWND midiHwnd, HWND midiview)
{
    HWND pianoHwnd = (midiHwnd && IsWindow(midiHwnd)) ? GetDlgItem(midiHwnd, 1003) : nullptr;
    if (pianoHwnd != g_midiPianoHwnd)
    {
        g_midiPianoHwnd = pianoHwnd;
        g_midiRulerTopPx = 0;
        g_midiRulerTopNeedsDetect = true;
    }

    if (!g_midiRulerTopNeedsDetect && g_midiRulerTopPx > 0)
    {
        return;
    }

    if (pianoHwnd && IsWindow(pianoHwnd) && IsWindowVisible(pianoHwnd))
    {
        RECT prc{};
        GetClientRect(pianoHwnd, &prc);
        HDC hdc = GetDC(pianoHwnd);
        if (hdc)
        {
            const int detected = DetectMidiRulerHeightFromDC(hdc, 0, 0, prc.right - prc.left, prc.bottom - prc.top);
            ReleaseDC(pianoHwnd, hdc);
            if (detected > 0)
            {
                g_midiRulerTopPx = detected;
                g_midiRulerTopNeedsDetect = false;
                return;
            }
        }
    }

    if (g_midiRulerTopPx <= 0)
    {
        g_midiRulerTopPx = FallbackMidiRulerHeightPx(midiview);
    }
}

static BOOL WINAPI Hooked_BitBlt(HDC hdcDest, int x, int y, int cx, int cy, HDC hdcSrc, int xSrc, int ySrc, DWORD rop)
{
    // Cheap rejects first: only while playing, plain copies from off-screen memory DCs
    if (hdcDest && hdcSrc && rop == SRCCOPY && cx > 0 && cy > 0 &&
        GetObjectType(hdcSrc) == OBJ_MEMDC)
    {
        HWND dstWnd = WindowFromDC(hdcDest);

        // One-shot unobstructed ruler-height detection whenever midipianoview paints
        if (dstWnd && g_midiRulerTopNeedsDetect && dstWnd == g_midiPianoHwnd && y == 0 && cy >= 140 && cx >= 32)
        {
            const int detected = DetectMidiRulerHeightFromDC(hdcSrc, xSrc, ySrc, cx, cy);
            if (detected > 0)
            {
                g_midiRulerTopPx = detected;
                g_midiRulerTopNeedsDetect = false;
            }
        }

        if (!g_wasPlaying)
        {
            return Real_BitBlt(hdcDest, x, y, cx, cy, hdcSrc, xSrc, ySrc, rop);
        }

        HWND targetHwnd = nullptr;
        int playheadX = -1;

        if (dstWnd && dstWnd == g_subclassedArrange)
        {
            targetHwnd = g_subclassedArrange;
            playheadX = g_currentPlayheadX;
        }
        else if (dstWnd && g_midiActiveSmooth && dstWnd == g_midiViewHwnd)
        {
            ++g_midiBitBltSeen;
            targetHwnd = g_midiViewHwnd;
            playheadX = g_midiPlayheadX;
        }

        const int phWidth = g_playheadWidth.load(std::memory_order_relaxed);
        if (targetHwnd && playheadX >= 0 &&
            playheadX < (x + cx) && (playheadX + phWidth) > x &&
            IsClientOriginAligned(hdcDest, targetHwnd))
        {
            // Clip to the client area: REAPER's themed scrollbars live in the non-client area below/right
            // of the canvas but are blitted through a DC with the same origin, so without this the
            // playhead would be painted over the horizontal scrollbar. For midiview, also clip below
            // the top MIDI ruler/barline-label area so the playhead starts cleanly at the grid.
            RECT client{};
            GetClientRect(targetHwnd, &client);
            if (targetHwnd == g_midiViewHwnd && g_midiRulerTopPx > 0)
            {
                client.top = std::min<LONG>(client.bottom, g_midiRulerTopPx);
            }

            const int stripL = std::max({ playheadX, x, static_cast<int>(client.left) });
            const int stripR = std::min({ playheadX + phWidth, x + cx, static_cast<int>(client.right) });
            const int bandT = std::max(y, static_cast<int>(client.top));
            const int bandB = std::min(y + cy, static_cast<int>(client.bottom));
            const int stripW = stripR - stripL;
            const int bandH = bandB - bandT;

            if (stripW > 0 && bandH > 0 && EnsureDIBStrip(hdcSrc, phWidth, bandH))
            {
                if (targetHwnd == g_midiViewHwnd)
                {
                    ++g_midiBitBltDrawn;
                    g_midiLastPaintedPlayheadX = playheadX;
                }
                else if (targetHwnd == g_subclassedArrange)
                {
                    g_lastPaintedPlayheadX = playheadX;
                }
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
    }

    return Real_BitBlt(hdcDest, x, y, cx, cy, hdcSrc, xSrc, ySrc, rop);
}

static bool InstallBitBltHookForModule(HMODULE hMod)
{
    if (!hMod)
    {
        return false;
    }

    for (const auto& entry : g_iatBitBltSlots)
    {
        if (entry.mod == hMod)
        {
            return true;
        }
    }

    auto* base = reinterpret_cast<uint8_t*>(hMod);
    auto* dos = reinterpret_cast<PIMAGE_DOS_HEADER>(base);
    if (dos->e_magic != IMAGE_DOS_SIGNATURE)
    {
        return false;
    }

    auto* nt = reinterpret_cast<PIMAGE_NT_HEADERS>(base + dos->e_lfanew);
    if (nt->Signature != IMAGE_NT_SIGNATURE)
    {
        return false;
    }

    const DWORD importRva = nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_IMPORT].VirtualAddress;
    if (!importRva)
    {
        return false;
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
                    void* origFn = reinterpret_cast<void*>(iatThunk->u1.Function);
                    if (origFn != reinterpret_cast<void*>(&Hooked_BitBlt))
                    {
                        if (g_iatBitBltSlots.empty())
                        {
                            Real_BitBlt = reinterpret_cast<BitBlt_t>(origFn);
                        }
                        iatThunk->u1.Function = reinterpret_cast<ULONG_PTR>(&Hooked_BitBlt);
                        g_iatBitBltSlots.push_back({ hMod, reinterpret_cast<void**>(&iatThunk->u1.Function), origFn });
                    }
                    VirtualProtect(&iatThunk->u1.Function, sizeof(ULONG_PTR), oldProtect, &oldProtect);
                    return true;
                }
                return false;
            }
        }
    }
    return false;
}

static void EnsureWindowModuleBitBltHooked(HWND hwnd)
{
    if (!hwnd || !IsWindow(hwnd))
    {
        return;
    }

    const ULONG_PTR classProc = static_cast<ULONG_PTR>(GetClassLongPtrW(hwnd, GCLP_WNDPROC));
    if (classProc)
    {
        HMODULE hMod = nullptr;
        if (GetModuleHandleExW(
            GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
            reinterpret_cast<LPCWSTR>(classProc),
            &hMod) && hMod)
        {
            InstallBitBltHookForModule(hMod);
        }
    }
}

static void InstallBitBltHook()
{
    InstallBitBltHookForModule(GetModuleHandleW(nullptr));
    InstallBitBltHookForModule(GetModuleHandleW(L"reaper_midi.dll"));
}

static void RemoveBitBltHook()
{
    for (const auto& entry : g_iatBitBltSlots)
    {
        if (entry.slot && entry.original)
        {
            DWORD oldProtect = 0;
            if (VirtualProtect(entry.slot, sizeof(void*), PAGE_READWRITE, &oldProtect))
            {
                *entry.slot = entry.original;
                VirtualProtect(entry.slot, sizeof(void*), oldProtect, &oldProtect);
            }
        }
    }
    g_iatBitBltSlots.clear();
}

static LRESULT CALLBACK ArrangeWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam)
{
    if (msg == WM_PAINT && g_wasPlaying)
    {
        // Guarantee REAPER's native playhead stays hidden even if this paint was triggered
        // synchronously from inside a MIDI editor message. Do NOT force a full-canvas
        // InvalidateRect here: Hooked_BitBlt composites into partial blits cleanly, so
        // avoiding forced full-screen repaints saves ~10ms/frame on stationary/partial paints.
        ScopedNativeCursorOverride cursorGuard(true);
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

static void StopMidiPlaybackState()
{
    g_midiActiveSmooth = false;
    g_midiPlayheadX = -1;
    g_midiLastPaintedPlayheadX = -1;
    g_midiLastReqScrollPx = INT_MIN;
    g_midiLastActualScrollPx = INT_MIN;
    g_midiFollowPaused = false;
}

static void ResetMidiSmoothState()
{
    StopMidiPlaybackState();
    g_midiCalibrated = false;
    g_midiNeedsRecalibrate = false;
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
        if (hwnd == g_midiViewHwnd)
        {
            g_midiViewHwnd = nullptr;
            g_midiPianoHwnd = nullptr;
            g_midiRulerTopPx = 0;
            g_midiRulerTopNeedsDetect = true;
            ResetMidiSmoothState();
        }
        if (hwnd == g_midiCachedEditorHwnd)
        {
            g_midiCachedEditorHwnd = nullptr;
            g_midiPianoHwnd = nullptr;
            g_midiRulerTopPx = 0;
            g_midiRulerTopNeedsDetect = true;
            ResetMidiSmoothState();
        }
        return DefSubclassProc(hwnd, uMsg, wParam, lParam);
    }

    // Skip high-frequency non-drawing query messages to avoid unnecessary theme lookups
    if (uMsg == WM_NCHITTEST || uMsg == WM_SETCURSOR || uMsg == WM_GETTEXT ||
        uMsg == WM_GETTEXTLENGTH || uMsg == WM_GETDLGCODE || uMsg == WM_GETOBJECT)
    {
        return DefSubclassProc(hwnd, uMsg, wParam, lParam);
    }

    // When full smooth MIDI editor mode is active, keep REAPER's native playhead hidden
    // (we draw our own 240Hz playhead in Hooked_BitBlt) and repaint midiview cleanly.
    // Otherwise (e.g. Notation / Event List view or uncalibrated), fall back to showing
    // REAPER's native playhead during MIDI editor messages.
    if (g_wasPlaying && g_midiActiveSmooth)
    {
        ScopedNativeCursorOverride cursorGuard(true);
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
    g_midiViewHwnd = nullptr;
    g_midiPianoHwnd = nullptr;
    g_midiRulerTopPx = 0;
    g_midiRulerTopNeedsDetect = true;
    g_midiCachedEditorHwnd = nullptr;
    ResetMidiSmoothState();
}

static HWND FindMidiViewHwnd(HWND midiHwnd)
{
    if (!midiHwnd || !IsWindow(midiHwnd))
    {
        return nullptr;
    }

    HWND h = GetDlgItem(midiHwnd, 1001);
    if (h && IsWindow(h))
    {
        wchar_t title[64]{};
        GetWindowTextW(h, title, 64);
        if (_wcsicmp(title, L"midiview") == 0)
        {
            return h;
        }
    }

    HWND found = nullptr;
    EnumChildWindows(midiHwnd, [](HWND child, LPARAM lp) -> BOOL
    {
        wchar_t title[64]{};
        GetWindowTextW(child, title, 64);
        if (_wcsicmp(title, L"midiview") == 0)
        {
            *reinterpret_cast<HWND*>(lp) = child;
            return FALSE;
        }
        return TRUE;
    }, reinterpret_cast<LPARAM>(&found));

    return found ? found : h;
}

static bool GetMidiScrollInfo(HWND midiview, SCROLLINFO* si)
{
    if (!midiview || !si)
    {
        return false;
    }
    si->cbSize = sizeof(SCROLLINFO);
    si->fMask = SIF_ALL;
    if (CoolSB_GetScrollInfo)
    {
        return CoolSB_GetScrollInfo(midiview, SB_HORZ, si) != FALSE;
    }
    return GetScrollInfo(midiview, SB_HORZ, si) != FALSE;
}

static int SetMidiHorizontalScroll(HWND midiview, int targetPos, SCROLLINFO* outVerify = nullptr, int* outAttempts = nullptr)
{
    g_midiInSelfScroll = true;

    int reqPos = targetPos;
    SCROLLINFO verify{};
    int actualPos = targetPos;
    int attemptsUsed = 0;

    for (int attempt = 0; attempt < 2; ++attempt)
    {
        attemptsUsed = attempt + 1;
        if (attempt > 0)
        {
            ++g_midiRetryCount;
        }
        if (CoolSB_SetScrollInfo)
        {
            SCROLLINFO si{};
            si.cbSize = sizeof(SCROLLINFO);
            si.fMask = SIF_POS | SIF_TRACKPOS;
            si.nPos = reqPos;
            si.nTrackPos = reqPos;
            CoolSB_SetScrollInfo(midiview, SB_HORZ, &si, FALSE);
        }
        else if (CoolSB_SetScrollPos)
        {
            CoolSB_SetScrollPos(midiview, SB_HORZ, reqPos, FALSE);
        }
        else
        {
            SetScrollPos(midiview, SB_HORZ, reqPos, FALSE);
        }

        SendMessageW(midiview, WM_HSCROLL, MAKEWPARAM(SB_THUMBPOSITION, static_cast<WORD>(reqPos & 0xFFFF)), 0);

        if (!GetMidiScrollInfo(midiview, &verify))
        {
            actualPos = reqPos;
            break;
        }
        actualPos = verify.nPos;

        if (actualPos == targetPos)
        {
            break;
        }

        // If clamped against scrollbar min/max bounds, don't retry
        const int maxScroll = std::max(verify.nMin, verify.nMax - static_cast<int>(verify.nPage) + 1);
        if (targetPos <= verify.nMin || targetPos >= maxScroll)
        {
            break;
        }

        // REAPER's internal PPQ/time rounding can land 1px short (e.g. req -> req-1).
        // Nudge once by the residual so the viewport lands on the exact target pixel.
        const int diff = targetPos - actualPos;
        if (std::abs(diff) > 2)
        {
            break;
        }
        reqPos += diff;
    }

    g_midiInSelfScroll = false;

    if (outVerify)
    {
        *outVerify = verify;
    }
    if (outAttempts)
    {
        *outAttempts = attemptsUsed;
    }
    return actualPos;
}

static MidiTimebase QueryMidiTimebase(HWND midiHwnd)
{
    if (GetToggleCommandStateEx)
    {
        if (GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_PROJ_SYNCED) == 1)
        {
            return MidiTimebase::ProjectSynced;
        }
        if (GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_PROJ_TIME) == 1)
        {
            return MidiTimebase::ProjectTime;
        }
        if (GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_SRC_BEATS) == 1)
        {
            return MidiTimebase::SourceBeats;
        }
        if (GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_PROJ_BEATS) == 1)
        {
            return MidiTimebase::ProjectBeats;
        }
    }

    if (MIDIEditor_GetSetting_int)
    {
        const int unit = MIDIEditor_GetSetting_int(midiHwnd, "timebase_unit");
        if (unit == 0)
        {
            return MidiTimebase::ProjectTime;
        }
    }
    return MidiTimebase::ProjectBeats;
}

static bool ParseTakeCfgEditView(void* take, double* outLeftPos, double* outHZoom, std::string* outRawLine = nullptr)
{
    if (!take || !GetMediaItemTake_Item || !GetItemStateChunk)
    {
        return false;
    }

    void* item = GetMediaItemTake_Item(take);
    if (!item)
    {
        return false;
    }

    int activeTakeIdx = 0;
    if (CountTakes && GetTake)
    {
        const int nTakes = CountTakes(item);
        for (int i = 0; i < nTakes; ++i)
        {
            if (GetTake(item, i) == take)
            {
                activeTakeIdx = i;
                break;
            }
        }
    }

    if (g_chunkBuf.size() < 262144)
    {
        g_chunkBuf.resize(262144);
    }

    bool gotChunk = false;
    for (int attempt = 0; attempt < 6; ++attempt)
    {
        g_chunkBuf[0] = '\0';
        if (!GetItemStateChunk(item, &g_chunkBuf[0], static_cast<int>(g_chunkBuf.size()), false))
        {
            return false;
        }
        const size_t len = std::strlen(g_chunkBuf.c_str());
        if (len + 4 < g_chunkBuf.size() || g_chunkBuf.size() >= (8u * 1024u * 1024u))
        {
            gotChunk = true;
            break;
        }
        g_chunkBuf.resize(g_chunkBuf.size() * 2);
    }

    if (!gotChunk)
    {
        return false;
    }

    int currentTake = 0;
    const char* matchedLine = nullptr;
    const char* fallbackLine = nullptr;
    size_t matchedLen = 0;
    size_t fallbackLen = 0;

    const char* p = g_chunkBuf.c_str();
    while (*p)
    {
        const char* lineStart = p;
        while (*p && *p != '\n' && *p != '\r')
        {
            ++p;
        }
        const char* lineEnd = p;
        while (*p == '\n' || *p == '\r')
        {
            ++p;
        }

        while (lineStart < lineEnd && (*lineStart == ' ' || *lineStart == '\t'))
        {
            ++lineStart;
        }
        const size_t len = static_cast<size_t>(lineEnd - lineStart);

        if (len >= 4 && std::strncmp(lineStart, "TAKE", 4) == 0 && (len == 4 || lineStart[4] == ' '))
        {
            ++currentTake;
        }
        else if (len > 12 && std::strncmp(lineStart, "CFGEDITVIEW ", 12) == 0)
        {
            if (!fallbackLine)
            {
                fallbackLine = lineStart;
                fallbackLen = len;
            }
            if (currentTake == activeTakeIdx)
            {
                matchedLine = lineStart;
                matchedLen = len;
                break;
            }
        }
    }

    const char* useLine = matchedLine ? matchedLine : fallbackLine;
    const size_t useLen = matchedLine ? matchedLen : fallbackLen;
    if (!useLine)
    {
        return false;
    }

    std::string lineStr(useLine, useLen);
    const char* numPtr = lineStr.c_str() + 12; // after "CFGEDITVIEW "
    char* end1 = nullptr;
    const double leftPos = std::strtod(numPtr, &end1);
    if (end1 == numPtr)
    {
        return false;
    }
    char* end2 = nullptr;
    const double hZoom = std::strtod(end1, &end2);
    if (end2 == end1 || hZoom <= 1e-9)
    {
        return false;
    }

    if (outLeftPos) *outLeftPos = leftPos;
    if (outHZoom) *outHZoom = hZoom;
    if (outRawLine) *outRawLine = lineStr;
    return true;
}

static double TimeToMidiCoord(void* take, MidiTimebase tb, double timeSec)
{
    if (tb == MidiTimebase::ProjectTime || tb == MidiTimebase::ProjectSynced)
    {
        return timeSec;
    }
    if (take && MIDI_GetPPQPosFromProjTime)
    {
        return MIDI_GetPPQPosFromProjTime(take, timeSec);
    }
    return timeSec;
}

static void InvalidatePlayheadStrip(HWND hwnd, int oldX, int newX)
{
    if (!hwnd || !IsWindow(hwnd))
    {
        return;
    }
    RECT rc{};
    GetClientRect(hwnd, &rc);
    const int phWidth = g_playheadWidth.load(std::memory_order_relaxed);
    if (oldX >= 0)
    {
        RECT r{ std::max<LONG>(rc.left, oldX - 1), rc.top, std::min<LONG>(rc.right, oldX + phWidth + 1), rc.bottom };
        if (r.right > r.left) InvalidateRect(hwnd, &r, FALSE);
    }
    if (newX >= 0 && newX != oldX)
    {
        RECT r{ std::max<LONG>(rc.left, newX - 1), rc.top, std::min<LONG>(rc.right, newX + phWidth + 1), rc.bottom };
        if (r.right > r.left) InvalidateRect(hwnd, &r, FALSE);
    }
}

static bool CalibrateMidiView(HWND midiHwnd, HWND midiview, void* take, MidiTimebase tb, int width, const SCROLLINFO& si, int pxPerUnit1024, double /*arrangeZoom*/)
{
    // In Project Synced (40461), midiview's left edge is always g_viewStart from GetSet_ArrangeView2,
    // and on REAPER 7.80+ pixels_per_timebase_unit gives midiview's exact px/sec with zero chunk reads!
    if (tb == MidiTimebase::ProjectSynced && pxPerUnit1024 > 0)
    {
        g_midiCachedEditorHwnd = midiHwnd;
        g_midiViewHwnd = midiview;
        g_midiCachedTake = take;
        g_midiCachedTimebase = tb;
        g_midiCachedWidth = width;
        g_midiCachedScrollMin = si.nMin;
        g_midiCachedScrollMax = si.nMax;
        g_midiCachedPxPerUnit1024 = pxPerUnit1024;
        g_midiPxPerCoord = static_cast<double>(pxPerUnit1024) / 1024.0;
        g_midiOriginOffsetPx = 0.0;
        g_midiCalibrated = true;
        g_midiNeedsRecalibrate = false;
        g_midiLastReqScrollPx = INT_MIN;
        g_midiLastActualScrollPx = INT_MIN;
        QueryPerformanceCounter(&g_midiLastCalQpc);
        ++g_midiCalCount;
        RecordMidiCalTrace(0, si.nPos, si.nPos, -1, si.nMax);
        EnsureWindowModuleBitBltHooked(midiview);
        RefreshMidiRulerHeight(midiHwnd, midiview);
        return true;
    }

    double cfgLeftPos = 0.0;
    double cfgHZoom = 0.0;
    std::string rawLine;
    if (!ParseTakeCfgEditView(take, &cfgLeftPos, &cfgHZoom, &rawLine))
    {
        return false;
    }

    double leftCoord = cfgLeftPos;
    if (tb == MidiTimebase::ProjectTime || tb == MidiTimebase::ProjectSynced)
    {
        // CFGEDITVIEW's leftmost position is always stored in PPQ ticks even in Project Time / Synced
        if (!MIDI_GetProjTimeFromPPQPos)
        {
            return false;
        }
        leftCoord = MIDI_GetProjTimeFromPPQPos(take, cfgLeftPos);
    }

    const double pxPerCoord = cfgHZoom;
    if (pxPerCoord <= 1e-9)
    {
        return false;
    }

    g_lastCfgEditViewLine = rawLine;
    g_midiCachedEditorHwnd = midiHwnd;
    g_midiViewHwnd = midiview;
    g_midiCachedTake = take;
    g_midiCachedTimebase = tb;
    g_midiCachedWidth = width;
    g_midiCachedScrollMin = si.nMin;
    g_midiCachedScrollMax = si.nMax;
    g_midiCachedPxPerUnit1024 = pxPerUnit1024;
    g_midiPxPerCoord = pxPerCoord;
    g_midiOriginOffsetPx = static_cast<double>(si.nPos) - (leftCoord * pxPerCoord);
    g_midiCalibrated = true;
    g_midiNeedsRecalibrate = false;
    g_midiLastReqScrollPx = INT_MIN;
    g_midiLastActualScrollPx = INT_MIN;
    QueryPerformanceCounter(&g_midiLastCalQpc);
    ++g_midiCalCount;
    RecordMidiCalTrace(static_cast<int>(std::llround(g_midiOriginOffsetPx)), si.nPos, si.nPos, -1, si.nMax);

    EnsureWindowModuleBitBltHooked(midiview);
    RefreshMidiRulerHeight(midiHwnd, midiview);
    return true;
}

static bool MidiNeedsCalibration(HWND midiHwnd, HWND midiview, void* take, MidiTimebase tb, int width, const SCROLLINFO& si, int pxPerUnit1024, double /*arrangeZoom*/)
{
    if (!g_midiCalibrated || g_midiNeedsRecalibrate ||
        midiHwnd != g_midiCachedEditorHwnd ||
        midiview != g_midiViewHwnd ||
        take != g_midiCachedTake ||
        tb != g_midiCachedTimebase ||
        width != g_midiCachedWidth)
    {
        return true;
    }

    // On REAPER 7.80+, pixels_per_timebase_unit detects zoom changes directly without
    // relying on si.nMax (which REAPER can fluctuate by +/-1px during normal scrolling).
    if (pxPerUnit1024 > 0)
    {
        return pxPerUnit1024 != g_midiCachedPxPerUnit1024;
    }

    // Fallback for older REAPER without pixels_per_timebase_unit: ignore small scroll-induced nMax jitter
    return std::abs(si.nMax - g_midiCachedScrollMax) > 32;
}

static void PrecalibrateMidiEditorIfStopped()
{
    if (!MIDIEditor_GetActive || !MIDIEditor_GetTake)
    {
        return;
    }

    LARGE_INTEGER now{};
    QueryPerformanceCounter(&now);
    const double sinceLast = static_cast<double>(now.QuadPart - g_midiLastIdleCheckQpc.QuadPart) / static_cast<double>(g_qpcFreq.QuadPart);
    if (g_midiLastIdleCheckQpc.QuadPart != 0 && sinceLast < 0.100)
    {
        return;
    }
    g_midiLastIdleCheckQpc = now;

    HWND midiHwnd = MIDIEditor_GetActive();
    if (!midiHwnd || !IsWindow(midiHwnd) || !IsWindowVisible(midiHwnd))
    {
        return;
    }
    if (MIDIEditor_GetMode && MIDIEditor_GetMode(midiHwnd) != 0)
    {
        return;
    }
    HWND midiview = FindMidiViewHwnd(midiHwnd);
    if (!midiview || !IsWindow(midiview) || !IsWindowVisible(midiview))
    {
        return;
    }
    RECT rc{};
    GetClientRect(midiview, &rc);
    const int width = rc.right - rc.left;
    if (width <= 0)
    {
        return;
    }
    void* take = MIDIEditor_GetTake(midiHwnd);
    if (!take)
    {
        return;
    }
    SCROLLINFO si{};
    if (!GetMidiScrollInfo(midiview, &si))
    {
        return;
    }

    const MidiTimebase tb = QueryMidiTimebase(midiHwnd);
    const int pxPerUnit1024 = MIDIEditor_GetSetting_int ? MIDIEditor_GetSetting_int(midiHwnd, "pixels_per_timebase_unit") : -1;
    const double arrangeZoom = GetHZoomLevel ? GetHZoomLevel() : 0.0;

    if (MidiNeedsCalibration(midiHwnd, midiview, take, tb, width, si, pxPerUnit1024, arrangeZoom))
    {
        CalibrateMidiView(midiHwnd, midiview, take, tb, width, si, pxPerUnit1024, arrangeZoom);
    }
}

static void UpdateMidiEditor(double currentArrangeZoom, double frameDeltaMs, bool arrangeShifted, double syncedMidiPlayTime)
{
    if (!MIDIEditor_GetActive || !MIDIEditor_GetTake)
    {
        StopMidiPlaybackState();
        return;
    }

    HWND midiHwnd = MIDIEditor_GetActive();
    if (!midiHwnd || !IsWindow(midiHwnd) || !IsWindowVisible(midiHwnd))
    {
        StopMidiPlaybackState();
        return;
    }

    // Only engage smooth piano-roll mode in Piano Roll view (mode 0); Notation / Event List fall back to native playhead
    if (MIDIEditor_GetMode && MIDIEditor_GetMode(midiHwnd) != 0)
    {
        StopMidiPlaybackState();
        return;
    }

    HWND midiview = FindMidiViewHwnd(midiHwnd);
    if (!midiview || !IsWindow(midiview) || !IsWindowVisible(midiview))
    {
        StopMidiPlaybackState();
        return;
    }

    RECT rc{};
    GetClientRect(midiview, &rc);
    const int width = rc.right - rc.left;
    if (width <= 0)
    {
        StopMidiPlaybackState();
        return;
    }

    void* take = MIDIEditor_GetTake(midiHwnd);
    if (!take)
    {
        StopMidiPlaybackState();
        return;
    }

    SCROLLINFO si{};
    if (!GetMidiScrollInfo(midiview, &si))
    {
        StopMidiPlaybackState();
        return;
    }

    const MidiTimebase tb = QueryMidiTimebase(midiHwnd);
    const int pxPerUnit1024 = MIDIEditor_GetSetting_int ? MIDIEditor_GetSetting_int(midiHwnd, "pixels_per_timebase_unit") : -1;

    if (MidiNeedsCalibration(midiHwnd, midiview, take, tb, width, si, pxPerUnit1024, currentArrangeZoom))
    {
        // Project Synced on REAPER 7.80+ needs zero chunk reads, so calibrate immediately.
        // For other timebases, rate-limit GetItemStateChunk so rapid zooming never stalls audio.
        const bool instantCal = (tb == MidiTimebase::ProjectSynced && pxPerUnit1024 > 0);
        LARGE_INTEGER now{};
        QueryPerformanceCounter(&now);
        const double sinceCal = static_cast<double>(now.QuadPart - g_midiLastCalQpc.QuadPart) / static_cast<double>(g_qpcFreq.QuadPart);
        if (instantCal || g_midiLastCalQpc.QuadPart == 0 || sinceCal >= 0.100)
        {
            if (!CalibrateMidiView(midiHwnd, midiview, take, tb, width, si, pxPerUnit1024, currentArrangeZoom))
            {
                ResetMidiSmoothState();
                return;
            }
        }
        else
        {
            return;
        }
    }

    // Disable REAPER's native MIDI editor auto-scroll while we drive the viewport
    if (GetToggleCommandStateEx && MIDIEditor_OnCommand)
    {
        if (GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_AUTO_SCROLL) == 1)
        {
            MIDIEditor_OnCommand(midiHwnd, ACTION_MIDI_AUTO_SCROLL);
        }
    }

    const bool wasSmooth = g_midiActiveSmooth;
    g_midiActiveSmooth = true;

    const double playheadCoord = TimeToMidiCoord(take, tb, g_smoothPlayPos);
    const double playheadScrollPxD = playheadCoord * g_midiPxPerCoord + g_midiOriginOffsetPx;
    const int64_t playheadTotalPx = static_cast<int64_t>(std::llround(playheadScrollPxD));

    if (!wasSmooth)
    {
        // Match arrange view's follow state (starts detached unless Jump/Follow action was invoked).
        g_midiFollowPaused = g_followPaused;
        if (tb != MidiTimebase::ProjectSynced)
        {
            g_midiPrevFreePlayheadPx = playheadScrollPxD - static_cast<double>(si.nPos);
        }
    }

    bool midiShifted = false;

    if (tb == MidiTimebase::ProjectSynced)
    {
        // In Project Synced (40461), REAPER locks midiview's left edge directly to the arrange view's
        // start time (g_viewStart). Using syncedMidiPlayTime (quantized to the same arrange pixel
        // grid while arrange is actively scrolling, and continuous g_smoothPlayPos when stationary)
        // prevents the +/-0.5px sub-pixel sawtooth between continuous playPos and integer arrange scroll.
        g_midiFollowPaused = false;
        g_midiPlayheadX = static_cast<int>(std::llround((syncedMidiPlayTime - g_viewStart) * g_midiPxPerCoord));
        midiShifted = arrangeShifted;
    }
    else if (g_scrollEnabled.load(std::memory_order_relaxed))
    {
        const double anchor = g_anchorRatio.load(std::memory_order_relaxed);
        const int anchorPx = static_cast<int>(std::round(static_cast<double>(width) * anchor));

        // Detect if the user manually panned the MIDI editor (wheel, scrollbar, hand-drag, etc.).
        // Allow up to 2px tolerance so REAPER's own internal rounding nudges never falsely pause following.
        if (!g_midiFollowPaused && g_midiLastActualScrollPx != INT_MIN && std::abs(si.nPos - g_midiLastActualScrollPx) > 2)
        {
            g_midiFollowPaused = true;
            g_midiPrevFreePlayheadPx = playheadScrollPxD - static_cast<double>(si.nPos);
            RecordMidiScrTrace("PAN", g_midiLastActualScrollPx, si.nPos, si.nPos, static_cast<int>(std::round(g_midiPrevFreePlayheadPx)), si.nMax, 0, frameDeltaMs);
        }

        if (g_midiFollowPaused)
        {
            const double freePx = playheadScrollPxD - static_cast<double>(si.nPos);
            g_midiPlayheadX = static_cast<int>(std::round(freePx));

            const bool caughtUp = (g_midiPrevFreePlayheadPx < anchorPx) && (freePx >= anchorPx);
            const bool ranOffRight = (g_midiPrevFreePlayheadPx >= 0.0 && g_midiPrevFreePlayheadPx < width) && (freePx >= width);
            g_midiPrevFreePlayheadPx = freePx;

            if (g_autoResumeOnCatchup.load(std::memory_order_relaxed) && (caughtUp || ranOffRight))
            {
                g_midiFollowPaused = false;
                g_midiLastReqScrollPx = INT_MIN;
                g_midiLastActualScrollPx = INT_MIN;
                RecordMidiScrTrace("RES", anchorPx, si.nPos, si.nPos, g_midiPlayheadX, si.nMax, 0, frameDeltaMs);
            }
        }

        if (!g_midiFollowPaused)
        {
            const int64_t target64 = std::max<int64_t>(static_cast<int64_t>(si.nMin), playheadTotalPx - static_cast<int64_t>(anchorPx));
            const int targetScrollPx = static_cast<int>(std::min<int64_t>(target64, static_cast<int64_t>(INT_MAX)));

            if (targetScrollPx != g_midiLastReqScrollPx)
            {
                // Pre-set playhead X so any synchronous repaint inside WM_HSCROLL draws at the right column
                g_midiPlayheadX = static_cast<int>(playheadTotalPx - static_cast<int64_t>(targetScrollPx));

                SCROLLINFO verify{};
                int attempts = 0;
                const int actualPos = SetMidiHorizontalScroll(midiview, targetScrollPx, &verify, &attempts);
                RecordMidiScrTrace("SCR", targetScrollPx, si.nPos, actualPos, static_cast<int>(playheadTotalPx - static_cast<int64_t>(actualPos)), verify.nMax, attempts, frameDeltaMs);
                g_midiLastReqScrollPx = targetScrollPx;
                g_midiLastActualScrollPx = actualPos;
                midiShifted = true;
                if (verify.cbSize == sizeof(SCROLLINFO))
                {
                    g_midiCachedScrollMin = verify.nMin;
                    g_midiCachedScrollMax = verify.nMax;
                }
            }

            const int curScroll = (g_midiLastActualScrollPx != INT_MIN) ? g_midiLastActualScrollPx : si.nPos;
            g_midiPlayheadX = static_cast<int>(playheadTotalPx - static_cast<int64_t>(curScroll));
        }
    }
    else
    {
        g_midiPlayheadX = static_cast<int>(playheadTotalPx - static_cast<int64_t>(si.nPos));
    }

    if (midiShifted)
    {
        if (g_midiPlayheadX != g_midiLastPaintedPlayheadX)
        {
            InvalidatePlayheadStrip(midiview, g_midiLastPaintedPlayheadX, g_midiPlayheadX);
        }
        UpdateWindow(midiview);
    }
    else if (g_midiPlayheadX != g_midiLastPaintedPlayheadX || !wasSmooth)
    {
        InvalidatePlayheadStrip(midiview, g_midiLastPaintedPlayheadX, g_midiPlayheadX);
        UpdateWindow(midiview);
    }
}

static void DumpMidiDiagnostics()
{
    if (!ShowConsoleMsg)
    {
        return;
    }

    std::string out;
    out.reserve(2048);
    char buf[512]{};

    out += "=== SmoothScroll MIDI Editor Diagnostics ===\n";

    HWND midiHwnd = MIDIEditor_GetActive ? MIDIEditor_GetActive() : nullptr;
    std::snprintf(buf, sizeof(buf), "midiHwnd=%p visible=%d mode=%d\n",
        midiHwnd,
        midiHwnd ? static_cast<int>(IsWindowVisible(midiHwnd)) : 0,
        (midiHwnd && MIDIEditor_GetMode) ? MIDIEditor_GetMode(midiHwnd) : -99);
    out += buf;

    if (!midiHwnd)
    {
        out += "No active MIDI editor.\n";
        ShowConsoleMsg(out.c_str());
        return;
    }

    HWND midiview = FindMidiViewHwnd(midiHwnd);
    RECT mrc{};
    if (midiview) GetClientRect(midiview, &mrc);
    RECT mscr{};
    if (midiview) GetWindowRect(midiview, &mscr);
    RECT ascr{};
    if (g_subclassedArrange) GetWindowRect(g_subclassedArrange, &ascr);

    std::snprintf(buf, sizeof(buf), "midiview=%p client=(%ldx%ld) screen=(%ld,%ld)-(%ld,%ld) arrangeScreenX=%ld\n",
        midiview, mrc.right - mrc.left, mrc.bottom - mrc.top,
        mscr.left, mscr.top, mscr.right, mscr.bottom, ascr.left);
    out += buf;

    SCROLLINFO si{};
    const bool gotSi = GetMidiScrollInfo(midiview, &si);
    std::snprintf(buf, sizeof(buf), "CoolSB_GetScrollInfo=%p CoolSB_SetScrollInfo=%p ok=%d nMin=%d nMax=%d nPage=%u nPos=%d nTrackPos=%d\n",
        reinterpret_cast<void*>(CoolSB_GetScrollInfo),
        reinterpret_cast<void*>(CoolSB_SetScrollInfo),
        static_cast<int>(gotSi), si.nMin, si.nMax, si.nPage, si.nPos, si.nTrackPos);
    out += buf;

    const int tbUnit = MIDIEditor_GetSetting_int ? MIDIEditor_GetSetting_int(midiHwnd, "timebase_unit") : -99;
    const int pxPerUnit = MIDIEditor_GetSetting_int ? MIDIEditor_GetSetting_int(midiHwnd, "pixels_per_timebase_unit") : -99;
    std::snprintf(buf, sizeof(buf), "MIDIEditor_GetSetting_int: timebase_unit=%d pixels_per_timebase_unit=%d (%.4f)\n",
        tbUnit, pxPerUnit, pxPerUnit / 1024.0);
    out += buf;

    if (GetToggleCommandStateEx)
    {
        std::snprintf(buf, sizeof(buf), "Toggles(32060): ProjBeats(40459)=%d ProjTime(40460)=%d ProjSynced(40461)=%d SrcBeats(40470)=%d AutoScroll(40750)=%d\n",
            GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_PROJ_BEATS),
            GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_PROJ_TIME),
            GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_PROJ_SYNCED),
            GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_TIMEBASE_SRC_BEATS),
            GetToggleCommandStateEx(MIDI_SECTION_ID, ACTION_MIDI_AUTO_SCROLL));
        out += buf;
    }

    if (g_subclassedArrange)
    {
        SCROLLINFO asi{};
        const bool gotAsi = GetMidiScrollInfo(g_subclassedArrange, &asi);
        std::snprintf(buf, sizeof(buf), "Arrange CoolSB: ok=%d nMin=%d nMax=%d nPage=%u nPos=%d\n",
            static_cast<int>(gotAsi), asi.nMin, asi.nMax, asi.nPage, asi.nPos);
        out += buf;
    }

    void* take = MIDIEditor_GetTake ? MIDIEditor_GetTake(midiHwnd) : nullptr;
    double cfgLeft = 0.0, cfgZoom = 0.0;
    std::string rawCfg;
    const bool gotCfg = ParseTakeCfgEditView(take, &cfgLeft, &cfgZoom, &rawCfg);
    const double cfgLeftSec = (gotCfg && take && MIDI_GetProjTimeFromPPQPos) ? MIDI_GetProjTimeFromPPQPos(take, cfgLeft) : 0.0;
    std::snprintf(buf, sizeof(buf), "take=%p CFGEDITVIEW ok=%d leftPPQ=%.4f leftSec=%.4fs hZoom=%.6f raw=[%s]\n",
        take, static_cast<int>(gotCfg), cfgLeft, cfgLeftSec, cfgZoom, rawCfg.c_str());
    out += buf;

    const double playPos = GetPlayPosition ? GetPlayPosition() : 0.0;
    const double ppqPos = (take && MIDI_GetPPQPosFromProjTime) ? MIDI_GetPPQPosFromProjTime(take, playPos) : 0.0;
    const double qnPos = TimeMap2_timeToQN ? TimeMap2_timeToQN(nullptr, playPos) : 0.0;
    const double arrZoom = GetHZoomLevel ? GetHZoomLevel() : 0.0;
    std::snprintf(buf, sizeof(buf), "playPos=%.4fs ppq=%.2f qn=%.4f arrangeZoom=%.4f\n",
        playPos, ppqPos, qnPos, arrZoom);
    out += buf;

    std::snprintf(buf, sizeof(buf), "state: smooth=%d cal=%d calCount=%u tb=%d pxPerCoord=%.6f originOff=%.2f playheadX=%d rulerTop=%d followPaused=%d\n",
        static_cast<int>(g_midiActiveSmooth), static_cast<int>(g_midiCalibrated), g_midiCalCount,
        static_cast<int>(g_midiCachedTimebase), g_midiPxPerCoord, g_midiOriginOffsetPx,
        g_midiPlayheadX, g_midiRulerTopPx, static_cast<int>(g_midiFollowPaused));
    out += buf;

    std::snprintf(buf, sizeof(buf), "counters: arrZoomChanges=%u arrRetries=%u midiCal=%u midiRetries=%u midiBitBltSeen=%llu drawn=%llu\n",
        g_arrangeZoomChangedCount, g_arrangeRetryCount, g_midiCalCount, g_midiRetryCount,
        static_cast<unsigned long long>(g_midiBitBltSeen),
        static_cast<unsigned long long>(g_midiBitBltDrawn));
    out += buf;

    out += "Recent ARRANGE scroll trace (dt set tl paint midi target->got exactPx zoom phX att):\n";
    const size_t arrStart = (g_arrTraceCount == ARR_TRACE_CAP) ? g_arrTraceHead : 0;
    for (size_t i = 0; i < g_arrTraceCount; ++i)
    {
        const auto& e = g_arrTrace[(arrStart + i) % ARR_TRACE_CAP];
        std::snprintf(buf, sizeof(buf), "  dt=%.2f set=%.2f tl=%.2f pnt=%.2f mid=%.2f %lld->%lld (%.2f) z=%.4f phX=%d att=%d\n",
            e.dtMs, e.setMs, e.tlMs, e.paintMs, e.midiWorkMs,
            static_cast<long long>(e.targetPx), static_cast<long long>(e.gotPx),
            e.exactActualPx, e.zoomAfter, e.playheadX, e.attempts);
        out += buf;
    }

    out += "Recent MIDI scroll trace (tag dtMs req before->after phX att nMax):\n";
    const size_t scrStart = (g_midiScrTraceCount == MIDI_TRACE_CAP) ? g_midiScrTraceHead : 0;
    for (size_t i = 0; i < g_midiScrTraceCount; ++i)
    {
        const auto& e = g_midiScrTrace[(scrStart + i) % MIDI_TRACE_CAP];
        std::snprintf(buf, sizeof(buf), "  %s dt=%.2f req=%d %d->%d phX=%d att=%d nMax=%d\n",
            e.tag ? e.tag : "?", e.dtMs, e.reqPos, e.posBefore, e.posAfter, e.playheadX, e.attempts, e.nMax);
        out += buf;
    }

    out += "Recent MIDI cal trace (off nPos nMax):\n";
    const size_t calStart = (g_midiCalTraceCount == MIDI_TRACE_CAP) ? g_midiCalTraceHead : 0;
    const size_t calShow = std::min<size_t>(g_midiCalTraceCount, 6);
    for (size_t i = g_midiCalTraceCount - calShow; i < g_midiCalTraceCount; ++i)
    {
        const auto& e = g_midiCalTrace[(calStart + i) % MIDI_TRACE_CAP];
        std::snprintf(buf, sizeof(buf), "  CAL off=%d nPos=%d nMax=%d\n", e.reqPos, e.posBefore, e.nMax);
        out += buf;
    }

    ShowConsoleMsg(out.c_str());
}

// When opening a MIDI item (or switching takes) while in Project Synced timebase, REAPER
// often zooms out massively to fit the entire MIDI item — yanking both the MIDI editor and
// the arrange view out of your current zoom. This watches for that transition and restores
// your pre-open arrange view span/position within a short 200 ms protection window.
static void GuardMidiOpenZoom(bool isPlaying)
{
    if (!GetSet_ArrangeView2 || !MIDIEditor_GetActive)
    {
        return;
    }

    double curStart = 0.0;
    double curEnd = 0.0;
    GetSet_ArrangeView2(nullptr, false, 0, 0, &curStart, &curEnd);
    const double curSpan = curEnd - curStart;

    HWND midiHwnd = MIDIEditor_GetActive();
    const bool midiVisible = midiHwnd && IsWindow(midiHwnd) && IsWindowVisible(midiHwnd);
    void* curTake = (midiVisible && MIDIEditor_GetTake) ? MIDIEditor_GetTake(midiHwnd) : nullptr;

    LARGE_INTEGER now{};
    QueryPerformanceCounter(&now);

    if (!midiVisible)
    {
        g_midiWasVisible = false;
        g_lastObservedMidiTake = nullptr;
        g_midiOpenRestoreUntilQpc.QuadPart = 0;
        if (curSpan > 0.0001)
        {
            g_preMidiArrStart = curStart;
            g_preMidiArrEnd = curEnd;
            g_hasPreMidiArrView = true;
        }
        return;
    }

    const bool justOpened = !g_midiWasVisible;
    const bool takeSwitched = g_midiWasVisible && curTake && g_lastObservedMidiTake && (curTake != g_lastObservedMidiTake);
    g_midiWasVisible = true;
    g_lastObservedMidiTake = curTake;

    if ((justOpened || takeSwitched) &&
        g_preserveZoomOnMidiOpen.load(std::memory_order_relaxed) &&
        g_hasPreMidiArrView &&
        QueryMidiTimebase(midiHwnd) == MidiTimebase::ProjectSynced)
    {
        g_midiOpenRestoreStart = g_preMidiArrStart;
        g_midiOpenRestoreEnd = g_preMidiArrEnd;
        g_midiOpenRestoreUntilQpc.QuadPart = now.QuadPart + static_cast<LONGLONG>(0.200 * static_cast<double>(g_qpcFreq.QuadPart));
    }

    if (g_midiOpenRestoreUntilQpc.QuadPart != 0)
    {
        if (now.QuadPart > g_midiOpenRestoreUntilQpc.QuadPart)
        {
            g_midiOpenRestoreUntilQpc.QuadPart = 0;
        }
        else if (g_preserveZoomOnMidiOpen.load(std::memory_order_relaxed))
        {
            const double savedSpan = g_midiOpenRestoreEnd - g_midiOpenRestoreStart;
            const bool spanJumped = savedSpan > 0.0001 && std::abs(curSpan - savedSpan) > (savedSpan * 0.02);
            const bool posJumped = !isPlaying && savedSpan > 0.0001 && std::abs(curStart - g_midiOpenRestoreStart) > (savedSpan * 0.15);

            if (spanJumped || posJumped)
            {
                double restoreS = g_midiOpenRestoreStart;
                double restoreE = g_midiOpenRestoreEnd;

                // If actively following during playback, preserve the zoom span centered on the playhead
                if (isPlaying && g_wasPlaying && !g_followPaused && g_scrollEnabled.load(std::memory_order_relaxed))
                {
                    const double anchor = g_anchorRatio.load(std::memory_order_relaxed);
                    restoreS = std::max(0.0, g_smoothPlayPos - savedSpan * anchor);
                    restoreE = restoreS + savedSpan;
                }

                GetSet_ArrangeView2(nullptr, true, 0, 0, &restoreS, &restoreE);

                double verifyS = restoreS;
                double verifyE = restoreE;
                GetSet_ArrangeView2(nullptr, false, 0, 0, &verifyS, &verifyE);
                g_viewStart = verifyS;
                g_cachedSpan = verifyE - verifyS;
                if (GetHZoomLevel)
                {
                    g_cachedZoom = GetHZoomLevel();
                }
                g_lastScrollPx = -1;
                g_midiNeedsRecalibrate = true;
            }
            return;
        }
    }

    // Outside the restore window, keep tracking the user's current arrange view for future take switches
    if (curSpan > 0.0001)
    {
        g_preMidiArrStart = curStart;
        g_preMidiArrEnd = curEnd;
        g_hasPreMidiArrView = true;
    }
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

    GuardMidiOpenZoom(isPlaying);

    if (!isPlaying)
    {
        if (g_wasPlaying)
        {
            g_wasPlaying = false;
            g_lastRawPos = -1.0;
            g_lastScrollPx = -1;
            g_currentPlayheadX = -1;
            g_lastPaintedPlayheadX = -1;
            g_followPaused = true;
            g_followRequested = false;
            HWND prevMidiView = g_midiViewHwnd;
            StopMidiPlaybackState();
            SetNativePlayheadHidden(false);
            InvalidateRect(arrangeHwnd, nullptr, FALSE);
            if (prevMidiView && IsWindow(prevMidiView))
            {
                InvalidateRect(prevMidiView, nullptr, FALSE);
            }
        }
        PrecalibrateMidiEditorIfStopped();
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
        g_lastAppliedLeadOffsetSec = leadOffsetSec;
        g_lastScrollPx = -1;

        double startTime = 0.0;
        double endTime = 0.0;
        GetSet_ArrangeView2(nullptr, false, 0, 0, &startTime, &endTime);
        g_cachedSpan = endTime - startTime;
        g_viewStart = startTime;
        g_cachedZoom = currentZoom;
        g_cachedWidth = width;

        // Playback starts detached (viewport stays where you are) so plain Play never yanks
        // your view away. Use the "SmoothScroll: Jump to playhead and follow" action (standalone
        // or in a composite Play + Follow action) to snap to the playhead and engage following.
        if (g_followRequested && g_scrollEnabled.load(std::memory_order_relaxed))
        {
            g_followPaused = false;
            g_followRequested = false;
        }
        else
        {
            g_followPaused = true;
            g_followRequested = false;
            g_prevFreePlayheadPx = (g_smoothPlayPos - startTime) * currentZoom;
        }
    }

    // Tolerant compare: re-setting the view can nudge REAPER's zoom by a few ULPs, which must not
    // be mistaken for a real zoom change (that would force a full re-scroll every frame).
    const bool zoomChanged = std::abs(currentZoom - g_cachedZoom) > (g_cachedZoom * 1e-9);
    if (zoomChanged || width != g_cachedWidth || g_cachedSpan <= 0.0001)
    {
        if (zoomChanged)
        {
            ++g_arrangeZoomChangedCount;
        }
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

    // Advance monotonically on the crystal-steady QPC clock and phase-lock gently to the audio clock.
    // Apply any live change to the user's Visual Offset slider immediately so it feels responsive.
    const double leadDelta = leadOffsetSec - g_lastAppliedLeadOffsetSec;
    g_lastAppliedLeadOffsetSec = leadOffsetSec;

    const double prevSmoothPos = g_smoothPlayPos;
    g_smoothPlayPos += frameDelta * playRate + leadDelta;

    const double drift = trueAudioPosNow - g_smoothPlayPos;
    if (std::abs(drift) > 0.150 || frameDelta > 0.100)
    {
        // Genuine discontinuity (seek, loop wrap, stall) - snap straight to the audio clock
        g_smoothPlayPos = trueAudioPosNow;
    }
    else
    {
        // Frame-rate-independent slow PLL (0.8 s time constant) with rate clamped to +/-1.5% of
        // playback speed. Audio buffer arrival beats against 60/240 Hz VBlank by +/-5..15 ms;
        // without rate clamping, a fast per-frame gain turns that beat into visible velocity
        // wobble on waveforms and grid labels. +/-1.5% is 300x larger than real crystal skew
        // (~0.005%) yet completely invisible in motion.
        const double alpha = 1.0 - std::exp(-std::max(0.0, frameDelta) / 0.8);
        double corr = drift * alpha;
        const double maxCorr = std::max(0.0, frameDelta) * std::abs(playRate) * 0.015;
        corr = std::max(-maxCorr, std::min(maxCorr, corr));
        g_smoothPlayPos += corr;

        // Small phase corrections must never move the playhead backwards (only when user isn't dragging offset back)
        if (playRate >= 0.0 && leadDelta >= 0.0 && g_smoothPlayPos < prevSmoothPos)
        {
            g_smoothPlayPos = prevSmoothPos;
        }
    }

    bool viewportShifted = false;
    int64_t arrangePlayheadTotalPx = 0;
    ArrangeTraceEntry arrTrace{};
    arrTrace.dtMs = frameDelta * 1000.0;
    arrTrace.zoomBefore = currentZoom;
    arrTrace.zoomAfter = currentZoom;

    if (g_scrollEnabled.load(std::memory_order_relaxed))
    {
        const double anchor = g_anchorRatio.load(std::memory_order_relaxed);
        const int anchorPx = static_cast<int>(std::round(static_cast<double>(width) * anchor));
        const int64_t playheadTotalPx = static_cast<int64_t>(std::llround(g_smoothPlayPos * currentZoom));
        arrangePlayheadTotalPx = playheadTotalPx;

        // Consume any follow request triggered mid-playback by Jump/Toggle Follow action
        if (g_followRequested)
        {
            g_followRequested = false;
            g_followPaused = false;
            g_lastScrollPx = -1;
        }

        // Read REAPER's current view so we can tell if the user has panned it themselves
        double curStart = 0.0;
        double curEnd = 0.0;
        GetSet_ArrangeView2(nullptr, false, 0, 0, &curStart, &curEnd);

        if (!g_followPaused && g_lastScrollPx != -1 && std::abs(curStart - g_viewStart) * currentZoom > 0.5)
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

            // Optional catch-up: resume when the playhead catches up with the anchor (user looked ahead),
            // or when it runs off the right edge after having been visible (user looked behind).
            const bool caughtUp = (g_prevFreePlayheadPx < anchorPx) && (freePx >= anchorPx);
            const bool ranOffRight = (g_prevFreePlayheadPx >= 0.0 && g_prevFreePlayheadPx < width) && (freePx >= width);
            g_prevFreePlayheadPx = freePx;

            if (g_autoResumeOnCatchup.load(std::memory_order_relaxed) && (caughtUp || ranOffRight))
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

                // Pre-set expected playhead X so any synchronous paint triggered inside GetSet_ArrangeView2
                // draws the playhead at the exact new column on the first pass.
                g_currentPlayheadX = static_cast<int>(playheadTotalPx - targetScrollPx);
                if (g_midiActiveSmooth && g_midiCachedTimebase == MidiTimebase::ProjectSynced && g_midiPxPerCoord > 1e-9)
                {
                    const double expectedStart = static_cast<double>(targetScrollPx) / currentZoom;
                    const double expectedPlayTime = (targetScrollPx > 0)
                        ? (static_cast<double>(playheadTotalPx) / currentZoom)
                        : g_smoothPlayPos;
                    g_midiPlayheadX = static_cast<int>(std::llround((expectedPlayTime - expectedStart) * g_midiPxPerCoord));
                }

                LARGE_INTEGER tSet0{};
                QueryPerformanceCounter(&tSet0);

                double actualStart = reqStart;
                double actualEnd = reqStart + g_cachedSpan;
                int attemptsUsed = 0;
                for (int attempt = 0; attempt < 2; ++attempt)
                {
                    attemptsUsed = attempt + 1;
                    if (attempt > 0)
                    {
                        ++g_arrangeRetryCount;
                    }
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

                LARGE_INTEGER tSet1{};
                QueryPerformanceCounter(&tSet1);

                g_viewStart = actualStart;
                g_actualScrollPx = viewStartToPx(actualStart);
                viewportShifted = true;

                arrTrace.setMs = static_cast<double>(tSet1.QuadPart - tSet0.QuadPart) * 1000.0 / static_cast<double>(g_qpcFreq.QuadPart);
                arrTrace.targetPx = targetScrollPx;
                arrTrace.gotPx = g_actualScrollPx;
                arrTrace.exactActualPx = actualStart * currentZoom;
                arrTrace.zoomAfter = GetHZoomLevel();
                arrTrace.attempts = attemptsUsed;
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

    LARGE_INTEGER tTl0{};
    QueryPerformanceCounter(&tTl0);

    if (viewportShifted)
    {
        HWND timelineHwnd = GetDlgItem(g_hwndMain, 1005);
        if (timelineHwnd)
        {
            UpdateWindow(timelineHwnd);
        }
    }

    LARGE_INTEGER tPaint0{};
    QueryPerformanceCounter(&tPaint0);

    if (viewportShifted)
    {
        // GetSet_ArrangeView2(true) already invalidates (or paints) arrangeHwnd; avoid forcing a
        // second full-canvas redraw. Only touch the narrow playhead strip if X changed.
        if (g_currentPlayheadX != g_lastPaintedPlayheadX)
        {
            InvalidatePlayheadStrip(arrangeHwnd, g_lastPaintedPlayheadX, g_currentPlayheadX);
        }
        UpdateWindow(arrangeHwnd);
    }
    else if (g_currentPlayheadX != g_lastPaintedPlayheadX)
    {
        // Stationary / look-ahead / sub-pixel frame: only repaint the narrow old+new playhead strips!
        InvalidatePlayheadStrip(arrangeHwnd, g_lastPaintedPlayheadX, g_currentPlayheadX);
        UpdateWindow(arrangeHwnd);
    }

    LARGE_INTEGER afterArr{};
    QueryPerformanceCounter(&afterArr);

    const bool arrangeActivelyScrolling = g_scrollEnabled.load(std::memory_order_relaxed) && !g_followPaused && (g_actualScrollPx > 0);
    const double syncedMidiPlayTime = arrangeActivelyScrolling
        ? (static_cast<double>(arrangePlayheadTotalPx) / currentZoom)
        : g_smoothPlayPos;

    UpdateMidiEditor(currentZoom, frameDelta * 1000.0, viewportShifted, syncedMidiPlayTime);

    if (viewportShifted)
    {
        LARGE_INTEGER afterMidi{};
        QueryPerformanceCounter(&afterMidi);
        arrTrace.tlMs = static_cast<double>(tPaint0.QuadPart - tTl0.QuadPart) * 1000.0 / static_cast<double>(g_qpcFreq.QuadPart);
        arrTrace.paintMs = static_cast<double>(afterArr.QuadPart - tPaint0.QuadPart) * 1000.0 / static_cast<double>(g_qpcFreq.QuadPart);
        arrTrace.midiWorkMs = static_cast<double>(afterMidi.QuadPart - afterArr.QuadPart) * 1000.0 / static_cast<double>(g_qpcFreq.QuadPart);
        arrTrace.playheadX = g_currentPlayheadX;
        RecordArrangeTrace(arrTrace);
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

static HBRUSH g_settingsDarkBrush = nullptr;
static bool g_settingsIsDark = false;
static constexpr COLORREF SS_DARK_BG = RGB(43, 43, 43);
static constexpr COLORREF SS_DARK_TEXT = RGB(238, 238, 238);

static bool DetectSettingsDarkMode()
{
    DWORD val = 1;
    DWORD sz = sizeof(val);
    if (RegGetValueW(HKEY_CURRENT_USER,
                     L"Software\\Microsoft\\Windows\\CurrentVersion\\Themes\\Personalize",
                     L"AppsUseLightTheme", RRF_RT_REG_DWORD, nullptr, &val, &sz) == ERROR_SUCCESS)
    {
        return val == 0;
    }
    return false;
}

static void ApplyDarkThemeToControl(HWND ctrl)
{
    if (!ctrl || !g_settingsIsDark) return;
    using SetWindowTheme_t = HRESULT(WINAPI*)(HWND, LPCWSTR, LPCWSTR);
    static SetWindowTheme_t fnSetWindowTheme = []() -> SetWindowTheme_t
    {
        HMODULE h = GetModuleHandleW(L"uxtheme.dll");
        if (!h) h = LoadLibraryW(L"uxtheme.dll");
        return h ? reinterpret_cast<SetWindowTheme_t>(GetProcAddress(h, "SetWindowTheme")) : nullptr;
    }();
    if (fnSetWindowTheme)
    {
        fnSetWindowTheme(ctrl, L"DarkMode_Explorer", nullptr);
    }
}

static LRESULT CALLBACK SettingsWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam)
{
    switch (msg)
    {
    case WM_ERASEBKGND:
        if (g_settingsIsDark && g_settingsDarkBrush)
        {
            RECT rc{};
            GetClientRect(hwnd, &rc);
            FillRect(reinterpret_cast<HDC>(wParam), &rc, g_settingsDarkBrush);
            return 1;
        }
        break;

    case WM_CTLCOLORSTATIC:
    case WM_CTLCOLORBTN:
    case WM_CTLCOLORDLG:
        if (g_settingsIsDark && g_settingsDarkBrush)
        {
            HDC hdc = reinterpret_cast<HDC>(wParam);
            SetTextColor(hdc, SS_DARK_TEXT);
            SetBkColor(hdc, SS_DARK_BG);
            return reinterpret_cast<LRESULT>(g_settingsDarkBrush);
        }
        break;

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
            g_midiLastReqScrollPx = INT_MIN;
            UpdateSettingsLabels();
            SaveSettings();
        }
        else if (ctrl == g_widthSlider)
        {
            const int w = static_cast<int>(SendMessageW(g_widthSlider, TBM_GETPOS, 0, 0));
            g_playheadWidth.store(std::max(PLAYHEAD_WIDTH_MIN, std::min(PLAYHEAD_WIDTH_MAX, w)), std::memory_order_relaxed);
            if (g_subclassedArrange) InvalidateRect(g_subclassedArrange, nullptr, FALSE);
            if (g_midiViewHwnd) InvalidateRect(g_midiViewHwnd, nullptr, FALSE);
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
            g_midiLastReqScrollPx = INT_MIN;
            SaveSettings();
        }
        else if (id == IDC_CHECK_AUTORESUME)
        {
            const bool checked = (SendMessageW(g_autoResumeCheckbox, BM_GETCHECK, 0, 0) == BST_CHECKED);
            g_autoResumeOnCatchup.store(checked, std::memory_order_relaxed);
            SaveSettings();
        }
        else if (id == IDC_CHECK_PRESERVE_MIDI_ZOOM)
        {
            const bool checked = (SendMessageW(g_preserveMidiZoomCheckbox, BM_GETCHECK, 0, 0) == BST_CHECKED);
            g_preserveZoomOnMidiOpen.store(checked, std::memory_order_relaxed);
            SaveSettings();
        }
        else if (id == IDC_BTN_RESET)
        {
            g_visualOffsetMs.store(0.0, std::memory_order_relaxed);
            g_anchorRatio.store(0.50, std::memory_order_relaxed);
            g_playheadWidth.store(2, std::memory_order_relaxed);
            g_scrollEnabled.store(true, std::memory_order_relaxed);
            g_autoResumeOnCatchup.store(false, std::memory_order_relaxed);
            g_preserveZoomOnMidiOpen.store(true, std::memory_order_relaxed);
            g_lastScrollPx = -1;
            g_midiLastReqScrollPx = INT_MIN;
            SendMessageW(g_offsetSlider, TBM_SETPOS, TRUE, 0 - OFFSET_MIN_MS);
            SendMessageW(g_anchorSlider, TBM_SETPOS, TRUE, 50);
            SendMessageW(g_widthSlider, TBM_SETPOS, TRUE, 2);
            SendMessageW(g_scrollCheckbox, BM_SETCHECK, BST_CHECKED, 0);
            SendMessageW(g_autoResumeCheckbox, BM_SETCHECK, BST_UNCHECKED, 0);
            SendMessageW(g_preserveMidiZoomCheckbox, BM_SETCHECK, BST_CHECKED, 0);
            UpdateSettingsLabels();
            SaveSettings();
        }
        return 0;
    }

    case WM_CLOSE:
        DestroyWindow(hwnd);
        return 0;

    case WM_DESTROY:
        if (g_settingsDarkBrush)
        {
            DeleteObject(g_settingsDarkBrush);
            g_settingsDarkBrush = nullptr;
        }
        g_settingsHwnd = nullptr;
        g_offsetSlider = nullptr;
        g_offsetLabel = nullptr;
        g_anchorSlider = nullptr;
        g_anchorLabel = nullptr;
        g_widthSlider = nullptr;
        g_widthLabel = nullptr;
        g_scrollCheckbox = nullptr;
        g_autoResumeCheckbox = nullptr;
        g_preserveMidiZoomCheckbox = nullptr;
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
    const int winH = 368;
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
        WS_POPUP | WS_CAPTION | WS_SYSMENU,
        winX, winY, winW, winH,
        g_hwndMain, nullptr, g_hInst, nullptr
    );

    if (!g_settingsHwnd)
    {
        return;
    }

    g_settingsIsDark = DetectSettingsDarkMode();
    if (g_settingsIsDark)
    {
        if (!g_settingsDarkBrush)
        {
            g_settingsDarkBrush = CreateSolidBrush(SS_DARK_BG);
        }
        BOOL useDark = TRUE;
        if (FAILED(DwmSetWindowAttribute(g_settingsHwnd, 20, &useDark, sizeof(useDark))))
        {
            DwmSetWindowAttribute(g_settingsHwnd, 19, &useDark, sizeof(useDark));
        }
    }

    HFONT hFont = static_cast<HFONT>(GetStockObject(DEFAULT_GUI_FONT));

    g_offsetLabel = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | WS_VISIBLE, 16, 14, 390, 20, g_settingsHwnd, nullptr, g_hInst, nullptr);
    SendMessageW(g_offsetLabel, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    g_offsetSlider = CreateWindowExW(0, TRACKBAR_CLASSW, L"", WS_CHILD | WS_VISIBLE | TBS_AUTOTICKS, 12, 36, 394, 32, g_settingsHwnd, reinterpret_cast<HMENU>(IDC_SLIDER_OFFSET), g_hInst, nullptr);
    ApplyDarkThemeToControl(g_offsetSlider);
    SendMessageW(g_offsetSlider, TBM_SETRANGE, TRUE, MAKELONG(0, OFFSET_MAX_MS - OFFSET_MIN_MS));
    SendMessageW(g_offsetSlider, TBM_SETTICFREQ, 25, 0);
    const int curOffsetPos = static_cast<int>(std::round(g_visualOffsetMs.load(std::memory_order_relaxed))) - OFFSET_MIN_MS;
    SendMessageW(g_offsetSlider, TBM_SETPOS, TRUE, std::max(0, std::min(OFFSET_MAX_MS - OFFSET_MIN_MS, curOffsetPos)));

    g_anchorLabel = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | WS_VISIBLE, 16, 78, 390, 20, g_settingsHwnd, nullptr, g_hInst, nullptr);
    SendMessageW(g_anchorLabel, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    g_anchorSlider = CreateWindowExW(0, TRACKBAR_CLASSW, L"", WS_CHILD | WS_VISIBLE | TBS_AUTOTICKS, 12, 100, 394, 32, g_settingsHwnd, reinterpret_cast<HMENU>(IDC_SLIDER_ANCHOR), g_hInst, nullptr);
    ApplyDarkThemeToControl(g_anchorSlider);
    SendMessageW(g_anchorSlider, TBM_SETRANGE, TRUE, MAKELONG(10, 90));
    SendMessageW(g_anchorSlider, TBM_SETTICFREQ, 10, 0);
    const int curAnchorPct = static_cast<int>(std::round(g_anchorRatio.load(std::memory_order_relaxed) * 100.0));
    SendMessageW(g_anchorSlider, TBM_SETPOS, TRUE, std::max(10, std::min(90, curAnchorPct)));

    g_widthLabel = CreateWindowExW(0, L"STATIC", L"", WS_CHILD | WS_VISIBLE, 16, 142, 390, 20, g_settingsHwnd, nullptr, g_hInst, nullptr);
    SendMessageW(g_widthLabel, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    g_widthSlider = CreateWindowExW(0, TRACKBAR_CLASSW, L"", WS_CHILD | WS_VISIBLE | TBS_AUTOTICKS, 12, 164, 394, 32, g_settingsHwnd, reinterpret_cast<HMENU>(static_cast<INT_PTR>(IDC_SLIDER_WIDTH)), g_hInst, nullptr);
    ApplyDarkThemeToControl(g_widthSlider);
    SendMessageW(g_widthSlider, TBM_SETRANGE, TRUE, MAKELONG(PLAYHEAD_WIDTH_MIN, PLAYHEAD_WIDTH_MAX));
    SendMessageW(g_widthSlider, TBM_SETTICFREQ, 1, 0);
    SendMessageW(g_widthSlider, TBM_SETPOS, TRUE, g_playheadWidth.load(std::memory_order_relaxed));

    g_scrollCheckbox = CreateWindowExW(0, L"BUTTON", L"Enable continuous smooth scrolling during playback", WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX, 16, 206, 390, 24, g_settingsHwnd, reinterpret_cast<HMENU>(static_cast<INT_PTR>(IDC_CHECK_SCROLL)), g_hInst, nullptr);
    ApplyDarkThemeToControl(g_scrollCheckbox);
    SendMessageW(g_scrollCheckbox, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);
    SendMessageW(g_scrollCheckbox, BM_SETCHECK, g_scrollEnabled.load(std::memory_order_relaxed) ? BST_CHECKED : BST_UNCHECKED, 0);

    g_autoResumeCheckbox = CreateWindowExW(0, L"BUTTON", L"Auto-resume following when playhead catches up to anchor", WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX, 16, 234, 390, 24, g_settingsHwnd, reinterpret_cast<HMENU>(static_cast<INT_PTR>(IDC_CHECK_AUTORESUME)), g_hInst, nullptr);
    ApplyDarkThemeToControl(g_autoResumeCheckbox);
    SendMessageW(g_autoResumeCheckbox, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);
    SendMessageW(g_autoResumeCheckbox, BM_SETCHECK, g_autoResumeOnCatchup.load(std::memory_order_relaxed) ? BST_CHECKED : BST_UNCHECKED, 0);

    g_preserveMidiZoomCheckbox = CreateWindowExW(0, L"BUTTON", L"Preserve zoom when opening MIDI editor (Project synced)", WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX, 16, 262, 390, 24, g_settingsHwnd, reinterpret_cast<HMENU>(static_cast<INT_PTR>(IDC_CHECK_PRESERVE_MIDI_ZOOM)), g_hInst, nullptr);
    ApplyDarkThemeToControl(g_preserveMidiZoomCheckbox);
    SendMessageW(g_preserveMidiZoomCheckbox, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);
    SendMessageW(g_preserveMidiZoomCheckbox, BM_SETCHECK, g_preserveZoomOnMidiOpen.load(std::memory_order_relaxed) ? BST_CHECKED : BST_UNCHECKED, 0);

    HWND hResetBtn = CreateWindowExW(0, L"BUTTON", L"Reset defaults", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 306, 294, 96, 24, g_settingsHwnd, reinterpret_cast<HMENU>(static_cast<INT_PTR>(IDC_BTN_RESET)), g_hInst, nullptr);
    ApplyDarkThemeToControl(hResetBtn);
    SendMessageW(hResetBtn, WM_SETFONT, reinterpret_cast<WPARAM>(hFont), TRUE);

    UpdateSettingsLabels();
    ShowWindow(g_settingsHwnd, SW_SHOWNORMAL);
    UpdateWindow(g_settingsHwnd);
    SetForegroundWindow(g_settingsHwnd);
}

static void TriggerJumpToPlayheadAndFollow()
{
    const int playState = GetPlayState ? GetPlayState() : 0;
    const bool isPlaying = (playState & 1) != 0 && (playState & 2) == 0;
    if (!isPlaying)
    {
        // Do nothing when stopped (so composite "Play/stop + Jump to playhead and follow"
        // doesn't jump the view or leave a stale latch when stopping playback).
        g_followRequested = false;
        return;
    }

    if (!g_scrollEnabled.load(std::memory_order_relaxed))
    {
        g_scrollEnabled.store(true, std::memory_order_relaxed);
        if (g_scrollCheckbox && IsWindow(g_scrollCheckbox))
        {
            SendMessageW(g_scrollCheckbox, BM_SETCHECK, BST_CHECKED, 0);
        }
        SaveSettings();
    }

    g_followRequested = true;
    g_followPaused = false;
    g_midiFollowPaused = false;
    g_lastScrollPx = -1;
    g_midiLastReqScrollPx = INT_MIN;
    g_midiLastActualScrollPx = INT_MIN;
}

static void TriggerToggleFollowPlayhead()
{
    const int playState = GetPlayState ? GetPlayState() : 0;
    const bool isPlaying = (playState & 1) != 0 && (playState & 2) == 0;
    if (!isPlaying)
    {
        g_followRequested = false;
        return;
    }

    if (g_wasPlaying && !g_followPaused && g_scrollEnabled.load(std::memory_order_relaxed))
    {
        g_followRequested = false;
        g_followPaused = true;
        g_midiFollowPaused = true;
    }
    else
    {
        TriggerJumpToPlayheadAndFollow();
    }
}

static bool HandlePluginCommand(int command)
{
    if (command == 0)
    {
        return false;
    }
    if (command == g_cmdOpenSettings || command == g_cmdMidiOpenSettings)
    {
        OpenSettingsWindow();
        return true;
    }
    if (command == g_cmdJumpFollow || command == g_cmdMidiJumpFollow)
    {
        TriggerJumpToPlayheadAndFollow();
        return true;
    }
    if (command == g_cmdToggleFollow || command == g_cmdMidiToggleFollow)
    {
        TriggerToggleFollowPlayhead();
        return true;
    }
    if (command == g_cmdToggleScroll)
    {
        const bool next = !g_scrollEnabled.load(std::memory_order_relaxed);
        g_scrollEnabled.store(next, std::memory_order_relaxed);
        g_lastScrollPx = -1;
        g_midiLastReqScrollPx = INT_MIN;
        if (g_scrollCheckbox && IsWindow(g_scrollCheckbox))
        {
            SendMessageW(g_scrollCheckbox, BM_SETCHECK, next ? BST_CHECKED : BST_UNCHECKED, 0);
        }
        SaveSettings();
        return true;
    }
    if (command == g_cmdMidiDiagnostics)
    {
        DumpMidiDiagnostics();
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
    if (command_id == 0)
    {
        return -1;
    }
    if (command_id == g_cmdToggleScroll)
    {
        return g_scrollEnabled.load(std::memory_order_relaxed) ? 1 : 0;
    }
    if (command_id == g_cmdToggleFollow || command_id == g_cmdMidiToggleFollow)
    {
        return (g_wasPlaying && !g_followPaused && g_scrollEnabled.load(std::memory_order_relaxed)) ? 1 : 0;
    }
    return -1;
}

static int (*g_pluginRegister)(const char*, void*) = nullptr;

static void PopulateSmoothScrollSubmenu(HMENU hSub)
{
    if (!hSub)
    {
        return;
    }

    if (g_cmdOpenSettings)
    {
        AppendMenuW(hSub, MF_STRING, static_cast<UINT_PTR>(g_cmdOpenSettings), L"Live Settings...");
    }
    AppendMenuW(hSub, MF_SEPARATOR, 0, nullptr);
    if (g_cmdJumpFollow)
    {
        AppendMenuW(hSub, MF_STRING, static_cast<UINT_PTR>(g_cmdJumpFollow), L"Jump to Playhead and Follow");
    }
    if (g_cmdToggleFollow)
    {
        AppendMenuW(hSub, MF_STRING, static_cast<UINT_PTR>(g_cmdToggleFollow), L"Toggle Follow Playhead");
    }
    if (g_cmdToggleScroll)
    {
        const UINT flags = MF_STRING | (g_scrollEnabled.load(std::memory_order_relaxed) ? MF_CHECKED : MF_UNCHECKED);
        AppendMenuW(hSub, flags, static_cast<UINT_PTR>(g_cmdToggleScroll), L"Continuous Smooth Scrolling");
    }
    AppendMenuW(hSub, MF_SEPARATOR, 0, nullptr);
    if (g_cmdMidiDiagnostics)
    {
        AppendMenuW(hSub, MF_STRING, static_cast<UINT_PTR>(g_cmdMidiDiagnostics), L"MIDI Editor Diagnostics (Console)");
    }
}

// Official REAPER menu hook: REAPER rebuilds the Extensions menu after all plugins finish
// loading (which wipes one-shot AppendMenu calls made in ReaperPluginEntry) and invokes this
// callback with menustr == "Main extensions".
static void CustomMenuHook(const char* menustr, HMENU menu, int flag)
{
    if (!menustr || !menu || std::strcmp(menustr, "Main extensions") != 0)
    {
        return;
    }

    if (flag == 0)
    {
        // Avoid duplicate insertion if REAPER invokes initialize more than once on the same HMENU
        const int count = GetMenuItemCount(menu);
        for (int i = 0; i < count; ++i)
        {
            wchar_t title[64]{};
            if (GetMenuStringW(menu, i, title, 64, MF_BYPOSITION) > 0 && std::wcscmp(title, L"SmoothScroll") == 0)
            {
                return;
            }
        }

        HMENU hSub = CreatePopupMenu();
        if (hSub)
        {
            PopulateSmoothScrollSubmenu(hSub);
            AppendMenuW(menu, MF_POPUP, reinterpret_cast<UINT_PTR>(hSub), L"SmoothScroll");
        }
    }
    else if (flag == 1)
    {
        // Refresh toggle checkmarks right before the Extensions menu opens
        if (g_cmdToggleScroll)
        {
            CheckMenuItem(menu, static_cast<UINT>(g_cmdToggleScroll),
                MF_BYCOMMAND | (g_scrollEnabled.load(std::memory_order_relaxed) ? MF_CHECKED : MF_UNCHECKED));
        }
        if (g_cmdToggleFollow)
        {
            const bool following = g_wasPlaying && !g_followPaused && g_scrollEnabled.load(std::memory_order_relaxed);
            CheckMenuItem(menu, static_cast<UINT>(g_cmdToggleFollow),
                MF_BYCOMMAND | (following ? MF_CHECKED : MF_UNCHECKED));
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
        if (g_pluginRegister)
        {
            g_pluginRegister("-hookcustommenu", reinterpret_cast<void*>(&CustomMenuHook));
            g_pluginRegister = nullptr;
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
    *(void**)&MIDIEditor_GetTake = rec->GetFunc("MIDIEditor_GetTake");
    *(void**)&MIDIEditor_GetMode = rec->GetFunc("MIDIEditor_GetMode");
    *(void**)&MIDIEditor_OnCommand = rec->GetFunc("MIDIEditor_OnCommand");
    *(void**)&MIDIEditor_GetSetting_int = rec->GetFunc("MIDIEditor_GetSetting_int");
    *(void**)&GetToggleCommandStateEx = rec->GetFunc("GetToggleCommandStateEx");
    *(void**)&GetMediaItemTake_Item = rec->GetFunc("GetMediaItemTake_Item");
    *(void**)&GetTake = rec->GetFunc("GetTake");
    *(void**)&CountTakes = rec->GetFunc("CountTakes");
    *(void**)&GetItemStateChunk = rec->GetFunc("GetItemStateChunk");
    *(void**)&MIDI_GetPPQPosFromProjTime = rec->GetFunc("MIDI_GetPPQPosFromProjTime");
    *(void**)&MIDI_GetProjTimeFromPPQPos = rec->GetFunc("MIDI_GetProjTimeFromPPQPos");
    *(void**)&TimeMap2_timeToQN = rec->GetFunc("TimeMap2_timeToQN");
    *(void**)&GetMediaItemInfo_Value = rec->GetFunc("GetMediaItemInfo_Value");
    *(void**)&CoolSB_GetScrollInfo = rec->GetFunc("CoolSB_GetScrollInfo");
    *(void**)&CoolSB_SetScrollPos = rec->GetFunc("CoolSB_SetScrollPos");
    *(void**)&CoolSB_SetScrollInfo = rec->GetFunc("CoolSB_SetScrollInfo");
    *(void**)&ShowConsoleMsg = rec->GetFunc("ShowConsoleMsg");

    LoadSettings();
    QueryPerformanceFrequency(&g_qpcFreq);
    InstallBitBltHook();

    if (rec->Register)
    {
        static custom_action_register_t actSettings{ 0, "SMOOTHSCROLL_SETTINGS", "SmoothScroll: Open live settings window...", nullptr };
        static custom_action_register_t actToggle{ 0, "SMOOTHSCROLL_TOGGLE_SCROLL", "SmoothScroll: Toggle smooth continuous scrolling", nullptr };
        static custom_action_register_t actJumpFollow{ 0, "SMOOTHSCROLL_JUMP_FOLLOW", "SmoothScroll: Jump to playhead and follow", nullptr };
        static custom_action_register_t actToggleFollow{ 0, "SMOOTHSCROLL_TOGGLE_FOLLOW", "SmoothScroll: Toggle follow playhead", nullptr };
        static custom_action_register_t actMidiDiag{ 0, "SMOOTHSCROLL_MIDI_DIAG", "SmoothScroll: MIDI Editor Diagnostics (Console)", nullptr };
        static custom_action_register_t actMidiJumpFollow{ MIDI_SECTION_ID, "SMOOTHSCROLL_MIDI_JUMP_FOLLOW", "SmoothScroll: Jump to playhead and follow", nullptr };
        static custom_action_register_t actMidiToggleFollow{ MIDI_SECTION_ID, "SMOOTHSCROLL_MIDI_TOGGLE_FOLLOW", "SmoothScroll: Toggle follow playhead", nullptr };
        static custom_action_register_t actMidiSettings{ MIDI_SECTION_ID, "SMOOTHSCROLL_MIDI_SETTINGS", "SmoothScroll: Open live settings window...", nullptr };
        g_cmdOpenSettings = rec->Register("custom_action", &actSettings);
        g_cmdToggleScroll = rec->Register("custom_action", &actToggle);
        g_cmdJumpFollow = rec->Register("custom_action", &actJumpFollow);
        g_cmdToggleFollow = rec->Register("custom_action", &actToggleFollow);
        g_cmdMidiDiagnostics = rec->Register("custom_action", &actMidiDiag);
        g_cmdMidiJumpFollow = rec->Register("custom_action", &actMidiJumpFollow);
        g_cmdMidiToggleFollow = rec->Register("custom_action", &actMidiToggleFollow);
        g_cmdMidiOpenSettings = rec->Register("custom_action", &actMidiSettings);
        g_pluginRegister = rec->Register;
        rec->Register("hookcommand", reinterpret_cast<void*>(&HookCommandProc));
        rec->Register("hookcommand2", reinterpret_cast<void*>(&HookCommandProc2));
        rec->Register("toggleaction", reinterpret_cast<void*>(&ToggleActionCallback));
        rec->Register("hookcustommenu", reinterpret_cast<void*>(&CustomMenuHook));
    }

    if (AddExtensionsMainMenu)
    {
        AddExtensionsMainMenu();
    }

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