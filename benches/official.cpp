// The published C++ filter on the same keys as benches/growth. Built by
// scripts/bench.py with the unmodified headers in reference/upstream.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <new>
#include <string>
#include <time.h>
#include <vector>
#ifdef __APPLE__
#include <malloc/malloc.h>
static size_t usable(void* p) { return malloc_size(p); }
static int sched_getcpu() { return 0; }  // one thread, one counter partition
#else
#include <malloc.h>
static size_t usable(void* p) { return malloc_usable_size(p); }
#endif

// Usable sizes, because plain delete is not told the requested one.
static size_t live = 0, peak = 0;
static void* counted(size_t n) {
    void* p = std::malloc(n ? n : 1);
    if (!p) throw std::bad_alloc();
    live += usable(p);
    peak = std::max(peak, live);
    return p;
}
static void release(void* p) {
    if (p) live -= usable(p);
    std::free(p);
}
void* operator new(size_t n) { return counted(n); }
void* operator new[](size_t n) { return counted(n); }
void operator delete(void* p) noexcept { release(p); }
void operator delete[](void* p) noexcept { release(p); }
void operator delete(void* p, size_t) noexcept { release(p); }
void operator delete[](void* p, size_t) noexcept { release(p); }

#include "zenofilter.hpp"
using namespace zeno;

static uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ull;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}
static uint64_t now(clockid_t clock) {
    timespec t;
    clock_gettime(clock, &t);
    return uint64_t(t.tv_sec) * 1000000000ull + t.tv_nsec;
}
static uint64_t wall() { return now(CLOCK_MONOTONIC_RAW); }
static uint64_t cpu() { return now(CLOCK_THREAD_CPUTIME_ID); }

int main(int argc, char** argv) {
    std::map<std::string, std::string> a;
    for (int i = 2; i < argc; ++i) {
        std::string s = argv[i];
        a[s.substr(0, s.find('='))] = s.substr(s.find('=') + 1);
    }
    auto number = [&](const char* k, uint64_t d) { return a.count(k) ? std::stoull(a[k]) : d; };
    const std::string pass = argc > 1 ? argv[1] : "";
    const uint64_t n = number("n", 65536), seed = number("seed", 42);
    const uint64_t q = number("q0", 8), w = number("w0", 16), r = number("r", 4);
    const uint64_t negatives = number("negatives", 1 << 20);
    auto present = [&](uint64_t i) { return mix(i ^ seed << 48); };
    auto absent = [&](uint64_t i) { return mix((i | 1ull << 41) ^ seed << 48); };
    const bool memory = pass == "steps";
    auto fresh = [&] {
        auto* f = new ZenoFilter(q, q + w, 0, r, hashmode::Default, 0, number("alpha", 900) / 1000.0);
        f->set_auto_resize(true);
        return f;
    };
    auto fill = [&](ZenoFilter& f, auto&& each) {
        for (uint64_t i = 0; i < n; ++i)
            if (!each(f, i)) {
                std::printf("failed inserted=%llu\n", (unsigned long long)i);
                std::_Exit(2);
            }
    };
    auto insert = [&](ZenoFilter& f, uint64_t i) { return f.insert(present(i), 0, 1, kNoLock) >= 0; };

    const size_t outside = live;
    ZenoFilter& f = *fresh();
    uint64_t value = 0;
    const uint64_t t0 = wall(), c0 = cpu();
    if (memory) {
        uint64_t slots = f.get_num_slots();
        fill(f, [&](ZenoFilter& f, uint64_t i) {
            const size_t before = live;
            peak = live;
            const uint64_t t = wall();
            if (!insert(f, i)) return false;
            if (f.get_num_slots() != slots)
                // The time includes the insert that triggered the growth.
                std::printf("growth inserted=%llu len=%llu slots_before=%llu slots=%llu "
                            "heap_before=%zu heap_live=%zu heap_peak=%zu peak_extra=%zu grow_ns=%llu\n",
                            (unsigned long long)i, (unsigned long long)i, (unsigned long long)slots,
                            (unsigned long long)f.get_num_slots(), before - outside, live - outside,
                            peak - outside, peak - std::max(before, live), (unsigned long long)(wall() - t));
            slots = f.get_num_slots();
            return true;
        });
    } else {
        fill(f, insert);
    }
    const uint64_t c = cpu() - c0, t = wall() - t0;
    const size_t held = live - outside;
    const uint64_t some = std::min<uint64_t>(n, 1 << 20);
    std::vector<uint64_t> keys(n);
    for (uint64_t i = 0; i < n; ++i) keys[i] = present(i);
    for (uint64_t i = 0; i < some; ++i)
        std::swap(keys[i], keys[i + (mix(i) >> 20) % (n - i)]);
    uint64_t hits = 0, fp = 0;
    const uint64_t p0 = wall(), pc0 = cpu();
    for (uint64_t i = 0; i < some; ++i) hits += f.query(keys[i], value, kNoLock) > 0;
    const uint64_t pc = cpu() - pc0, p = wall() - p0;
    for (uint64_t i = 0; i < some; ++i) keys[i] = absent(i);
    const uint64_t q0 = wall(), qc0 = cpu();
    for (uint64_t i = 0; i < some; ++i) fp += f.query(keys[i], value, kNoLock) > 0;
    const uint64_t qc = cpu() - qc0, qn = wall() - q0;
    if (pass == "fpr") {
        fp = 0;
        for (uint64_t i = 0; i < negatives; ++i) fp += f.query(absent(i), value, kNoLock) > 0;
    }
    uint64_t missed = some - hits;
    for (uint64_t i = 0; i < n; ++i) missed += !(f.query(present(i), value, kNoLock) > 0);
    const uint64_t slots = f.get_num_slots();
    // Growth happens inside insert, so single steps are timed on a second
    // filter. That keeps the clock out of the total above.
    uint64_t grow = 0, worst = 0, growths = 0;
    if (pass == "throughput") {
        ZenoFilter& g = *fresh();
        uint64_t before = g.get_num_slots();
        fill(g, [&](ZenoFilter& g, uint64_t i) {
            const uint64_t t = cpu();
            if (!insert(g, i)) return false;
            if (g.get_num_slots() != before) {
                const uint64_t d = cpu() - t;
                grow += d;
                worst = std::max(worst, d);
                before = g.get_num_slots();
                ++growths;
            }
            return true;
        });
    }
    const uint64_t asked = pass == "fpr" ? negatives : some;
    std::printf("run ops=%llu len=%llu slots=%llu bytes=%zu heap_live=%zu total_ns=%.2f total_cpu=%.2f "
                "steady_cpu=%.2f growths=%llu worst_grow_cpu=%llu pos_ns=%.2f pos_cpu=%.2f neg_ns=%.2f "
                "neg_cpu=%.2f fn=%llu fp=%llu negatives=%llu fpr=%.9f\n",
                (unsigned long long)n, (unsigned long long)n, (unsigned long long)slots, held, held,
                double(t) / n, double(c) / n, (double(c) - double(grow)) / n, (unsigned long long)growths,
                (unsigned long long)worst, double(p) / some, double(pc) / some, double(qn) / some,
                double(qc) / some, (unsigned long long)missed, (unsigned long long)fp,
                (unsigned long long)asked, double(fp) / asked);
    std::fflush(stdout);
    // The destructor may wait for a flag that this port never clears.
    std::_Exit(missed ? 3 : 0);
}
