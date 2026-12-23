// Local driver. The six upstream headers are byte-for-byte unchanged.
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#ifdef __APPLE__
static int sched_getcpu() { return 0; }  // one thread, one counter partition
#endif
#include "zenofilter.hpp"
using namespace zeno;
static int checkpoint(ZenoFilter& f, unsigned n, unsigned w, unsigned r) {
    unsigned misses = 0, fp = 0;
    uint64_t value = 0;
    for (unsigned j = 0; j < n; ++j)
        misses += !f.query(j, value, kNoLock);
    for (unsigned j = 5000; j < 15000; ++j)
        fp += !!f.query(j, value, kNoLock);
    std::printf("%u,%u,%u,%llu,%u,%u\n", w,r,n,
                (unsigned long long) f.get_num_slots(),misses,fp);
    return misses ? 3 : 0;
}
int main(int argc, char** argv) {
    std::setbuf(stdout,nullptr);
    if (argc == 3) {
        std::puts("width,r,inserted,slots,false_negatives,fp_of_10000");
        { unsigned w=std::atoi(argv[1]), r=std::atoi(argv[2]);
            if ((w!=4 && w!=8 && w!=16) || (r!=1 && r!=2 && r!=4)) return 5;
            ZenoFilter f(8,8+w,0,r,hashmode::Default,0,0.9);
            f.set_auto_resize(true);
            auto slots = f.get_num_slots();
            for (unsigned i=0;i<4096;++i) {
                if (f.insert(i,0,1,kNoLock)<0) return 2;
                if (slots != f.get_num_slots() || i==4095) {
                    slots=f.get_num_slots();
                    if (checkpoint(f,i+1,w,r)) std::_Exit(3);
                }
            }
        }
        return 0;
    }
    ZenoFilter f(8,12,0,2,hashmode::Default,0,0.9);
    for (unsigned i=0;i<48;++i) if(f.insert(i,0,1,kNoLock)<0) return 2;
    for (unsigned t=0;t<=10;++t) {
        for(unsigned i=0;i<4096;++i) {
            uint64_t value=0;
            uint64_t key=i; auto hash=MurmurHash64A(&key,8,0);
            auto hit=f.query(i,value,kNoLock)>0;
            std::printf("%u,%u,%016llx,%u\n",t,i,(unsigned long long)hash,unsigned(hit));
        }
        if(t<10 && f.grow(0,0,kNoLock)<0)return 4;
    }
}
