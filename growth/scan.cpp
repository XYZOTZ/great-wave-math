#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <immintrin.h>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>
#include <omp.h>

using U = std::uint64_t;
static_assert(std::endian::native == std::endian::little && GMP_NUMB_BITS == 64);

struct Point {
    int i, j, k;
};

static int bits(const mpz_class& x) {
    return static_cast<int>(mpz_sizeinbase(x.get_mpz_t(), 2));
}

// 只有在截取的 64 位不能决定结果时才需要做完整的除法。
static int exact(int i, int j) {
    mpz_class x = mpz_class(1) << i, y;
    mpz_ui_pow_ui(y.get_mpz_t(), 3, j);
    if (x < y) std::swap(x, y);
    mpz_class m = 7*y, r = x % m;
    if (2*r > m) r = m-r;
    if (r == 0) throw std::logic_error("zero residue");
    return std::min(bits(x/y), bits(y/r))-1;
}

// F 表示到 0 或 1 较近一侧的距离，向下取整到 64 个二进制位。
// 原分数仍有因子 7 在分母中，因而恰好取整的情形不会出现。
static void test(std::vector<Point>& dst, int i, int j, int first, int height, U f) {
    if (f >> 63) f = ~f;
    if (f > (U(1) << (64-first))/7) return;
    int k = first;
    while (k <= 60 && k <= height) {
        const U cut = (U(1) << (64-k))/7;
        if (f > cut) {
            if (k > first) dst.push_back({i, j, k-1});
            return;
        }
        if (f == cut) break;
        ++k;
    }
    int score = exact(i, j);
    if (score >= first) dst.push_back({i, j, score});
}

// 在相邻的两组 64 位整数中截取一个从任意位置开始的 64 位片段。
static inline U window(const U* data, int bit) {
    const int i = bit/64, r = bit%64;
    return r ? (data[i]>>r) | (data[i+1]<<(64-r)) : data[i];
}

// 对于 k ≥ 13，开头至少 15 位相同，连续八个起点共用第 8p+56 至 8p+63 位。
// 对于 k ≥ 21，距离 0 或 1 至多 1/(7·2^k)，所以开头至少 23 位完全相同。
// 连续八个起点 s=8p,...,8p+7 共有的第 8p+48 至 8p+63 位正好是两个字节。
// 一次检查 32 个字节，按 31 个字节前进，边界上的一对保留到下一次。
template<bool forward>
static inline void scan(std::vector<Point>& dst, const U* data, int offset, int end,
                 int j, int bound, int first, int e) {
    const int lo = std::max(0, (forward ? 1 : 0)-offset);
    const int hi = std::min({end-1,forward ? bound : bound-1,e+1-first})-offset;
    if (hi < lo) return;
    const auto* bytes = reinterpret_cast<const unsigned char*>(data);
    auto inspect = [&](int group) {
        for (int t=std::max(group*8,lo); t<=std::min(group*8+7,hi); ++t) {
            const int s = offset+t;
            test(dst, forward ? s : bound-s, j, first, e-s, window(data,t));
        }
    };
    int p=0;
    const int final = hi/8;
    if (first >= 13) {
        const int stride = first >= 21 ? 31 : 32;
        const int skip = first >= 21 ? 6 : 7;
        for (; p+stride-1<=final; p+=stride) {
            __m256i word = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(bytes+p+skip));
            unsigned a = _mm256_movemask_epi8(_mm256_cmpeq_epi8(word,_mm256_setzero_si256()));
            unsigned b = _mm256_movemask_epi8(_mm256_cmpeq_epi8(word,_mm256_set1_epi8(-1)));
            unsigned starts = first >= 21 ? (a & (a >> 1)) | (b & (b >> 1)) : a | b;
            while (starts) {
                inspect(p+std::countr_zero(starts));
                starts &= starts-1;
            }
        }
    }
    for (; p<=final; ++p) inspect(p);
}

// 下列两个不等式把 log₂3 夹在 50508/31867 与 24727/15601 之间。
// 两端相差 1/(15601·31867)。因此在允许的范围内，比值的二进制
// 对数向下取整后只可能等于 e-s 或 e+1-s。不确定时交给 exact。
static void check_log() {
    mpz_class z;
    mpz_ui_pow_ui(z.get_mpz_t(),3,15601);
    if (bits(z) != 24727) throw std::logic_error("log upper bound");
    mpz_ui_pow_ui(z.get_mpz_t(),3,31867);
    if (bits(z) != 50509) throw std::logic_error("log lower bound");
    static_assert(24727LL*31867 - 50508LL*15601 == 1);
}

struct Carry {
    U previous;
    U digit;
};

template<bool forward>
static void rows(std::vector<Point>& dst, int start, int end, int first,
                 int bound, const std::string& digits) {
    // 正向依次生成 floor(2^64·3^j/7)。反向依次生成 floor(2^(bound+64)/(7·3^j))。
    // 后者等于将 floor(2^(bound+64)/7) 的三进制表示去掉末尾 j 位。
    if (!forward) end = std::min(end,1+static_cast<int>(digits.size()));
    if (start>=end) return;
    const int initial = forward ? start : end-1;
    const int size = end-start;
    mpz_class v;
    unsigned long rem = 0;
    if (forward) {
        mpz_ui_pow_ui(v.get_mpz_t(), 3, initial);
        v <<= 64;
        rem = mpz_fdiv_q_ui(v.get_mpz_t(), v.get_mpz_t(), 7);
    } else if (digits.size()>static_cast<std::size_t>(initial)) {
        v.set_str(digits.substr(0,digits.size()-initial),3);
    }
    std::vector<Carry> carries(size);
    for (int t=0; t<size-1; ++t) {
        if (forward) {
            rem *= 3;
            carries[t].digit = rem/7;
            rem %= 7;
        } else {
            carries[t].digit = digits[digits.size()-initial+t]-'0';
        }
    }
    // 从低到高按列分段，每次在同一段上连续更新很多行。
    // 每行另存一组 64 位整数以拼接跨段的片段，以及乘 3 加一位的进位。
    const int width = 16384;
    const int limbs = bound/64+2;
    std::vector<U> space(width+1);
    U* p = space.data()+1;
    const int stored = static_cast<int>(mpz_size(v.get_mpz_t()));
    for (int a=0; a<limbs; a+=width) {
        const int n = std::min(width,limbs-a);
        std::fill_n(p,n,U(0));
        if (stored>a) std::copy_n(mpz_limbs_read(v.get_mpz_t())+a,std::min(n,stored-a),p);
        const int offset = a ? 64*(a-1) : 0;
        const int stop = 64*(a+n-1);
        for (int t=0; t<size; ++t) {
            const int j = forward ? initial+t : initial-t;
            const int log3 = static_cast<int>(50508LL*j/31867);
            const int e = forward ? log3 : bound-2-log3;
            // 这里多留出两位供下一次乘 3。未触及的更高位均为零。
            const int used = std::min(n,(e+130)/64-a);
            if (used<=0) continue;
            auto& c = carries[t];
            p[-1] = c.previous;
            c.previous = p[n-1];
            scan<forward>(dst,a ? p-1 : p,offset,stop,j,bound,first,e);
            if (t+1==size) break;
            U extra = mpn_mul_1(p,p,used,3);
            extra += mpn_add_1(p,p,used,c.digit);
            c.digit = extra;
        }
    }
}
int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "usage: scan first_k bound output.csv\n";
        return 2;
    }
    const int first = std::stoi(argv[1]);
    const int bound = std::stoi(argv[2]);
    if (first < 1 || first > 60 || bound < 1 || bound > 100000000)
        throw std::invalid_argument("first_k 1..60, bound 1..100000000");
    check_log();
    const int threads = omp_get_max_threads();
    const int chunk = std::min(524288, std::max(256, (bound+threads*6-1)/(threads*6)));
    const int groups = (bound+chunk-1)/chunk;
    std::vector<std::vector<Point>> results(groups);
    const double began = omp_get_wtime();
    mpz_class y = (mpz_class(1) << (bound+64))/7;
    const std::string digits = y.get_str(3);
    #pragma omp parallel for schedule(dynamic)
    for (int t = 0; t < groups; ++t) {
        const int start = 1+t*chunk, end = std::min(bound+1, start+chunk);
        auto& out = results[t];
        rows<true>(out,start,end,first,bound,digits);
        rows<false>(out,start,end,first,bound,digits);
        std::sort(out.begin(),out.end(),[](Point a,Point b) {
            return a.j != b.j ? a.j < b.j : a.i < b.i;
        });
    }
    std::ofstream out;
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out.open(argv[3]);
    out << "i,j,k\n";
    std::size_t count = 0;
    for (const auto& block : results) {
        count += block.size();
        for (auto [i,j,k] : block) out << i << ',' << j << ',' << k << '\n';
    }
    out.close();
    std::cout << "k >= " << first << ", b <= " << bound << ", " << count
              << " points, " << omp_get_wtime()-began << " s\n";
}
