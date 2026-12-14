#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Point {
    int i, j, k;
    int radius() const { return std::max(i,j); }
    bool operator<(const Point& t) const {
        if (i != t.i) return i < t.i;
        return j < t.j;
    }
};

struct Pair {
    Point u, v;
};

// 先按 i 做筛选。u+v=w 时，i 较小的那一项必不超过 w.i/2。
// 只需循环到首次出现解的半径，并保留该半径的所有并列解。
static void solve(const std::vector<Point>& input, int k, int cap) {
    std::vector<Point> pts;
    for (auto q : input) if (q.k >= k) pts.push_back(q);
    if (pts.empty()) return;
    std::sort(pts.begin(), pts.end());
    std::vector<Point> order = pts;
    std::sort(order.begin(), order.end(), [](Point a, Point b) {
        return a.radius() != b.radius() ? a.radius() < b.radius() : a < b;
    });
    std::vector<int> head(cap+1, -1);
    std::vector<int> next;
    for (int a=0; a<static_cast<int>(pts.size()); ++a) {
        next.push_back(head[pts[a].i]);
        head[pts[a].i] = a;
    }
    int best = 0;
    std::vector<Pair> pairs;
    for (auto w: order) {
        if (best && w.radius() > best) break;
        const int end = w.i/2;
        for (auto u: pts) {
            if (u.i > end) break;
            const int a = w.i-u.i, b = w.j-u.j;
            if (b <= 0 || (a == u.i && b < u.j)) continue;
            for (int cur=head[a]; cur >= 0; cur=next[cur]) {
                if (pts[cur].j == b) {
                    best = w.radius();
                    pairs.push_back({u,pts[cur]});
                    break;
                }
            }
        }
    }
    const auto p = order[0];
    if (pairs.empty()) {
        std::cout << k << ' ' << cap << ' ' << p.radius() << ' ' << p.i << ' ' << p.j
                  << " 0 0 0 0 0 0 0\n";
    }
    for (auto t:pairs) {
        std::cout << k << ' ' << cap << ' ' << p.radius() << ' ' << p.i << ' ' << p.j
                  << ' ' << best << ' ' << pairs.size() << ' ' << t.u.i << ' ' << t.u.j
                  << ' ' << t.v.i << ' ' << t.v.j << ' ' << best/std::exp2(0.75*k) << '\n';
    }
    std::cout << std::flush;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "usage: triples min_k max_k bound < points.txt\n";
        return 2;
    }
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int first = std::stoi(argv[1]), last = std::stoi(argv[2]), cap = std::stoi(argv[3]);
    std::vector<Point> points;
    Point q;
    while (std::cin >> q.i >> q.j >> q.k) {
        if (q.i<=0 || q.j<=0 || q.radius()>cap || q.k<=0)
            throw std::invalid_argument("invalid point");
        points.push_back(q);
    }
    if (!std::cin.eof() || points.empty()) throw std::invalid_argument("invalid input");
    std::cout << "k cap b2 i j b3 classes i1 j1 i2 j2 ratio\n";
    for (int k=first; k<=last; ++k) solve(points,k,cap);
}
