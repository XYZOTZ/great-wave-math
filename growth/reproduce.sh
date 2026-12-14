#!/usr/bin/env bash
set -euo pipefail

if (( $# != 1 && $# != 2 )); then
    printf '用法：bash reproduce.sh 新建的输出目录 [最高档位 1-30]\n' >&2
    exit 2
fi
last=${2:-30}
if [[ ! "$last" =~ ^([1-9]|[12][0-9]|30)$ ]]; then
    printf '最高档位必须是 1 到 30 的整数。\n' >&2
    exit 2
fi
src="$(cd -- "$(dirname -- "$0")" && pwd)"
mkdir -- "$1"
cd -- "$1"
python3 "$src/verify.py" --through "$last"
read -r -a flags <<< "${CXXFLAGS:-}"
"${CXX:-g++}" "${flags[@]}" -O3 -mavx2 -std=c++20 -fopenmp "$src/scan.cpp" -lgmpxx -lgmp -o scan
"${CXX:-g++}" "${flags[@]}" -O3 -std=c++20 "$src/triples.cpp" -o triples

# 按精度逐步扩大范围，保留区间重叠部分用于检查。
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-5}"
for spec in 1:160 7:800 10:3282 12:16384 15:65536 18:262144 19:524288 \
            23:2097152 25:4194304 26:8388608 28:16777216 30:33554432; do
    k=${spec%:*}
    b=${spec#*:}
    if (( k > last )); then break; fi
    points="set-$k-$b.csv"
    ./scan "$k" "$b" "$points"
    end=$((k+7))
    if (( end > last )); then end=$last; fi
    tail -n +2 "$points" | tr , ' ' | ./triples "$k" "$end" "$b" > "sum-$k-$b.txt"
done

python3 "$src/verify.py" --through "$last" sum-*.txt
