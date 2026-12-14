import assert from 'node:assert/strict'

// 标记前 h 个顶点为 3 mod 4。逐个翻转无向边，保持每列的和为零。
const t = 7
const n = t - 1
const edges = []
for (let j = 1; j < t; j++) {
  for (let i = 0; i < j; i++) edges.push([i, j, (1 << i) | (1 << j)])
}
const size = 2 ** edges.length

function enumerate(h) {
  const rows = new Uint8Array(t)
  for (const [i, j] of edges) {
    if (j < h) {
      rows[i] ^= 1 << j
      rows[j] ^= 1 << j
    }
  }
  const counts = Array(t).fill(0)
  const basis = new Uint8Array(t)
  for (let step = 0; step < size; step++) {
    if (step) {
      const [i, j, mask] = edges[31 - Math.clz32(step & -step)]
      rows[i] ^= mask
      rows[j] ^= mask
    }
    basis.fill(0)
    let rank = 0
    for (const row of rows) {
      let v = row
      while (v) {
        const pivot = 31 - Math.clz32(v)
        if (!basis[pivot]) {
          basis[pivot] = v
          rank++
          break
        }
        v ^= basis[pivot]
      }
    }
    counts[n - rank]++
  }
  return counts
}

// 用二元域子空间数及其矩反推分布，与逐矩阵消元独立。
function spaces(m, k) {
  if (k < 0 || k > m) return 0
  let count = 1
  for (let i = 1; i <= k; i++) count = count * (2 ** (m - i + 1) - 1) / (2 ** i - 1)
  return count
}

function isotropic(a, j) {
  let count = 1
  for (let i = 0; i < j; i++) count = count * (2 ** (2 * a - i) - 2 ** i) / (2 ** j - 2 ** i)
  return count
}

function predict(h) {
  const b = Number(h > 0 && h % 2 === 0)
  const a = Math.max(0, Math.floor((h - 1) / 2))
  const radical = n - b - 2 * a
  const counts = Array(t).fill(0)
  for (let k = n; k >= 0; k--) {
    let subspaces = 0
    for (let j = Math.max(0, k - radical); j <= Math.min(a, k); j++) {
      subspaces += isotropic(a, j) * spaces(radical, k - j) * 2 ** (j * (radical - k + j))
    }
    counts[k] = subspaces * 2 ** (edges.length - n * k + k * (k - 1) / 2)
    for (let r = k + 1; r <= n; r++) counts[k] -= counts[r] * spaces(r, k)
  }
  return counts
}

for (let h = 0; h <= t; h++) {
  const actual = enumerate(h)
  assert.deepEqual(actual, predict(h))
  assert.equal(actual.reduce((x, y) => x + y), size)
  console.log('h =', h, 'counts by rank 0..6 =', actual.join(', '))
}
console.log((t + 1) * size, 'matrices checked')
