// count_sequences: counts, by dynamic programming over the states from which the reversed permutation is
// reachable, the number of all-rich allowable sequences on n elements without the rotation reduction
// (Section 9.1, Theorem A: 2.18327e8 for n = 11), together with the reachable and good states.
// Usage: count_sequences N
package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
	"time"
)

const MAXN = 13

var n int
var fact [14]uint64

type perm [MAXN]int8

func rank(p *perm) uint64 {
	var r uint64
	for i := 0; i < n; i++ {
		c := 0
		for j := i + 1; j < n; j++ {
			if p[j] < p[i] {
				c++
			}
		}
		r += uint64(c) * fact[n-1-i]
	}
	return r
}

type block struct{ s, L int8 }

func moves(p *perm, f func(m []block)) {
	cur := make([]block, 0, MAXN)
	var rec func(i int)
	rec = func(i int) {
		if i >= n {
			has3 := false
			for _, b := range cur {
				if b.L >= 3 {
					has3 = true
				}
			}
			if has3 && !(len(cur) == 1 && int(cur[0].L) == n) {
				f(cur)
			}
			return
		}
		rec(i + 1)
		for L := 2; i+L <= n; L++ {
			if p[i+L-1] < p[i+L-2] {
				break
			}
			cur = append(cur, block{int8(i), int8(L)})
			rec(i + L)
			cur = cur[:len(cur)-1]
		}
	}
	rec(0)
}

func apply(p *perm, m []block) perm {
	q := *p
	for _, b := range m {
		for k := int8(0); k < b.L; k++ {
			q[b.s+k] = p[b.s+b.L-1-k]
		}
	}
	return q
}

var vis, gd []uint64
var tr uint64

func getb(b []uint64, r uint64) bool { return b[r>>6]&(1<<(r&63)) != 0 }
func setb(b []uint64, r uint64)      { b[r>>6] |= 1 << (r & 63) }

func isGood(p *perm) bool {
	r := rank(p)
	if getb(vis, r) {
		return getb(gd, r)
	}
	setb(vis, r)
	if r == tr {
		setb(gd, r)
		return true
	}
	ok := false
	moves(p, func(m []block) {
		q := apply(p, m)
		if isGood(&q) {
			ok = true
		}
	})
	if ok {
		setb(gd, r)
	}
	return ok
}

var goodRanks []uint64
var cnt []float64 // path counts (float64: may exceed 2^64 in principle; reported with ~15 digits)
var done []bool

func idx(r uint64) int {
	i := sort.Search(len(goodRanks), func(i int) bool { return goodRanks[i] >= r })
	return i
}

func count(p *perm) float64 {
	r := rank(p)
	i := idx(r)
	if done[i] {
		return cnt[i]
	}
	var c float64
	if r == tr {
		c = 1
	} else {
		moves(p, func(m []block) {
			q := apply(p, m)
			rq := rank(&q)
			if getb(gd, rq) {
				c += count(&q)
			}
		})
	}
	cnt[i] = c
	done[i] = true
	return c
}

func main() {
	n, _ = strconv.Atoi(os.Args[1])
	t0 := time.Now()
	fact[0] = 1
	for i := 1; i <= 13; i++ {
		fact[i] = fact[i-1] * uint64(i)
	}
	vis = make([]uint64, fact[n]/64+1)
	gd = make([]uint64, fact[n]/64+1)
	var id, tg perm
	for i := 0; i < n; i++ {
		id[i] = int8(i)
		tg[i] = int8(n - 1 - i)
	}
	tr = rank(&tg)
	isGood(&id)
	var nv uint64
	for i := range vis {
		for b := 0; b < 64; b++ {
			if vis[i]&(1<<b) != 0 {
				nv++
			}
			if gd[i]&(1<<b) != 0 {
				goodRanks = append(goodRanks, uint64(i)*64+uint64(b))
			}
		}
	}
	fmt.Printf("n=%d states=%d good=%d  %.1fs\n", n, nv, len(goodRanks), time.Since(t0).Seconds())
	cnt = make([]float64, len(goodRanks))
	done = make([]bool, len(goodRanks))
	total := count(&id)
	fmt.Printf("all-rich sequences (all, not reduced by rotation) = %.6g  %.1fs\n", total, time.Since(t0).Seconds())
	k := 0
	moves(&id, func(m []block) {
		q := apply(&id, m)
		if getb(gd, rank(&q)) {
			fmt.Printf("  first move %d %v: %.6g\n", k, m, count(&q))
		}
		k++
	})
}
