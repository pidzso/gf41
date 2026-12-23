// enum_second: the second enumeration of Section 9.1 (Theorem A, n = 11; also run at n = 7 to 10).
// Enumerates the all-rich allowable sequences on n elements (each move reverses disjoint increasing
// blocks of length >= 2, at least one of length >= 3, not the single full block), keeping only the
// sequences whose first move has the largest block-length signature (every later move is at most the
// first), and reduces their types (lines = blocks, classes = moves) up to relabelling of the points.
// Prints the numbers of sequences and types and writes one line per type: "n|lines|classes|...".
// Usage: enum_second n out.txt threads
package main

import (
	"bufio"
	"fmt"
	"os"
	"sort"
	"strconv"
	"sync"
)

var n int

type Mask = uint16

// signature of a move: block lengths sorted descending, packed base 16
func sigOf(lens []int) uint64 {
	s := append([]int(nil), lens...)
	sort.Sort(sort.Reverse(sort.IntSlice(s)))
	var r uint64
	for i := 0; i < 6; i++ {
		r <<= 4
		if i < len(s) {
			r |= uint64(s[i])
		}
	}
	return r
}

type Move struct {
	b   [][2]int
	sig uint64
}

func movesFrom(p []int) []Move {
	var res []Move
	var cur [][2]int
	var rec func(i int)
	rec = func(i int) {
		if i >= n {
			if len(cur) == 0 {
				return
			}
			big := false
			var lens []int
			for _, b := range cur {
				if b[1]-b[0] >= 2 {
					big = true
				}
				lens = append(lens, b[1]-b[0]+1)
			}
			if !big || (len(cur) == 1 && cur[0][0] == 0 && cur[0][1] == n-1) {
				return
			}
			res = append(res, Move{append([][2]int(nil), cur...), sigOf(lens)})
			return
		}
		rec(i + 1)
		for j := i + 1; j < n && p[j] > p[j-1]; j++ {
			cur = append(cur, [2]int{i, j})
			rec(j + 1)
			cur = cur[:len(cur)-1]
		}
	}
	rec(0)
	return res
}

func enc64(p []int) uint64 {
	var r uint64
	for i, x := range p {
		r |= uint64(x) << uint(4*i)
	}
	return r
}

// a labelled configuration: classes as uint64 keys (sorted masks packed 11 bits each, up to 5)
type Conf [16]uint64 // sorted, zero padded (N <= 16 assumed; checked)

func classKey(ms []Mask) uint64 {
	s := make([]int, len(ms))
	for i, m := range ms {
		s[i] = int(m)
	}
	sort.Ints(s)
	var r uint64
	for _, m := range s {
		r = r<<11 | uint64(m)
	}
	return r
}

type worker struct {
	dead     map[uint64]bool
	cap      uint64
	path     []uint64
	labelled map[Conf]struct{}
	nseq     int64
}

func (w *worker) search(p []int) bool {
	done := true
	for i := 0; i < n; i++ {
		if p[i] != n-1-i {
			done = false
			break
		}
	}
	if done {
		w.nseq++
		if len(w.path) > 16 {
			panic("N>16")
		}
		var c Conf
		s := append([]uint64(nil), w.path...)
		sort.Slice(s, func(i, j int) bool { return s[i] < s[j] })
		copy(c[:], s)
		w.labelled[c] = struct{}{}
		return true
	}
	k := enc64(p)
	if w.dead[k] {
		return false
	}
	any := false
	for _, mv := range movesFrom(p) {
		if mv.sig > w.cap {
			continue
		}
		var cl []Mask
		for _, b := range mv.b {
			var m Mask
			for i := b[0]; i <= b[1]; i++ {
				m |= 1 << uint(p[i])
			}
			cl = append(cl, m)
		}
		w.path = append(w.path, classKey(cl))
		q := append([]int(nil), p...)
		for _, b := range mv.b {
			for a, c := b[0], b[1]; a < c; a, c = a+1, c-1 {
				q[a], q[c] = q[c], q[a]
			}
		}
		if w.search(q) {
			any = true
		}
		w.path = w.path[:len(w.path)-1]
	}
	if !any {
		w.dead[k] = true
	}
	return any
}

// ---------- canonical form of a configuration ----------
func unpack(c Conf) [][]Mask {
	var cls [][]Mask
	for _, k := range c {
		if k == 0 {
			continue
		}
		var ms []Mask
		for k > 0 {
			ms = append(ms, Mask(k&2047))
			k >>= 11
		}
		cls = append(cls, ms)
	}
	return cls
}

func mix(h, x uint64) uint64 {
	h ^= x + 0x9e3779b97f4a7c15 + (h << 6) + (h >> 2)
	h *= 0xff51afd7ed558ccd
	return h ^ (h >> 29)
}

func rankU(v []uint64) []int {
	u := append([]uint64(nil), v...)
	sort.Slice(u, func(i, j int) bool { return u[i] < u[j] })
	r := make([]int, len(v))
	for i, x := range v {
		r[i] = sort.Search(len(u), func(j int) bool { return u[j] >= x })
	}
	// compress ranks to 0..k-1
	m := map[int]int{}
	keys := []int{}
	for _, x := range r {
		if _, ok := m[x]; !ok {
			m[x] = 0
			keys = append(keys, x)
		}
	}
	sort.Ints(keys)
	for i, x := range keys {
		m[x] = i
	}
	for i := range r {
		r[i] = m[r[i]]
	}
	return r
}

func ndist(c []int) int {
	seen := make([]bool, len(c)+1)
	k := 0
	for _, x := range c {
		if !seen[x] {
			seen[x] = true
			k++
		}
	}
	return k
}

type lineInfo struct {
	m  Mask
	cs int // size of its class (number of lines)
}

func refine(col []int, lines []lineInfo) []int {
	for {
		v := make([]uint64, n)
		for p := 0; p < n; p++ {
			var ls []uint64
			for _, L := range lines {
				if L.m&(1<<uint(p)) != 0 {
					var cs []int
					for q := 0; q < n; q++ {
						if L.m&(1<<uint(q)) != 0 && q != p {
							cs = append(cs, col[q])
						}
					}
					sort.Ints(cs)
					h := uint64(L.cs)*1000003 + 17
					for _, x := range cs {
						h = mix(h, uint64(x)+1)
					}
					ls = append(ls, h)
				}
			}
			sort.Slice(ls, func(i, j int) bool { return ls[i] < ls[j] })
			h := uint64(col[p]) + 1
			for _, x := range ls {
				h = mix(h, x)
			}
			v[p] = uint64(col[p])<<40 | (h >> 24)
		}
		nc := rankU(v)
		if ndist(nc) == ndist(col) {
			return nc
		}
		col = nc
	}
}

func permMask(L Mask, perm []int) Mask {
	var r Mask
	for p := 0; p < n; p++ {
		if L&(1<<uint(p)) != 0 {
			r |= 1 << uint(perm[p])
		}
	}
	return r
}

func encode(cls [][]Mask, perm []int) Conf {
	s := make([]uint64, len(cls))
	for i, cl := range cls {
		ms := make([]Mask, len(cl))
		for j, m := range cl {
			ms[j] = permMask(m, perm)
		}
		s[i] = classKey(ms)
	}
	sort.Slice(s, func(i, j int) bool { return s[i] < s[j] })
	var c Conf
	copy(c[:], s)
	return c
}

func less(a, b Conf) bool {
	for i := range a {
		if a[i] != b[i] {
			return a[i] < b[i]
		}
	}
	return false
}

func canon(c Conf) Conf {
	cls := unpack(c)
	var lines []lineInfo
	for _, cl := range cls {
		for _, m := range cl {
			lines = append(lines, lineInfo{m, len(cl)})
		}
	}
	col := refine(make([]int, n), lines)
	var best Conf
	have := false
	var rec func(col []int)
	rec = func(col []int) {
		if ndist(col) == n {
			e := encode(cls, col)
			if !have || less(e, best) {
				best, have = e, true
			}
			return
		}
		cnt := make([]int, n)
		for _, x := range col {
			cnt[x]++
		}
		target, ts := -1, 1000
		for c := 0; c < n; c++ {
			if cnt[c] > 1 && cnt[c] < ts {
				target, ts = c, cnt[c]
			}
		}
		for v := 0; v < n; v++ {
			if col[v] != target {
				continue
			}
			w := make([]uint64, n)
			for p := 0; p < n; p++ {
				w[p] = uint64(col[p]) * 2
				if p != v {
					w[p]++
				}
			}
			rec(refine(rankU(w), lines))
		}
	}
	rec(col)
	return best
}

func main() {
	n, _ = strconv.Atoi(os.Args[1])
	threads, _ := strconv.Atoi(os.Args[3])
	id := make([]int, n)
	for i := range id {
		id[i] = i
	}
	roots := movesFrom(id)
	// jobs: each root move, with cap = its signature
	jobs := make(chan Move)
	results := make(chan *worker)
	var wg sync.WaitGroup
	for t := 0; t < threads; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			deadBy := map[uint64]map[uint64]bool{}
			for mv := range jobs {
				if deadBy[mv.sig] == nil {
					deadBy[mv.sig] = map[uint64]bool{}
				}
				w := &worker{dead: deadBy[mv.sig], cap: mv.sig, labelled: map[Conf]struct{}{}}
				var cl []Mask
				for _, b := range mv.b {
					var m Mask
					for i := b[0]; i <= b[1]; i++ {
						m |= 1 << uint(id[i])
					}
					cl = append(cl, m)
				}
				w.path = []uint64{classKey(cl)}
				q := append([]int(nil), id...)
				for _, b := range mv.b {
					for a, c := b[0], b[1]; a < c; a, c = a+1, c-1 {
						q[a], q[c] = q[c], q[a]
					}
				}
				w.search(q)
				cs := map[Conf]struct{}{}
				for c := range w.labelled {
					cs[canon(c)] = struct{}{}
				}
				w.labelled = cs
				results <- w
			}
		}()
	}
	go func() {
		for _, mv := range roots {
			jobs <- mv
		}
		close(jobs)
		wg.Wait()
		close(results)
	}()
	types := map[Conf]struct{}{}
	var nseq int64
	jobsDone := 0
	for w := range results {
		nseq += w.nseq
		for c := range w.labelled {
			types[c] = struct{}{}
		}
		jobsDone++
		if jobsDone%50 == 0 {
			fmt.Fprintf(os.Stderr, "jobs %d/%d seq %d types %d\n", jobsDone, len(roots), nseq, len(types))
		}
	}
	fmt.Fprintf(os.Stderr, "n=%d root moves=%d cut sequences=%d\n", n, len(roots), nseq)
	fmt.Fprintf(os.Stderr, "types=%d\n", len(types))
	f, _ := os.Create(os.Args[2])
	defer f.Close()
	bw := bufio.NewWriter(f)
	defer bw.Flush()
	// deterministic order
	all := make([]Conf, 0, len(types))
	for c := range types {
		all = append(all, c)
	}
	sort.Slice(all, func(i, j int) bool { return less(all[i], all[j]) })
	for _, c := range all {
		cls := unpack(c)
		var H []int
		var gs [][]int
		for _, cl := range cls {
			var g []int
			for _, m := range cl {
				g = append(g, int(m))
				if popc(m) >= 3 {
					H = append(H, int(m))
				}
			}
			gs = append(gs, g)
		}
		fmt.Fprintf(bw, "%d|%v|%v|true\n", n, H, gs)
	}
}

func popc(m Mask) int {
	k := 0
	for m > 0 {
		k += int(m & 1)
		m >>= 1
	}
	return k
}
