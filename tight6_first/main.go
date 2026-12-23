// tight6_first: the first enumeration of minimal tight designs with k = 6 (Theorem C, Section 4.4), by
// depth-first search: branching on the uncovered requirement with the fewest options over all compatible
// signed lines; the root branch is the line through the mixed pair (a0, b1), one representative per orbit of
// the stabilizer of that pair under relabelling and the exchange of a and b; canonical forms are relabelled
// images, so classes are never merged wrongly.  Writes one class per line (its lines as bit masks) and prints
// the numbers of designs and classes.  Also reproduces 2, 28, 2616 designs and 1, 2, 22 classes for k = 3, 4, 5.
// Usage: tight6_first k outfile workers timelimit_s [mode]   (mode "cyc", designs invariant under the cyclic
// shift, is not used by the paper)
package main

import (
	"bufio"
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

var m, np int
var lines []uint32
var lineIdx map[uint32]int
var linePairs [][2]uint64
var reqLines [][]int
var nReq int
var lineReqs [][]int
var mode string

type cmap struct{ ta, tb []uint32 }

var maps []cmap
var lowm uint32

func popc(x uint32) int {
	c := 0
	for x != 0 {
		x &= x - 1
		c++
	}
	return c
}

func perms(n int) [][]int {
	if n == 0 {
		return [][]int{{}}
	}
	var out [][]int
	for _, p := range perms(n - 1) {
		for pos := 0; pos <= len(p); pos++ {
			q := make([]int, 0, n)
			q = append(q, p[:pos]...)
			q = append(q, n-1)
			q = append(q, p[pos:]...)
			out = append(out, q)
		}
	}
	return out
}

func apply(mp cmap, l uint32) uint32 { return mp.ta[l&lowm] | mp.tb[l>>uint(m)] }

func less(a, b []uint32) bool {
	for k := range a {
		if a[k] != b[k] {
			return a[k] < b[k]
		}
	}
	return false
}

// canonFast: the same kind of canonical form, minimum of the sorted image-mask list over a restricted set of
// relabelings: those that order the indices by an isomorphism-invariant key (lexicographically smallest key sequence
// over sw in {0,1}; ties in the key order are permuted in all ways). The candidate set is equivariant (for D' = g(D)
// it is the candidate set of D composed with g^-1), so the minimum is a class invariant; automorphisms of D lie in it,
// so the number of minimizers is |Aut(D)|.
func pointInv(ds []uint32, p int) uint64 {
	var cnt [8][8]int
	for _, l := range ds {
		if l>>uint(p)&1 == 1 {
			sz := popc(l)
			na := popc(l & lowm)
			if p >= m {
				na = sz - na // count points of the same sign as p
			}
			cnt[sz][na]++
		}
	}
	var h uint64
	for a := 3; a < 8; a++ {
		for b := 0; b < 8; b++ {
			h = h*7 + uint64(cnt[a][b])
		}
	}
	return h
}

type key2 struct{ x, y uint64 }

func canonFast(ds []uint32) (string, int) {
	inv := make([]uint64, np)
	for p := 0; p < np; p++ {
		inv[p] = pointInv(ds, p)
	}
	var bestKeys []key2
	var cands [][]int // each: sw, then order of original indices
	for sw := 0; sw < 2; sw++ {
		ks := make([]key2, m)
		idx := make([]int, m)
		for i := 0; i < m; i++ {
			if sw == 0 {
				ks[i] = key2{inv[i], inv[m+i]}
			} else {
				ks[i] = key2{inv[m+i], inv[i]}
			}
			idx[i] = i
		}
		sort.Slice(idx, func(a, b int) bool {
			ka, kb := ks[idx[a]], ks[idx[b]]
			if ka.x != kb.x {
				return ka.x < kb.x
			}
			return ka.y < kb.y
		})
		sk := make([]key2, m)
		for t, i := range idx {
			sk[t] = ks[i]
		}
		cmp := 0
		if bestKeys != nil {
			for t := 0; t < m; t++ {
				if sk[t] != bestKeys[t] {
					if sk[t].x < bestKeys[t].x || (sk[t].x == bestKeys[t].x && sk[t].y < bestKeys[t].y) {
						cmp = -1
					} else {
						cmp = 1
					}
					break
				}
			}
		}
		if bestKeys == nil || cmp < 0 {
			bestKeys = sk
			cands = nil
		}
		if bestKeys == nil || cmp <= 0 {
			// expand ties: all orders of idx within equal-key blocks
			var rec func(pos int, cur []int)
			blocks := [][]int{}
			for t := 0; t < m; {
				u := t
				for u < m && sk[u] == sk[t] {
					u++
				}
				blocks = append(blocks, idx[t:u])
				t = u
			}
			var expand func(b int, cur []int)
			expand = func(b int, cur []int) {
				if b == len(blocks) {
					c := append([]int{sw}, cur...)
					cands = append(cands, c)
					return
				}
				for _, p := range permsOf(blocks[b]) {
					expand(b+1, append(append([]int{}, cur...), p...))
				}
			}
			_ = rec
			expand(0, nil)
		}
	}
	best := make([]uint32, len(ds))
	cur := make([]uint32, len(ds))
	first := true
	stab := 0
	pos := make([]int, m)
	for _, c := range cands {
		sw := c[0]
		for t, i := range c[1:] {
			pos[i] = t
		}
		for k, l := range ds {
			var img uint32
			for p := 0; p < np; p++ {
				if l>>uint(p)&1 == 1 {
					i, s := p%m, p/m
					img |= 1 << uint(pos[i]+m*(s^sw))
				}
			}
			cur[k] = img
		}
		insSort(cur)
		if first || less(cur, best) {
			copy(best, cur)
			first = false
			stab = 1
		} else if !less(best, cur) {
			stab++
		}
	}
	var sb strings.Builder
	for k, l := range best {
		if k > 0 {
			sb.WriteByte(' ')
		}
		sb.WriteString(strconv.Itoa(int(l)))
	}
	return sb.String(), stab
}

func insSort(a []uint32) {
	for i := 1; i < len(a); i++ {
		for j := i; j > 0 && a[j] < a[j-1]; j-- {
			a[j], a[j-1] = a[j-1], a[j]
		}
	}
}

func permsOf(xs []int) [][]int {
	if len(xs) <= 1 {
		return [][]int{append([]int{}, xs...)}
	}
	var out [][]int
	for k := range xs {
		rest := append(append([]int{}, xs[:k]...), xs[k+1:]...)
		for _, p := range permsOf(rest) {
			out = append(out, append([]int{xs[k]}, p...))
		}
	}
	return out
}

func canon(ds []uint32) (string, int) {
	best := make([]uint32, len(ds))
	cur := make([]uint32, len(ds))
	first := true
	stab := 0
	for _, mp := range maps {
		for k, l := range ds {
			cur[k] = apply(mp, l)
		}
		sort.Slice(cur, func(a, b int) bool { return cur[a] < cur[b] })
		if first || less(cur, best) {
			copy(best, cur)
			first = false
			stab = 1
		} else if !less(best, cur) {
			stab++
		}
	}
	var sb strings.Builder
	for k, l := range best {
		if k > 0 {
			sb.WriteByte(' ')
		}
		sb.WriteString(strconv.Itoa(int(l)))
	}
	return sb.String(), stab
}

type state struct {
	chosen  []int
	used    [2]uint64
	covered []int
	classes map[string]int
	leaves  int64
	minimal int64
}

var gLeaves, gMinimal int64
var stopped int32
var tStart time.Time
var tLimit float64

func (s *state) compatible(l int) bool {
	return linePairs[l][0]&s.used[0] == 0 && linePairs[l][1]&s.used[1] == 0
}

func (s *state) isMinimal() bool {
	for _, l := range s.chosen {
		L := lines[l]
		if L&lowm != 0 && L>>uint(m) != 0 {
			continue
		}
		removable := true
		for _, r := range lineReqs[l] {
			if s.covered[r] < 2 {
				removable = false
				break
			}
		}
		if removable {
			return false
		}
	}
	return true
}

func cycInvariant(ds []uint32) bool {
	set := map[uint32]bool{}
	for _, l := range ds {
		set[l] = true
	}
	for _, l := range ds {
		var img uint32
		for p := 0; p < np; p++ {
			if l>>uint(p)&1 == 1 {
				i, sg := p%m, p/m
				img |= 1 << uint((i+1)%m+m*sg)
			}
		}
		if !set[img] {
			return false
		}
	}
	return true
}

func (s *state) add(l int) {
	s.chosen = append(s.chosen, l)
	s.used[0] |= linePairs[l][0]
	s.used[1] |= linePairs[l][1]
	for _, r := range lineReqs[l] {
		s.covered[r]++
	}
}
func (s *state) remove(l int) {
	for _, r := range lineReqs[l] {
		s.covered[r]--
	}
	s.used[0] &^= linePairs[l][0]
	s.used[1] &^= linePairs[l][1]
	s.chosen = s.chosen[:len(s.chosen)-1]
}

func (s *state) dfs() {
	if atomic.LoadInt32(&stopped) != 0 {
		return
	}
	best, bestCnt := -1, 1<<30
	for r := 0; r < nReq; r++ {
		if s.covered[r] > 0 {
			continue
		}
		c := 0
		for _, l := range reqLines[r] {
			if s.compatible(l) {
				c++
			}
		}
		if c < bestCnt {
			best, bestCnt = r, c
			if c == 0 {
				return
			}
		}
	}
	if best < 0 {
		s.leaves++
		if s.leaves&0xfff == 0 {
			atomic.AddInt64(&gLeaves, 0x1000)
			if time.Since(tStart).Seconds() > tLimit {
				atomic.StoreInt32(&stopped, 1)
			}
		}
		if !s.isMinimal() {
			return
		}
		s.minimal++
		ds := make([]uint32, len(s.chosen))
		for k, l := range s.chosen {
			ds[k] = lines[l]
		}
		if mode == "cyc" && !cycInvariant(ds) {
			return
		}
		k, st := canonFast(ds)
		if _, ok := s.classes[k]; !ok {
			s.classes[k] = len(maps) / st
		}
		return
	}
	for _, l := range reqLines[best] {
		if !s.compatible(l) {
			continue
		}
		s.add(l)
		s.dfs()
		s.remove(l)
	}
}

func main() {
	m, _ = strconv.Atoi(os.Args[1])
	out := os.Args[2]
	W, _ := strconv.Atoi(os.Args[3])
	tLimit, _ = strconv.ParseFloat(os.Args[4], 64)
	mode = "all"
	if len(os.Args) > 5 {
		mode = os.Args[5]
	}
	np = 2 * m
	lowm = uint32(1)<<uint(m) - 1
	pairBit := make([][]int, np)
	for p := range pairBit {
		pairBit[p] = make([]int, np)
	}
	b := 0
	for p := 0; p < np; p++ {
		for q := p + 1; q < np; q++ {
			pairBit[p][q], pairBit[q][p] = b, b
			b++
		}
	}
	lineIdx = map[uint32]int{}
	for mask := uint32(1); mask < uint32(1)<<uint(np); mask++ {
		if popc(mask) < 3 || (mask&lowm)&(mask>>uint(m)) != 0 {
			continue
		}
		lineIdx[mask] = len(lines)
		lines = append(lines, mask)
	}
	linePairs = make([][2]uint64, len(lines))
	for k, L := range lines {
		for p := 0; p < np; p++ {
			for q := p + 1; q < np; q++ {
				if L>>uint(p)&1 == 1 && L>>uint(q)&1 == 1 {
					bb := pairBit[p][q]
					linePairs[k][bb/64] |= 1 << uint(bb%64)
				}
			}
		}
	}
	var reqPairs [][][2]int
	for i := 0; i < m; i++ {
		for j := 0; j < m; j++ {
			if i != j {
				reqPairs = append(reqPairs, [][2]int{{i, m + j}})
			}
		}
	}
	for i := 0; i < m; i++ {
		for j := i + 1; j < m; j++ {
			reqPairs = append(reqPairs, [][2]int{{i, j}, {m + i, m + j}})
		}
	}
	nReq = len(reqPairs)
	reqLines = make([][]int, nReq)
	lineReqs = make([][]int, len(lines))
	for r, ps := range reqPairs {
		for k, L := range lines {
			hit := false
			for _, pq := range ps {
				if L>>uint(pq[0])&1 == 1 && L>>uint(pq[1])&1 == 1 {
					hit = true
				}
			}
			if hit {
				reqLines[r] = append(reqLines[r], k)
				lineReqs[k] = append(lineReqs[k], r)
			}
		}
	}
	var stabMaps []cmap
	for _, p := range perms(m) {
		for sw := 0; sw < 2; sw++ {
			ta := make([]uint32, 1<<uint(m))
			tb := make([]uint32, 1<<uint(m))
			for x := 0; x < 1<<uint(m); x++ {
				var ia, ib uint32
				for i := 0; i < m; i++ {
					if x>>uint(i)&1 == 1 {
						ia |= 1 << uint(p[i]+m*sw)
						ib |= 1 << uint(p[i]+m*(1-sw))
					}
				}
				ta[x], tb[x] = ia, ib
			}
			mp := cmap{ta, tb}
			maps = append(maps, mp)
			pair := uint32(1)<<0 | uint32(1)<<uint(m+1)
			if apply(mp, pair) == pair {
				stabMaps = append(stabMaps, mp)
			}
		}
	}
	// root: requirement (a0,b1) is reqPairs index 0 (i=0, j=1)
	var roots []int
	for _, l := range reqLines[0] {
		L := lines[l]
		rep := true
		for _, mp := range stabMaps {
			if apply(mp, L) < L {
				rep = false
				break
			}
		}
		if rep || mode == "noroot" {
			roots = append(roots, l)
		}
	}
	fmt.Printf("m=%d: %d lines, %d root lines through (a0,b1), %d stabilizer elements, %d root orbit representatives\n", m, len(lines), len(reqLines[0]), len(stabMaps), len(roots))
	tStart = time.Now()
	jobs := make(chan int, len(roots))
	for _, r := range roots {
		jobs <- r
	}
	close(jobs)
	results := make(chan *state, len(roots))
	var wg sync.WaitGroup
	for w := 0; w < W; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for r := range jobs {
				s := &state{covered: make([]int, nReq), classes: map[string]int{}}
				s.add(r)
				s.dfs()
				results <- s
			}
		}()
	}
	done := make(chan bool)
	go func() {
		for {
			select {
			case <-done:
				return
			case <-time.After(60 * time.Second):
				fmt.Printf("  progress %.0fs: leaves ~%d\n", time.Since(tStart).Seconds(), atomic.LoadInt64(&gLeaves))
			}
		}
	}()
	wg.Wait()
	close(done)
	close(results)
	classes := map[string]int{}
	var leaves, minimal int64
	for s := range results {
		leaves += s.leaves
		minimal += s.minimal
		for k, v := range s.classes {
			classes[k] = v
		}
	}
	tot := 0
	for _, v := range classes {
		tot += v
	}
	status := "COMPLETE"
	if stopped != 0 {
		status = "STOPPED (time limit): INCOMPLETE"
	}
	fmt.Printf("m=%d mode=%s: leaves %d, minimal leaves %d, classes %d, distinct designs in these classes %d, %.1fs %s\n", m, mode, leaves, minimal, len(classes), tot, time.Since(tStart).Seconds(), status)
	keys := make([]string, 0, len(classes))
	for k := range classes {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(a, b int) bool {
		na, nb := len(strings.Fields(keys[a])), len(strings.Fields(keys[b]))
		if na != nb {
			return na < nb
		}
		return keys[a] < keys[b]
	})
	f, _ := os.Create(out)
	w := bufio.NewWriter(f)
	for _, k := range keys {
		fmt.Fprintf(w, "%s\n", k)
	}
	w.Flush()
	f.Close()
}
