// enum_first: the first enumeration of Section 9.1 (Theorem A, n = 7 to 11).
// Enumerates the allowable sequences on n elements in which every move reverses disjoint increasing
// blocks, at least one of length >= 3, and no move reverses all n elements (Lemma 2.3), keeping only
// sequences that are lexicographically least among the 4N rotations and reflections of their periodic
// word; collects the type of each (partition of the C(n,2) pairs into direction classes, blocks = the
// point sets of the lines) and reduces the types to a canonical form by colour refinement and
// individualization.  Prints the numbers of reachable states, sequences, labelled configurations and
// types, and writes one line per type: "n class-id-of-each-pair(comma separated)".
// Usage: enum_first N OUTFILE [prune [lo hi [canon]]]
//   prune = 1 cuts partial sequences containing a Fano subplane; lo hi restrict the first move;
//   canon = 0 switches the rotation reduction off.  The paper uses only the default (enum_first N OUTFILE).
package main

import (
	"bufio"
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
	"time"
)

const MAXN = 12

var n int
var fact [13]uint64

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

var nGoodCalls uint64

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

// ---------- partial structure for pruning ----------
var cls [MAXN][MAXN]int8 // class (= move index) of each pair, -1 unknown
var prune int

// Fano test on the partial structure: points 0..n-1 (P) and n..n+s-1 (infinity points of moves 0..s-1).
// Known lines: each block of length L of move k gives the line block+{inf_k} (L+1 points);
// the line at infinity holds all inf points; for a point p of P and a move k in which p is in no block,
// the line {p, inf_k} has only 2 points (irrelevant for Fano). Two P-points with unknown class: unknown line.
// lineOf(x,y) returns an id of the known line through x and y, or -1 if unknown.
// A Fano sub-plane: 7 points such that the known lines restricted to them are 7 triples covering all pairs.
var steps int

func lineID(x, y int) int {
	// ids: P-P pair: 1000 + cls*16 + min(block rep) ... we use: for P-P pair the line is (class k, block); encode block by its min element
	if x > y {
		x, y = y, x
	}
	if y < n { // both in P
		k := cls[x][y]
		if k < 0 {
			return -1
		}
		m := x
		for z := 0; z < n; z++ {
			if z != x && cls[x][z] == k && z < m {
				m = z
			}
		}
		return 1 + int(k)*MAXN + m
	}
	if x >= n { // both at infinity
		return 0
	}
	k := y - n // x in P, y = inf point of move k
	m := x
	found := false
	for z := 0; z < n; z++ {
		if z != x && cls[x][z] == int8(k) {
			found = true
			if z < m {
				m = z
			}
		}
	}
	if !found {
		return -2 - x*100 - k // 2-point line, unique id
	}
	return 1 + k*MAXN + m
}

func hasFano() bool {
	tot := n + steps
	// collinear triples among known lines with >= 3 points
	// build line id matrix
	var L [MAXN + 70][MAXN + 70]int
	for x := 0; x < tot; x++ {
		for y := x + 1; y < tot; y++ {
			id := lineID(x, y)
			L[x][y] = id
			L[y][x] = id
		}
	}
	// search 7-subsets forming Fano: choose a quadrangle a,b,c,d (all 6 lines known, pairwise distinct,
	// so no 3 collinear), diagonal points e = ab.cd, f = ac.bd, g = ad.bc must be existing points,
	// and e,f,g collinear on a known line.
	inter := func(l1, l2 int, ex1, ex2 int) int {
		// a point z (not ex1/ex2) on both lines
		for z := 0; z < tot; z++ {
			if z == ex1 || z == ex2 {
				continue
			}
			_ = z
		}
		return -1
	}
	_ = inter
	// For speed: map from line id to member list
	members := map[int][]int{}
	for x := 0; x < tot; x++ {
		for y := x + 1; y < tot; y++ {
			id := L[x][y]
			if id >= 0 || id == 0 {
				if id < 0 {
					continue
				}
				ms := members[id]
				has := func(v int) bool {
					for _, w := range ms {
						if w == v {
							return true
						}
					}
					return false
				}
				if !has(x) {
					ms = append(ms, x)
				}
				if !has(y) {
					ms = append(ms, y)
				}
				members[id] = ms
			}
		}
	}
	meet := func(l1, l2 int) int {
		if l1 < 0 || l2 < 0 || l1 == l2 {
			return -1
		}
		for _, z := range members[l1] {
			for _, w := range members[l2] {
				if z == w {
					return z
				}
			}
		}
		return -1
	}
	for a := 0; a < tot; a++ {
		for b := a + 1; b < tot; b++ {
			if L[a][b] < 0 {
				continue
			}
			for c := b + 1; c < tot; c++ {
				if L[a][c] < 0 || L[b][c] < 0 || L[a][c] == L[a][b] || L[b][c] == L[a][b] {
					continue
				}
				for d := c + 1; d < tot; d++ {
					if L[a][d] < 0 || L[b][d] < 0 || L[c][d] < 0 {
						continue
					}
					if L[a][d] == L[a][b] || L[a][d] == L[a][c] || L[b][d] == L[a][b] || L[b][d] == L[b][c] || L[c][d] == L[a][c] || L[c][d] == L[b][c] {
						continue
					}
					e := meet(L[a][b], L[c][d])
					if e < 0 {
						continue
					}
					f := meet(L[a][c], L[b][d])
					if f < 0 {
						continue
					}
					g := meet(L[a][d], L[b][c])
					if g < 0 {
						continue
					}
					if L[e][f] >= 0 && L[e][f] == L[e][g] {
						return true
					}
				}
			}
		}
	}
	return false
}

// ---------- labelled configurations ----------
var npairs int
var labelled = map[string]struct{}{}
var nseq uint64
var types = map[string]int{}
var typeOrder []string

func labelKey() string {
	var buf [MAXN * MAXN]byte
	var rel [128]int8
	for i := range rel {
		rel[i] = -1
	}
	nx := int8(0)
	t := 0
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			k := cls[i][j]
			if rel[k] < 0 {
				rel[k] = nx
				nx++
			}
			buf[t] = byte(rel[k])
			t++
		}
	}
	return string(buf[:t])
}

// ---------- rotation/reflection canonical sequences ----------
// A sequence is a word W = (m_1..m_N) of moves, each move coded by its block pattern on positions.
// The periodic continuation is W ++ mirror(W); every window of length N of it, and the reverse of
// every such window, is again an all-rich allowable sequence of an isomorphic configuration (the same
// point set seen from another starting angle / with the rotation reversed).  We keep only words that are
// lexicographically minimal among these 4N words.  Necessary condition used to prune early: the first
// code is <= code(m_k) and <= code(mirror(m_k)) for every k.
func code(m []block) uint64 {
	var d [MAXN]uint64
	for _, b := range m {
		d[b.s] = uint64(b.L)
	}
	var c uint64
	for i := 0; i < n; i++ {
		c = c*16 + d[i]
	}
	return c
}
func mircode(m []block) uint64 {
	var d [MAXN]uint64
	for _, b := range m {
		d[n-int(b.s)-int(b.L)] = uint64(b.L)
	}
	var c uint64
	for i := 0; i < n; i++ {
		c = c*16 + d[i]
	}
	return c
}

var word, mword []uint64
var useCanon = true

func isMinRotation() bool {
	N := len(word)
	w2 := make([]uint64, 2*N)
	copy(w2, word)
	copy(w2[N:], mword)
	for r := 0; r < 2*N; r++ {
		// forward window
		for t := 0; t < N; t++ {
			a, b := word[t], w2[(r+t)%(2*N)]
			if b < a {
				return false
			}
			if b > a {
				break
			}
		}
		// reversed window: element t is w2[(r+N-1-t)]
		for t := 0; t < N; t++ {
			a, b := word[t], w2[(r+N-1-t)%(2*N)]
			if b < a {
				return false
			}
			if b > a {
				break
			}
		}
	}
	return true
}

var firstLo, firstHi = 0, 1 << 30
var firstIdx = -1
var tStart time.Time

func labelRelabel(b []byte) string { // class ids relabelled by first appearance
	var rel [256]int
	for i := range rel {
		rel[i] = -1
	}
	nx := 0
	out := make([]byte, len(b))
	for t, k := range b {
		if rel[k] < 0 {
			rel[k] = nx
			nx++
		}
		out[t] = byte(rel[k])
	}
	return string(out)
}

func dfs(p *perm, step int) {
	if rank(p) == tr {
		if useCanon && !isMinRotation() {
			return
		}
		nseq++
		key := labelKey()
		if _, ok := labelled[key]; !ok {
			labelled[key] = struct{}{}
			ck := canon(key)
			if _, ok2 := types[ck]; !ok2 {
				typeOrder = append(typeOrder, ck)
			}
			types[ck]++
		}
		return
	}
	moves(p, func(m []block) {
		cm, cmm := code(m), mircode(m)
		if useCanon {
			if step == 0 {
				if cmm < cm {
					return
				}
			} else if cm < word[0] || cmm < word[0] {
				return
			}
		}
		q := apply(p, m)
		if !isGood(&q) {
			return
		}
		if step == 0 {
			firstIdx++
			if firstIdx < firstLo || firstIdx >= firstHi {
				return
			}
		}
		word = append(word, cm)
		mword = append(mword, cmm)
		defer func() {
			word = word[:len(word)-1]
			mword = mword[:len(mword)-1]
			if step == 0 {
				fmt.Printf("  first move #%d code %x done: seq=%d labelled=%d types=%d %.1fs\n", firstIdx, cm, nseq, len(labelled), len(types), time.Since(tStart).Seconds())
				os.Stdout.Sync()
			}
		}()
		for _, b := range m {
			for x := b.s; x < b.s+b.L; x++ {
				for y := x + 1; y < b.s+b.L; y++ {
					u, v := p[x], p[y]
					cls[u][v] = int8(step)
					cls[v][u] = int8(step)
				}
			}
		}
		cut := false
		if prune == 1 {
			steps = step + 1
			cut = hasFano()
		}
		if !cut {
			dfs(&q, step+1)
		}
		for _, b := range m { // undo: pairs not yet reversed on the current path stay -1
			for x := b.s; x < b.s+b.L; x++ {
				for y := x + 1; y < b.s+b.L; y++ {
					u, v := p[x], p[y]
					cls[u][v] = -1
					cls[v][u] = -1
				}
			}
		}
	})
}

// ---------- canonical form ----------
type config struct {
	c  [MAXN][MAXN]int8
	nc int
}

func decode(key string) *config {
	cf := &config{}
	t := 0
	for i := 0; i < n; i++ {
		cf.c[i][i] = -1
		for j := i + 1; j < n; j++ {
			k := int8(key[t])
			t++
			cf.c[i][j] = k
			cf.c[j][i] = k
			if int(k)+1 > cf.nc {
				cf.nc = int(k) + 1
			}
		}
	}
	return cf
}

func encodeWith(cf *config, inv []int) string {
	var buf [MAXN * MAXN]byte
	var rel [128]int8
	for i := range rel {
		rel[i] = -1
	}
	nx := int8(0)
	t := 0
	for a := 0; a < n; a++ {
		for b := a + 1; b < n; b++ {
			k := cf.c[inv[a]][inv[b]]
			if rel[k] < 0 {
				rel[k] = nx
				nx++
			}
			buf[t] = byte(rel[k])
			t++
		}
	}
	return string(buf[:t])
}

func rankSigs(sigs [][]int) []int {
	idx := make([]int, len(sigs))
	for i := range idx {
		idx[i] = i
	}
	less := func(a, b []int) bool {
		for t := 0; t < len(a) && t < len(b); t++ {
			if a[t] != b[t] {
				return a[t] < b[t]
			}
		}
		return len(a) < len(b)
	}
	eq := func(a, b []int) bool { return !less(a, b) && !less(b, a) }
	sort.Slice(idx, func(x, y int) bool { return less(sigs[idx[x]], sigs[idx[y]]) })
	out := make([]int, len(sigs))
	r := 0
	for t, i := range idx {
		if t > 0 && !eq(sigs[idx[t-1]], sigs[i]) {
			r++
		}
		out[i] = r
	}
	return out
}

func canon(key string) string {
	cf := decode(key)
	// block size of point i in class k
	bs := func(i int, k int8) int {
		s := 1
		for j := 0; j < n; j++ {
			if cf.c[i][j] == k {
				s++
			}
		}
		return s
	}
	csig := make([][]int, cf.nc)
	for k := 0; k < cf.nc; k++ {
		var s []int
		for i := 0; i < n; i++ {
			s = append(s, bs(i, int8(k)))
		}
		sort.Ints(s)
		csig[k] = s
	}
	crank := rankSigs(csig)
	var pinv [MAXN][MAXN]int
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if i != j {
				pinv[i][j] = crank[cf.c[i][j]]*16 + bs(i, cf.c[i][j])
			}
		}
	}
	refine := func(col []int) []int {
		cur := append([]int(nil), col...)
		ncol := -1
		for {
			sigs := make([][]int, n)
			for i := 0; i < n; i++ {
				var s []int
				for j := 0; j < n; j++ {
					if j != i {
						s = append(s, pinv[i][j]*64+cur[j])
					}
				}
				sort.Ints(s)
				sigs[i] = append([]int{cur[i]}, s...)
			}
			nw := rankSigs(sigs)
			m := 0
			for _, v := range nw {
				if v+1 > m {
					m = v + 1
				}
			}
			cur = nw
			if m == ncol {
				return cur
			}
			ncol = m
		}
	}
	best := ""
	var search func(col []int)
	search = func(col []int) {
		// find smallest colour whose cell is non-singleton
		cnt := make([]int, n)
		for _, v := range col {
			cnt[v]++
		}
		cell := -1
		for v := 0; v < n; v++ {
			if cnt[v] > 1 {
				cell = v
				break
			}
		}
		if cell < 0 {
			inv := make([]int, n)
			for i, v := range col {
				inv[v] = i
			}
			e := encodeWith(cf, inv)
			if best == "" || e < best {
				best = e
			}
			return
		}
		for v := 0; v < n; v++ {
			if col[v] != cell {
				continue
			}
			nc := make([]int, n)
			for x := 0; x < n; x++ {
				nc[x] = 2*col[x] + 1
			}
			nc[v] = 2 * col[v]
			search(refine(nc))
		}
	}
	search(refine(make([]int, n)))
	return best
}

func main() {
	n, _ = strconv.Atoi(os.Args[1])
	out := os.Args[2]
	if len(os.Args) > 3 {
		prune, _ = strconv.Atoi(os.Args[3])
	}
	if len(os.Args) > 5 {
		firstLo, _ = strconv.Atoi(os.Args[4])
		firstHi, _ = strconv.Atoi(os.Args[5])
	}
	if len(os.Args) > 6 && os.Args[6] == "0" {
		useCanon = false
	}
	t0 := time.Now()
	tStart = t0
	fact[0] = 1
	for i := 1; i <= 12; i++ {
		fact[i] = fact[i-1] * uint64(i)
	}
	npairs = n * (n - 1) / 2
	vis = make([]uint64, fact[n]/64+1)
	gd = make([]uint64, fact[n]/64+1)
	var id, tg perm
	for i := 0; i < n; i++ {
		id[i] = int8(i)
		tg[i] = int8(n - 1 - i)
	}
	tr = rank(&tg)
	for i := 0; i < MAXN; i++ {
		for j := 0; j < MAXN; j++ {
			cls[i][j] = -1
		}
	}
	g := isGood(&id)
	var nv, ng uint64
	for i := range vis {
		for b := 0; b < 64; b++ {
			if vis[i]&(1<<b) != 0 {
				nv++
			}
			if gd[i]&(1<<b) != 0 {
				ng++
			}
		}
	}
	fmt.Printf("n=%d reachable=%v states=%d good=%d  %.1fs\n", n, g, nv, ng, time.Since(t0).Seconds())
	if g {
		dfs(&id, 0)
	}
	fmt.Printf("sequences=%d labelled=%d types=%d  %.1fs\n", nseq, len(labelled), len(types), time.Since(t0).Seconds())
	// signature stats
	sigc := map[string]int{}
	f, _ := os.Create(out)
	w := bufio.NewWriter(f)
	for _, ck := range typeOrder {
		cf := decode(ck)
		rich := 0
		sizes := map[int]int{}
		for k := 0; k < cf.nc; k++ {
			seen := make([]bool, n)
			for i := 0; i < n; i++ {
				if seen[i] {
					continue
				}
				s := 1
				for j := 0; j < n; j++ {
					if cf.c[i][j] == int8(k) {
						s++
						seen[j] = true
					}
				}
				seen[i] = true
				if s >= 3 {
					rich++
					sizes[s]++
				}
			}
		}
		ks := []int{}
		for s := range sizes {
			ks = append(ks, s)
		}
		sort.Ints(ks)
		var sb strings.Builder
		for _, s := range ks {
			fmt.Fprintf(&sb, "%dx%d ", s, sizes[s])
		}
		sigc[fmt.Sprintf("dirs=%d rich=%d sizes=%s", cf.nc, rich, sb.String())]++
		ids := make([]string, len(ck))
		for t := range ck {
			ids[t] = strconv.Itoa(int(ck[t]))
		}
		fmt.Fprintf(w, "%d %s %d\n", n, strings.Join(ids, ","), types[ck])
	}
	w.Flush()
	f.Close()
	keys := []string{}
	for k := range sigc {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		fmt.Printf("  %s : %d\n", k, sigc[k])
	}
}
