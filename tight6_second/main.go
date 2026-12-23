// tight6_second: the second enumeration of minimal tight designs (Theorem C, Section 4.4), written separately:
// depth-first search on the first uncovered requirement in a fixed order (mixed pairs, then pure pairs),
// options in a fixed order, taking option k forbids options 0..k-1 below it, so every design is reached exactly
// once without symmetry reduction; the number of classes modulo relabelling and the exchange of a and b by
// Burnside's lemma.  With a class list of tight6_first it checks that list: every class valid, minimal and
// tight, pairwise non-isomorphic, orbit sizes summing to the number of designs, and that sampleN of its own
// designs, drawn with the given seed, all lie in listed classes.
// Usage: tight6_second k [classfile sampleN seed]
package main

import (
	"bufio"
	"fmt"
	"math/rand"
	"os"
	"sort"
	"strconv"
	"strings"
	"time"
)

var m, np int
var lines []uint32
var lineID map[uint32]int

func popc(x uint32) int {
	c := 0
	for x != 0 {
		x &= x - 1
		c++
	}
	return c
}

type req struct {
	mixed bool
	p, q  int // mixed: points p=a_i, q=b_j ; pure: indices i,j
}

var reqs []req
var opts [][]int

var cov []uint32 // cov[p] = points q with pair covered
var forb []int    // forbid counter per line
var design []int
var nDesigns int64
var nNodes int64

// burnside
type gel struct {
	pm   []int // point map
	size int64
}

var reps []gel
var fix []int64
var mark []bool

// sampling
var sampleN int
var sample [][]uint32
var rng *rand.Rand

func mapMask(pm []int, L uint32) uint32 {
	var r uint32
	for p := 0; p < np; p++ {
		if L>>uint(p)&1 == 1 {
			r |= 1 << uint(pm[p])
		}
	}
	return r
}

func compatible(L uint32) bool {
	for p := 0; p < np; p++ {
		if L>>uint(p)&1 == 1 && cov[p]&L != 0 {
			return false
		}
	}
	return true
}

func addLine(L uint32) {
	for p := 0; p < np; p++ {
		if L>>uint(p)&1 == 1 {
			cov[p] |= L &^ (1 << uint(p))
		}
	}
}
func removeLine(L uint32) {
	for p := 0; p < np; p++ {
		if L>>uint(p)&1 == 1 {
			cov[p] &^= L &^ (1 << uint(p))
		}
	}
}

func covered(r req) bool {
	if r.mixed {
		return cov[r.p]>>uint(r.q)&1 == 1
	}
	i, j := r.p, r.q
	return cov[i]>>uint(j)&1 == 1 || cov[m+i]>>uint(m+j)&1 == 1
}

// pure line L (all a or all b) removable iff every pair's opposite-sign pair covered
func removable(L uint32) bool {
	A := L & ((1 << uint(m)) - 1)
	B := L >> uint(m)
	var idx uint32
	var off int
	if A != 0 && B != 0 {
		return false
	}
	if A != 0 {
		idx = A
		off = m // opposite = b
	} else {
		idx = B
		off = 0
	}
	for i := 0; i < m; i++ {
		if idx>>uint(i)&1 == 0 {
			continue
		}
		for j := i + 1; j < m; j++ {
			if idx>>uint(j)&1 == 0 {
				continue
			}
			if cov[off+i]>>uint(off+j)&1 == 0 {
				return false
			}
		}
	}
	return true
}

func anyRemovable() bool {
	for _, d := range design {
		if removable(lines[d]) {
			return true
		}
	}
	return false
}

func leaf() {
	nDesigns++
	for _, d := range design {
		mark[lines[d]] = true
	}
	for gi, g := range reps {
		ok := true
		for _, d := range design {
			if !mark[mapMask(g.pm, lines[d])] {
				ok = false
				break
			}
		}
		if ok {
			fix[gi]++
		}
	}
	for _, d := range design {
		mark[lines[d]] = false
	}
	if sampleN > 0 {
		cp := make([]uint32, len(design))
		for k, d := range design {
			cp[k] = lines[d]
		}
		if len(sample) < sampleN {
			sample = append(sample, cp)
		} else {
			r := rng.Int63n(nDesigns)
			if r < int64(sampleN) {
				sample[r] = cp
			}
		}
	}
}

func dfs() {
	nNodes++
	ri := -1
	for k, r := range reqs {
		if !covered(r) {
			ri = k
			break
		}
	}
	if ri < 0 {
		leaf()
		return
	}
	var took []int
	for _, li := range opts[ri] {
		if forb[li] > 0 {
			continue
		}
		L := lines[li]
		if compatible(L) {
			addLine(L)
			design = append(design, li)
			if !anyRemovable() {
				dfs()
			}
			design = design[:len(design)-1]
			removeLine(L)
		}
		forb[li]++
		took = append(took, li)
	}
	for _, li := range took {
		forb[li]--
	}
}

func perms(n int) [][]int {
	var out [][]int
	p := make([]int, n)
	for i := range p {
		p[i] = i
	}
	var rec func(k int)
	rec = func(k int) {
		if k == n {
			c := make([]int, n)
			copy(c, p)
			out = append(out, c)
			return
		}
		for i := k; i < n; i++ {
			p[k], p[i] = p[i], p[k]
			rec(k + 1)
			p[k], p[i] = p[i], p[k]
		}
	}
	rec(0)
	return out
}

func cycleType(p []int) string {
	n := len(p)
	seen := make([]bool, n)
	var cs []int
	for i := 0; i < n; i++ {
		if seen[i] {
			continue
		}
		c := 0
		for j := i; !seen[j]; j = p[j] {
			seen[j] = true
			c++
		}
		cs = append(cs, c)
	}
	sort.Ints(cs)
	return fmt.Sprint(cs)
}

func pointMap(p []int, sw int) []int {
	pm := make([]int, np)
	for s := 0; s < 2; s++ {
		for i := 0; i < m; i++ {
			pm[s*m+i] = (s^sw)*m + p[i]
		}
	}
	return pm
}

var allG [][]int

func canon(d []uint32) string {
	var best []uint32
	img := make([]uint32, len(d))
	for _, pm := range allG {
		for k, L := range d {
			img[k] = mapMask(pm, L)
		}
		sort.Slice(img, func(a, b int) bool { return img[a] < img[b] })
		if best == nil || less(img, best) {
			best = append([]uint32(nil), img...)
		}
	}
	var sb strings.Builder
	for _, x := range best {
		sb.WriteString(strconv.Itoa(int(x)))
		sb.WriteByte(' ')
	}
	return sb.String()
}
func less(a, b []uint32) bool {
	if len(a) != len(b) {
		return len(a) < len(b)
	}
	for i := range a {
		if a[i] != b[i] {
			return a[i] < b[i]
		}
	}
	return false
}

func stabSize(d []uint32) int {
	set := map[uint32]bool{}
	for _, L := range d {
		set[L] = true
	}
	c := 0
	for _, pm := range allG {
		ok := true
		for _, L := range d {
			if !set[mapMask(pm, L)] {
				ok = false
				break
			}
		}
		if ok {
			c++
		}
	}
	return c
}

// standalone validity: lines distinct indices, size>=3, pairwise share <=1, tight, minimal
func validMinimalTight(d []uint32) string {
	for _, L := range d {
		if L>>uint(np) != 0 {
			return "bit out of range"
		}
		if popc(L) < 3 {
			return "short line"
		}
		if (L & (L >> uint(m)) & ((1 << uint(m)) - 1)) != 0 {
			return "repeated index"
		}
	}
	for a := 0; a < len(d); a++ {
		for b := a + 1; b < len(d); b++ {
			if popc(d[a]&d[b]) >= 2 {
				return "lines share 2 points"
			}
			if d[a] == d[b] {
				return "dup line"
			}
		}
	}
	cv := func(dd []uint32, p, q int) bool {
		for _, L := range dd {
			if L>>uint(p)&1 == 1 && L>>uint(q)&1 == 1 {
				return true
			}
		}
		return false
	}
	tight := func(dd []uint32) bool {
		for i := 0; i < m; i++ {
			for j := 0; j < m; j++ {
				if i != j && !cv(dd, i, m+j) {
					return false
				}
			}
		}
		for i := 0; i < m; i++ {
			for j := i + 1; j < m; j++ {
				if !cv(dd, i, j) && !cv(dd, m+i, m+j) {
					return false
				}
			}
		}
		return true
	}
	if !tight(d) {
		return "not tight"
	}
	for k := range d {
		rest := append(append([]uint32(nil), d[:k]...), d[k+1:]...)
		if tight(rest) {
			return "not minimal"
		}
	}
	return ""
}

func readDesigns(fn string) [][]uint32 {
	f, err := os.Open(fn)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	var out [][]uint32
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) == 0 {
			continue
		}
		var d []uint32
		for _, x := range fs {
			v, err := strconv.Atoi(x)
			if err != nil {
				panic(err)
			}
			d = append(d, uint32(v))
		}
		out = append(out, d)
	}
	return out
}

func main() {
	t0 := time.Now()
	m, _ = strconv.Atoi(os.Args[1])
	np = 2 * m
	lineID = map[uint32]int{}
	for L := uint32(0); L < 1<<uint(np); L++ {
		if popc(L) >= 3 && (L&(L>>uint(m))&((1<<uint(m))-1)) == 0 {
			lineID[L] = len(lines)
			lines = append(lines, L)
		}
	}
	for i := 0; i < m; i++ {
		for j := 0; j < m; j++ {
			if i != j {
				reqs = append(reqs, req{true, i, m + j})
			}
		}
	}
	for i := 0; i < m; i++ {
		for j := i + 1; j < m; j++ {
			reqs = append(reqs, req{false, i, j})
		}
	}
	for _, r := range reqs {
		var o []int
		for li, L := range lines {
			if r.mixed {
				if L>>uint(r.p)&1 == 1 && L>>uint(r.q)&1 == 1 {
					o = append(o, li)
				}
			} else {
				i, j := r.p, r.q
				if (L>>uint(i)&1 == 1 && L>>uint(j)&1 == 1) || (L>>uint(m+i)&1 == 1 && L>>uint(m+j)&1 == 1) {
					o = append(o, li)
				}
			}
		}
		opts = append(opts, o)
	}
	cov = make([]uint32, np)
	forb = make([]int, len(lines))
	mark = make([]bool, 1<<uint(np))
	// conjugacy reps of S_m x C2
	ps := perms(m)
	ctCount := map[string]int64{}
	ctRep := map[string][]int{}
	var ctKeys []string
	for _, p := range ps {
		k := cycleType(p)
		if _, ok := ctRep[k]; !ok {
			ctRep[k] = p
			ctKeys = append(ctKeys, k)
		}
		ctCount[k]++
		for sw := 0; sw < 2; sw++ {
			allG = append(allG, pointMap(p, sw))
		}
	}
	for _, k := range ctKeys {
		for sw := 0; sw < 2; sw++ {
			reps = append(reps, gel{pointMap(ctRep[k], sw), ctCount[k]})
		}
	}
	fix = make([]int64, len(reps))
	var a10file string
	if len(os.Args) > 4 {
		a10file = os.Args[2]
		sampleN, _ = strconv.Atoi(os.Args[3])
		seed, _ := strconv.Atoi(os.Args[4])
		rng = rand.New(rand.NewSource(int64(seed)))
	}
	dfs()
	var tot int64
	for gi, g := range reps {
		tot += g.size * fix[gi]
	}
	G := int64(len(allG))
	fmt.Printf("m=%d candidate lines %d; minimal tight designs %d; nodes %d; burnside sum %d / |G| %d = classes %d (rem %d); %.1fs\n",
		m, len(lines), nDesigns, nNodes, tot, G, tot/G, tot%G, time.Since(t0).Seconds())
	for gi := range reps {
		fmt.Printf("  rep %d size %d fix %d\n", gi, reps[gi].size, fix[gi])
	}
	if a10file == "" {
		return
	}
	// validate the class list of tight6_first
	A := readDesigns(a10file)
	idx := map[string]int{}
	var orbitSum int64
	bad := 0
	for k, d := range A {
		if e := validMinimalTight(d); e != "" {
			bad++
			if bad < 10 {
				fmt.Printf("listed class %d invalid: %s\n", k, e)
			}
		}
		c := canon(d)
		if j, ok := idx[c]; ok {
			fmt.Printf("listed classes %d and %d isomorphic\n", j, k)
		}
		idx[c] = k
		orbitSum += G / int64(stabSize(d))
	}
	fmt.Printf("first list: %d classes, %d invalid, %d distinct canonical, orbit-size sum %d\n", len(A), bad, len(idx), orbitSum)
	miss := 0
	hit := map[int]bool{}
	for _, d := range sample {
		if e := validMinimalTight(d); e != "" {
			fmt.Println("own sample design invalid:", e)
		}
		c := canon(d)
		if j, ok := idx[c]; !ok {
			miss++
		} else {
			hit[j] = true
		}
	}
	fmt.Printf("own sample: %d designs, %d not in the first list, %d distinct listed classes hit; total %.1fs\n", len(sample), miss, len(hit), time.Since(t0).Seconds())
}
