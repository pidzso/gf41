// enum_second_small: the second enumeration for n <= 10 (Section 9.1, Theorem A): all allowable sequences on
// n elements in which every move reverses disjoint increasing blocks, at least one of length >= 3, and no
// move reverses all n elements, without rotation reduction; their labelled configurations and their types up
// to relabelling.  Prints the numbers of sequences, labelled configurations and types (on stderr) and writes
// one type per line for exact_realizer.py.
// Usage: enum_second_small n outfile
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

var n int

type Mask = uint16

// ---------- canonical form by individualisation-refinement ----------

// refine colours of points given lines (rich lines only, plus optional class data for type)
func refine(col []int, lines []Mask) []int {
	for {
		sigs := make([]string, n)
		for p := 0; p < n; p++ {
			var ls []string
			for _, L := range lines {
				if L&(1<<uint(p)) != 0 {
					var cs []int
					for q := 0; q < n; q++ {
						if L&(1<<uint(q)) != 0 && q != p {
							cs = append(cs, col[q])
						}
					}
					sort.Ints(cs)
					ls = append(ls, fmt.Sprint(cs))
				}
			}
			sort.Strings(ls)
			sigs[p] = fmt.Sprintf("%06d|%s", col[p], strings.Join(ls, ";"))
		}
		nc := rankStrings(sigs)
		if numDistinct(nc) == numDistinct(col) {
			return nc
		}
		col = nc
	}
}

func rankStrings(s []string) []int {
	u := append([]string(nil), s...)
	sort.Strings(u)
	m := map[string]int{}
	k := 0
	for i, x := range u {
		if i == 0 || x != u[i-1] {
			m[x] = k
			k++
		}
	}
	r := make([]int, len(s))
	for i, x := range s {
		r[i] = m[x]
	}
	return r
}

func numDistinct(c []int) int {
	m := map[int]bool{}
	for _, x := range c {
		m[x] = true
	}
	return len(m)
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

// encoder: given perm (point -> new label), produce encoding string
type encoder func(perm []int) string

func canon(lines []Mask, enc encoder) string {
	col := make([]int, n)
	col = refine(col, lines)
	best := ""
	var rec func(col []int)
	rec = func(col []int) {
		if numDistinct(col) == n {
			e := enc(col) // col is a permutation 0..n-1
			if best == "" || e < best {
				best = e
			}
			return
		}
		// first smallest non-singleton cell
		cnt := map[int]int{}
		for _, c := range col {
			cnt[c]++
		}
		target, tsize := -1, 1000
		for c := 0; c < n; c++ {
			if cnt[c] > 1 && cnt[c] < tsize {
				target, tsize = c, cnt[c]
			}
		}
		for v := 0; v < n; v++ {
			if col[v] != target {
				continue
			}
			s := make([]string, n)
			for p := 0; p < n; p++ {
				b := 1
				if p == v {
					b = 0
				}
				s[p] = fmt.Sprintf("%06d%d", col[p], b)
			}
			rec(refine(rankStrings(s), lines))
		}
	}
	rec(col)
	return best
}

func encH(lines []Mask) encoder {
	return func(perm []int) string {
		m := make([]int, len(lines))
		for i, L := range lines {
			m[i] = int(permMask(L, perm))
		}
		sort.Ints(m)
		return fmt.Sprint(m)
	}
}

// ---------- allowable sequences (written from the statement) ----------
// state: permutation of labels 0..n-1 (start = identity, end = reverse).
// move: reverse a nonempty set of disjoint contiguous blocks, each of length >= 2 whose
// labels are increasing (pairs not yet reversed); at least one block of length >= 3;
// not the single full block.

type move struct {
	blocks []Mask
}

var dead = map[uint64]bool{}
var labelled = map[string]bool{}
var nseq int

func enc64(p []int) uint64 {
	var r uint64
	for i, x := range p {
		r |= uint64(x) << uint(4*i)
	}
	return r
}

func movesFrom(p []int) [][][2]int {
	var res [][][2]int
	var cur [][2]int
	var rec func(i int)
	rec = func(i int) {
		if i >= n {
			if len(cur) == 0 {
				return
			}
			big := false
			for _, b := range cur {
				if b[1]-b[0] >= 2 {
					big = true
				}
			}
			if !big {
				return
			}
			if len(cur) == 1 && cur[0][0] == 0 && cur[0][1] == n-1 {
				return
			}
			res = append(res, append([][2]int(nil), cur...))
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

func apply(p []int, mv [][2]int) []int {
	q := append([]int(nil), p...)
	for _, b := range mv {
		for a, c := b[0], b[1]; a < c; a, c = a+1, c-1 {
			q[a], q[c] = q[c], q[a]
		}
	}
	return q
}

var path [][]Mask

func search(p []int) bool {
	done := true
	for i := 0; i < n; i++ {
		if p[i] != n-1-i {
			done = false
			break
		}
	}
	if done {
		nseq++
		// labelled configuration key: sorted classes of sorted masks
		var gs []string
		for _, cl := range path {
			m := make([]int, len(cl))
			for i, x := range cl {
				m[i] = int(x)
			}
			sort.Ints(m)
			gs = append(gs, fmt.Sprint(m))
		}
		sort.Strings(gs)
		labelled[strings.Join(gs, ";")] = true
		return true
	}
	k := enc64(p)
	if dead[k] {
		return false
	}
	any := false
	for _, mv := range movesFrom(p) {
		var cl []Mask
		for _, b := range mv {
			var m Mask
			for i := b[0]; i <= b[1]; i++ {
				m |= 1 << uint(p[i])
			}
			cl = append(cl, m)
		}
		path = append(path, cl)
		if search(apply(p, mv)) {
			any = true
		}
		path = path[:len(path)-1]
	}
	if !any {
		dead[k] = true
	}
	return any
}

func main() {
	n, _ = strconv.Atoi(os.Args[1])
	out, _ := os.Create(os.Args[2])
	defer out.Close()
	w := bufio.NewWriter(out)
	defer w.Flush()
	p := make([]int, n)
	for i := range p {
		p[i] = i
	}
	search(p)
	fmt.Fprintf(os.Stderr, "n=%d sequences=%d labelled configs=%d\n", n, nseq, len(labelled))
	seen := map[string]bool{}
	for key := range labelled {
		var classes [][]Mask
		var H []Mask
		for _, g := range strings.Split(key, ";") {
			var cl []Mask
			for _, f := range strings.Fields(strings.Trim(g, "[]")) {
				v, _ := strconv.Atoi(f)
				cl = append(cl, Mask(v))
				if bits.OnesCount(uint(v)) >= 3 {
					H = append(H, Mask(v))
				}
			}
			classes = append(classes, cl)
		}
		enc := func(perm []int) string {
			var gs []string
			for _, cl := range classes {
				m := make([]int, len(cl))
				for i, L := range cl {
					m[i] = int(permMask(L, perm))
				}
				sort.Ints(m)
				gs = append(gs, fmt.Sprint(m))
			}
			sort.Strings(gs)
			return strings.Join(gs, "")
		}
		c := canon(H, enc)
		if seen[c] {
			continue
		}
		seen[c] = true
		gi := make([][]int, len(classes))
		for i, cl := range classes {
			for _, L := range cl {
				gi[i] = append(gi[i], int(L))
			}
		}
		fmt.Fprintf(w, "%d|%v|%v|%v\n", n, H, gi, true)
	}
	fmt.Fprintf(os.Stderr, "types=%d\n", len(seen))
}
