// rich_systems: the third enumeration of Section 9.1 (Theorem A, n <= 8), which does not use allowable
// sequences or Theorem 2.1: all systems of rich lines (lines of size >= 3, pairwise meeting in at most one
// point) on n points up to isomorphism, and all partitions of all lines (the rich lines and the pairs not
// covered by them) into parallel classes (lines of one class pairwise disjoint, every class holding a rich
// line, at least Nmin classes), up to isomorphism.  Writes one type per line for exact_realizer.py and prints
// the number of types.  The paper uses Nmin = 3 and melchior = 0 (no use of Ungar's or Melchior's bounds).
// Usage: rich_systems n Nmin melchior(0/1) outfile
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

// ---------- level-wise generation of H ----------

func parseH(s string) []Mask {
	s = strings.Trim(s, "[]")
	if s == "" {
		return nil
	}
	var r []Mask
	for _, f := range strings.Fields(s) {
		v, _ := strconv.Atoi(f)
		r = append(r, Mask(v))
	}
	return r
}

func main() {
	n, _ = strconv.Atoi(os.Args[1])
	nmin, _ := strconv.Atoi(os.Args[2])
	melch := os.Args[3] == "1"
	out, _ := os.Create(os.Args[4])
	defer out.Close()
	w := bufio.NewWriter(out)
	defer w.Flush()

	var cand []Mask
	for m := 0; m < 1<<uint(n); m++ {
		k := bits.OnesCount(uint(m))
		if k >= 3 && k <= n-1 {
			cand = append(cand, Mask(m))
		}
	}
	level := map[string][]Mask{"[]": nil}
	var allH [][]Mask
	for b := 0; len(level) > 0; b++ {
		fmt.Fprintf(os.Stderr, "level %d: %d hypergraphs\n", b, len(level))
		next := map[string][]Mask{}
		for _, H := range level {
			if len(H) >= nmin {
				allH = append(allH, H)
			}
			for _, l := range cand {
				ok := true
				for _, L := range H {
					if bits.OnesCount(uint(L&l)) > 1 {
						ok = false
						break
					}
				}
				if !ok {
					continue
				}
				H2 := append(append([]Mask(nil), H...), l)
				key := canon(H2, encH(H2))
				if _, ok := next[key]; !ok {
					next[key] = H2
				}
			}
		}
		level = next
	}
	fmt.Fprintf(os.Stderr, "H with >= %d lines: %d\n", nmin, len(allH))

	// ---------- class assignment ----------
	total, totalM := 0, 0
	seen := map[string]bool{}
	for _, H := range allH {
		var pairs []Mask
		for i := 0; i < n; i++ {
			for j := i + 1; j < n; j++ {
				pm := Mask(1<<uint(i) | 1<<uint(j))
				cov := false
				for _, L := range H {
					if L&pm == pm {
						cov = true
						break
					}
				}
				if !cov {
					pairs = append(pairs, pm)
				}
			}
		}
		allLines := append(append([]Mask(nil), H...), pairs...)
		b := len(H)
		cls := make([]int, len(allLines))
		var used []Mask // union of points per class
		var rec func(i int)
		rec = func(i int) {
			if i < b && len(used)+(b-i) < nmin {
				return
			}
			if i == len(allLines) {
				N := len(used)
				if N < nmin || N < 2 {
					return
				}
				// Melchior: sum_d s_d >= N + sum_rich(|L|-2)
				sd := 0
				for _, u := range used {
					sd += n - bits.OnesCount(uint(u))
				}
				rhs := N
				for _, L := range H {
					rhs += bits.OnesCount(uint(L)) - 2
				}
				mok := sd >= rhs
				if melch && !mok {
					return
				}
				enc := func(perm []int) string {
					groups := make([][]int, N)
					for k, L := range allLines {
						groups[cls[k]] = append(groups[cls[k]], int(permMask(L, perm)))
					}
					var gs []string
					for _, g := range groups {
						sort.Ints(g)
						gs = append(gs, fmt.Sprint(g))
					}
					sort.Strings(gs)
					return strings.Join(gs, "")
				}
				key := canon(H, enc)
				if !seen[key] {
					seen[key] = true
					total++
					if mok {
						totalM++
					}
					// write: n ; rich lines ; classes as lists of masks
					groups := make([][]int, N)
					for k, L := range allLines {
						groups[cls[k]] = append(groups[cls[k]], int(L))
					}
					fmt.Fprintf(w, "%d|%v|%v|%v\n", n, H, groups, mok)
				}
				return
			}
			l := allLines[i]
			for c := range used {
				if used[c]&l == 0 {
					cls[i] = c
					used[c] |= l
					rec(i + 1)
					used[c] &^= l
				}
			}
			if i < b {
				cls[i] = len(used)
				used = append(used, l)
				rec(i + 1)
				used = used[:len(used)-1]
			}
		}
		rec(0)
	}
	fmt.Fprintf(os.Stderr, "types: %d (Melchior-passing %d)\n", total, totalM)
}
