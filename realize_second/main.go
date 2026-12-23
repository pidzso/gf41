// realize_second: the second realizer of Section 9.1 (Theorem A, n = 11; controls at n = 7, 9, 10).
// Reads the types written by enum_second.  The construction (frame, rules R1, R2, R3, parameter
// u = (2T-5)/(7T+3)) is recorded as a straight-line program over Z[T] using only +, -, * with formal
// degrees, and evaluated modulo the prime 2^61-1 and exactly as integer Taylor series at rational points.
// Verdicts:
//   R0   no parameter, some equation nonzero modulo the prime                          (Lemma 9.2)
//   RB   one parameter, some equation full, gcd modulo the prime constant              (Lemma 9.3(a),(c))
//   RS   gcd splits into linear factors whose roots lift to rationals c_j, (T-c_j)^e_j divides every
//        equation exactly, and every candidate configuration is degenerate               (Lemmas 9.3, 9.4)
//   F-*  criterion not applicable: decided by realize_second_exact
//   M    two or more parameters in every frame: decided by second_multiparameter.py
// Writes one line per type that is not R0, RB or RS, and a TALLY line.
// Usage: realize_second types.txt start end threads out.txt
package main

import (
	"bufio"
	"fmt"
	"math/big"
	"math/bits"
	"math/rand"
	"os"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

const P uint64 = (1 << 61) - 1

func mulm(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, r := bits.Div64(hi, lo, P)
	return r
}
func addm(a, b uint64) uint64 {
	s := a + b
	if s >= P {
		s -= P
	}
	return s
}
func subm(a, b uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + P - b
}
func powm(a, e uint64) uint64 {
	r := uint64(1)
	for e > 0 {
		if e&1 == 1 {
			r = mulm(r, a)
		}
		a = mulm(a, a)
		e >>= 1
	}
	return r
}
func invm(a uint64) uint64 { return powm(a, P-2) }

type Poly []uint64

func trim(c Poly) Poly {
	for len(c) > 0 && c[len(c)-1] == 0 {
		c = c[:len(c)-1]
	}
	return c
}
func padd(a, b Poly, sub bool) Poly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	c := make(Poly, n)
	for i := range c {
		var x, y uint64
		if i < len(a) {
			x = a[i]
		}
		if i < len(b) {
			y = b[i]
		}
		if sub {
			c[i] = subm(x, y)
		} else {
			c[i] = addm(x, y)
		}
	}
	return trim(c)
}
func pmul(a, b Poly) Poly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	c := make(Poly, len(a)+len(b)-1)
	for i, x := range a {
		if x == 0 {
			continue
		}
		for j, y := range b {
			c[i+j] = addm(c[i+j], mulm(x, y))
		}
	}
	return trim(c)
}
func pmod(a, b Poly) Poly {
	a = append(Poly(nil), a...)
	ib := invm(b[len(b)-1])
	for len(a) >= len(b) {
		f := mulm(a[len(a)-1], ib)
		s := len(a) - len(b)
		for i, y := range b {
			a[s+i] = subm(a[s+i], mulm(f, y))
		}
		a = trim(a[:len(a)-1])
	}
	return trim(a)
}
func pdivq(a, b Poly) Poly {
	a = append(Poly(nil), a...)
	ib := invm(b[len(b)-1])
	q := make(Poly, len(a)-len(b)+1)
	for len(a) >= len(b) {
		f := mulm(a[len(a)-1], ib)
		s := len(a) - len(b)
		q[s] = f
		for i, y := range b {
			a[s+i] = subm(a[s+i], mulm(f, y))
		}
		a = a[:len(a)-1]
	}
	return trim(q)
}
func pgcd(a, b Poly) Poly {
	a, b = trim(a), trim(b)
	for len(b) > 0 {
		a, b = b, pmod(a, b)
	}
	return a
}
func monic(a Poly) Poly {
	if len(a) == 0 {
		return a
	}
	iv := invm(a[len(a)-1])
	c := make(Poly, len(a))
	for i, x := range a {
		c[i] = mulm(x, iv)
	}
	return c
}
func ppowmod(base Poly, e uint64, m Poly) Poly {
	r := Poly{1}
	b := pmod(base, m)
	for e > 0 {
		if e&1 == 1 {
			r = pmod(pmul(r, b), m)
		}
		b = pmod(pmul(b, b), m)
		e >>= 1
	}
	return r
}
func peval(a Poly, x uint64) uint64 {
	var r uint64
	for i := len(a) - 1; i >= 0; i-- {
		r = addm(mulm(r, x), a[i])
	}
	return r
}

// roots of a squarefree h that is a product of distinct linear factors
func splitRoots(h Poly, rng *rand.Rand) []uint64 {
	h = monic(h)
	if len(h) <= 1 {
		return nil
	}
	if len(h) == 2 {
		return []uint64{subm(0, h[0])}
	}
	for tries := 0; tries < 200; tries++ {
		a := rng.Uint64() % P
		w := ppowmod(Poly{a, 1}, (P-1)/2, h)
		w = padd(w, Poly{1}, true)
		f := pgcd(h, w)
		if len(f) > 1 && len(f) < len(h) {
			return append(splitRoots(f, rng), splitRoots(pdivq(h, f), rng)...)
		}
	}
	return nil
}

// ---------------- straight-line program ----------------
type Op struct {
	k    byte // 'c' const, 't' param, '+', '-', '*'
	a, b int
	c    int64
}
type Prog struct {
	ops []Op
	val []Poly
	fd  []int
	one int
}

func (g *Prog) push(o Op, v Poly, fd int) int {
	g.ops = append(g.ops, o)
	g.val = append(g.val, v)
	g.fd = append(g.fd, fd)
	return len(g.ops) - 1
}
func (g *Prog) cst(c int64) int {
	x := uint64((c%int64(P) + int64(P)) % int64(P))
	v := Poly{}
	if x != 0 {
		v = Poly{x}
	}
	return g.push(Op{k: 'c', c: c}, v, 0)
}
func (g *Prog) param() int { return g.push(Op{k: 't'}, Poly{0, 1}, 1) }
func (g *Prog) add(a, b int, sub bool) int {
	k := byte('+')
	if sub {
		k = '-'
	}
	fd := g.fd[a]
	if g.fd[b] > fd {
		fd = g.fd[b]
	}
	return g.push(Op{k: k, a: a, b: b}, padd(g.val[a], g.val[b], sub), fd)
}
func (g *Prog) mul(a, b int) int {
	if a == g.one {
		return b
	}
	if b == g.one {
		return a
	}
	return g.push(Op{k: '*', a: a, b: b}, pmul(g.val[a], g.val[b]), g.fd[a]+g.fd[b])
}

type RF struct{ n, d int }
type V struct{ x, y RF }

func (g *Prog) rc(c int64) RF { return RF{g.cst(c), g.one} }
func (g *Prog) radd(a, b RF, sub bool) RF {
	if a.d == g.one && b.d == g.one {
		return RF{g.add(a.n, b.n, sub), g.one}
	}
	return RF{g.add(g.mul(a.n, b.d), g.mul(b.n, a.d), sub), g.mul(a.d, b.d)}
}
func (g *Prog) rmul(a, b RF) RF { return RF{g.mul(a.n, b.n), g.mul(a.d, b.d)} }
func (g *Prog) rdiv(a, b RF) RF { return RF{g.mul(a.n, b.d), g.mul(a.d, b.n)} }
func (g *Prog) rzero(a RF) bool { return len(g.val[a.n]) == 0 }
func (g *Prog) cross(u, v V) RF { return g.radd(g.rmul(u.x, v.y), g.rmul(u.y, v.x), true) }
func (g *Prog) vsub(a, b V) V   { return V{g.radd(a.x, b.x, true), g.radd(a.y, b.y, true)} }

// ---------------- types ----------------
var n int

type Type struct {
	H     []int
	C     [][]int
	lines [][][]int
	cls   [][]int
}

func pts(m int) []int {
	var r []int
	for i := 0; i < n; i++ {
		if m>>uint(i)&1 == 1 {
			r = append(r, i)
		}
	}
	return r
}

var numRe = regexp.MustCompile(`\d+`)
var grpRe = regexp.MustCompile(`\[([\d ]*)\]`)

func parse(line string) Type {
	f := strings.Split(strings.TrimSpace(line), "|")
	n, _ = strconv.Atoi(f[0])
	var t Type
	for _, s := range numRe.FindAllString(f[1], -1) {
		v, _ := strconv.Atoi(s)
		t.H = append(t.H, v)
	}
	body := strings.TrimSpace(f[2])
	body = body[1 : len(body)-1]
	for _, gg := range grpRe.FindAllStringSubmatch(body, -1) {
		var cl []int
		for _, s := range numRe.FindAllString(gg[1], -1) {
			v, _ := strconv.Atoi(s)
			cl = append(cl, v)
		}
		t.C = append(t.C, cl)
	}
	t.cls = make([][]int, n)
	for i := range t.cls {
		t.cls[i] = make([]int, n)
	}
	for k, cl := range t.C {
		var ls [][]int
		for _, m := range cl {
			p := pts(m)
			ls = append(ls, p)
			for _, i := range p {
				for _, j := range p {
					t.cls[i][j] = k
				}
			}
		}
		t.lines = append(t.lines, ls)
	}
	return t
}

// combinatorial plan: number of parameters (2 means >= 2)
func plan(t *Type, a, b, c int) int {
	N := len(t.C)
	have := make([]bool, n)
	hasD := make([]bool, N)
	have[a], have[b], have[c] = true, true, true
	cnt, np := 3, 0
	inL := func(L []int, q int) bool {
		for _, x := range L {
			if x == q {
				return true
			}
		}
		return false
	}
	anyHave := func(L []int) bool {
		for _, x := range L {
			if have[x] {
				return true
			}
		}
		return false
	}
	for {
		changed := true
		for changed {
			changed = false
			for k := 0; k < N; k++ {
				if hasD[k] {
					continue
				}
				for _, L := range t.lines[k] {
					kn := 0
					for _, p := range L {
						if have[p] {
							kn++
						}
					}
					if kn >= 2 {
						hasD[k] = true
						changed = true
						break
					}
				}
			}
			for q := 0; q < n; q++ {
				if have[q] {
					continue
				}
				cons := 0
				for k := 0; k < N && cons < 2; k++ {
					if !hasD[k] {
						continue
					}
					for _, L := range t.lines[k] {
						if inL(L, q) && anyHave(L) {
							cons++
						}
					}
				}
				if cons >= 2 {
					have[q] = true
					cnt++
					changed = true
				}
			}
		}
		if cnt == n {
			return np
		}
		if np >= 1 {
			return 2
		}
		done := false
		for q := 0; q < n && !done; q++ {
			if have[q] {
				continue
			}
			for k := 0; k < N && !done; k++ {
				if !hasD[k] {
					continue
				}
				for _, L := range t.lines[k] {
					if inL(L, q) && anyHave(L) {
						have[q] = true
						cnt++
						np++
						done = true
						break
					}
				}
			}
		}
		if done {
			continue
		}
		for k := 0; k < N && !done; k++ {
			if hasD[k] {
				continue
			}
			for _, L := range t.lines[k] {
				if anyHave(L) {
					done = true
				}
			}
			if done {
				hasD[k] = true
				np++
			}
		}
		if done {
			continue
		}
		return 2
	}
}

// build: placement rules R1-R3, recorded in g. code 0 ok, 1 det zero mod p, 2 needs >= 2 params
var MA, MB, MC, MD int64 = 2, -5, 7, 3 // Moebius u = (MA t + MB)/(MC t + MD), det 41

// homogeneous point (X:Y:W) and direction (x:y) as SLP registers
type H3 struct{ X, Y, W int }
type Dir struct{ x, y int }

func (g *Prog) sub2(a, b, c, d int) int { return g.add(g.mul(a, b), g.mul(c, d), true) } // a*b - c*d

// direction of the pair p -> q (multiple W_p W_q of the affine difference)
func (g *Prog) pdir(p, q H3) Dir {
	return Dir{g.sub2(q.X, p.W, p.X, q.W), g.sub2(q.Y, p.W, p.Y, q.W)}
}

// line through p with direction d: p x (dx, dy, 0)
func (g *Prog) line(p H3, d Dir) H3 {
	return H3{g.mul(g.cst(-1), g.mul(p.W, d.y)), g.mul(p.W, d.x), g.sub2(p.X, d.y, p.Y, d.x)}
}

func (g *Prog) meet(l1, l2 H3) H3 {
	return H3{g.sub2(l1.Y, l2.W, l1.W, l2.Y), g.sub2(l1.W, l2.X, l1.X, l2.W), g.sub2(l1.X, l2.Y, l1.Y, l2.X)}
}

// build: placement rules R1-R3 in homogeneous fraction-free form.
// code 0 ok, 1 a new point has W == 0 mod p (frame skipped), 2 needs >= 2 params
func build(g *Prog, t *Type, a, b, c int, constParam bool) (pt []H3, D []Dir, np int, code int) {
	N := len(t.C)
	pt = make([]H3, n)
	have := make([]bool, n)
	D = make([]Dir, N)
	hasD := make([]bool, N)
	z, o := g.cst(0), g.one
	pt[a] = H3{z, z, o}
	pt[b] = H3{o, z, o}
	pt[c] = H3{z, o, o}
	have[a], have[b], have[c] = true, true, true
	kac := t.cls[a][c]
	cnt := 3
	for {
		changed := true
		for changed {
			changed = false
			for k := 0; k < N; k++ {
				if hasD[k] {
					continue
				}
				for _, L := range t.lines[k] {
					var kn []int
					for _, p := range L {
						if have[p] {
							kn = append(kn, p)
						}
					}
					if len(kn) >= 2 {
						D[k] = g.pdir(pt[kn[0]], pt[kn[1]])
						hasD[k] = true
						changed = true
						break
					}
				}
			}
			for q := 0; q < n; q++ {
				if have[q] {
					continue
				}
				var ls []H3
				for k := 0; k < N && len(ls) < 2; k++ {
					if !hasD[k] {
						continue
					}
					for _, L := range t.lines[k] {
						in := false
						for _, x := range L {
							if x == q {
								in = true
							}
						}
						if !in {
							continue
						}
						for _, x := range L {
							if have[x] {
								ls = append(ls, g.line(pt[x], D[k]))
								break
							}
						}
					}
				}
				if len(ls) >= 2 {
					Q := g.meet(ls[0], ls[1])
					if len(g.val[Q.W]) == 0 {
						return pt, D, np, 1
					}
					pt[q] = Q
					have[q] = true
					cnt++
					changed = true
				}
			}
		}
		if cnt == n {
			break
		}
		if np >= 1 {
			return pt, D, np, 2
		}
		var un, ud int // u = un/ud
		if constParam {
			un, ud = g.cst(MA), g.cst(MC)
		} else {
			T := g.param()
			un = g.add(g.mul(g.cst(MA), T), g.cst(MB), false)
			ud = g.add(g.mul(g.cst(MC), T), g.cst(MD), false)
		}
		done := false
		for q := 0; q < n && !done; q++ {
			if have[q] {
				continue
			}
			for k := 0; k < N && !done; k++ {
				if !hasD[k] {
					continue
				}
				for _, L := range t.lines[k] {
					in, kn := false, -1
					for _, x := range L {
						if x == q {
							in = true
						}
						if have[x] && kn < 0 {
							kn = x
						}
					}
					if in && kn >= 0 {
						p, d := pt[kn], D[k]
						// p/W + u d  ->  (X ud + un W dx, Y ud + un W dy, W ud)
						pt[q] = H3{g.add(g.mul(p.X, ud), g.mul(un, g.mul(p.W, d.x)), false),
							g.add(g.mul(p.Y, ud), g.mul(un, g.mul(p.W, d.y)), false), g.mul(p.W, ud)}
						have[q] = true
						cnt++
						np++
						done = true
						break
					}
				}
			}
		}
		if done {
			continue
		}
		for k := 0; k < N && !done; k++ {
			if hasD[k] {
				continue
			}
			touch := false
			for _, L := range t.lines[k] {
				for _, x := range L {
					if have[x] {
						touch = true
					}
				}
			}
			if touch {
				if k == kac {
					D[k] = Dir{z, o}
				} else {
					D[k] = Dir{ud, un} // direction (1, u) times ud
				}
				hasD[k] = true
				np++
				done = true
			}
		}
		if done {
			continue
		}
		return pt, D, np, 2
	}
	return pt, D, np, 0
}

// equation numerators: for each class k and each pair x<y on a line of k: cross(pdir(x,y), D[k])
func equations(g *Prog, t *Type, pt []H3, D []Dir) []int {
	var eqs []int
	for k := range t.C {
		for _, L := range t.lines[k] {
			for x := 0; x < len(L); x++ {
				for y := x + 1; y < len(L); y++ {
					v := g.pdir(pt[L[x]], pt[L[y]])
					e := g.sub2(v.x, D[k].y, v.y, D[k].x)
					if len(g.val[e]) != 0 {
						eqs = append(eqs, e)
					}
				}
			}
		}
	}
	return eqs
}

// ---------------- exact integer Taylor series replay ----------------
// value of register r at t = (a + b*eps)/b, times b^fd[r], truncated mod eps^e: integer series
func replay(g *Prog, a, b *big.Int, e int, need []int) [][]*big.Int {
	m := len(g.ops)
	val := make([][]*big.Int, m)
	pw := []*big.Int{big.NewInt(1)}
	bpow := func(k int) *big.Int {
		for len(pw) <= k {
			pw = append(pw, new(big.Int).Mul(pw[len(pw)-1], b))
		}
		return pw[k]
	}
	zero := func() []*big.Int {
		s := make([]*big.Int, e)
		for i := range s {
			s[i] = new(big.Int)
		}
		return s
	}
	for i, o := range g.ops {
		s := zero()
		switch o.k {
		case 'c':
			s[0].SetInt64(o.c)
		case 't':
			s[0].Set(a)
			if e > 1 {
				s[1].Set(b)
			}
		case '+', '-':
			fa, fb, f := g.fd[o.a], g.fd[o.b], g.fd[i]
			for j := 0; j < e; j++ {
				x := new(big.Int).Mul(val[o.a][j], bpow(f-fa))
				y := new(big.Int).Mul(val[o.b][j], bpow(f-fb))
				if o.k == '+' {
					s[j].Add(x, y)
				} else {
					s[j].Sub(x, y)
				}
			}
		case '*':
			for j := 0; j < e; j++ {
				for k := 0; j+k < e; k++ {
					if val[o.a][j].Sign() == 0 || val[o.b][k].Sign() == 0 {
						continue
					}
					s[j+k].Add(s[j+k], new(big.Int).Mul(val[o.a][j], val[o.b][k]))
				}
			}
		}
		val[i] = s
	}
	return val
}

func ratrecon(r uint64) (*big.Int, *big.Int, bool) {
	// find a/b with |a|,|b| <= sqrt(P/2), a = b r mod P
	pm := new(big.Int).SetUint64(P)
	bound := new(big.Int).Sqrt(new(big.Int).Rsh(pm, 1))
	r0, r1 := new(big.Int).Set(pm), new(big.Int).SetUint64(r)
	s0, s1 := big.NewInt(0), big.NewInt(1)
	for r1.Cmp(bound) > 0 {
		q := new(big.Int).Quo(r0, r1)
		r0, r1 = r1, new(big.Int).Sub(r0, new(big.Int).Mul(q, r1))
		s0, s1 = s1, new(big.Int).Sub(s0, new(big.Int).Mul(q, s1))
	}
	if s1.Sign() == 0 || new(big.Int).Abs(s1).Cmp(bound) > 0 {
		return nil, nil, false
	}
	a, b := new(big.Int).Set(r1), new(big.Int).Set(s1)
	if b.Sign() < 0 {
		a.Neg(a)
		b.Neg(b)
	}
	// check a == b r mod P
	chk := new(big.Int).Mod(new(big.Int).Sub(a, new(big.Int).Mul(b, new(big.Int).SetUint64(r))), pm)
	if chk.Sign() != 0 {
		return nil, nil, false
	}
	return a, b, true
}

// exact check of the configuration at t = a/b: "deg" (no realization with this parameter) or "real"
func exactAt(g *Prog, t *Type, pt []H3, D []Dir, a, b *big.Int) string {
	val := replay(g, a, b, 1, nil)
	rat := func(r int) *big.Rat {
		den := new(big.Int).Exp(b, big.NewInt(int64(g.fd[r])), nil)
		return new(big.Rat).SetFrac(val[r][0], den)
	}
	type pnt struct{ x, y *big.Rat }
	P2 := make([]pnt, n)
	for i := 0; i < n; i++ {
		w := rat(pt[i].W)
		if w.Sign() == 0 {
			return "deg" // W = 0: two placing lines parallel, impossible at a realization
		}
		P2[i] = pnt{new(big.Rat).Quo(rat(pt[i].X), w), new(big.Rat).Quo(rat(pt[i].Y), w)}
	}
	crs := func(u, v pnt) *big.Rat {
		return new(big.Rat).Sub(new(big.Rat).Mul(u.x, v.y), new(big.Rat).Mul(u.y, v.x))
	}
	dif := func(i, j int) pnt { return pnt{new(big.Rat).Sub(P2[j].x, P2[i].x), new(big.Rat).Sub(P2[j].y, P2[i].y)} }
	N := len(t.C)
	dir := make([]pnt, N)
	for k := 0; k < N; k++ {
		L := t.lines[k][0]
		dir[k] = dif(L[0], L[1])
		if dir[k].x.Sign() == 0 && dir[k].y.Sign() == 0 {
			return "deg"
		}
	}
	for k := 0; k < N; k++ {
		for l := k + 1; l < N; l++ {
			if crs(dir[k], dir[l]).Sign() == 0 {
				return "deg"
			}
		}
	}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			v := dif(i, j)
			if v.x.Sign() == 0 && v.y.Sign() == 0 {
				return "deg"
			}
			if crs(v, dir[t.cls[i][j]]).Sign() != 0 {
				return "deg"
			}
		}
	}
	return "real"
}

var tPow, tRep, tBuild, nRoots, sumDeg, nG int64

func decide(t *Type, rng *rand.Rand) string {
	type fr struct{ a, b, c, k int }
	var frames []fr
	for full := 0; full <= 1 && len(frames) == 0; full++ {
		for _, Lm := range t.H {
			Lp := pts(Lm)
			for ai := range Lp {
				for bi := range Lp {
					if ai == bi || (full == 0 && ai > 1) || (full == 0 && bi > 1) || (full == 1 && ai <= 1 && bi <= 1) {
						continue
					}
					for c := 0; c < n; c++ {
						if Lm>>uint(c)&1 == 1 {
							continue
						}
						k := plan(t, Lp[ai], Lp[bi], c)
						if k <= 1 {
							frames = append(frames, fr{Lp[ai], Lp[bi], c, k})
						}
					}
				}
			}
		}
	}
	// zero-parameter frames first
	for pass := 0; pass <= 1; pass++ {
		for _, f := range frames {
			if f.k != pass {
				continue
			}
			g := &Prog{}
			g.one = g.cst(1)
			pt, D, np, code := build(g, t, f.a, f.b, f.c, false)
			if code != 0 || np != pass {
				continue
			}
			eqs := equations(g, t, pt, D)
			if np == 0 {
				if len(eqs) > 0 {
					return "R0"
				}
				return "F-C0"
			}
			if len(eqs) == 0 {
				return "F-noeq"
			}
			full := false
			var gg Poly
			for _, r := range eqs {
				if len(g.val[r])-1 == g.fd[r] {
					full = true
				}
				gg = pgcd(gg, g.val[r])
			}
			if !full {
				return "F-nofull"
			}
			if len(gg) <= 1 {
				return "RB"
			}
			gg = monic(gg)
			atomic.AddInt64(&sumDeg, int64(len(gg)-1))
			atomic.AddInt64(&nG, 1)
			t0 := time.Now()
			// squarefree part (p > degree, so gcd with the derivative is the repeated part)
			der := make(Poly, len(gg)-1)
			for i := 1; i < len(gg); i++ {
				der[i-1] = mulm(gg[i], uint64(i))
			}
			sq := gg
			if rp := pgcd(gg, trim(der)); len(rp) > 1 {
				sq = pdivq(gg, monic(rp))
			}
			tp := ppowmod(Poly{0, 1}, P, sq)
			h := pgcd(sq, padd(tp, Poly{0, 1}, true))
			roots := splitRoots(h, rng)
			atomic.AddInt64(&tPow, int64(time.Since(t0)))
			atomic.AddInt64(&nRoots, int64(len(roots)))
			if len(roots) != len(h)-1 {
				return "F-nosplit"
			}
			tot := 0
			mult := make([]int, len(roots))
			for i, r := range roots {
				cur := gg
				for len(cur) > 1 && peval(cur, r) == 0 {
					cur = pdivq(cur, Poly{subm(0, r), 1})
					mult[i]++
				}
				tot += mult[i]
			}
			if tot != len(gg)-1 {
				return "F-nosplit"
			}
			anyReal := false
			{ // the parameter value u = MA/MC (t = infinity), checked exactly
				g2 := &Prog{}
				g2.one = g2.cst(1)
				pt2, D2, _, code2 := build(g2, t, f.a, f.b, f.c, true)
				if code2 != 0 {
					return "F-inf"
				}
				if exactAt(g2, t, pt2, D2, big.NewInt(0), big.NewInt(1)) == "real" {
					anyReal = true
				}
			}
			for i, r := range roots {
				a, b, ok := ratrecon(r)
				if !ok {
					return "F-norecon"
				}
				t1 := time.Now()
				ser := replay(g, a, b, mult[i], nil)
				atomic.AddInt64(&tRep, int64(time.Since(t1)))
				for _, er := range eqs {
					for j := 0; j < mult[i]; j++ {
						if ser[er][j].Sign() != 0 {
							return "F-verify"
						}
					}
				}
				if exactAt(g, t, pt, D, a, b) == "real" {
					anyReal = true
				}
			}
			if anyReal {
				return "REAL"
			}
			return "RS"
		}
	}
	return "M"
}

func main() {
	f, _ := os.Open(os.Args[1])
	st, _ := strconv.Atoi(os.Args[2])
	en, _ := strconv.Atoi(os.Args[3])
	th, _ := strconv.Atoi(os.Args[4])
	out, _ := os.Create(os.Args[5])
	defer out.Close()
	bw := bufio.NewWriter(out)
	defer bw.Flush()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	type job struct {
		i int
		s string
	}
	jobs := make(chan job, 256)
	type res struct {
		i int
		v string
	}
	resc := make(chan res, 256)
	var wg sync.WaitGroup
	for w := 0; w < th; w++ {
		wg.Add(1)
		go func(seed int64) {
			defer wg.Done()
			rng := rand.New(rand.NewSource(seed))
			for j := range jobs {
				t := parse(j.s)
				resc <- res{j.i, decide(&t, rng)}
			}
		}(int64(w + 1))
	}
	go func() {
		i := 0
		for sc.Scan() {
			if i >= st && i < en {
				jobs <- job{i, sc.Text()}
			}
			i++
			if i >= en {
				break
			}
		}
		close(jobs)
		wg.Wait()
		close(resc)
	}()
	tally := map[string]int{}
	cnt := 0
	for r := range resc {
		tally[r.v]++
		cnt++
		if r.v != "R0" && r.v != "RB" && r.v != "RS" {
			fmt.Fprintf(bw, "%d %s\n", r.i, r.v)
		}
		if cnt%100000 == 0 {
			fmt.Fprintf(os.Stderr, "%d done %v\n", cnt, tally)
			bw.Flush()
		}
	}
	fmt.Fprintf(bw, "TALLY %v\n", tally)
	fmt.Fprintf(os.Stderr, "TALLY %v\n", tally)
	fmt.Fprintf(os.Stderr, "pow %.1fs replay %.1fs nG %d avgdeg %.1f roots %d\n", float64(tPow)/1e9, float64(tRep)/1e9, nG, float64(sumDeg)/float64(nG+1), nRoots)
}
