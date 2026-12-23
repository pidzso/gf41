// realize_first: the first realizer of Section 9.1 (Theorem A, n = 11; also run at n = 7, 9, 10).
// Reads the types written by enum_first.  For each type it fixes an affine frame on three points in no
// common block, places the other points by construction (intersection of two known lines, or one point
// with a parameter on a known line), with points as vectors of integer binary forms in a homogeneous
// parameter, and decides the remaining equations exactly: rejection modulo primes where a full equation
// keeps its degree (the analogue of Lemma 9.3), exact verification of the gcd at rational roots in
// Z[eps]/(eps^e) (the analogue of Lemma 9.4), and exact integer polynomial arithmetic with Sturm sequences.
// Types whose every frame needs two parameters are printed as HARD and decided by first_two_parameter.py.
// Prints one line per type that is not rejected and a final TALLY.
// Usage: realize_first TYPESFILE [lo hi]   (lines lo..hi-1 of TYPESFILE; 4 worker goroutines,
// environment variable REALIZE_WORKERS sets their number)
package main

import (
	"bufio"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"runtime/pprof"
	"strconv"
	"strings"
	"sync"
	"time"
)

// ---------------- univariate polynomials over Q ----------------
type Poly []*big.Rat

func trim(p Poly) Poly {
	for len(p) > 0 && p[len(p)-1].Sign() == 0 {
		p = p[:len(p)-1]
	}
	return p
}
func pconst(r *big.Rat) Poly { return trim(Poly{new(big.Rat).Set(r)}) }
func pint(v int64) Poly     { return pconst(big.NewRat(v, 1)) }
func pvar() Poly            { return Poly{new(big.Rat), big.NewRat(1, 1)} }
func deg(p Poly) int        { return len(p) - 1 }
func isZero(p Poly) bool    { return len(p) == 0 }
func padd(a, b Poly) Poly {
	m := len(a)
	if len(b) > m {
		m = len(b)
	}
	c := make(Poly, m)
	for i := 0; i < m; i++ {
		c[i] = new(big.Rat)
		if i < len(a) {
			c[i].Add(c[i], a[i])
		}
		if i < len(b) {
			c[i].Add(c[i], b[i])
		}
	}
	return trim(c)
}
func pneg(a Poly) Poly {
	c := make(Poly, len(a))
	for i := range a {
		c[i] = new(big.Rat).Neg(a[i])
	}
	return c
}
func psub(a, b Poly) Poly { return padd(a, pneg(b)) }
func pmul(a, b Poly) Poly {
	if len(a) == 0 || len(b) == 0 {
		return Poly{}
	}
	c := make(Poly, len(a)+len(b)-1)
	for i := range c {
		c[i] = new(big.Rat)
	}
	t := new(big.Rat)
	for i := range a {
		if a[i].Sign() == 0 {
			continue
		}
		for j := range b {
			t.Mul(a[i], b[j])
			c[i+j].Add(c[i+j], t)
		}
	}
	return trim(c)
}
func pscale(a Poly, r *big.Rat) Poly {
	c := make(Poly, len(a))
	for i := range a {
		c[i] = new(big.Rat).Mul(a[i], r)
	}
	return trim(c)
}
func pdivmod(a, b Poly) (Poly, Poly) {
	if len(b) == 0 {
		panic("div by zero poly")
	}
	r := make(Poly, len(a))
	for i := range a {
		r[i] = new(big.Rat).Set(a[i])
	}
	r = trim(r)
	if len(r) < len(b) {
		return Poly{}, r
	}
	q := make(Poly, len(r)-len(b)+1)
	for i := range q {
		q[i] = new(big.Rat)
	}
	lb := b[len(b)-1]
	t := new(big.Rat)
	for len(r) >= len(b) && len(r) > 0 {
		d := len(r) - len(b)
		co := new(big.Rat).Quo(r[len(r)-1], lb)
		q[d] = co
		for j := range b {
			t.Mul(co, b[j])
			r[d+j].Sub(r[d+j], t)
		}
		r = trim(r[:len(r)-1])
	}
	return trim(q), r
}
func monic(a Poly) Poly {
	if len(a) == 0 {
		return a
	}
	inv := new(big.Rat).Inv(a[len(a)-1])
	return pscale(a, inv)
}
func pgcd(a, b Poly) Poly {
	a, b = trim(a), trim(b)
	for len(b) > 0 {
		_, r := pdivmod(a, b)
		a, b = b, r
	}
	return monic(a)
}
func peval(p Poly, x *big.Rat) *big.Rat {
	r := new(big.Rat)
	for i := len(p) - 1; i >= 0; i-- {
		r.Mul(r, x)
		r.Add(r, p[i])
	}
	return r
}
func pderiv(p Poly) Poly {
	if len(p) <= 1 {
		return Poly{}
	}
	c := make(Poly, len(p)-1)
	for i := 1; i < len(p); i++ {
		c[i-1] = new(big.Rat).Mul(p[i], big.NewRat(int64(i), 1))
	}
	return trim(c)
}
func pstr(p Poly) string {
	if len(p) == 0 {
		return "0"
	}
	var parts []string
	for i := len(p) - 1; i >= 0; i-- {
		if p[i].Sign() == 0 {
			continue
		}
		parts = append(parts, fmt.Sprintf("(%s)*s**%d", p[i].RatString(), i))
	}
	return strings.Join(parts, "+")
}

// number of distinct real roots (Sturm)
func realRootCount(p Poly) int {
	p = trim(p)
	if deg(p) <= 0 {
		return 0
	}
	// squarefree part
	g := pgcd(p, pderiv(p))
	if deg(g) > 0 {
		p, _ = pdivmod(p, g)
	}
	seq := []Poly{p, pderiv(p)}
	for {
		a, b := seq[len(seq)-2], seq[len(seq)-1]
		if len(b) == 0 {
			break
		}
		_, r := pdivmod(a, b)
		if len(r) == 0 {
			break
		}
		seq = append(seq, pneg(r))
	}
	signAt := func(inf int) int { // inf=+1 or -1
		ch := 0
		last := 0
		for _, q := range seq {
			if len(q) == 0 {
				continue
			}
			s := q[len(q)-1].Sign()
			if inf < 0 && deg(q)%2 == 1 {
				s = -s
			}
			if s != 0 {
				if last != 0 && s != last {
					ch++
				}
				last = s
			}
		}
		return ch
	}
	return signAt(-1) - signAt(1)
}

// ---------------- rational functions ----------------
type RF struct{ num, den Poly }

func rfp(p Poly) RF { return RF{p, pint(1)} }
func norm(a RF) RF {
	if isZero(a.num) {
		return RF{Poly{}, pint(1)}
	}
	g := pgcd(a.num, a.den)
	if deg(g) > 0 {
		a.num, _ = pdivmod(a.num, g)
		a.den, _ = pdivmod(a.den, g)
	}
	lc := new(big.Rat).Inv(a.den[len(a.den)-1])
	return RF{pscale(a.num, lc), pscale(a.den, lc)}
}
func radd(a, b RF) RF { return norm(RF{padd(pmul(a.num, b.den), pmul(b.num, a.den)), pmul(a.den, b.den)}) }
func rsub(a, b RF) RF { return norm(RF{psub(pmul(a.num, b.den), pmul(b.num, a.den)), pmul(a.den, b.den)}) }
func rmul(a, b RF) RF { return norm(RF{pmul(a.num, b.num), pmul(a.den, b.den)}) }
func rdiv(a, b RF) RF { return norm(RF{pmul(a.num, b.den), pmul(a.den, b.num)}) }
func rzero(a RF) bool { return isZero(a.num) }

type Pt [2]RF

func vsub(p, q Pt) Pt   { return Pt{rsub(p[0], q[0]), rsub(p[1], q[1])} }
func cross(u, v Pt) RF  { return rsub(rmul(u[0], v[1]), rmul(u[1], v[0])) }

// ---------------- configuration ----------------
type Config struct {
	n      int
	c      [][]int // class of pair
	nc     int
	blocks [][]int   // all blocks (size >= 2)
	bcls   []int     // class of block
	bOf    [][]int   // bOf[p][k] = block index of p in class k, -1 if alone
	cblk   [][]int   // blocks of each class
}

func parse(line string) (*Config, int) {
	f := strings.Fields(line)
	n, _ := strconv.Atoi(f[0])
	ids := strings.Split(f[1], ",")
	cnt, _ := strconv.Atoi(f[2])
	cf := &Config{n: n}
	cf.c = make([][]int, n)
	for i := range cf.c {
		cf.c[i] = make([]int, n)
		cf.c[i][i] = -1
	}
	t := 0
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			k, _ := strconv.Atoi(ids[t])
			t++
			cf.c[i][j], cf.c[j][i] = k, k
			if k+1 > cf.nc {
				cf.nc = k + 1
			}
		}
	}
	cf.bOf = make([][]int, n)
	for i := range cf.bOf {
		cf.bOf[i] = make([]int, cf.nc)
		for k := range cf.bOf[i] {
			cf.bOf[i][k] = -1
		}
	}
	cf.cblk = make([][]int, cf.nc)
	for k := 0; k < cf.nc; k++ {
		for i := 0; i < n; i++ {
			if cf.bOf[i][k] >= 0 {
				continue
			}
			b := []int{i}
			for j := i + 1; j < n; j++ {
				if cf.c[i][j] == k {
					b = append(b, j)
				}
			}
			if len(b) >= 2 {
				id := len(cf.blocks)
				cf.blocks = append(cf.blocks, b)
				cf.bcls = append(cf.bcls, k)
				cf.cblk[k] = append(cf.cblk[k], id)
				for _, x := range b {
					cf.bOf[x][k] = id
				}
			}
		}
	}
	// sanity: blocks are cliques of the class
	for bi, b := range cf.blocks {
		for x := 0; x < len(b); x++ {
			for y := x + 1; y < len(b); y++ {
				if cf.c[b[x]][b[y]] != cf.bcls[bi] {
					panic("class is not a disjoint union of cliques")
				}
			}
		}
	}
	return cf, cnt
}

func plan(cf *Config, frame [3]int) (int, []int) {
	n := cf.n
	known := make([]bool, n)
	for _, x := range frame {
		known[x] = true
	}
	order := []int{}
	npar := 0
	nk := 3
	for nk < n {
		dirKnown := make([]bool, cf.nc)
		kin := make([]int, len(cf.blocks))
		for bi, b := range cf.blocks {
			for _, x := range b {
				if known[x] {
					kin[bi]++
				}
			}
			if kin[bi] >= 2 {
				dirKnown[cf.bcls[bi]] = true
			}
		}
		best, bkl := -1, -1
		for p := 0; p < n; p++ {
			if known[p] {
				continue
			}
			kl := 0
			for k := 0; k < cf.nc; k++ {
				bi := cf.bOf[p][k]
				if bi < 0 {
					continue
				}
				if kin[bi] >= 2 || (kin[bi] >= 1 && dirKnown[k]) {
					kl++
				}
			}
			if kl > bkl {
				best, bkl = p, kl
			}
		}
		if bkl < 2 {
			npar += 2 - bkl
		}
		order = append(order, best)
		known[best] = true
		nk++
	}
	return npar, order
}

// ---------------- stage 1: fraction-free modular certificate of "no realization" ----------------
// Homogeneous coordinates [x:y:w] with polynomial entries in one variable t over F_p, p = 2^61-1.
// The parameter enters as s = (a t + b)/(c t + d) (fixed Moebius map, ad-bc != 0), so that all
// quantities are forms on P^1 of tracked formal degree.  Every operation is a ring operation in
// Z[t] (no division), hence commutes with reduction mod p.  At a real realization with parameter s*
// (t* in P^1(R)), every point vector is a nonzero multiple of the true point, so every equation form
// A_i (collinearity determinant, parallelism of two block lines) vanishes at t*.  Reducing a common
// root in P^1(Qbar) modulo a prime above p gives a common root in P^1(Fbar_p) of all A_i mod p.  So if
// (i) the gcd over F_p of all A_i mod p is a nonzero constant (no common finite root mod p) and
// (ii) some A_i mod p has degree equal to its formal degree (t = infinity is not a common root mod p),
// the type has no realization at all (not even complex): verdict CERT-EQ.  Otherwise: exact stage.
const MP = (1 << 61) - 1

func mmul(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	r := (lo & MP) + (lo >> 61) + (hi << 3)
	r = (r & MP) + (r >> 61)
	if r >= MP {
		r -= MP
	}
	return r
}
func madd(a, b uint64) uint64 {
	r := a + b
	if r >= MP {
		r -= MP
	}
	return r
}
func msub(a, b uint64) uint64 {
	if a >= b {
		return a - b
	}
	return a + MP - b
}
func mpow(a, e uint64) uint64 {
	r := uint64(1)
	for e > 0 {
		if e&1 == 1 {
			r = mmul(r, a)
		}
		a = mmul(a, a)
		e >>= 1
	}
	return r
}
func minv(a uint64) uint64 { return mpow(a, MP-2) }
func mfrom(v int64) uint64 {
	if v >= 0 {
		return uint64(v) % MP
	}
	return MP - (uint64(-v) % MP)
}

type FP struct {
	c  []uint64 // trimmed
	fd int      // formal degree
}

func ftrim(c []uint64) []uint64 {
	for len(c) > 0 && c[len(c)-1] == 0 {
		c = c[:len(c)-1]
	}
	return c
}
func fconst(v int64) FP { return FP{ftrim([]uint64{mfrom(v)}), 0} }
func flin(a, b int64) FP { return FP{ftrim([]uint64{mfrom(b), mfrom(a)}), 1} } // a t + b
func fadd(x, y FP) FP {
	m := len(x.c)
	if len(y.c) > m {
		m = len(y.c)
	}
	c := make([]uint64, m)
	for i := range c {
		var u, v uint64
		if i < len(x.c) {
			u = x.c[i]
		}
		if i < len(y.c) {
			v = y.c[i]
		}
		c[i] = madd(u, v)
	}
	fd := x.fd
	if y.fd > fd {
		fd = y.fd
	}
	return FP{ftrim(c), fd}
}
func fsub(x, y FP) FP {
	m := len(x.c)
	if len(y.c) > m {
		m = len(y.c)
	}
	c := make([]uint64, m)
	for i := range c {
		var u, v uint64
		if i < len(x.c) {
			u = x.c[i]
		}
		if i < len(y.c) {
			v = y.c[i]
		}
		c[i] = msub(u, v)
	}
	fd := x.fd
	if y.fd > fd {
		fd = y.fd
	}
	return FP{ftrim(c), fd}
}
func fmul(x, y FP) FP {
	if len(x.c) == 0 || len(y.c) == 0 {
		return FP{nil, x.fd + y.fd}
	}
	c := make([]uint64, len(x.c)+len(y.c)-1)
	for i, u := range x.c {
		if u == 0 {
			continue
		}
		for j, v := range y.c {
			c[i+j] = madd(c[i+j], mmul(u, v))
		}
	}
	return FP{ftrim(c), x.fd + y.fd}
}
func fgcd(a, b []uint64) []uint64 {
	a = append([]uint64(nil), a...)
	b = append([]uint64(nil), b...)
	for len(b) > 0 {
		// a mod b
		ib := minv(b[len(b)-1])
		for len(a) >= len(b) {
			co := mmul(a[len(a)-1], ib)
			d := len(a) - len(b)
			for j := range b {
				a[d+j] = msub(a[d+j], mmul(co, b[j]))
			}
			a = ftrim(a[:len(a)-1])
		}
		a, b = b, a
	}
	return a
}

type V3 [3]FP

func fcross(u, v V3) V3 {
	return V3{fsub(fmul(u[1], v[2]), fmul(u[2], v[1])), fsub(fmul(u[2], v[0]), fmul(u[0], v[2])), fsub(fmul(u[0], v[1]), fmul(u[1], v[0]))}
}
func fdot(u, v V3) FP { return fadd(fadd(fmul(u[0], v[0]), fmul(u[1], v[1])), fmul(u[2], v[2])) }

func stage1(cf *Config, frame [3]int, order []int) (bool, []uint64, bool) {
	n := cf.n
	X := make([]*V3, n)
	z, o := fconst(0), fconst(1)
	X[frame[0]] = &V3{z, z, o}
	X[frame[1]] = &V3{o, z, o}
	X[frame[2]] = &V3{z, o, o}
	linf := V3{z, z, o}
	used := false
	clsDir := func(k int) *V3 {
		for _, bi := range cf.cblk[k] {
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				d := fcross(fcross(*X[kp[0]], *X[kp[1]]), linf)
				return &d
			}
		}
		return nil
	}
	for _, p := range order {
		type ln struct {
			l, p0, d V3
		}
		var lines []ln
		for k := 0; k < cf.nc; k++ {
			bi := cf.bOf[p][k]
			if bi < 0 {
				continue
			}
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				l := fcross(*X[kp[0]], *X[kp[1]])
				lines = append(lines, ln{l, *X[kp[0]], fcross(l, linf)})
			} else if len(kp) == 1 {
				if d := clsDir(k); d != nil {
					lines = append(lines, ln{fcross(*X[kp[0]], *d), *X[kp[0]], *d})
				}
			}
		}
		if len(lines) >= 2 {
			v := fcross(lines[0].l, lines[1].l)
			X[p] = &v
		} else if len(lines) == 1 && !used {
			used = true
			m := flin(5, 2)  // c t + d
			nn := flin(3, -7) // a t + b ; ad - bc = 6 + 35 = 41
			p0, d := lines[0].p0, lines[0].d
			v := V3{fadd(fmul(p0[0], m), fmul(fmul(nn, p0[2]), d[0])), fadd(fmul(p0[1], m), fmul(fmul(nn, p0[2]), d[1])), fmul(p0[2], m)}
			X[p] = &v
		} else {
			return false, nil, false
		}
	}
	var eqs []FP
	for _, b := range cf.blocks {
		if len(b) < 3 {
			continue
		}
		l := fcross(*X[b[0]], *X[b[1]])
		for _, q := range b[2:] {
			eqs = append(eqs, fdot(l, *X[q]))
		}
	}
	for k := 0; k < cf.nc; k++ {
		b0 := cf.blocks[cf.cblk[k][0]]
		l0 := fcross(*X[b0[0]], *X[b0[1]])
		for _, bi := range cf.cblk[k][1:] {
			b := cf.blocks[bi]
			l := fcross(*X[b[0]], *X[b[1]])
			eqs = append(eqs, fsub(fmul(l0[0], l[1]), fmul(l0[1], l[0])))
		}
	}
	full := false
	for _, e := range eqs {
		if len(e.c) > 0 && len(e.c)-1 == e.fd {
			full = true
			break
		}
	}
	if !full {
		return false, nil, false
	}
	var g []uint64
	for _, e := range eqs {
		g = fgcd(g, e.c)
		if len(g) == 1 {
			return true, nil, false
		}
	}
	return false, g, full
}

func choosePlan(cf *Config) (int, [3]int, []int) {
	n := cf.n
	bestN := 99
	var bestF [3]int
	var bestO []int
	for a := 0; a < n && bestN > 1; a++ {
		for b := 0; b < n && bestN > 1; b++ {
			for c := 0; c < n && bestN > 1; c++ {
				if a == b || a == c || b == c {
					continue
				}
				if cf.c[a][b] == cf.c[a][c] && cf.bOf[a][cf.c[a][b]] == cf.bOf[a][cf.c[a][c]] {
					continue
				}
				np, ord := plan(cf, [3]int{a, b, c})
				if np < bestN {
					bestN, bestF, bestO = np, [3]int{a, b, c}, ord
				}
			}
		}
	}
	return bestN, bestF, bestO
}

// ---------------- stage 2: exact fraction-free construction over Z[t] ----------------
// Same homogeneous construction as stage 1, with exact integer polynomials.  The equations A_i and
// the non-degeneracy forms N_j (w-coordinate of every point; for each two classes the cross product
// of the directions of their representative block lines) are exact.  At a realization t* every A_i
// vanishes and every N_j is nonzero (points are finite, classes are not parallel).  Steps:
//  N_j identically 0 -> REJ-NDZ.  0 parameters: some A_i != 0 -> REJ-EQ, else REAL (rational).
//  1 parameter: G = gcd over Q of the A_i, by a modular gcd (primes with a full equation, minimal
//  degree, CRT, rational reconstruction) that is accepted only after exact division of every A_i by
//  the candidate (a candidate dividing all A_i of degree >= deg G is G).  Then every factor shared with
//  some N_j is removed (exactly, via N_j mod G), giving G'; G' constant -> REJ-EQ/REJ-DEG; no real root
//  (Sturm) -> REJ-REAL; else REAL.  Reconstruction failure -> the slow exact routine realizeExact.
type ZP struct {
	c  []*big.Int
	fd int
}

func ztrim(c []*big.Int) []*big.Int {
	for len(c) > 0 && c[len(c)-1].Sign() == 0 {
		c = c[:len(c)-1]
	}
	return c
}
func zconst(v int64) ZP { return ZP{ztrim([]*big.Int{big.NewInt(v)}), 0} }
func zlin(a, b int64) ZP { return ZP{ztrim([]*big.Int{big.NewInt(b), big.NewInt(a)}), 1} }
func zaddsub(x, y ZP, sub bool) ZP {
	m := len(x.c)
	if len(y.c) > m {
		m = len(y.c)
	}
	c := make([]*big.Int, m)
	for i := range c {
		c[i] = new(big.Int)
		if i < len(x.c) {
			c[i].Set(x.c[i])
		}
		if i < len(y.c) {
			if sub {
				c[i].Sub(c[i], y.c[i])
			} else {
				c[i].Add(c[i], y.c[i])
			}
		}
	}
	fd := x.fd
	if y.fd > fd {
		fd = y.fd
	}
	return ZP{ztrim(c), fd}
}
func zadd(x, y ZP) ZP { return zaddsub(x, y, false) }
func zsub(x, y ZP) ZP { return zaddsub(x, y, true) }
func zmul(x, y ZP) ZP {
	if len(x.c) == 0 || len(y.c) == 0 {
		return ZP{nil, x.fd + y.fd}
	}
	c := make([]*big.Int, len(x.c)+len(y.c)-1)
	for i := range c {
		c[i] = new(big.Int)
	}
	t := new(big.Int)
	for i, u := range x.c {
		if u.Sign() == 0 {
			continue
		}
		for j, v := range y.c {
			t.Mul(u, v)
			c[i+j].Add(c[i+j], t)
		}
	}
	return ZP{ztrim(c), x.fd + y.fd}
}

type V3Z [3]ZP

func zcross(u, v V3Z) V3Z {
	return V3Z{zsub(zmul(u[1], v[2]), zmul(u[2], v[1])), zsub(zmul(u[2], v[0]), zmul(u[0], v[2])), zsub(zmul(u[0], v[1]), zmul(u[1], v[0]))}
}
func zdot(u, v V3Z) ZP { return zadd(zadd(zmul(u[0], v[0]), zmul(u[1], v[1])), zmul(u[2], v[2])) }

// returns eqs, nds, nparams, ok
func constructZ(cf *Config, frame [3]int, order []int) ([]ZP, []ZP, int, bool) {
	n := cf.n
	X := make([]*V3Z, n)
	z, o := zconst(0), zconst(1)
	X[frame[0]] = &V3Z{z, z, o}
	X[frame[1]] = &V3Z{o, z, o}
	X[frame[2]] = &V3Z{z, o, o}
	linf := V3Z{z, z, o}
	used := 0
	clsDir := func(k int) *V3Z {
		for _, bi := range cf.cblk[k] {
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				d := zcross(zcross(*X[kp[0]], *X[kp[1]]), linf)
				return &d
			}
		}
		return nil
	}
	for _, p := range order {
		type ln struct{ l, p0, d V3Z }
		var lines []ln
		for k := 0; k < cf.nc; k++ {
			bi := cf.bOf[p][k]
			if bi < 0 {
				continue
			}
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				l := zcross(*X[kp[0]], *X[kp[1]])
				lines = append(lines, ln{l, *X[kp[0]], zcross(l, linf)})
			} else if len(kp) == 1 {
				if d := clsDir(k); d != nil {
					lines = append(lines, ln{zcross(*X[kp[0]], *d), *X[kp[0]], *d})
				}
			}
		}
		if len(lines) >= 2 {
			v := zcross(lines[0].l, lines[1].l)
			X[p] = &v
		} else if len(lines) == 1 && used == 0 {
			used = 1
			m := zlin(5, 2)
			nn := zlin(3, -7)
			p0, d := lines[0].p0, lines[0].d
			v := V3Z{zadd(zmul(p0[0], m), zmul(zmul(nn, p0[2]), d[0])), zadd(zmul(p0[1], m), zmul(zmul(nn, p0[2]), d[1])), zmul(p0[2], m)}
			X[p] = &v
		} else {
			return nil, nil, 0, false
		}
	}
	var eqs, nds []ZP
	for _, b := range cf.blocks {
		if len(b) < 3 {
			continue
		}
		l := zcross(*X[b[0]], *X[b[1]])
		for _, q := range b[2:] {
			eqs = append(eqs, zdot(l, *X[q]))
		}
	}
	rep := make([]V3Z, cf.nc)
	for k := 0; k < cf.nc; k++ {
		b0 := cf.blocks[cf.cblk[k][0]]
		rep[k] = zcross(*X[b0[0]], *X[b0[1]])
		for _, bi := range cf.cblk[k][1:] {
			b := cf.blocks[bi]
			l := zcross(*X[b[0]], *X[b[1]])
			eqs = append(eqs, zsub(zmul(rep[k][0], l[1]), zmul(rep[k][1], l[0])))
		}
	}
	for p := 0; p < n; p++ {
		nds = append(nds, X[p][2])
	}
	for k := 0; k < cf.nc; k++ {
		for m := k + 1; m < cf.nc; m++ {
			nds = append(nds, zsub(zmul(rep[k][0], rep[m][1]), zmul(rep[k][1], rep[m][0])))
		}
	}
	return eqs, nds, used, true
}

var primes []uint64

func initPrimes() {
	x := new(big.Int).SetUint64((1 << 62) - 1)
	for len(primes) < 200 {
		if x.ProbablyPrime(10) {
			primes = append(primes, x.Uint64())
		}
		x.Sub(x, big.NewInt(2))
	}
}

func gmul(a, b, p uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	return bits.Rem64(hi, lo, p)
}
func gpow(a, e, p uint64) uint64 {
	r := uint64(1)
	for e > 0 {
		if e&1 == 1 {
			r = gmul(r, a, p)
		}
		a = gmul(a, a, p)
		e >>= 1
	}
	return r
}
func gred(c []*big.Int, p uint64) []uint64 {
	P := new(big.Int).SetUint64(p)
	r := make([]uint64, len(c))
	t := new(big.Int)
	for i, v := range c {
		t.Mod(v, P)
		r[i] = t.Uint64()
	}
	for len(r) > 0 && r[len(r)-1] == 0 {
		r = r[:len(r)-1]
	}
	return r
}
func ggcd(a, b []uint64, p uint64) []uint64 {
	a = append([]uint64(nil), a...)
	b = append([]uint64(nil), b...)
	for len(b) > 0 {
		ib := gpow(b[len(b)-1], p-2, p)
		for len(a) >= len(b) {
			co := gmul(a[len(a)-1], ib, p)
			d := len(a) - len(b)
			for j := range b {
				a[d+j] = (a[d+j] + p - gmul(co, b[j], p)) % p
			}
			a = a[:len(a)-1]
			for len(a) > 0 && a[len(a)-1] == 0 {
				a = a[:len(a)-1]
			}
		}
		a, b = b, a
	}
	if len(a) > 0 {
		ia := gpow(a[len(a)-1], p-2, p)
		for i := range a {
			a[i] = gmul(a[i], ia, p)
		}
	}
	return a
}

func ratRecon(a, M *big.Int) *big.Rat {
	// find r/s = a mod M with |r|, s <= sqrt(M/2)
	bound := new(big.Int).Sqrt(new(big.Int).Rsh(M, 1))
	r0, r1 := new(big.Int).Set(M), new(big.Int).Mod(a, M)
	s0, s1 := big.NewInt(0), big.NewInt(1)
	for r1.CmpAbs(bound) > 0 {
		q := new(big.Int).Quo(r0, r1)
		r0, r1 = r1, new(big.Int).Sub(r0, new(big.Int).Mul(q, r1))
		s0, s1 = s1, new(big.Int).Sub(s0, new(big.Int).Mul(q, s1))
	}
	if s1.Sign() == 0 || s1.CmpAbs(bound) > 0 {
		return nil
	}
	return new(big.Rat).SetFrac(r1, s1)
}

func toRat(c []*big.Int) Poly {
	p := make(Poly, len(c))
	for i, v := range c {
		p[i] = new(big.Rat).SetInt(v)
	}
	return trim(p)
}

var nFallback int64

func stage2(cf *Config, frame [3]int, order []int) (string, string) {
	eqs, nds, np, ok := constructZ(cf, frame, order)
	if !ok {
		return "", ""
	}
	for _, q := range nds {
		if len(q.c) == 0 {
			return "REJ-NDZ", ""
		}
	}
	if np == 0 {
		for _, e := range eqs {
			if len(e.c) > 0 {
				return "REJ-EQ", "0 param"
			}
		}
		return "REAL", fmt.Sprintf("frame=%v order=%v rational", frame, order)
	}
	// modular gcd
	type gp struct {
		p uint64
		g []uint64
	}
	var good []gp
	minDeg := 1 << 30
	var G Poly
	for pi := 0; pi < len(primes); pi++ {
		p := primes[pi]
		full := false
		var g []uint64
		for _, e := range eqs {
			r := gred(e.c, p)
			if len(r) > 0 && len(r)-1 == e.fd {
				full = true
			}
			g = ggcd(g, r, p)
		}
		if !full || len(g) == 0 {
			continue
		}
		if len(g) == 1 {
			return "REJ-EQ", "gcd constant mod p"
		}
		d := len(g) - 1
		if d < minDeg {
			minDeg = d
			good = good[:0]
		}
		if d > minDeg {
			continue
		}
		good = append(good, gp{p, g})
		if len(good) < 2 || (len(good)&(len(good)-1)) != 0 { // try reconstruction at 2,4,8,.. primes
			continue
		}
		// CRT
		M := big.NewInt(1)
		coef := make([]*big.Int, minDeg+1)
		for i := range coef {
			coef[i] = big.NewInt(0)
		}
		for _, q := range good {
			P := new(big.Int).SetUint64(q.p)
			// combine coef (mod M) with q.g (mod P)
			Minv := new(big.Int).ModInverse(new(big.Int).Mod(M, P), P)
			for i := 0; i <= minDeg; i++ {
				cur := new(big.Int).Mod(coef[i], P)
				diff := new(big.Int).Sub(new(big.Int).SetUint64(q.g[i]), cur)
				diff.Mul(diff, Minv)
				diff.Mod(diff, P)
				coef[i].Add(coef[i], diff.Mul(diff, M))
			}
			M.Mul(M, P)
		}
		cand := make(Poly, minDeg+1)
		okr := true
		for i := range coef {
			r := ratRecon(coef[i], M)
			if r == nil {
				okr = false
				break
			}
			cand[i] = r
		}
		if !okr {
			continue
		}
		cand = trim(cand)
		divides := true
		for _, e := range eqs {
			if len(e.c) == 0 {
				continue
			}
			_, rem := pdivmod(toRat(e.c), cand)
			if len(rem) != 0 {
				divides = false
				break
			}
		}
		if divides {
			G = cand
			break
		}
	}
	if G == nil {
		nFallback++
		return "", ""
	}
	for _, q := range nds {
		_, r := pdivmod(toRat(q.c), G)
		for {
			g := pgcd(G, r)
			if deg(g) <= 0 {
				break
			}
			G, _ = pdivmod(G, g)
			if deg(G) == 0 {
				return "REJ-DEG", ""
			}
			_, r = pdivmod(toRat(q.c), G)
		}
	}
	if realRootCount(G) == 0 {
		return "REJ-REAL", "G'(t)=" + pstr(G)
	}
	return "REAL", fmt.Sprintf("frame=%v order=%v G'(t)=%s", frame, order, pstr(G))
}

// ---------------- stage 3: generic ring construction ----------------
// The construction is a straight-line program of ring operations, run over any ring:
//   DR  : formal degrees (int), FPR: F_p[t], QR: Q[t]/(C) (exact, big rationals).
// Pipeline (stage3): G = gcd over Q of the equation forms is obtained as the monic candidate C
// reconstructed (CRT + rational reconstruction) from gcds mod several primes of minimal degree, all
// primes having a full equation (so deg gcd mod p >= deg G); C is accepted only if every equation is
// exactly 0 in Q[t]/(C) (then C | G and deg C >= deg G, so C = G).  Then, exactly in Q[t]/(G), every
// non-degeneracy form N_j is reduced and gcd(G, N_j) removed; G' constant -> REJ-DEG; no real root ->
// REJ-REAL; else REAL.  0 parameters: the ring Q[t]/(t) = Q, all exact.
type Ring interface {
	K(v int64) any
	L(a, b int64) any
	Add(x, y any) any
	Sub(x, y any) any
	Mul(x, y any) any
}

type DR struct{}

func (DR) K(v int64) any    { return 0 }
func (DR) L(a, b int64) any { return 1 }
func (DR) Add(x, y any) any {
	if x.(int) > y.(int) {
		return x
	}
	return y
}
func (DR) Sub(x, y any) any { return DR{}.Add(x, y) }
func (DR) Mul(x, y any) any { return x.(int) + y.(int) }

type FPR struct{ p uint64 }

func (r FPR) K(v int64) any {
	var x uint64
	if v >= 0 {
		x = uint64(v) % r.p
	} else {
		x = r.p - uint64(-v)%r.p
	}
	return ftrim([]uint64{x})
}
func (r FPR) L(a, b int64) any {
	return ftrim([]uint64{at(r.K(b).([]uint64), 0), at(r.K(a).([]uint64), 0)})
}

func at(g []uint64, i int) uint64 {
	if i < len(g) {
		return g[i]
	}
	return 0
}
func (r FPR) Add(x, y any) any {
	a, b := x.([]uint64), y.([]uint64)
	m := len(a)
	if len(b) > m {
		m = len(b)
	}
	c := make([]uint64, m)
	for i := range c {
		s := at(a, i) + at(b, i)
		if s >= r.p {
			s -= r.p
		}
		c[i] = s
	}
	return ftrim(c)
}
func (r FPR) Sub(x, y any) any {
	a, b := x.([]uint64), y.([]uint64)
	m := len(a)
	if len(b) > m {
		m = len(b)
	}
	c := make([]uint64, m)
	for i := range c {
		u, v := at(a, i), at(b, i)
		if u >= v {
			c[i] = u - v
		} else {
			c[i] = u + r.p - v
		}
	}
	return ftrim(c)
}
func (r FPR) Mul(x, y any) any {
	a, b := x.([]uint64), y.([]uint64)
	if len(a) == 0 || len(b) == 0 {
		return []uint64(nil)
	}
	c := make([]uint64, len(a)+len(b)-1)
	for i, u := range a {
		if u == 0 {
			continue
		}
		for j, v := range b {
			s := c[i+j] + gmul(u, v, r.p)
			if s >= r.p {
				s -= r.p
			}
			c[i+j] = s
		}
	}
	return ftrim(c)
}

type QR struct{ C Poly } // C monic

func (q QR) red(p Poly) Poly {
	if len(p) < len(q.C) {
		return p
	}
	_, r := pdivmod(p, q.C)
	return r
}
func (q QR) K(v int64) any    { return q.red(pint(v)) }
func (q QR) L(a, b int64) any { return q.red(trim(Poly{big.NewRat(b, 1), big.NewRat(a, 1)})) }
func (q QR) Add(x, y any) any { return padd(x.(Poly), y.(Poly)) }
func (q QR) Sub(x, y any) any { return psub(x.(Poly), y.(Poly)) }
func (q QR) Mul(x, y any) any { return q.red(pmul(x.(Poly), y.(Poly))) }

type V3G [3]any

func gcross(R Ring, u, v V3G) V3G {
	return V3G{R.Sub(R.Mul(u[1], v[2]), R.Mul(u[2], v[1])), R.Sub(R.Mul(u[2], v[0]), R.Mul(u[0], v[2])), R.Sub(R.Mul(u[0], v[1]), R.Mul(u[1], v[0]))}
}

func constructG(R Ring, cf *Config, frame [3]int, order []int) (eqs, nds []any, np int, ok bool) {
	n := cf.n
	X := make([]*V3G, n)
	z, o := R.K(0), R.K(1)
	X[frame[0]] = &V3G{z, z, o}
	X[frame[1]] = &V3G{o, z, o}
	X[frame[2]] = &V3G{z, o, o}
	linf := V3G{z, z, o}
	clsDir := func(k int) *V3G {
		for _, bi := range cf.cblk[k] {
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				d := gcross(R, gcross(R, *X[kp[0]], *X[kp[1]]), linf)
				return &d
			}
		}
		return nil
	}
	for _, p := range order {
		type ln struct{ l, p0, d V3G }
		var lines []ln
		for k := 0; k < cf.nc; k++ {
			bi := cf.bOf[p][k]
			if bi < 0 {
				continue
			}
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				l := gcross(R, *X[kp[0]], *X[kp[1]])
				lines = append(lines, ln{l, *X[kp[0]], gcross(R, l, linf)})
			} else if len(kp) == 1 {
				if d := clsDir(k); d != nil {
					lines = append(lines, ln{gcross(R, *X[kp[0]], *d), *X[kp[0]], *d})
				}
			}
		}
		if len(lines) >= 2 {
			v := gcross(R, lines[0].l, lines[1].l)
			X[p] = &v
		} else if len(lines) == 1 && np == 0 {
			np = 1
			m := R.L(5, 2)
			nn := R.L(3, -7)
			p0, d := lines[0].p0, lines[0].d
			v := V3G{R.Add(R.Mul(p0[0], m), R.Mul(R.Mul(nn, p0[2]), d[0])), R.Add(R.Mul(p0[1], m), R.Mul(R.Mul(nn, p0[2]), d[1])), R.Mul(p0[2], m)}
			X[p] = &v
		} else {
			return nil, nil, 0, false
		}
	}
	for _, b := range cf.blocks {
		if len(b) < 3 {
			continue
		}
		l := gcross(R, *X[b[0]], *X[b[1]])
		for _, q := range b[2:] {
			eqs = append(eqs, R.Add(R.Add(R.Mul(l[0], X[q][0]), R.Mul(l[1], X[q][1])), R.Mul(l[2], X[q][2])))
		}
	}
	rep := make([]V3G, cf.nc)
	for k := 0; k < cf.nc; k++ {
		b0 := cf.blocks[cf.cblk[k][0]]
		rep[k] = gcross(R, *X[b0[0]], *X[b0[1]])
		for _, bi := range cf.cblk[k][1:] {
			b := cf.blocks[bi]
			l := gcross(R, *X[b[0]], *X[b[1]])
			eqs = append(eqs, R.Sub(R.Mul(rep[k][0], l[1]), R.Mul(rep[k][1], l[0])))
		}
	}
	for p := 0; p < n; p++ {
		nds = append(nds, X[p][2])
	}
	for k := 0; k < cf.nc; k++ {
		for m := k + 1; m < cf.nc; m++ {
			nds = append(nds, R.Sub(R.Mul(rep[k][0], rep[m][1]), R.Mul(rep[k][1], rep[m][0])))
		}
	}
	return eqs, nds, np, true
}

var nRecon int64

func stage3(cf *Config, frame [3]int, order []int) (string, string) {
	fdE, _, np, ok := constructG(DR{}, cf, frame, order)
	if !ok {
		return "", ""
	}
	var G Poly
	if np == 0 {
		G = Poly{new(big.Rat), big.NewRat(1, 1)} // t
	} else {
		minDeg := 1 << 30
		type gp struct {
			p uint64
			g []uint64
		}
		var good []gp
		for pi := 0; pi < 64 && G == nil; pi++ {
			p := primes[pi]
			eqs, _, _, _ := constructG(FPR{p}, cf, frame, order)
			full := false
			var g []uint64
			for i, e := range eqs {
				r := e.([]uint64)
				if len(r) > 0 && len(r)-1 == fdE[i].(int) {
					full = true
				}
				g = ggcd(g, r, p)
				if full && len(g) == 1 {
					break
				}
			}
			if !full || len(g) == 0 {
				continue
			}
			if len(g) == 1 {
				return "REJ-EQ", "gcd constant mod p"
			}
			d := len(g) - 1
			if d < minDeg {
				minDeg = d
				good = good[:0]
			}
			if d > minDeg {
				continue
			}
			good = append(good, gp{p, g})
			if len(good)&(len(good)-1) != 0 {
				continue
			}
			M := big.NewInt(1)
			coef := make([]*big.Int, minDeg+1)
			for i := range coef {
				coef[i] = big.NewInt(0)
			}
			for _, q := range good {
				P := new(big.Int).SetUint64(q.p)
				Minv := new(big.Int).ModInverse(new(big.Int).Mod(M, P), P)
				for i := 0; i <= minDeg; i++ {
					cur := new(big.Int).Mod(coef[i], P)
					diff := new(big.Int).Sub(new(big.Int).SetUint64(q.g[i]), cur)
					diff.Mul(diff, Minv)
					diff.Mod(diff, P)
					coef[i].Add(coef[i], diff.Mul(diff, M))
				}
				M.Mul(M, P)
			}
			cand := make(Poly, minDeg+1)
			okr := true
			for i := range coef {
				r := ratRecon(coef[i], M)
				if r == nil {
					okr = false
					break
				}
				cand[i] = r
			}
			if !okr {
				continue
			}
			cand = trim(cand)
			if deg(cand) != minDeg || cand[minDeg].Cmp(big.NewRat(1, 1)) != 0 {
				continue
			}
			nRecon++
			eqx, _, _, _ := constructG(QR{cand}, cf, frame, order)
			allz := true
			for _, e := range eqx {
				if len(e.(Poly)) != 0 {
					allz = false
					break
				}
			}
			if allz {
				G = cand
			}
		}
		if G == nil {
			return "", ""
		}
	}
	eqx, ndx, _, _ := constructG(QR{G}, cf, frame, order)
	if np == 0 {
		for _, e := range eqx {
			if len(e.(Poly)) != 0 {
				return "REJ-EQ", "0 param"
			}
		}
	}
	for _, q := range ndx {
		r := q.(Poly)
		for {
			g := pgcd(G, r)
			if deg(g) <= 0 {
				break
			}
			G, _ = pdivmod(G, g)
			if deg(G) == 0 {
				return "REJ-DEG", ""
			}
			_, r = pdivmod(r, G)
		}
	}
	if np == 0 {
		return "REAL", fmt.Sprintf("frame=%v order=%v rational", frame, order)
	}
	if realRootCount(G) == 0 {
		return "REJ-REAL", "G'(t)=" + pstr(G)
	}
	return "REAL", fmt.Sprintf("frame=%v order=%v G'(t)=%s", frame, order, pstr(G))
}

// ---------------- stage 4: rational-root certificate ----------------
// For 1 parameter: g = gcd mod p of the equation forms (p with a full equation, so deg g >= deg G,
// G the gcd over Q).  If g splits over F_p into linear factors (t - r_j)^e_j and every r_j lifts by
// rational reconstruction to c_j in Q, put C = prod (t - c_j)^e_j.  We check exactly, in the truncated
// rings Q[t]/((t - c_j)^e_j), that every equation form vanishes there; then C | every A_i, so C | G,
// and deg C = deg g >= deg G gives C = G.  The roots of G are then exactly the c_j: a root is
// degenerate iff some non-degeneracy form vanishes at it (constant term in that ring).  All degenerate:
// REJ-DEG; a non-degenerate rational root: REAL (rational realization).  Anything else: "" (next stage).
func polyMulMod(a, b, m []uint64, p uint64) []uint64 {
	r := FPR{p}.Mul(a, b).([]uint64)
	return polyRem(r, m, p)
}
func polyRem(a, m []uint64, p uint64) []uint64 {
	a = append([]uint64(nil), a...)
	if len(m) == 0 {
		return a
	}
	im := gpow(m[len(m)-1], p-2, p)
	for len(a) >= len(m) {
		co := gmul(a[len(a)-1], im, p)
		d := len(a) - len(m)
		for j := range m {
			a[d+j] = (a[d+j] + p - gmul(co, m[j], p)) % p
		}
		a = a[:len(a)-1]
		for len(a) > 0 && a[len(a)-1] == 0 {
			a = a[:len(a)-1]
		}
	}
	return a
}
func polyPowMod(base []uint64, e uint64, m []uint64, p uint64) []uint64 {
	r := []uint64{1}
	b := polyRem(base, m, p)
	for e > 0 {
		if e&1 == 1 {
			r = polyMulMod(r, b, m, p)
		}
		b = polyMulMod(b, b, m, p)
		e >>= 1
	}
	return r
}

// distinct roots in F_p of a squarefree product of linear factors h (monic)
func splitRoots(h []uint64, p uint64, seed *uint64) []uint64 {
	if len(h) <= 1 {
		return nil
	}
	if len(h) == 2 { // t + h0
		return []uint64{(p - h[0]) % p}
	}
	for tries := 0; tries < 60; tries++ {
		*seed = *seed*6364136223846793005 + 1442695040888963407
		a := *seed % p
		w := polyPowMod([]uint64{a, 1}, (p-1)/2, h, p)
		w = FPR{p}.Sub(w, []uint64{1}).([]uint64)
		g := ggcd(h, w, p)
		if len(g) > 1 && len(g) < len(h) {
			q := polyDiv(h, g, p)
			return append(splitRoots(g, p, seed), splitRoots(q, p, seed)...)
		}
	}
	return nil
}
func polyDiv(a, b []uint64, p uint64) []uint64 {
	a = append([]uint64(nil), a...)
	q := make([]uint64, len(a)-len(b)+1)
	ib := gpow(b[len(b)-1], p-2, p)
	for len(a) >= len(b) {
		co := gmul(a[len(a)-1], ib, p)
		d := len(a) - len(b)
		q[d] = co
		for j := range b {
			a[d+j] = (a[d+j] + p - gmul(co, b[j], p)) % p
		}
		a = a[:len(a)-1]
	}
	return q
}

// ZE: the forms evaluated at the homogeneous parameter (t0, t1) = (a + b*eps, b), i.e. t = a/b + eps,
// in Z[eps]/(eps^e).  Every construction quantity is a form in (t0, t1); a form vanishes to order >= e
// at t = a/b iff its image here is 0.  The value at t = a/b is the constant term (times b^deg != 0).
type ZE struct {
	e    int
	a, b *big.Int
}

func (r ZE) mk(c []*big.Int) []*big.Int {
	if len(c) > r.e {
		c = c[:r.e]
	}
	for len(c) > 0 && c[len(c)-1].Sign() == 0 {
		c = c[:len(c)-1]
	}
	return c
}
func (r ZE) K(v int64) any { return r.mk([]*big.Int{big.NewInt(v)}) }
func (r ZE) L(al, be int64) any { // al*t0 + be*t1 = al*a + be*b + al*b*eps
	c0 := new(big.Int).Mul(big.NewInt(al), r.a)
	c0.Add(c0, new(big.Int).Mul(big.NewInt(be), r.b))
	c1 := new(big.Int).Mul(big.NewInt(al), r.b)
	return r.mk([]*big.Int{c0, c1})
}
func (r ZE) Add(x, y any) any {
	a, b := x.([]*big.Int), y.([]*big.Int)
	m := len(a)
	if len(b) > m {
		m = len(b)
	}
	c := make([]*big.Int, m)
	for i := range c {
		c[i] = new(big.Int)
		if i < len(a) {
			c[i].Set(a[i])
		}
		if i < len(b) {
			c[i].Add(c[i], b[i])
		}
	}
	return r.mk(c)
}
func (r ZE) Sub(x, y any) any {
	a, b := x.([]*big.Int), y.([]*big.Int)
	m := len(a)
	if len(b) > m {
		m = len(b)
	}
	c := make([]*big.Int, m)
	for i := range c {
		c[i] = new(big.Int)
		if i < len(a) {
			c[i].Set(a[i])
		}
		if i < len(b) {
			c[i].Sub(c[i], b[i])
		}
	}
	return r.mk(c)
}
func (r ZE) Mul(x, y any) any {
	a, b := x.([]*big.Int), y.([]*big.Int)
	if len(a) == 0 || len(b) == 0 {
		return []*big.Int(nil)
	}
	m := len(a) + len(b) - 1
	if m > r.e {
		m = r.e
	}
	c := make([]*big.Int, m)
	for i := range c {
		c[i] = new(big.Int)
	}
	t := new(big.Int)
	for i, u := range a {
		for j, v := range b {
			if i+j >= m {
				break
			}
			t.Mul(u, v)
			c[i+j].Add(c[i+j], t)
		}
	}
	return r.mk(c)
}

func stage4(cf *Config, frame [3]int, order []int, stage1G []uint64, stage1Full bool) (string, string) {
	// g, full: gcd mod p = 2^61-1 of the equation forms and the fullness flag, from stage1 (same plan)
	p := uint64(MP)
	g, full := stage1G, stage1Full
	if !full || len(g) == 0 {
		return "", ""
	}
	if len(g) == 1 {
		return "REJ-EQ", "gcd constant mod p"
	}
	// distinct roots in F_p
	tp := polyPowMod([]uint64{0, 1}, p, g, p)
	h := ggcd(g, FPR{p}.Sub(tp, []uint64{0, 1}).([]uint64), p)
	seed := uint64(12345)
	roots := splitRoots(h, p, &seed)
	if len(roots) != len(h)-1 {
		return "", ""
	}
	rest := append([]uint64(nil), g...)
	var mult []int
	for _, r := range roots {
		e := 0
		for len(rest) > 1 {
			// synthetic division by (t - r)
			q := make([]uint64, len(rest)-1)
			carry := uint64(0)
			for i := len(rest) - 1; i >= 1; i-- {
				carry = (rest[i] + gmul(carry, r, p)) % p
				q[i-1] = carry
			}
			rem := (rest[0] + gmul(carry, r, p)) % p
			if rem != 0 {
				break
			}
			rest = q
			e++
		}
		mult = append(mult, e)
	}
	if len(rest) != 1 {
		return "", "" // g has non-linear irreducible factors over F_p
	}
	P := new(big.Int).SetUint64(p)
	nondegRoot := false
	var desc []string
	for j, r := range roots {
		c := ratRecon(new(big.Int).SetUint64(r), P)
		if c == nil {
			return "", ""
		}
		// exact check in Z[eps]/(eps^e) at t = c + eps (homogeneous, c = a/b)
		R := ZE{mult[j], new(big.Int).Set(c.Num()), new(big.Int).Set(c.Denom())}
		eqx, ndx, _, _ := constructG(R, cf, frame, order)
		for _, e := range eqx {
			if len(e.([]*big.Int)) != 0 {
				return "", "" // candidate does not divide: leave to the next stage
			}
		}
		deg0 := false
		for _, q := range ndx {
			qq := q.([]*big.Int)
			if len(qq) == 0 || qq[0].Sign() == 0 {
				deg0 = true
				break
			}
		}
		if !deg0 {
			nondegRoot = true
			desc = append(desc, "t="+c.RatString())
		}
	}
	if nondegRoot {
		return "REAL", fmt.Sprintf("frame=%v order=%v rational root %v", frame, order, desc)
	}
	return "REJ-DEG", "rational roots, all degenerate"
}

var useStage1 = true

func realize(cf *Config) (string, string) {
	if os.Getenv("REALIZE_FANOTEST") != "" { // report Fano verdict together with the full verdict
		fz := fanoQ(cf)
		v, d := realize2(cf)
		if fz {
			return "FANO+" + v, d
		}
		return v, d
	}
	if os.Getenv("REALIZE_NOFANO") == "" && fanoQ(cf) {
		return "REJ-FANO", ""
	}
	return realize2(cf)
}

func realize2(cf *Config) (string, string) {
	if useStage1 {
		np, f, o := choosePlan(cf)
		cert, g1, full1 := false, []uint64(nil), false
		if np <= 1 {
			cert, g1, full1 = stage1(cf, f, o)
		}
		if cert {
			return "CERT-EQ", ""
		}
		if np == 1 && os.Getenv("REALIZE_NOSTAGE4") == "" {
			if v, d := stage4(cf, f, o, g1, full1); v != "" {
				return v + "/4", d
			}
		}
		if np <= 1 && os.Getenv("REALIZE_STAGE3") != "" {
			if v, d := stage3(cf, f, o); v != "" {
				return v, d
			}
		}
		if np <= 1 && os.Getenv("REALIZE_NOSTAGE2") == "" {
			if v, d := stage2(cf, f, o); v != "" {
				return v, d
			}
		}
	}
	nFallback++
	return realizeExact(cf)
}

func realizeExact(cf *Config) (string, string) {
	n := cf.n
	bestN := 99
	var bestF [3]int
	var bestO []int
	for a := 0; a < n && bestN > 1; a++ {
		for b := 0; b < n && bestN > 1; b++ {
			for c := 0; c < n && bestN > 1; c++ {
				if a == b || a == c || b == c {
					continue
				}
				if cf.c[a][b] == cf.c[a][c] && cf.bOf[a][cf.c[a][b]] == cf.bOf[a][cf.c[a][c]] {
					continue // a,b,c in one block
				}
				np, ord := plan(cf, [3]int{a, b, c})
				if np < bestN {
					bestN, bestF, bestO = np, [3]int{a, b, c}, ord
				}
			}
		}
	}
	if bestN >= 2 {
		return "HARD", fmt.Sprintf("params=%d", bestN)
	}
	X := make([]*Pt, n)
	zero, one := rfp(Poly{}), rfp(pint(1))
	X[bestF[0]] = &Pt{zero, zero}
	X[bestF[1]] = &Pt{one, zero}
	X[bestF[2]] = &Pt{zero, one}
	dens := []Poly{}
	nparams := 0
	clsDir := func(k int) *Pt {
		for _, bi := range cf.cblk[k] {
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				d := vsub(*X[kp[1]], *X[kp[0]])
				return &d
			}
		}
		return nil
	}
	for _, p := range bestO {
		type line struct{ P, d Pt }
		var lines []line
		for k := 0; k < cf.nc; k++ {
			bi := cf.bOf[p][k]
			if bi < 0 {
				continue
			}
			var kp []int
			for _, x := range cf.blocks[bi] {
				if X[x] != nil {
					kp = append(kp, x)
				}
			}
			if len(kp) >= 2 {
				lines = append(lines, line{*X[kp[0]], vsub(*X[kp[1]], *X[kp[0]])})
			} else if len(kp) == 1 {
				if d := clsDir(k); d != nil {
					lines = append(lines, line{*X[kp[0]], *d})
				}
			}
		}
		if len(lines) >= 2 {
			l1, l2 := lines[0], lines[1]
			den := cross(l1.d, l2.d)
			if rzero(den) {
				return "REJ-PAR", fmt.Sprintf("point %d", p)
			}
			t := rdiv(cross(vsub(l2.P, l1.P), l2.d), den)
			X[p] = &Pt{radd(l1.P[0], rmul(t, l1.d[0])), radd(l1.P[1], rmul(t, l1.d[1]))}
		} else if len(lines) == 1 {
			if nparams >= 1 {
				return "HARD", "second parameter needed"
			}
			nparams++
			s := rfp(pvar())
			l1 := lines[0]
			X[p] = &Pt{radd(l1.P[0], rmul(s, l1.d[0])), radd(l1.P[1], rmul(s, l1.d[1]))}
		} else {
			return "HARD", "free point"
		}
		dens = append(dens, X[p][0].den, X[p][1].den)
	}
	// equations
	var eqs []Poly
	addEq := func(e RF) {
		if !isZero(e.num) {
			eqs = append(eqs, e.num)
		}
		dens = append(dens, e.den)
	}
	for _, b := range cf.blocks {
		for _, q := range b[2:] {
			addEq(cross(vsub(*X[b[1]], *X[b[0]]), vsub(*X[q], *X[b[0]])))
		}
	}
	rep := make([]Pt, cf.nc)
	for k := 0; k < cf.nc; k++ {
		b0 := cf.blocks[cf.cblk[k][0]]
		rep[k] = vsub(*X[b0[1]], *X[b0[0]])
		for _, bi := range cf.cblk[k][1:] {
			b := cf.blocks[bi]
			addEq(cross(rep[k], vsub(*X[b[1]], *X[b[0]])))
		}
	}
	var nd []Poly
	for k := 0; k < cf.nc; k++ {
		for l := k + 1; l < cf.nc; l++ {
			e := cross(rep[k], rep[l])
			if rzero(e) {
				return "REJ-NDZ", fmt.Sprintf("classes %d,%d forced parallel", k, l)
			}
			nd = append(nd, e.num)
			dens = append(dens, e.den)
		}
	}
	nd = append(nd, dens...)
	if nparams == 0 {
		if len(eqs) > 0 {
			return "REJ-EQ", "constant equation"
		}
		return "REAL", "rational, no parameter"
	}
	if len(eqs) == 0 {
		return "FAMILY", "1-parameter family, no equation"
	}
	G := Poly{}
	for _, e := range eqs {
		G = pgcd(G, e)
		if deg(G) == 0 {
			return "REJ-EQ", "gcd constant"
		}
	}
	for _, q := range nd {
		for {
			g := pgcd(G, q)
			if deg(g) <= 0 {
				break
			}
			G, _ = pdivmod(G, g)
		}
		if deg(G) == 0 {
			return "REJ-DEG", "all roots degenerate"
		}
	}
	if realRootCount(G) == 0 {
		return "REJ-REAL", "G'=" + pstr(G)
	}
	return "REAL", fmt.Sprintf("frame=%v order=%v G'=%s", bestF, bestO, pstr(G))
}

// fanoQ: combinatorial obstruction.  Q = P plus the points at infinity D_k of the classes; its lines with
// >= 3 points are the blocks (plus their D_k) and the line at infinity.  In a realization Q is realized
// exactly in the real projective plane.  If four points of Q, no three on a common line of Q, have all
// three diagonal points (intersections of opposite sides) in Q and these lie on one line of Q, the
// real projective plane would contain a Fano subplane: impossible (diagonal points of a real quadrangle
// are never collinear).  Verdict REJ-FANO.
func fanoQ(cf *Config) bool {
	n, nc := cf.n, cf.nc
	T := n + nc
	B := len(cf.blocks)
	L := make([][]int, T)
	for i := range L {
		L[i] = make([]int, T)
	}
	for x := 0; x < T; x++ {
		for y := x + 1; y < T; y++ {
			id := -1
			if y < n {
				id = cf.bOf[x][cf.c[x][y]]
			} else if x < n {
				id = cf.bOf[x][y-n] // -1 if x alone in that direction (2-point line)
			} else {
				id = B
			}
			L[x][y], L[y][x] = id, id
		}
	}
	mem := make([][]int, B+1)
	for bi, b := range cf.blocks {
		mem[bi] = append(append([]int(nil), b...), n+cf.bcls[bi])
	}
	for k := 0; k < nc; k++ {
		mem[B] = append(mem[B], n+k)
	}
	meet := func(l1, l2 int) int {
		if l1 < 0 || l2 < 0 || l1 == l2 {
			return -1
		}
		for _, z := range mem[l1] {
			for _, w := range mem[l2] {
				if z == w {
					return z
				}
			}
		}
		return -1
	}
	for a := 0; a < T; a++ {
		for b := a + 1; b < T; b++ {
			ab := L[a][b]
			if ab < 0 {
				continue
			}
			for c := b + 1; c < T; c++ {
				ac, bc := L[a][c], L[b][c]
				if ac < 0 || bc < 0 || ac == ab || bc == ab {
					continue
				}
				for d := c + 1; d < T; d++ {
					ad, bd, cd := L[a][d], L[b][d], L[c][d]
					if ad < 0 || bd < 0 || cd < 0 || ad == ab || ad == ac || bd == ab || bd == bc || cd == ac || cd == bc {
						continue
					}
					e := meet(ab, cd)
					if e < 0 {
						continue
					}
					f := meet(ac, bd)
					if f < 0 {
						continue
					}
					g := meet(ad, bc)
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

func main() {
	initPrimes()
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	lo, hi := 0, 1<<30
	if len(os.Args) > 3 {
		lo, _ = strconv.Atoi(os.Args[2])
		hi, _ = strconv.Atoi(os.Args[3])
	}
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	t0 := time.Now()
	if pf := os.Getenv("REALIZE_PROF"); pf != "" {
		fp, _ := os.Create(pf)
		pprof.StartCPUProfile(fp)
		defer pprof.StopCPUProfile()
	}
	tally := map[string]int{}
	k := -1
	out := bufio.NewWriter(os.Stdout)
	type job struct {
		k    int
		line string
	}
	type res struct {
		k    int
		v, d string
	}
	jobs := make(chan job, 1000)
	results := make(chan res, 1000)
	var wg sync.WaitGroup
	workers := 4
	if os.Getenv("REALIZE_NOSTAGE1") != "" {
		useStage1 = false
	}
	if w := os.Getenv("REALIZE_WORKERS"); w != "" {
		workers, _ = strconv.Atoi(w)
	}
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := range jobs {
				cf, _ := parse(j.line)
				tt := time.Now()
				v, d := realize(cf)
				if os.Getenv("REALIZE_SLOW") != "" && time.Since(tt).Seconds() > 0.2 {
					fmt.Fprintf(os.Stderr, "slow type %d %.2fs %s %s\n", j.k, time.Since(tt).Seconds(), v, d)
				}
				results <- res{j.k, v, d}
			}
		}()
	}
	done := make(chan bool)
	go func() {
		cnt := 0
		for r := range results {
			cnt++
			tally[r.v]++
			if strings.HasPrefix(r.v, "REAL") || r.v == "FAMILY" || r.v == "HARD" {
				fmt.Fprintf(out, "type %d %s %s\n", r.k, r.v, r.d)
				out.Flush()
			}
			if cnt%20000 == 0 {
				fmt.Fprintf(os.Stderr, "progress %d %v %.1fs\n", cnt, tally, time.Since(t0).Seconds())
			}
		}
		done <- true
	}()
	for sc.Scan() {
		k++
		if k < lo || k >= hi {
			continue
		}
		jobs <- job{k, sc.Text()}
	}
	close(jobs)
	wg.Wait()
	close(results)
	<-done
	fmt.Fprintf(out, "TALLY %v  lines %d..%d  %.1fs\n", tally, lo, k+1, time.Since(t0).Seconds())
	out.Flush()
}
