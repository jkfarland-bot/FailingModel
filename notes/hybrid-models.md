# Stronger theories: Chen, Dirichlet and a single Goldbach exception over $T$

This note climbs above the theory $T$ of the repository (open induction for discretely ordered
rings, Bézout, prime divisors, cofinal primes). It adds true statements about primes to $T$ and
asks whether Goldbach then follows. It does not, even when the added statements are Chen's theorem,
Dirichlet's theorem, Bertrand's postulate and the prime $k$-tuple conjecture, or a statement that
Goldbach fails at most once.

The tool is a *hybrid* of the two residue models of the repository. The failing PID freezes every
prime of the tower at a fresh standard prime. The positive PID keeps the two summands of every
splitting step as units. The hybrid keeps chosen summands as units and freezes everything else.

## 1. The ladder and where it stops

| Theory | Split models ($\mathbb Z\oplus$ divisible) | Goldbach |
| --- | --- | --- |
| open induction, normal open induction | exist (Carl, Theorems 1–2) | fails in them (shadow obstruction) |
| $T$ | unknown | independent (repository, Lean) |
| $T$ + Dirichlet for one class $b\not\equiv\pm1 \pmod m$ | none (Theorem 1 below) | still independent (Theorem 2) |
| $T$ + Chen + Dirichlet + Bertrand + $k$-tuples | none | still independent (Theorems 2–3) |
| $I\!E_1$ | open (Carl's question) | open |
| $I\!E_2$ | none (Carl, Theorem 4) | open |

$I\!E_1$ itself stays out of reach. Wilmers (JSL 50, 1985) shows it has no recursive nonstandard
models. A Goldbach-failing split model of $I\!E_1$ would answer Carl's open question
(arXiv 1605.09222) and separate $I\!E_1$ from $I\!E_2$, which is also open. So the climb below
adds to $T$ the arithmetic facts that the known proofs about primes use, one family at a time.

## 2. Theorem 1: Dirichlet excludes split models

**Theorem 1** (Lean: `Failing.Shadow.no_infinite_prime_in_class`). Let $M$ be a discretely ordered
ring with a ring homomorphism $\varepsilon:M\to\mathbb Z$ such that $x-\varepsilon(x)$ is divisible
by every nonzero integer. Every infinite positive prime $p$ has $\varepsilon(p)=\pm1$, so
$p\equiv\pm1\pmod m$ for every nonzero $m$. In particular no infinite prime is $\equiv2\pmod5$.

*Proof.* Write $c=\varepsilon(p)$. If $c=0$ then $p=2y$; if $|c|\ge2$ then $p=c(1+y)$. Either is
a factorization into two nonunits, because the only units are $\pm1$ and $p$ is infinite. Then
$p-c$ is divisible by $m$. $\square$

This is the step of Carl's Lemma 7 that rules out split models of $I\!E_2$, isolated from the
overspill that produces the prime. Over $T$, any one instance of Dirichlet's theorem with a class
$b\not\equiv\pm1$ therefore kills the shadow obstruction (`notes/shadow-obstruction.md`). A failing
model of such a theory needs the frozen-prime mechanism of the PID instead.

## 3. The hybrid model

Fix the ordered Bézout tower $D=\bigcup_n\mathbb Q[G_n]$ of the repository (`Failing/Pid/Tower.lean`)
and a set $S$ of positive elements of the bottom level $\mathbb Q[\omega]$. Every positive infinite
$x\in D$ is split at infinitely many stages $n$: a generator $u_n=\delta_n x$ with $0<\delta_n<1$
transcendental over the previous level is adjoined, and $u_n$, $x-u_n$ are primes of $D$
(`split_stage_exists`, `Split.lean`).

**Special classes.** For every splitting stage $n$ the class of $u_n$ is special. If the target
$x_n$ is not in $S$, the class of $x_n-u_n$ is special too. Every other prime class of $D$ is
*frozen*.

**Residue maps.** For each standard prime $\ell$ choose $\tau_\ell:D\to\mathbb Q_\ell$ as in the
failing model (`Freeze.lean`), with three changes.

1. A frozen class $T_k$ gets a fresh prime $\ell_k$ and a point killing $T_k$. The point is nonzero
   on the earlier classes, as before, and also makes every special element of its level a unit.
   Special classes are never killed.
2. Filler points also make every special element of their level a unit.
3. At a splitting stage beyond a prime's decision level, $u_n$ goes to a unit, and to a unit
   different from the residue of $x_n$ whenever $x_n/2$ is $\ell$-integral (the positive model's
   rule, `PositiveLift.lean`).

Put $M_S=\{f\in D:\tau_\ell(f)\in\mathbb Z_\ell\ \forall\ell\}$. Finite valuation support holds as
in the failing model, so the residue-ring lemma makes $M_S$ a PID and an integer part of a real
closure. Hence $M_S\models T$. Every prime of $M_S$ is a standard prime, the unit-valued multiple
of a frozen class, or the unit-valued multiple of a special class. The generator $u_n$ is itself
unit-valued, and so is $x_n-u_n$ whenever $x_n\in M_S$ is even.

**Lemma A (no sum on $S$).** No $s\in S$ is a sum of two primes of $M_S$, of any signs.

*Proof.* Let $s=A+B$.

- *$A$ frozen, of class $k$.* Its fresh prime $\ell_k$ divides the denominator of $A$ over its
  primitive form, so $A\notin W_{\ell_k}$ (`nonstd_bad`), while $s\in\mathbb Z[G]\subseteq W_{\ell_k}$.
  So $B\notin W_{\ell_k}$. A standard $B$ is in $W_{\ell_k}$. A frozen $B$ of another class is
  handled by the stage order as in `no_sum`, and $B=\pm A$ gives $s\in\{0,2A\}$, which `W_two`
  excludes. Let $B$ be special, from stage $n$. If the level $n+1$ of $B$ is at most the freezing
  level of $T_k$, the freezing point makes $B$'s primitive form a unit at $\ell_k$, so
  $B\in W_{\ell_k}$. If it is larger, then $A=s-B$ involves $u_n$, so the class $T_k$ lies above
  level $n$, which contradicts its freezing level.
- *Neither frozen.* Each special prime from stage $n$ is $a u_n+b$ with $a\in\mathbb Q^\times$ and
  $b$ in level $n$, and $u_n$ is transcendental over level $n$. If $A$ and $B$ come from different
  stages, the later generator would be algebraic over the earlier levels and $s$. If one is
  standard, the same holds. If both come from stage $n$, the $u_n$ terms must cancel. Since $u_n$
  is unit-valued, its normalization is $\pm u_n$, so $\{A,B\}=\{\pm u_n,\pm(x_n-u_n)\}$ and $s=\pm x_n$.
  That forces $x_n=s\in S$, but then $x_n-u_n$ is frozen. $\square$

**Lemma B (Goldbach off $S$).** Every positive infinite even $x\in M_S$ with $x\notin S$ is a sum
of two positive primes.

*Proof.* At a splitting stage for $x$, both $u_n$ and $x-u_n$ are unit-valued: beyond a prime's
decision level by rule 3, below it by rules 1–2. Both are primes of $D$ and positive. $\square$

**Lemma C (Chen at $S$).** Let $s\in S\cap M_S$ be even and $q$ an odd prime with
$\tau_q(s)\in\mathbb Z_q^\times$. Then $s=p+q\,r$ with $p,r$ positive primes of $M_S$.

*Proof.* Use a splitting stage for the target $a=s/q\notin S$. Then $r=u_n$ is a unit-valued prime.
The partner $a-u_n=(s-qu_n)/q$ is special; it is a unit away from $q$ and has $q$-adic norm $q$, so
its normalized prime is $p=s-qu_n=(1-\delta_n)s>0$. $\square$

## 4. Theorem 2: Chen and almost-Goldbach do not give Goldbach

**Theorem 2** (Lean: `Failing/Hybrid.lean`).

(a) Take $S=\{2\omega^d:d\ge1\}$. Then $M_S\models T$, Goldbach fails at every element of
$S$ (a cofinal set), Goldbach holds at every other positive infinite even element, and every
positive infinite even element is $p+q$ or $p+qr$ with $p,q,r$ positive primes. Consequently
$$T+\text{eventual Chen}\ \nvdash\ \text{eventual Goldbach},$$
where eventual Chen is the sentence "above some threshold every even $x$ is $p+q$ or $p+qr$"
(`chen_not_entails_eventualGoldbach`; the model satisfies it with threshold $\omega$). Chen's
theorem makes the sentence true in $\mathbb Z$. The version with Chen's standard threshold $c_0$
also holds, on paper: the finite elements of $M_S$ are integers, and its standard primes are the
standard primes, so Chen's theorem covers the evens up to $\omega$.

(b) Take $S=\{2\omega\}$. Then $2\omega$ is not a sum of two primes of $M_S$, and every other
positive infinite even element is. So eventual Goldbach holds in $M_S$ (threshold $2\omega$) and
Goldbach fails:
$$T+\text{eventual Goldbach}\ \nvdash\ \text{Goldbach}$$
(`eventualGoldbach_not_entails_goldbach`), with no hypothesis. The standard exceptions of $M_S$
are those of $\mathbb Z$, so, *if Goldbach is true*, $T$ together with "Goldbach has at most one
exception" has a model where Goldbach fails, and no proof over $T$ can pass from "at most one
exception" to "no exception".

In Lean, Lemma A is `no_sum_S` (for $s\in S\cap\mathbb Z[\omega]$, positive and not an integer),
Lemma B is `hybrid_pair`, Lemma C is `hybrid_chen` (for any odd prime $q$ at which $s$ is a unit
with $s/q\notin S$; such $q$ exist by finite valuation support), and the cofinal primes are the
generators at the targets $\omega y$ (`hybrid_cofinal`).

The theorem is the model-theoretic face of the parity barrier: a prime plus a number with at most
two prime factors is available everywhere, a prime plus a prime is not.

## 5. Theorem 3: adding Dirichlet, Bertrand and $k$-tuples (paper level)

The splitting stages can carry more requirements, because each target is split infinitely often.
Index the stages of a target by a repetition counter and give each counter value a type.

- *Dirichlet.* At a stage of pair type, the residue of $u_n$ beyond the decision level is a free
  unit different from that of $x_n$. Let the counter enumerate all finite residue prescriptions
  modulo prime powers. For $(m,b)$ coprime and any $y$, a target $\omega y$ or $2\omega y$ then gives
  primes $u_n\equiv b\pmod m$ above $y$.
- *Prime $k$-tuples.* Stages of pattern type make $u_n+h$ special for $h$ in an admissible $H$, with
  residues avoiding $-H$, as in the pattern model (`Pattern.lean`). Their $u_n$-coefficients all
  have the same sign, so Lemma A's cancellation step is unaffected.
- *Bertrand.* Choose $\delta_n\in(1/3,2/3)$ at some stages; the good-extension estimate only needs
  $\delta_n$ generic. For $y\notin\frac12S$, the pair at target $2y$ has a member in $(y,2y)$. For
  $y\in\frac12 S$, use target $3y$.

None of these steps adds two specials with opposite $u_n$-coefficients whose constant terms sum
into $S$, so Lemma A and Theorem 2 survive. The resulting model satisfies $T$, Chen, Bertrand,
Dirichlet (all moduli, all coprime classes, primes in every dyadic interval above a bound), the
qualitative prime $k$-tuple conjecture with congruence conditions, and Goldbach off $S$, while
Goldbach fails on $S$. Short-interval primes $(y,y+s)$ for infinite $s$ come the same way, from
specials $y+u_n$ at targets $s$.

**Status.** Theorems 1 and 2 are in Lean (`Failing/Shadow.lean`, `Failing/Pid/HybridLift.lean`,
`HybridFreeze.lean`, `HybridSum.lean`, `Failing/Hybrid.lean`). The audit
`verification/HybridAxioms.lean` prints 25 declarations, each depending only on `propext`,
`Classical.choice` and `Quot.sound`. Theorem 3 and the standard-threshold form of Theorem 2(a) are
paper level.

## 6. Prior art

- Macintyre and Marker (*Primes and their residue rings in models of open induction*, APAL 43,
  1989) build normal models of open induction where every infinite even element is a sum of two
  primes, where Schinzel's hypothesis holds, and where the order type of the infinite primes is
  arbitrary. Their models are not stated to be Bézout, and none combines these with a failure of
  Goldbach. Their text was not readable here; this is from the zbMATH review.
- Glivická, Sgallová and Šaroch (arXiv 2204.06866) prescribe cofinal tuples of primes in PID
  subrings of $\mathbb Q[x]$ while every other nonstandard prime has no prime at standard distance.
  That is the same "keep a few, kill the rest" idea, in rings that are not models of open induction
  and with no sums of primes.
- Carl (arXiv 1605.09222) excludes split models of $I\!E_2$; Theorem 1 isolates his Dirichlet step.
- Searches for Goldbach together with Chen, Dirichlet or Bertrand over open induction found nothing.
