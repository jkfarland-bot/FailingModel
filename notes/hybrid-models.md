# Stronger theories: Chen, Dirichlet, Dickson, ternary Goldbach and a single exception over $T$

This note climbs above the theory $T$ of the repository (open induction for discretely ordered
rings, Bézout, prime divisors, cofinal primes). It adds true statements about primes to $T$ and
asks whether Goldbach then follows. It does not, even when the added statements are Chen's theorem,
Dirichlet's theorem, Bertrand's postulate, Dickson's conjecture for linear forms (which contains the
prime $k$-tuple conjecture), ternary Goldbach, a statement that Goldbach fails at most once, or a
statement that its exceptions are lacunary at every ratio.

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
| $T$ + Chen + Bertrand + Dickson + ternary Goldbach | none | still independent (Theorem 4) |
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
also holds (Lean, §5): the finite elements of $M_S$ are integers, and its standard primes are the
standard primes, so Chen's theorem covers the evens up to $\omega$.

(b) Take $S=\{2\omega\}$. Then $2\omega$ is not a sum of two primes of $M_S$, and every other
positive infinite even element is. So eventual Goldbach holds in $M_S$ (threshold $2\omega$) and
Goldbach fails:
$$T+\text{eventual Goldbach}\ \nvdash\ \text{Goldbach}$$
(`eventualGoldbach_not_entails_goldbach`), with no hypothesis. The standard exceptions of $M_S$
are those of $\mathbb Z$, so, *if Goldbach is true*, $T$ together with "Goldbach has at most one
exception" has a model where Goldbach fails, and no proof over $T$ can pass from "at most one
exception" to "no exception" (Lean, §5, with Goldbach in $\mathbb N$ as a hypothesis).

In Lean, Lemma A is `no_sum_S` (for $s\in S\cap\mathbb Z[\omega]$, positive and not an integer),
Lemma B is `hybrid_pair`, Lemma C is `hybrid_chen` (for any odd prime $q$ at which $s$ is a unit
with $s/q\notin S$; such $q$ exist by finite valuation support), and the cofinal primes are the
generators at the targets $\omega y$ (`hybrid_cofinal`).

The theorem is the model-theoretic face of the parity barrier: a prime plus a number with at most
two prime factors is available everywhere, a prime plus a prime is not.

## 5. Theorem 3: adding Bertrand, Dirichlet and prime $k$-tuples

Let *primeAxioms* be Bertrand's postulate ("for every $y\ge1$ there is a positive prime in
$(y,2y]$"), Dirichlet's theorem for every class $b \bmod m$ with $m>1$ and $\gcd(b,m)=1$ ("above
every element there is a positive prime $p=b+mk$"), and the qualitative prime $k$-tuples
conjecture for every admissible pattern $H\ni0$ ("above every element there is $p$ with every
$p+h$, $h\in H$, a positive prime"; every admissible pattern is a shift of one containing $0$).

**Theorem 3** (Lean: `Failing/HybridMore.lean`, stage types in `Failing/Pid/HybridLift.lean`).
If $2y$ and $2y+2$ are never both in $S$, then $M_S\models T+\text{primeAxioms}$
(`hybridModel_T_prime`). Hence, with the sets of Theorem 2,
$$T+\text{primeAxioms}+\text{eventual Chen}\ \nvdash\ \text{eventual Goldbach},\qquad
T+\text{primeAxioms}+\text{eventual Goldbach}\ \nvdash\ \text{Goldbach}$$
(`prime_chen_not_entails_eventualGoldbach`, `prime_eventualGoldbach_not_entails_goldbach`), with
no hypothesis.

*Construction.* A target is split at one stage per level $M$ from its first level on. The stage
reads a *type* from the first coordinate of $M$, so every target meets every type at stages
arbitrarily far along (`typed_stage_exists_ge`).

- *Plain stages* are the stages of §3: the generator is a unit, and the partner is a unit when the
  target is even and integral. Partners are special only at plain stages, so Lemmas B and C use a
  plain stage of their target and are otherwise unchanged.
- *Dirichlet stages* of type $(m,b)$. Beyond the decision level at a prime $\ell\mid m$ the
  generator is sent to $b+mw'$ with $w'$ generic in $\mathbb Z_\ell$ (an affine image of a generic
  point is generic). So $\|(u-b)/m\|_\ell\le1$; for $\ell\nmid m$ this holds because $u$ is a unit.
  A stage beyond the decisions at the finitely many $\ell\mid m$ gives $(u-b)/m\in M_S$, that is,
  $u\equiv b\pmod m$ (`hybrid_dirichlet`). Targets $\omega y$ make these primes cofinal.
- *Pattern stages* of an admissible $H\ni0$. The generator's residue at $\ell$ avoids $-H$, every
  shift $u+h$ is special (protected below the decision level, a unit beyond it) and prime in $D$,
  so it is a positive prime of $M_S$. In Lean these are now the linear stages of §6 for the forms
  $x+h$ (`hybrid_linear`). Lemma A gains one case: if
  $r(u+h)+r'(u+h')=s\in S$, then $r+r'=0$ (otherwise $u$ lies in the lower level), so $s=r(h-h')$
  is rational; a rational element of $\mathbb Z[\omega]$ is an integer (`rat_DZω_int`), which the
  choice of $s$ excludes.
- *Bertrand* needs no new stage and no condition on $\delta_n$. For infinite $y$, split whichever of
  $2y$, $2y+2$ lies outside $S$ at a plain stage. The two summands are distinct primes, each at least
  $2$ (the model is discrete and $1$ is a unit), so the larger lies in $(y,2y]$. Finite elements of
  $M_S$ are integers (bounded elements of $D$ are rational, rational elements of $M_S$ are integers)
  and standard primes stay prime, so Mathlib's Bertrand covers finite $y$ (`hybridModel_bertrand`).

**Standard threshold and one exception** (Lean, `Failing/HybridMore.lean`). The finite part of $M_S$
is $\mathbb Z$, so statements about $\mathbb N$ transfer, entering as hypotheses, not axioms.

- `prime_chenFrom_not_entails_eventualGoldbach`: if every even $n>c$ is $p+q$ or $p+qr$ in
  $\mathbb N$ (Chen's theorem gives such a $c$), then $T+\text{primeAxioms}+$ "every even $x>c$ is
  $p+q$ or $p+qr$" $\nvdash$ eventual Goldbach.
- `atMostOne_not_entails_goldbach`: if Goldbach holds in $\mathbb N$, then
  $T+\text{primeAxioms}+\text{eventual Goldbach}+$ "Goldbach has at most one exception" $\nvdash$
  Goldbach. In the model for $\{2\omega\}$ the only exception is $2\omega$.

$k$-tuples combined with congruence conditions are now part of Theorem 4. Short-interval primes are
discussed at the end of §6.

## 6. Theorem 4: Dickson's conjecture, ternary Goldbach and lacunary exceptions

Let *dicksonAxioms* be Dickson's conjecture for linear forms: for every list $\Psi$ of forms
$ax+c$ ($a\ge1$, $c\in\mathbb Z$) that is admissible (at every prime $\ell$ some residue class
keeps every form nonzero mod $\ell$), "above every element there is $x$ with every $ax+c\in\Psi$ a
positive prime". It contains the $k$-tuples conjecture ($x+h$), Dirichlet ($mx+b$), $k$-tuples in a
fixed class (twin primes $4x+1,4x+3$), Sophie Germain primes ($x,2x+1$) and Cunningham chains. Let
*dicksonTheory* be $T+\text{primeAxioms}+\text{dicksonAxioms}$.

**Theorem 4** (Lean: `Failing/HybridDickson.lean`; linear stages in `Failing/Pid/HybridLift.lean`).

1. Every hybrid model satisfies dicksonAxioms (`hybridModel_dickson`), and so
   $M_S\models\text{dicksonTheory}$ when $2y$ and $2y+2$ are never both in $S$.
2. Under the same condition $M_S$ satisfies eventual ternary Goldbach
   (`hybridModel_eventualTernary`), and the full ternary sentence (every odd $x>5$ is a sum of three
   positive primes) if it holds in $\mathbb N$, as Helfgott proved (`hybridModel_ternary`).
3. Hence
   $$\text{dicksonTheory}+\text{eventual Chen}+\text{eventual ternary Goldbach}\ \nvdash\
   \text{eventual Goldbach}$$
   (`dickson_not_entails_eventualGoldbach`, no hypothesis), and the same with Chen's standard
   threshold and the full ternary sentence, given both in $\mathbb N$
   (`dickson_std_not_entails_eventualGoldbach`). With eventual Goldbach added, Goldbach still does
   not follow (`dickson_eventualGoldbach_not_entails_goldbach`, no hypothesis); if Goldbach holds in
   $\mathbb N$, it does not follow even with ternary Goldbach and "at most one exception" added
   (`dickson_atMostOne_not_entails_goldbach`).
4. **Lacunary exceptions.** Let $\lambda_k$ say "if $x<y$ are even, above $2$ and not sums of two
   positive primes, then $kx<y$". In $\mathbb Z$ the scheme $\{\lambda_k\}$ allows at most one
   exception (take $k=y$), so it gives eventual Goldbach (`int_lacunary_eventualGoldbach`). Over
   $T$ it does not: if Goldbach holds in $\mathbb N$, then
   $$\text{dicksonTheory}+\text{ternary Goldbach}+\text{Chen from }2+\{\lambda_k:k\in\mathbb N\}\
   \nvdash\ \text{eventual Goldbach}$$
   (`lacunary_not_entails_eventualGoldbach`). In the model for $S=\{2\omega^d\}$ the exceptions are
   exactly the $2\omega^d$, and consecutive ones differ by the infinite factor $\omega$.

*Linear stages.* The pattern stages of §5 become stages carrying a list $\Psi$ of forms that contains
$x$, has positive leading coefficients and is admissible. Beyond the decision level at $\ell$ the
generator gets a generic $\ell$-adic value whose residue keeps every form nonzero, so every
$au+c$ is a unit there; below it, $au+c$ lies in the protected set, which fresh and filler points
make a unit. Each $au+c$ is prime in $D$ (`splitGen_form_prime`) and positive because $u$ is
infinite, so it is a positive prime of $M_S$ (`hybrid_linear`). Lemma A's same-stage case becomes
$r(au+c)+r'(a'u+c')=s$: if $ra+r'a'\neq0$ then $u$ lies in the lower level; otherwise $s=rc+r'c'$
is rational, hence an integer, which the choice of $s$ excludes. The $k$-tuples of §5 are the lists
$x+h$.

*Systems without the form $x$.* A stage needs $u$ itself to be a unit, so its list must contain $x$
and stay admissible. Every admissible $\Psi$ reduces to such a list by substitution. For a prime
$\ell$, pick $r$ with every $ar+c\not\equiv0 \pmod\ell$ and put $x=\ell y+r$; the new forms
$a\ell\,y+(ar+c)$ are nonzero mod $\ell$ for every $y$, admissibility at the other primes survives
because $\ell$ is invertible there, and a pattern for the new list gives one for the old. After
doing this for every prime $\ell\le|\Psi|+1$ (`exists_good`), adding the form $y$ keeps the list
admissible: at those primes take $y\equiv1$, and at larger $\ell$ at most $|\Psi|+1$ residues are
excluded (`eligible_of_good`).

*Ternary Goldbach.* An infinite odd $x$ has $x-3$ or $x-5$ outside $S$, since they are $2y+2$ and
$2y$ for $y=(x-5)/2$. That element is even, positive and infinite, so it is a sum of two primes by
Lemma B, and $x$ is $3$ or $5$ plus that sum. Finite elements are integers, where the theorem in
$\mathbb N$ applies.

*Short-interval primes are not reached.* The model's infinite primes are the forms $au+c$ and the
partners $x-u$ of splitting generators $u=\delta_n x$, where $\delta_n\in(0,1)$ is the real chosen
generically at stage $n$ of the tower. The tower fixes $\delta_n$ before any residue choice, with no
control of its size, so nothing forces a prime into $(y,(1+1/k)y)$ for every infinite $y$; Bertrand
works only because one of $u$, $x-u$ is at least $x/2$. Two routes remain open on paper: a tower
whose $\delta_n$ lies in a window chosen by the stage type, or special elements $bx-au$ with
$b-a\delta_n\in(1,1+1/k)$ (Kronecker), which fail at primes dividing $a$ where $x$ is not a unit.

**Status.** Theorems 1–4 are in Lean (`Failing/Shadow.lean`, `Failing/Pid/HybridLift.lean`,
`HybridFreeze.lean`, `HybridSum.lean`, `Failing/Hybrid.lean`, `Failing/HybridMore.lean`,
`Failing/HybridDickson.lean`). The audit `verification/HybridAxioms.lean` prints 59 declarations,
each depending only on `propext`, `Classical.choice` and `Quot.sound`.

## 7. Prior art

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
- Kaplan and Shelah (arXiv 1601.07099) assume Dickson's conjecture in $\mathbb N$ to show that
  $\mathrm{Th}(\mathbb Z,+,1,0,\mathrm{Pr})$ is decidable. That is Dickson as a hypothesis about
  $\mathbb Z$ in a language without multiplication, not as axioms over open induction.
- Searches for Goldbach together with Chen, Dirichlet or Bertrand over open induction found nothing.
