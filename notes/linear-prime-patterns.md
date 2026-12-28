# Linear prime patterns over open induction: the congruence dichotomy

Let $T$ be the theory of this repository: discretely ordered commutative rings with open induction
and the Bézout, prime-divisor and prime-cofinality axioms, in the language of ordered rings. This
note records which cofinal prime patterns $T$ decides. Everything stated as a theorem below is
proved in Lean with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), in
`Failing/ModelsT.lean`, `Failing/Linear.lean` and `Failing/Progression.lean`. The audit is
`verification/PatternAxioms.lean`.

**Main result in one sentence.** $T$ settles a linear prime pattern only for congruence reasons. It
refutes the pattern exactly when some fixed prime $\ell$ divides one of its forms at every residue
class. Otherwise it proves the pattern only when the pattern says no more than prime cofinality.

## Patterns

A *form* is a pair $(a,c)$ with $a$ a positive integer and $c\in\mathbb Z$, standing for $ax+c$.
For a finite list $\Psi$ of forms, the sentence

$$
L(\Psi)\;:=\;\forall b\,\exists x\,\Bigl(b<x\ \land\ \bigwedge_{(a,c)\in\Psi}\operatorname{Pr}^+(\underline a\,x+\underline c)\Bigr)
$$

says that cofinally many $x$ make every form a positive prime (`linearPattern`). Shift patterns
$x,x+h_1,\dots$ are the case $a=1$ (`primePattern`, `realize_primePattern_iff_linear`). The list
$\Psi$ is *admissible* if for every prime $\ell$ some residue $r$ has $ar+c\not\equiv0\pmod\ell$
for every form (`LinAdmissible`). This is the hypothesis of Dickson's conjecture. In
$\mathbb Z$, Dickson's conjecture says $L(\Psi)$ holds for every admissible $\Psi$.

The sentence for progressions of primes has a variable difference:

$$
\mathrm{AP}_k\;:=\;\forall b\,\exists p\,\exists d\,\Bigl(b<p\ \land\ 0<d\ \land\ \bigwedge_{i<k}\operatorname{Pr}^+(p+\underline i\,d)\Bigr)
$$

(`primeAP`). In $\mathbb Z$ it holds for every $k$ by the Green–Tao theorem.

## Theorems

**1. Refutation of inadmissible patterns, in every model** (`linearPattern_refuted`,
`primePattern_refuted`). If $\Psi$ is not admissible, every model of $T$ satisfies
$\neg L(\Psi)$.

In a model $R$, one instance of open induction (on $\ell y\le x$) gives division with remainder by
a standard $\ell$: $x=\ell q+r$ with $r$ one of $0,\dots,\ell-1$ (`div_of_T`). Inadmissibility at
$\ell$ picks a form with $\ell\mid ar+c$, so $\ell$ divides $ax+c$ in $R$. A positive prime
divisible by $\ell$ is at most $\ell$ (`le_of_natCast_dvd_prime`). So every $x$ beyond a fixed
bound fails the pattern. The repository note [cofinal prime patterns](cofinal-prime-patterns.md)
gives this argument on paper for shift patterns. The Lean proof reasons inside an arbitrary
first-order model of $T$. `models_of_rings` turns a statement about every commutative ring with a
linear order that models $T$ into semantic entailment, by rebuilding the ring and the order from
the axioms (`commRingOfT`, `linearOrderOfT`, `structure_eq_of_T`).

**2. Admissible patterns hold in a model of $T$** (`linearModel_T`, `linearModel_linearPattern`,
`linearPattern_not_refutable`). If $\Psi$ is admissible, choose for each prime $\ell$ a class
$\beta_\ell$ with $a\beta_\ell+c\not\equiv0$ for every form. The residue model on the Bézout tower
sends every later splitting generator $t$ to $\beta_\ell$. Then each $at+c$ is prime in the tower
(a unit of the $\mathbb Q$-algebra times $t-(-c/a)$, `splitGen_form_prime`) and a unit at every
rational prime (`linearEv_form`), so it stays prime in the model. Together with 1:

$$
T\models\neg L(\Psi)\iff\Psi\text{ is not admissible}\qquad(\texttt{linearPattern\_refutable\_iff}).
$$

**3. The failing PID refutes every pattern with two distinct forms** (`pid_not_linearPattern`).
In the failing PID the positive nonstandard primes come one per freezing stage, and the stages are
separated by the groups $W_\ell$ of their fresh primes $\ell$. Let $(a,c)\neq(a',c')$ be two forms
and suppose $A=ax+c$ and $B=a'x+c'$ are both positive primes with $x$ large. Then
$a'A-aB=a'c-ac'$ is a standard integer. Past the finitely many primes of the stages before
$J=a+a'+1$ (`early_bound`), the fresh primes of the stages involved exceed $a$ and $a'$, so the
separation puts $A$ and $B$ in the same stage (`same_stage_of_rel`). Then $A=\pm B$, which the
two distinct forms and positivity rule out.

**4. The dichotomy.** For a list $\Psi$ with two distinct forms,

$$
T\text{ decides }L(\Psi)\iff\Psi\text{ is not admissible},
$$

and then $T$ refutes it (`linearPattern_settled_iff`, `linearPattern_independent`). For shift
patterns the classification is complete (`primePattern_provable_iff`,
`primePattern_refutable_iff`, `primePattern_settled_iff`):

- $T$ proves the pattern exactly when all its shifts are equal (it is then prime cofinality);
- $T$ refutes it exactly when it is inadmissible;
- every other shift pattern is independent of $T$.

**5. Corollaries.** Sophie Germain primes $(x,2x+1)$ are independent of $T$
(`sophieGermain_independent`). So are Cunningham chains of the first kind of every length $k\ge2$,
the forms $2^ix+2^i-1$ for $i<k$ (`cunninghamChain_independent`).

**6. Progressions of primes** (`Failing/Progression.lean`). $T$ proves $\mathrm{AP}_k$ exactly
when $k\le2$ and never refutes it (`primeAP_provable_iff`, `primeAP_not_refutable`). For every
$k\ge3$, $\mathrm{AP}_k$ is independent of $T$ (`primeAP_independent`).

- *Failing side* (`pid_no_threeAP`). Suppose $p<p+d<p+2d$ are positive primes of the failing PID
  above $\omega$. One stage holds one positive prime, so the three primes come from three distinct
  stages. Take the latest of the three stages and its fresh prime $\ell>2$. The other two primes
  lie in $W_\ell$. The latest prime is $2b-a$, $(a+c)/2$ or $2b-c$ in terms of the other two, so
  $1$ or $2$ times it lies in $W_\ell$. Since $\ell$ does not divide $1$ or $2$, the prime itself
  lies in $W_\ell$, which its own stage forbids.
- *Holding side.* The shifts $0,k!,2\cdot k!,\dots,(k-1)\cdot k!$ form an admissible pattern
  (`apShifts_admissible`). For $\ell\le k$, every shift is $0$ modulo $\ell$. For $\ell>k$, the $k$
  shifts cannot cover all $\ell$ classes. Its residue model satisfies $\mathrm{AP}_k$ with
  difference $k!$ (`primeAP_of_primePattern`).

In $\mathbb Z$, three-term progressions of primes were known long before Green–Tao (van der Corput,
1939, by the circle method). Over $T$ even three terms fail in some model.

## What stays open

- **Dirichlet's theorem over $T$.** A single form $ax+c$ with $a\ge3$ and $\gcd(a,c)=1$ says that
  cofinally many primes lie in the class $c$ modulo $a$. Lean shows $T$ does not refute it
  (theorem 2), and that $T$ proves it for $a=1$ and for $a=2$ with $c$ odd
  (`linearPattern_shift_provable`, `linearPattern_odd_provable`). Argument 3 needs two distinct
  forms, so it says nothing here. Whether $T$ proves it for $a\ge3$ is open; see the next section.
- **Nonlinear forms** (Bunyakovsky's conjecture, for example $x^2+1$). Refutation by a fixed prime
  carries over unchanged, because $f(x)\equiv f(r)\pmod\ell$ for an integer polynomial $f$. The
  holding side would need $f(t)$ to stay prime in the tower, which has not been tried. For open
  induction alone, Macintyre and Marker's model of Schinzel's hypothesis covers it.
- **Patterns with several free variables or with parameters.** Binary Goldbach has the shape
  $\forall N\,\exists p\,\exists q$. It is not one of the sentences above, and the repository
  treats it separately.
- **Exact spectra.** The paper note proves exact cofinal pattern spectra and continuum many
  completions for shift patterns. Their analogues for linear forms and progressions are not
  formalized and have not been written out.

## Dirichlet's theorem over $T$: what is known and what a countermodel needs

**Prior art.** Macintyre and Marker (*Primes and their residue rings in models of open induction*,
Ann. Pure Appl. Logic, 1989, Zbl 0675.03040) build models of open induction in which all infinite
primes are congruent to $1$ modulo $4$, and others in which all are congruent to $3$ modulo $4$.
The same review lists models where Schinzel's hypothesis holds and models where every infinite even
element is a sum of two primes. If those models have cofinal primes, open induction with prime
cofinality does not prove Dirichlet's theorem for either class modulo $4$. The paper itself was not
readable here, so it is not checked whether their primes are cofinal or whether their models are
Bézout domains with the prime-divisor property, that is, models of $T$. Over $T$ the question stays
open.

**A reformulation.** Let $M$ be a PID model of $T$, so that every nonzero element is $\pm1$ times a
finite product of primes. Write $\chi$ for the nontrivial character modulo $3$. For $x\in M$ not
divisible by $3$, the residue of $x$ modulo $3$ is $\pm1$. The following are equivalent:

1. every positive nonstandard prime of $M$ is congruent to $1$ modulo $3$;
2. for every nonzero $x\in M$ not divisible by $3$,
   $x\equiv\operatorname{sign}(x)\prod_{\ell}\chi(\ell)^{v_\ell(x)}\pmod 3$, where the product
   runs over the standard primes $\ell\ne3$ and $v_\ell$ is the $\ell$-adic valuation.

For $M=\mathbb Z$, condition 2 is unique factorization. In a residue model on the Bézout tower,
condition 2 is a condition on the $\ell$-adic residue maps and the order together, an analogue for
the character modulo $3$ of the product formula. Under 1, every class $c\not\equiv1\pmod 3$ has no
prime above $\omega$, so Dirichlet's theorem for $3x+2$ fails.

**Why the existing models do not settle it.** In the residue models used here, every splitting
generator $t$ gives the primes $t-q$ for every rational $q$, and the residues of $t$ at all
standard primes are fixed at its stage. The normalized prime from $t-q$ then has residue
$(\beta_3-q)\prod_{\ell\ne3}\chi(\ell)^{-v_\ell}$ modulo $3$, where $\beta_3$ is the residue of $t$
and the valuations come from the other residues. The construction controls these only one prime
at a time. Forcing condition 2 by choosing fresh primes in a prescribed class needs, for each
prime of the tower, infinitely many fresh primes in that class at which it has a point. That is a
Chebotarev-type statement for finitely generated $\mathbb Z$-algebras, and it is not available in
Lean.

**A route that avoids residue bookkeeping.** A positive element $a^2+ab+b^2$ with $3\nmid a^2+ab+b^2$ is congruent to $1$
modulo $3$, since $a^2+ab+b^2\equiv(a-b)^2\pmod3$. Likewise an odd sum of two squares is
congruent to $1$ modulo $4$. So a model of $T$ in which every nonstandard prime is represented by
$x^2+xy+y^2$ (respectively $x^2+y^2$) refutes Dirichlet's theorem for $3x+2$ (respectively
$4x+3$). Otero (*Quadratic forms in normal open induction*, J. Symbolic Logic 58, 1993) shows
that, outside trivial cases, an element of a model of normal open induction becomes represented
by $x^2+by^2$ in some extension that is again a model. The open step is to keep $T$ (Bézout and
prime divisors) in a chain of such extensions while the new primes of each step are also made
representable.

## Prior art

As far as these searches reached, nothing here appears in print over $T$ beyond the shift-pattern
case. Over open induction alone, Macintyre and Marker already give models in which admissible
families hold (Schinzel's hypothesis) and models in which one class modulo $4$ has no infinite
prime.

- The repository note [cofinal prime patterns](cofinal-prime-patterns.md) (v1.1.0) proves on
  paper the refutation of inadmissible shift patterns and exact spectra for admissible families.
- Glivická, Sgallová and Šaroch (arXiv 2204.06866) prescribe cofinal shift tuples in PID subrings of
  $\mathbb Q[x]$, outside open induction in the ring language.
- Berarducci and Otero attribute open-induction models with cofinal twin primes to Moniri.
- Macintyre and Marker (1989) have models of open induction whose infinite primes all lie in one
  class modulo $4$, and models where Schinzel's hypothesis holds (see the previous section).
- Searches for Sophie Germain primes and progressions of primes with variable difference over open
  induction found nothing. Hetzl and Weiser (arXiv 2509.05653) study open
  induction without primes.

The texts of Macintyre–Marker and of Smith were not reachable here, so a result of this kind there
cannot be ruled out.
