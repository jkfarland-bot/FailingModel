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
  forms, so it says nothing here. Whether $T$ proves it for $a\ge3$ is open. Disproving it needs a
  model of $T$ whose large primes all avoid one class modulo $a$. Proving it by Euclid's argument
  needs a product of all primes below a nonstandard bound, which open induction does not supply.
- **Nonlinear forms** (Bunyakovsky's conjecture, for example $x^2+1$). Refutation by a fixed prime
  carries over unchanged, because $f(x)\equiv f(r)\pmod\ell$ for an integer polynomial $f$. The
  holding side would need $f(t)$ to stay prime in the tower, which has not been tried.
- **Patterns with several free variables or with parameters.** Binary Goldbach has the shape
  $\forall N\,\exists p\,\exists q$. It is not one of the sentences above, and the repository
  treats it separately.
- **Exact spectra.** The paper note proves exact cofinal pattern spectra and continuum many
  completions for shift patterns. Their analogues for linear forms and progressions are not
  formalized and have not been written out.

## Prior art

As far as these searches reached, nothing here appears in print beyond the shift-pattern case.

- The repository note [cofinal prime patterns](cofinal-prime-patterns.md) (v1.1.0) proves on
  paper the refutation of inadmissible shift patterns and exact spectra for admissible families.
- Glivická, Sgallová and Šaroch (arXiv 2204.06866) prescribe cofinal shift tuples in PID subrings of
  $\mathbb Q[x]$, outside open induction in the ring language.
- Berarducci and Otero attribute open-induction models with cofinal twin primes to Moniri.
- Searches for Sophie Germain primes, Dirichlet's theorem and progressions of primes with variable
  difference over open induction found nothing. Hetzl and Weiser (arXiv 2509.05653) study open
  induction without primes.

The texts of Macintyre–Marker and of Smith were not reachable here, so a result of this kind there
cannot be ruled out.
