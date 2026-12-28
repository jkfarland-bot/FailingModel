# Exact cofinal prime patterns with Goldbach failures

A pattern is a nonempty finite set $S\subseteq\mathbb Z$ with $\min S=0$. It is admissible if its residues omit a class modulo every rational prime. For two patterns $S$ and $U$, write $S\preceq U$ if $S=V-\min V$ for some nonempty subset $V\subseteq U$. A base $p$ realizes $S$ if every $p+s$ with $s\in S$ is a positive prime.

**Theorem.** Let $\mathcal F$ be any family of admissible patterns, and put $\mathcal F^*=\mathcal F\cup\{\{0\}\}$. There is a countable discretely ordered principal ideal domain $M\models\mathrm{IOpen}$ with the following properties.

1. A pattern $S$ has cofinally many bases in $M$ if and only if $S\preceq U$ for some $U\in\mathcal F^*$. Every occurrence with positive infinite base belongs to a single block of primes from the construction. The singleton pattern ensures that positive primes are cofinal, including when $\mathcal F$ is empty.
2. For every fixed positive integer $r$, cofinally many positive even elements and cofinally many positive odd elements of $M$ have no expression as a sum of at most $r$ positive primes.
3. There is a positive infinite $\omega\in M$ such that $2\omega+2k$ has no expression as a sum of two positive primes for any $k\in\mathbb Z$.

**Exact gap corollary.** For each subset $H$ of the positive even standard integers, there is such a model $M_H$ in which the positive prime pairs of gap $h$ have cofinally many lower members exactly for $h\in H$. The same spectrum holds for gaps between consecutive positive primes. For every positive standard $h\notin H$, every pair at that distance consists of standard primes. Thus each assignment of truth values to the cofinal even-gap sentences has a countable model that also satisfies all the bounded-sum failures above.

The proof modifies the residue schedule in Farland's PID construction. The entire tuple receives one fresh denominator prime, while every preceding numerator remains a unit at that prime. Relative to the integral form, adding tuple members multiplies a common nonintegral part by the number of terms. Subtracting two members of one tuple cancels that part, and a difference across stages retains it. [Farland, §§2 and 4](https://zenodo.org/records/24802900)

Glivická, Sgallová, and Šaroch prescribe cofinal progressions in PID subrings of $\mathbb Q[x]$. Their proof excludes integer differences between primes from different blocks, so choosing only two-term tuples already gives exact cofinal even-gap spectra in those rings. Appendix A places their polynomial rings outside open induction in the ring language. Berarducci and Otero also attribute cofinal twin-prime models of open induction to Moniri. Here exact gap control holds in countable open-induction PIDs together with cofinal bounded-sum failures of both parities. [Glivická, Sgallová, and Šaroch, Theorem 4.3](https://arxiv.org/html/2204.06866#S4.Thmthm3) · [Appendix A](https://arxiv.org/html/2204.06866#A1) · [Berarducci and Otero, postscript](https://matematicas.uam.es/~margarita.otero/ART/recNOI.pdf#page=14)

**Lean.** `Failing/Pattern.lean` formalizes a weaker statement with a simpler holding model: for every admissible pattern with two distinct shifts, the cofinal-pattern sentence is independent of $T$ (`Failing.FirstOrder.primePattern_independent`; twin primes in `twinPrimes_independent`). The failing PID gives the negative side through `Failing.Pid.no_sum`. The positive side uses one residue map on the Bézout tower that sends every later splitting generator $t$ to a fixed class $b_\ell$ with $b_\ell+h\not\equiv0\pmod\ell$ for each shift $h$; each $t+h$ is then prime in the polynomial ring over the previous level and a unit at every rational prime. That model has no bounded-sum failures, and the exact spectra below are not formalized. Lean also proves the refutation of inadmissible patterns below, in every model of $T$ (`Failing.FirstOrder.primePattern_refuted`), so $T$ proves a shift pattern exactly when its shifts are all equal and refutes it exactly when it is inadmissible (`primePattern_provable_iff`, `primePattern_refutable_iff`). The extension to linear forms and to progressions of primes is in [linear prime patterns](linear-prime-patterns.md).

## Tower and residue inputs

Use Farland's Bézout tower inside the hyperreals. Start with $\omega=[n\mapsto n]$. Write $A_n=\mathbb Z[G_n]$, $D_n=\mathbb Q[G_n]$, and $F_n=\operatorname{Frac}(D_n)$. Let $A=\bigcup_n A_n$, $D=\bigcup_n D_n$, and $K$ be the union of the relative real closures of the $F_n$ in the hyperreals. Alongside the integer-part and Bézout tasks, add countably many free polynomial steps. At the $e$-th of these steps, for $e\ge 1$, adjoin $y_e=\delta_e\omega^e$, with $0<\delta_e<1$ chosen to avoid the roots of nonzero polynomials over the field of real standard parts of finite elements of the preceding relative real closure. Farland's free-step lemma applies with $a=0$ and $b=\omega^e$, since $b$ is positive infinite. Dovetail the original tasks by enumerating the targets from every finite level in the enlarged tower. One can reserve one congruence class of stage indices modulo $3$ for each type of step.

All the level invariants used below are preserved by each step. The original tasks still give $D$ Bézout and ensure every element of $K$ is at finite distance from $D$. The remaining properties are that $D$ is a UFD with units $\mathbb Q^\times$, every finite element of $D$ is rational, and every element of $D$ is bounded in absolute value by a standard power of $\omega$. Each $A_n$ has $\ell$ prime for every rational prime $\ell$. Primes of $D_n$ stay prime in $D$, and $A_n\cap\ell A=\ell A_n$. Every nonzero element of $D$ has a rational multiple in $A$ that lies in none of the ideals $\ell A$. Such a multiple is called primitive here. These conclusions use the same level proofs and directed-union arguments as in Farland's construction. [Free-step lemma](https://github.com/jkfarland-bot/FailingModel/blob/f950eea76059ac3880d39b0209a897494b0a0d7d/Failing/Skel/Step.lean#L38-L41) · [Level invariants](https://github.com/jkfarland-bot/FailingModel/blob/f950eea76059ac3880d39b0209a897494b0a0d7d/Failing/Pid/Level.lean#L159-L222) · [Divisibility and primitive representatives](https://github.com/jkfarland-bot/FailingModel/blob/f950eea76059ac3880d39b0209a897494b0a0d7d/Failing/Pid/ZForm.lean#L21-L103)

We use two point-existence statements from Farland's freezing argument. They apply to the enlarged tower because their proofs use the same local step types.

- For $0\ne g\in A_n$, all sufficiently large rational primes $q$ admit a map $A_n\to\mathbb F_q$ nonzero on $g$. The induction along the tower keeps a nonzero coefficient when writing $g$ as a polynomial in a free parameter with coefficients in the previous ring. At a Bézout step one also keeps the denominator of the other generator nonzero. For large $q$, one can choose a residue for the free parameter off the roots of the resulting polynomial.
- If $t\in A_n$ is prime in $D_n$ and $t\nmid g$ there, arbitrarily large rational primes $q$ admit a map $A_n\to\mathbb F_q$ vanishing at $t$ and nonzero on $g$. This uses a closed point of $V(t)$ away from $V(g)$ in the finitely generated $\mathbb Q$-algebra $D_n$. Its number-field residue field has places of residue degree one at arbitrarily large rational primes by the Schur and Hensel argument. Excluding finitely many rational primes makes the generator values integral and the value of $g$ a unit.

Both arguments and the general lift are in [Farland, §4.3](https://zenodo.org/records/24802900), [filler points](https://github.com/jkfarland-bot/FailingModel/blob/f950eea76059ac3880d39b0209a897494b0a0d7d/Failing/Pid/Points.lean#L129-L228), and [fresh points](https://github.com/jkfarland-bot/FailingModel/blob/f950eea76059ac3880d39b0209a897494b0a0d7d/Failing/Pid/FreshPt.lean).

A map $A_n\to\mathbb F_q$ lifts to an embedding $F_n\to\mathbb Q_q$ respecting residues on $A_n$. At a free step, choose the lifting value for the free variable in its required residue disc and transcendental over the countable image of the preceding field. At a Bézout step $au+bv=1$, at least one of the prescribed residues of $a,b$ is nonzero. If $b$ is a unit, choose a generic lift of $u$ and solve for $v$. If $a$ is a unit, one can instead choose a generic lift of $v$ and solve for $u$. The embedding extends further to $D$. After level $n$ it suffices at each Bézout step to choose a generic image for one free parameter and solve the relation in $\mathbb Q_q$. At each free polynomial step, choose the image in $\mathbb Z_q$. Any prescribed congruence modulo $q^2$ at such a step is also possible, since each disc modulo $q^2$ is uncountable and the algebraic elements over the preceding image form a countable set. This extension ensures $\omega$ and every $y_e$ are integral at $q$. Integrality of higher Bézout generators is required only up through a level where residues are prescribed. [Farland's lifting construction](https://github.com/jkfarland-bot/FailingModel/blob/f950eea76059ac3880d39b0209a897494b0a0d7d/Failing/Pid/Lift.lean#L287-L442)

## The schedule

Fix an enumeration of the prime associate classes of the countable domain $D$. The family $\mathcal F^*$ is nonempty and countable, so choose a surjection $u\colon\mathbb N\to\mathcal F^*$. Concatenate the lists $(u(0),\ldots,u(j))$ for $j=0,1,\ldots$. This is the sequence of patterns for the tuple stages. Every member occurs infinitely often, and each round of the schedule still reserves an ordinary freezing step for the next prime class. In particular the schedule works for finite $\mathcal F$, for the empty family, and for any infinite family of admissible patterns.

Maintain a finite set of decided rational primes, with a global embedding $\tau_q:D\to\mathbb Q_q$ for each. Maintain a finite list of frozen numerators representing distinct prime classes of $D$, all in the current $A_L$. Write $g$ for their product, with the empty product equal to $1$. The invariant is that each undecided rational prime $q$ admits a map $A_L\to\mathbb F_q$ nonzero on $g$. At $L=0$ this holds because $A_0=\mathbb Z[\omega]$ is a polynomial ring and the frozen list is empty. To decide $q$ from the current level, choose such a point and lift it to a global embedding as above. Every frozen numerator then has unit $q$-adic value.

In each round decide the least undecided prime from the current level, perform an ordinary freezing step, and perform a tuple step for the next $S$. The first action ensures that every rational prime is eventually decided.

### Ordinary freezing

Take the least prime class still unfrozen in the enumeration and choose a positive primitive representative $t\in A$. Take $n\ge L$ with $t\in A_n$. The element $t$ is prime in $D_n$. Indeed, a factorization into nonunits there would remain a factorization into nonunits in $D$, since the units of $D$ are the nonzero rationals and already units of $D_n$. Irreducibility implies primality in the UFD $D_n$. Also $t\nmid g$ in $D_n$, since the entire frozen product consists of other prime classes in $D$.

Choose a filler bound $B$ for $gt$ at level $n$. Decide every currently undecided prime $q\le B$ from the old level $L$. Choose an odd fresh prime $\ell>B$ and greater than every decided prime, with a point of $A_n$ that kills $t$ and avoids $g$. Lift it and decide $\ell$, so $v_\ell(\tau_\ell(t))>0$ and $v_\ell(\tau_\ell(t'))=0$ for every earlier frozen numerator $t'$. Freeze $t$ and set $L=n$. Every still undecided prime is larger than $B$ and therefore has a point at the new level avoiding $gt$. This step ensures every prime class of $D$ is eventually frozen.

### Tuple freezing

Take a reserved free step $A_n\subset A_{n+1}=A_n[y_e]$ strictly after the current level $L$. The indices $e$ of the successive chosen steps increase. Choose a filler bound $B$ for the old product $g$ viewed in $A_n$, and decide the still undecided primes $q\le B$ from the old level $L$. Let $C$ be the product of all now decided primes. Choose an odd fresh prime $\ell>B$ greater than all now decided primes.

Choose $a\in\mathbb Z$ by the Chinese remainder theorem such that for each decided $q$,
$$
 a\equiv \ell u_q\pmod q,\qquad
 u_q\notin\{-s\bmod q:s\in S\}.
$$
Admissibility guarantees such $u_q$. For $s\in S$, put
$$
 t_s=Cy_e+a+\ell s,\qquad p_s=\frac{t_s}{\ell}.
$$
Each $t_s$ is prime in $D_{n+1}=D_n[y_e]$, where it is linear with unit leading coefficient. The $t_s$ are pairwise nonassociate in $D$, because their leading coefficients agree, their constants are distinct, and $D^\times=\mathbb Q^\times$. They are also nonassociate to all previously frozen numerators, which lie in $D_n$. All are positive infinite in the given order.

At a decided $q$, the old embedding sends $y_e$ into $\mathbb Z_q$, so $\tau_q(t_s)$ reduces to $\ell(u_q+s)\ne0$ modulo $q$. At $\ell$, choose a point of $A_n$ avoiding $g$, lift it as far as $F_n$, and extend it at the free step with the condition
$$
 C\tau_\ell(y_e)+a\equiv \ell u_\ell\pmod{\ell^2},
 \qquad u_\ell\notin\{-s\bmod\ell:s\in S\}.
$$
This is an allowed disc because $\ell\nmid C$. Now $v_\ell(\tau_\ell(t_s))=1$ for all $s$. Extend further and decide $\ell$.

For each still undecided prime $q$, there is a point at level $n$ avoiding $g$, because $q>B$. Extend it to $A_{n+1}$ by assigning the free variable $y_e$ the residue $C^{-1}(\ell u_q-a)$, with $u_q$ avoiding the forbidden classes as before. All $t_s$ are then nonzero. Freeze the entire group of $t_s$ and set $L=n+1$. This proves the invariant for the new product $g\prod_{s\in S} t_s$. The finite pruning before choosing $C$ is what allows this argument to use points from the enlarged level $n$ even when residue points from the old level cannot be extended through intermediate Bézout steps.

For the polynomial rung, the same tuple step extends a point of the old level by assigning residues to new indeterminates. Every such point extends through the intermediate polynomial steps. In the Bézout tower one uses the filler bound at the larger level and decides the finitely many exceptions before choosing $C$.

## The model

Every frozen numerator is a unit at all rational primes decided after its stage. Thus it has nonzero valuation only at finitely many primes. In the UFD $D$, every nonzero $f$ factors into finitely many of these numerators up to a rational unit. The rational unit also has finite valuation support, so $f$ does as well. Define
$$
 c(f)=\prod_q q^{v_q(\tau_q(f))}\in\mathbb Q_{>0},\qquad
 M=\{f\in D:\tau_q(f)\in\mathbb Z_q\text{ for all }q\}.
$$
Then $f/c(f)$ is unit-valued everywhere, and $f\in M\setminus\{0\}$ exactly when $c(f)$ is an integer. For the tuple stage, the valuations proved above and the invariant give $c(t_s)=\ell$ for every $s\in S$.

The only finite elements of $M$ are integers because its finite elements lie in $\mathbb Q$ and all the rational valuations are nonnegative there. Any $f\in D$ has a rational translate in $M$. In fact, clear the finitely many negative valuations by a positive integer $n$, so $nf\in M$. Choose $z\in\mathbb Z$ such that $\tau_q(nf)\equiv z\pmod {q^{v_q(n)}}$ for each $q\mid n$, using the Chinese remainder theorem. Then $f-z/n\in M$. Since every element of $K$ is at finite distance from $D$, it is also at finite distance from $M$. A finite hyperreal has a standard integer floor, so each element of $K$ has a floor in $M$. The same denominator clearing shows $\operatorname{Frac}(M)=\operatorname{Frac}(D)$, whose real closure in the hyperreals is $K$. Shepherdson's criterion gives open induction.

The standard positive primes $q$ are prime in $M$ because reduction at $q$ maps $M$ onto $\mathbb F_q$ with kernel $qM$. For a prime of $D$, its unit-valued rational normalization is prime in $M$. Dividing an element of $M$ in $D$ by a unit-valued prime leaves every valuation nonnegative. Every nonzero element of $M$ factors into the standard primes from $c(f)$ and the normalized $D$-primes from a factorization of $f/c(f)$ in $D$. The remaining unit of $D$ is a rational with all valuations zero, hence $\pm1$. This gives a UFD and identifies all its positive primes. Each prime class of $D$ supplies exactly one positive normalized prime, since the ratio of any two unit-valued rational normalizations has all rational valuations zero.

If $a,b\in M$ share no prime in $M$, they share no prime in $D$. For $a,b\ne0$, use the Bézout property of $D$ and clear the negative valuations of the two Bézout coefficients by a common positive integer $n$. This gives $n\in(a,b)M$. For each $q\mid n$, at least one of $\tau_q(a),\tau_q(b)$ is a unit. The Chinese remainder theorem supplies integers $s,t$ with $\tau_q(as+bt)\equiv1\pmod {q^{v_q(n)}}$ at all such $q$. Thus $as+bt-1\in nM$ and $1\in(a,b)M$. The zero cases of the pair require only the principal ideal of the other element. Dividing a general pair by its gcd proves that $M$ is Bézout. Finally, in any nonzero ideal pick an element with a minimal number of prime factors counted with multiplicity. Its gcd with any other nonzero ideal element lies in the ideal and has no fewer prime factors, so the chosen element divides every ideal element. Hence $M$ is a PID.

## Cofinality and the positive-sum obstruction

Every normalized $p_s$ from a tuple stage is a positive prime of $M$, and $p_s=p_0+s$. For fixed $S$, its occurrences use unbounded $e$. For every fixed standard $d$, if $e>d$, then $(C/\ell)\delta_e\omega^{e-d}$ is positive infinite. Therefore $p_0=(C/\ell)\delta_e\omega^e+a/\ell>\omega^d$. Tameness makes the tuple bases cofinal in $M$.

For each rational prime $\ell$, let $W_\ell\subseteq D$ be the localization of $A$ at the integers coprime to $\ell$. It is a ring containing $A$. Multiplication by an integer $m$ coprime to $\ell$ preserves membership and nonmembership in $W_\ell$. For a primitive numerator $t$, if $v_\ell(c(t))>0$ then $t/c(t)\notin W_\ell$. Indeed, if $d\,t/c(t)$ belonged to $A$ for an integer $d$ coprime to $\ell$, clearing the prime-to-$\ell$ part of the rational factor would force a multiple of $t$ by an integer coprime to $\ell$ into $\ell A$. Such an integer is invertible modulo $\ell A$ by a Bézout identity in $\mathbb Z$. Hence $t\in\ell A$, contrary to primitivity.

For a tuple numerator $t_s$, its coefficient $C$ on $y_e$ is nonzero modulo $\ell$. The free polynomial description of $A_{n+1}$ gives $t_s\notin\ell A_{n+1}$. Saturation of divisibility up the tower gives $t_s\notin\ell A$. Consequently $p_s=t_s/\ell\notin W_\ell$. In either type of freezing step, every earlier normalized prime lies in $W_\ell$ for the fresh prime $\ell$, since its numerator was a unit at $\ell$ and the normalization factor has valuation zero there. Standard primes also lie in $W_\ell$.

Suppose that a sum of at most $r$ positive primes belongs to $A$ and has at least one nonstandard term. Let $\ell$ be the fresh prime of the latest freezing step represented among its terms, and let $m$ be the number of those terms from that step. At an ordinary step, their contribution is $m$ times the unique positive normalized prime of that class. At a tuple step, their contribution is $mp_0+\sum_{j=1}^m s_j$ for $s_j\in S$. If $\ell>r$, then $1\le m\le r$ and $m$ is coprime to $\ell$. In either case the contribution lies outside $W_\ell$, while all the earlier and standard summands lie inside $W_\ell$. This contradicts membership of the total in $A$.

The fresh primes increase with the freezing steps. If the latest step represented in a sum in $A$ has fresh prime $\ell\le r$, all earlier represented steps have fresh primes at most $r$ as well. These steps form a finite initial segment, and each contains finitely many classes. Thus every sum in $A$ with at most $r$ positive prime summands is bounded by $r$ times the maximum of $\omega$ and the positive normalized primes from that segment. Every $\tau_q$ sends $\omega$ into $\mathbb Z_q$, so $\mathbb Z[\omega]\subseteq M\cap A$. The members of the cofinal families $2\omega^d$ and $2\omega^d+1$ above this bound give the even and odd failures. For $r=2$, every fresh prime is larger than $r$, so a sum in $A$ with two positive prime terms has both terms standard. This excludes binary representations of every $2\omega+2k$.

## Exact patterns and gaps

Consider the positive infinite primes of $M$, grouped by the freezing step of their prime class in $D$. Every such prime belongs to one step, by exhaustion of the prime classes and uniqueness of positive normalization. Each ordinary step contributes a singleton. Each tuple step contributes the translate $p_0+U$ of its assigned pattern $U$.

**Block isolation.** Let $p$ and $q$ be positive infinite primes from different steps. Use the fresh prime $\ell$ of the later step, and label the primes so that $q$ comes from that step. The earlier prime $p$ lies in $W_\ell$, while $q$ lies outside $W_\ell$. If $q-p\in A$, then $q=(q-p)+p\in W_\ell$, a contradiction. For primes from one tuple step, their differences are standard integers. Thus the equivalence classes on the positive infinite primes under differing by a standard integer are precisely the blocks of the construction.

If a pattern $S$ occurs with positive infinite base $p$, all the primes $p+s$ lie in one block by block isolation. Write the block as $p_0+U$, taking $U=\{0\}$ for a singleton. Then $p+S=p_0+V$ for a nonempty subset $V\subseteq U$. Since $\min S=0$, it follows that $S=V-\min V$. Conversely, if $S=V-\min V$ for some $V\subseteq U\in\mathcal F^*$, every tuple stage for $U$ gives an occurrence of $S$ at $p_0+\min V$. Those bases are cofinal. Any cofinal family of bases contains a positive infinite base since $\omega\in M$. This proves the asserted exact spectrum. $\square$

This characterizes the possible cofinal pattern families of open-induction domains with cofinal positive primes. Such a family contains $\{0\}$ and is closed under normalized nonempty subsets, since translating bases by a fixed offset preserves cofinality. To see that each member is admissible, take a standard rational prime $q$ and any $x\ge0$. If no $a\ge0$ satisfied $qa\le x<q(a+1)$, the open formula $qn\le x$ would hold at zero and be preserved by successor. Open induction would give $q(x+1)\le x$, a contradiction. Thus $0\le x-qa<q$, and discreteness makes the remainder one of $0,\ldots,q-1$. If $S$ covers every residue class modulo $q$, each base $p>q$ has some $p+s$ divisible by $q$. In this factorization both $q$ and the quotient exceed $1$, so $p+s$ is composite.

Conversely, any family of admissible patterns containing $\{0\}$ and closed under normalized nonempty subsets is its own spectrum in the construction above. Taking the family of all admissible patterns gives the simultaneous cofinal pattern theorem.

For exact prime gaps take $\mathcal F=\{\{0,h\}:h\in H\}$. Each pair in this family is admissible. Its two shifts coincide modulo $2$, and they occupy at most two classes modulo any odd prime. Thus $h\in H$ gives cofinal prime pairs of gap $h$. If $h\notin H$, no pair of positive infinite primes has gap $h$. Adding a standard integer to a standard integer remains standard, so a pair of gap $h\notin H$ must have both members standard. Its lower member is then below $\omega$. This includes arbitrary odd gaps and the case $H=\varnothing$.

In this pairs-only schedule, every pair with infinite lower member $p$ and positive standard gap $h$ consists of consecutive positive primes. An intervening prime $q$ would satisfy $0<q-p<h$, so $q-p$ would be a standard integer because the finite elements of $M_H$ are standard. Block isolation would put $q$ in the same two-member block as $p$ and $p+h$, which is impossible. Consequently $H$ is also the exact cofinal spectrum of gaps between consecutive positive primes. Even taking $H$ to be the set of all positive even integers leaves every infinite positive-prime block of size at most two. For example, the admissible triple $\{0,2,6\}$ then has no occurrence with infinite base.

### First-order consequences

Let $T$ consist of open induction together with the Bézout, prime-divisor, and prime-cofinality axioms. Every $M_H$ is a model of $T$, since it is an open-induction PID and its singleton stages give cofinal primes. For each fixed positive standard $h$, the sentence

$$
G_h\;:=\;\forall b\,\exists p\,\bigl(b<p\ \land\ \operatorname{Pr}^+(p)\ \land\ \operatorname{Pr}^+(p+\underline h)\bigr)
$$

uses the ordinary first-order positive-prime predicate and the numeral $\underline h$. For every positive even $h$, $M_H\models G_h$ exactly when $h\in H$. The same equivalence holds for the sentence obtained by adding the requirement $\forall q\,((p<q\land q<p+\underline h)\to\neg\operatorname{Pr}^+(q))$ to the displayed conjunction.

Let $T_{\mathrm{fail}}$ extend $T$ by two sentences for each fixed positive integer $r$. Write $R_r(x)$ for the disjunction over $1\le j\le r$ of $\exists p_1\cdots\exists p_j\, (\bigwedge_{i=1}^{j}\operatorname{Pr}^+(p_i)\land x=p_1+\cdots+p_j)$. For each $e\in\{0,1\}$ add the sentence

$$
\forall b\,\exists x\,\bigl(b<x\ \land\ 0<x\ \land\ (\exists y\,x=2y+\underline e)\ \land\ \neg R_r(x)\bigr).
$$

Every $M_H$ models this same theory. The models realize every assignment of truth values to all the sentences $G_2,G_4,G_6,\ldots$ over $T_{\mathrm{fail}}$.

If $H\ne H'$, some $G_h$ distinguishes $M_H$ from $M_{H'}$. There are therefore continuum many pairwise elementarily inequivalent countable open-induction PIDs with the same cofinal bounded-sum failures. Their complete theories give continuum many consistent completions of $T_{\mathrm{fail}}$, the maximum in this countable language.

## Polynomial version

Use Farland’s §3 order skeleton, with the same reserved free steps $y_e=\delta_e\omega^e$ interleaved with the integer-part tasks. The finite integral forms are polynomial rings over $\mathbb Z$, so divisibility by rational primes is preserved upon adjoining further variables. The fresh and filler point arguments of §3 supply the schedule, and all the lifts now extend through free variables. The normalization, factorization, and localization arguments give an open-induction UFD with cofinal admissible tuples and the same bounded-sum failures. [Farland, §3](https://zenodo.org/records/24802900)
