# Eventual Goldbach over open induction

Let $T$ consist of open induction for discretely ordered rings, the Bézout axiom, the prime-divisor axiom, and prime cofinality. Write $\operatorname{Pr}^{+}(p)$ for “$p>1$ and $p$ divides one factor whenever it divides a product.” In a discretely ordered domain this is the positive-prime predicate. Write $E$ for the sentence
$$
\exists b\;\forall x\;\bigl((b<x\ \wedge\ \exists y\ (x=y+y))
 \ \longrightarrow\
 \exists p\,\exists q\,
 (\operatorname{Pr}^{+}(p)\wedge\operatorname{Pr}^{+}(q)\wedge x=p+q)\bigr).
$$

**Theorem.** $T$ proves neither $E$ nor its negation. Both truth values occur in nonstandard discretely ordered PIDs satisfying open induction and prime cofinality.

## Negative model

Use Farland’s PID $M$ and its positive infinite element $\omega$. For each positive standard integer $d$, the element $2\omega^d$ lies in $M\cap D_{\mathbb Z}$. The power bound makes these elements cofinal in $M$. If two primes sum to an element of $D_{\mathbb Z}$, Theorem 4.3 says that they are both standard or opposite. An infinite positive element can satisfy neither case, so $M\models\neg E$. A PID has the Bézout and prime-divisor properties, so $M\models T$.

### Fixed numbers of positive prime summands

Fix a standard natural number $r$. Suppose a sum of at most $r$ positive primes belongs to $D_{\mathbb Z}$ and includes a nonstandard prime. Choose the latest freezing stage $n$ represented in the sum. There is only one positive prime from that stage, so its contribution is $m\pi_n$ for $1\le m\le r$. In the additive subgroup $W_{\ell_n}$ of elements with an integral-form multiple by an integer coprime to $\ell_n$, all earlier and standard summands belong to $W_{\ell_n}$, while $\pi_n$ does not. If $\ell_n>r$, multiplication by $m$ preserves nonmembership because $m$ is coprime to $\ell_n$. The total would then lie outside $W_{\ell_n}$, contradicting membership in $D_{\mathbb Z}$.

The distinct fresh denominator primes leave only finitely many stages with $\ell_n\le r$. Every summand in a representable element of the integral form is bounded by the maximum of $\omega$ and the positive primes from those stages. The sums are bounded by $r$ times that maximum. The families $2\omega^d$ and $2\omega^d+1$ belong to $\mathbb Z[\omega]\subseteq M\cap D_{\mathbb Z}$ and are cofinal. Beyond the bound, both families lack a representation by at most $r$ positive primes. [Farland, §§3–4](https://zenodo.org/records/24802900)

Taking $r=3$ refutes the first-order ternary Goldbach sentence in $M$. The standard integers model $T$ and satisfy the sentence by Helfgott’s theorem. Ternary Goldbach is therefore independent of $T$ at the paper-proof level. [Helfgott’s ternary Goldbach proof](https://arxiv.org/abs/1312.7748)

## Positive model from Smith

Farland cites Theorem 12.1(f) and the following note in Stuart T. Smith, *Building Discretely Ordered Bezout Domains and GCD Domains*, Journal of Algebra 159 (1993), 191–239, DOI [10.1006/jabr.1993.1154](https://doi.org/10.1006/jabr.1993.1154), for a nonstandard discretely ordered PID $M^+$ satisfying open induction in which every positive infinite even element is a sum of two positive primes. An arbitrary positive infinite $b$ witnesses $E$. For any $c\in M^+$, put $y=\max(c,0)+b$, so $2y$ is positive infinite and even. A representation $2y=p+q$ has $p\ge y$ or $q\ge y$, so positive primes are cofinal. Consequently $M^+\models T+E$.

The exact wording of Smith’s original theorem and following note still needs to be checked against the primary text. The following argument supplies the same model-existence conclusion directly from the tower and residue machinery of Farland §§2 and 4.

## Direct construction of the positive model

### The ordered tower

Use Farland’s underlying ordered Bézout tower in the hyperreals. Write $A_n=\mathbb Q[G_n]$, $B_n=\mathbb Z[G_n]$, $F_n=\operatorname{Frac}(A_n)$, and $D=\bigcup_n A_n$. Keep the integer-part and Bézout tasks, starting with $G_0=\{\omega\}$. An integer-part task whose target $x$ already belongs to the current rational algebra ordinarily leaves the level unchanged. If that target is positive infinite, use the task to split $x$. Every positive infinite $x\in D$ belongs to $A_m$ at some level $m$, and the original enumeration of the relative real closure at level $m$ eventually targets $x$. At its splitting step choose a generic real $0<\delta<1$ and put $t=\delta x$. The good-extension estimate of the tower applies with offset $0$ and scale $x$. It supplies the ordinary adjacent-level invariants, including $A_{n+1}=A_n[t]$ with $t$ transcendental over $F_n$.

The two elements $t$ and $x-t$ then satisfy $0<t,x-t<x$. Both are prime in $A_n[t]$, since quotienting by either gives $A_n$. The ordinary extension steps and the Bézout extension steps preserve every old prime. Consequently $t$ and $x-t$ are prime in $D$. Inserting these additional polynomial steps preserves Farland’s arguments for $D$ being a PID, for its units being the nonzero rationals, and for the existence of an encompassing real closure $K$ whose elements are all at finite distance from $D$.

### Embeddings into the local fields

For each standard prime $\ell$, construct a compatible sequence of field embeddings $F_n\hookrightarrow\mathbb Q_\ell$. The first sends $\omega$ to a generic point in $\mathbb Z_\ell$. When a step adjoins a transcendental $t$, its image may be chosen arbitrarily in any prescribed residue class, subject to being transcendental over the countable image of $F_n$. In a Bézout step $au+bv=1$, the image of $u$ may be chosen generically and then the image of $v$ is determined by the relation. If the image of $b$ is an $\ell$-adic unit, an integral image for $u$ gives an integral image for $v$.

At every splitting step for $x$, impose the following requirement. If $x$ has integral image at an odd $\ell$, or image in $2\mathbb Z_2$ at $\ell=2$, both $t$ and $x-t$ must have unit image. Choose the image of $t$ in a residue class other than $0$ and the residue of $x$. At an odd prime at most two classes are excluded. At $2$ the requirement applies exactly when both excluded residues are $0$. These choices work for any already fixed embedding of the previous level.

To obtain finite valuation support, fix a level $N$ and finitely many additional nonzero elements of $A_N$. Include in a finite list every such element and the two summands of each splitter through level $N$. For each list member clear a standard denominator to put its numerator in $B_N$, and form the product of these nonzero numerators. Farland’s filler-point lemma applied to this product gives, for every sufficiently large prime $\ell$, an integral point at level $N$ where all numerators are nonzero modulo $\ell$. Exclude the finitely many primes dividing the chosen denominators. A generic lift of the point gives a field embedding $F_N\hookrightarrow\mathbb Q_\ell$ under which every chosen element is a unit, including both summands of every splitter through level $N$. This uses the original filler argument without adding constraints to its induction.

Enumerate $D\setminus\{0\}$ as $f_1,f_2,\ldots$. Choose increasing levels $N_j$ containing $f_1,\ldots,f_j$. Apply the finite-list argument at $N_j$ and enlarge its bound to $B_j\ge j$. For each $\ell$, take the filler point associated with the largest $j$ for which $\ell>B_j$, or choose an integral base embedding if there is no such $j$. Extend after the chosen prefix over all remaining levels using the local splitting requirement. Beyond the prefix, Bézout generators may have nonintegral images. This yields embeddings $\tau_\ell:D\to\mathbb Q_\ell$. For a fixed $i$, each $\ell>B_i$ selects an index $j\ge i$, so $\tau_\ell(f_i)$ is a unit.

### The model and its prime representations

Put $M^+=\{f\in D:\tau_\ell(f)\in\mathbb Z_\ell\text{ for every }\ell\}$. The embedding conditions are exactly those used by Farland’s general residue-ring lemma. In particular $M^+$ is a PID and a discrete integer part of $K$, so it satisfies open induction. To see the rounding step explicitly, for any $f\in D$ there is a positive standard $d$ with $df\in M^+$, because $f$ has only finitely many negative $\ell$-adic valuations. Since positive standard integers belong to $M^+$, this also shows that $\operatorname{Frac}(M^+)=\operatorname{Frac}(D)$. CRT gives $a\in\mathbb Z$ with $\tau_\ell(df)\equiv a\pmod{\ell^{v_\ell(d)}}$ at every prime dividing $d$, hence $f-a/d\in M^+$. All elements of $K$ are within finite distance of $D$, which now provides the needed integer floor. The only finite elements of $M^+$ are the standard integers because the only finite elements of $D$ are rational.

Given positive infinite even $x\in M^+$, take its scheduled splitting step and write $x=t+(x-t)$. The local condition applies at every prime because $x\in M^+$ and $x/2\in M^+$. Thus the summands are unit-valued at every prime. Each is prime in $D$ and therefore prime in $M^+$. Indeed a unit-valued element dividing $w\in M^+$ in $D$ has its cofactor in $M^+$, and the element remains a nonunit because it was already a nonunit in $D$. Both summands are positive. The element $\omega$ lies in $M^+$ by construction, so $\omega$ witnesses $E$. The argument with $2(\max(c,0)+\omega)$ gives prime cofinality. This completes the direct positive construction and the two-model proof.

## Lean implementation

- [`Tower.lean`](../Failing/Pid/Tower.lean) uses eligible idle stages to split positive infinite targets. [`Split.lean`](../Failing/Pid/Split.lean) proves that the two summands are prime in the tower union.
- [`PositiveLift.lean`](../Failing/Pid/PositiveLift.lean) carries out the local splitter choices. [`PositiveResidues.lean`](../Failing/Pid/PositiveResidues.lean) chooses the finite prefixes and proves finite valuation support.
- [`BoundedSums.lean`](../Failing/Pid/BoundedSums.lean) formalizes the cofinal counterexamples of both parities. [`FirstOrder.lean`](../Failing/FirstOrder.lean) and [`Eventual.lean`](../Failing/Eventual.lean) give the theory and its negative consequences.
- [`Positive.lean`](../Failing/Positive.lean) proves that the positive PID satisfies the theory and eventual Goldbach. `eventualGoldbach_independent` gives both semantic non-entailments. `eventualGoldbach_unprovable` carries these to any proof calculus equipped with a soundness theorem.
