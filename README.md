# Exact collision counts and generalized collision profiles for additive subtraction bracket sequences

Kim Hutchison

## Mathematical results

Let $a,\delta$ be coprime positive integers, and let $k>0$ be an integer shift. Define
$w_n=n+a\lfloor n/a\rfloor+(a+\delta)\lfloor n/\delta\rfloor$ for $n\ge0$.
A lower collision endpoint is a value $w_n$ for which $w_n+k$ is also a value of the sequence. We give an exact count of distinct lower endpoints in $[0,H)$, where $H=a(3\delta+a)$ is the designated heap period. The collision set is nonempty exactly when this count is positive.

We also give an exact count of collision starts in each index block $[ah,a(h+1))$, for every $h\ge0$. When $k=\delta$ and $a<\delta<2a$, the formula recovers the original three-region count and identifies the individual starts. In this special case, put $r=a(h+1)\bmod\delta$ and $t=\delta-a$. The block count is $r$ for $r\le t$, $t$ for $t<r<a$, and $\delta-r$ for $a\le r$. These results answer Questions 20(i) and (ii) of Larsson and Manabe. They do not address the density question in Part (iii) or claim that $H$ is the least period.

## How the count works

For a collision starting at $n$, write the second index as $n+j$. Splitting each floor at $n+j$ gives two carry bits $e,f\in\{0,1\}$: a carry occurs when adding the two remainders reaches the corresponding denominator. For each of the four bit pairs, solve $w_j=k-ae-(a+\delta)f$ for a nonnegative increment $j$. If no such $j$ exists, discard that pair. The surviving pairs specify intervals for $n\bmod a$ and $n\bmod\delta$. Counting compatible pairs of residues gives the heap-period total; counting only the starts in a chosen block gives the block formula.

The reason to use the block formula rather than a universal three-region rule is that the starts can have holes. For $(a,\delta,k)=(3,4,13)$, starts 3 and 5 collide in the block $[3,6)$, but start 4 does not: 19 and 28 are sequence values, while 27 is not.

## Sources and relation to prior work

[Larsson and Manabe, *Additive Subtraction Games*, v2, §§4 and 7](https://arxiv.org/html/2603.10414v2#S7) pose Questions 20(i) and (ii) (Q19(i) and (ii) in v1) and establish the original restricted result, which is not claimed as new here.

[Manabe, *Purely Periodic Three-move Subtraction Games*, v2 (September 16, 2026), Lemmas 12–13 and Theorem 36](https://arxiv.org/html/2609.05358v2) gives the floor-difference framework and counts collisions at the special shift $k=\delta$, obtaining $a(\delta-a)$ per heap-period in the overlapping regime. [McBee, *Universal Nimber Structure*, §3.2, Lemma 3.2](https://hexagonmath.org/pdf/2612.01256v1#page=7) excludes collisions at the three legal move shifts; that is not an arbitrary-shift count.


To the best of the author's knowledge, this work constitutes the first public presentation of these specific results.

[TrureTuring's rational collision-density result](https://www.trureturing.org/research/larsson-manabe-2026-rational-bracket-collision-density/) establishes existence and rationality of the limiting density. Its [commit-pinned Lean declaration](https://github.com/the-omega-institute/trureturing/blob/5c622ead9d0188279e054c5b89e81fedfe101f9c/D5/S3/Arith/Density/RationalBracketCollisionDensity.lean), `result : claim`, addresses that part of Q20(iii), not the finite-period count of distinct lower collision endpoints, nonemptiness characterization or pointwise generalization of the original three-region profile.

A targeted literature and source-code comparison through December 17, 2026, identified no earlier equivalent proof. The claim does not extend to Q20(iii) or to first Lean formalization.

## Formalization and verification

[Challenge.lean](Challenge.lean) states the results; [Solution.lean](Solution.lean) provides their proofs. A local Lean v4.35.0-rc2 build and axiom check passed for the six declarations selected in [comparator.json](comparator.json). Palomar verification has not yet run.

## Authorship and production

Kim Hutchison selected the problem and scope and directed the work. ChatGPT assisted with mathematical arguments, Lean proof development, review and verification materials.

## Licence

The original materials in this repository are licensed under Apache-2.0. Cited works and dependencies retain their own terms. See [NOTICE](NOTICE).
