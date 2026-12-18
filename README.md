# Exact collision counts and generalized collision profiles for additive subtraction bracket sequences

Kim Hutchison

## Mathematical results

This joint development addresses Question 20(i) and (ii) of Larsson and Manabe's *Additive Subtraction Games* (Q19(i) and (ii) in v1). The Part (i) target is the finite-period count of distinct lower collision endpoints and a nonemptiness criterion for positive shifts in the stated domain. The Part (ii) target is a generalized collision profile with pointwise correspondence to the original three-region profile in the original regime.

The submission does not claim Q20(iii), a least-period result, or results for broader parameter classes.

## Proof structure

The candidate count uses a decomposition into compatible residue conditions, with exact correspondence to the public collision predicate. The candidate profile argument connects the generalized block count to the original profile, accounting for the original anchor convention.

## Why the block formula is needed

The arbitrary-shift formula counts lower collision endpoints, not index pairs with multiplicity. In the original primitive quadratic regime at the special shift $k=\delta$, it recovers the three-region profile and its gap interpretation.

The old contiguous interval of starts need not persist at a different shift, even in that same parameter regime. For $(a,\delta,k)=(3,4,13)$, the block of start indices $[3,6)$ has collisions at indices 3 and 5, but not at 4: their heap targets are 19, 27 and 28, and only 19 and 28 belong to the bracket image.

## Sources and relation to prior work

[Larsson and Manabe, *Additive Subtraction Games*, v2, §§4 and 7](https://arxiv.org/html/2603.10414v2#S7) pose Questions 20(i) and (ii) (Q19(i) and (ii) in v1) and establish the original restricted result, which is not claimed as new here.

[Manabe, *Purely Periodic Three-move Subtraction Games*, v2 (September 16, 2026), Lemmas 12–13 and Theorem 36](https://arxiv.org/html/2609.05358v2) gives the floor-difference framework and counts collisions at the special shift $k=\delta$, obtaining $a(\delta-a)$ per heap-period in the overlapping regime. [McBee, *Universal Nimber Structure*, §3.2, Lemma 3.2](https://hexagonmath.org/pdf/2612.01256v1#page=7) excludes collisions at the three legal move shifts; that is not an arbitrary-shift count.

For the bracket sequence specified in Question 20, the contribution here is an exact finite-period count and nonemptiness criterion for arbitrary positive heap shifts, together with a generalized block profile that recovers the original three-region case.

To the best of the author's knowledge, this work constitutes the first public presentation of these specific results.

[TrureTuring's rational collision-density result](https://www.trureturing.org/research/larsson-manabe-2026-rational-bracket-collision-density/) establishes existence and rationality of the limiting density. Its [commit-pinned Lean declaration](https://github.com/the-omega-institute/trureturing/blob/5c622ead9d0188279e054c5b89e81fedfe101f9c/D5/S3/Arith/Density/RationalBracketCollisionDensity.lean), `result : claim`, addresses that part of Q20(iii), not the finite-period count of distinct lower collision endpoints, nonemptiness characterization or pointwise generalization of the original three-region profile. Its October 29, 2026 preregistration does not establish the completed proof's first public availability.

A targeted literature and source-code comparison through December 17, 2026, identified no earlier equivalent proof. The claim does not extend to Q20(iii) or to first Lean formalization.

## Formalization and verification

The exact module-format Lean sources compiled locally with Lean v4.35.0-rc2. The Challenge and Solution printed the same types for the six selected declarations, and the Solution axiom reports contained only permitted axioms. Comparator and hosted registry verification have not yet run.

## Authorship and production

Kim Hutchison selected the problem and scope and directed the work. ChatGPT assisted with mathematical arguments, Lean proof development, review and verification materials.

## Licence

Apache-2.0 is the selected licence for original files that clear the release rights review. Cited sources and third-party dependencies retain their own terms. See NOTICE.
