# Improved lower bounds for the maximum size of Condorcet domains

Lean 4 formalization of *Improved lower bounds for the maximum size of Condorcet domains* by
Alexander Karpov, Klas Markström, Søren Riis, and Bei Zhou (`arXiv:2601.07336`), placed under
`namespace Papers.arxiv_2601_07336` in `Papers/arxiv_2601_07336/*.lean`.

## Source & Attribution

- **Title**: *Improved lower bounds for the maximum size of Condorcet domains*
- **Author(s)**: Alexander Karpov, Klas Markström, Søren Riis, Bei Zhou
- **Copyright**: Copyright © 2026 Alexander Karpov, Klas Markström, Søren Riis, Bei Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07336 (`arXiv:2601.07336`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Dependencies

The formalization builds directly on Mathlib and CSLib's canonical social-choice definitions:

- `Cslib.GameTheory.SocialChoice.Ranking` (`Ranking`, `Ranking.reverse`, `Ranking.restrict`,
  `Ranking.relabel`, `Ranking.top`, `Ranking.IsTop`, `Ranking.IsBottom`)
- `Cslib.GameTheory.SocialChoice.Profile` (`Profile`)
- `Cslib.GameTheory.SocialChoice.Majority` (`MajorityPrefers`)
- `Mathlib.Analysis.Subadditive` (`Submultiplicative.tendsto_lim`, `Submultiplicative.lim_le_rpow`)
- `Mathlib.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.{Real,NNReal,Continuity}`

## Scope & Coverage

Every mathematical definition, structural theorem, inductive-extension theorem, Section 7
proposition, Fishburn replacement inequality, and headline asymptotic theorem of
`arXiv:2601.07336` is formalized, together with kernel-verified constructive lower bounds for all
Table 1 entries (`n = 8, …, 20`), Fishburn maximum-width bounds (`g(4), …, g(9)`), and Table 4
entries `n = 21, 22`:

- **Section 2 (`Defs.lean`)**: Condorcet domains (`IsCondorcetDomain`), Sen's never-condition
  characterization (`isCondorcetDomain_iff_no_cycle`, `isCondorcetDomain_iff_forall_triple_never`),
  societal-axis never rules `iNj` (`AxisNeverRule`, `TripleAssignment`, `PartialTripleAssignment`),
  maximal/maximum/full/connected/peak-pit/maximum-width/Fishburn domains, isomorphism, duality,
  restrictions, `(k, s)`-abundance, ampleness, and copiousness.
- **Section 3 (`Defs.lean`, `Restrictions.lean`, `TableBoundsSmall.lean`)**: size functions
  `f = maxCDSize`, `g = maxPeakPitMaxWidthCDSize`, `h = maxPeakPitCDSize`, `g_w = maxWidthCDSize`,
  the inequalities `g(n) ≤ h(n) ≤ f(n)` and `g(n) ≤ g_w(n) ≤ f(n)`, exact values for `n = 1, 2, 3`,
  and constructive Fishburn lower bounds `g(4) ≥ 9` through `g(9) ≥ 488`.
- **Section 4 (`Restrictions.lean`)**: triple cardinality bound (`card_le_four_of_isCondorcetDomain`),
  copious implies ample (`isAmple_of_isCopious`), and full + copious implies maximal
  (`isMaximalCD_of_isFullCD_of_isCopious`).
- **Section 5 & Appendix A (`InductiveExtension.lean`)**: inductive extension from `n` to `n + 1`
  alternatives (`AreCompatibleOmit`, `mergeCompatibleOmit`, `IsCompletionOf`), exact characterization
  and cardinality `n - 1` of unassigned triples (`mem_unassignedTriples_mergeCompatibleOmit`,
  `ncard_unassignedTriples_mergeCompatibleOmit`), adjacent self-compatibility, and preservation of
  peak-pit structure and restrictions under completions.
- **Section 6 & Table 1 / Table 4 (`PrefixDAG.lean`, `TableBoundsSmall.lean`,
  `TableBoundsMedium.lean`, `TableBounds.lean`, `TableBoundsLarge.lean`)**: kernel-verified
  peak-pit lower bounds matching or exceeding every Table 1 entry (`n = 8..20`, with `h(20) ≥
  3,168,833 ≥ 3,155,366`) as well as Table 4 `n = 21` (`7,001,196 ≥ 6,674,931`) and `n = 22`
  (`15,473,752 ≥ 15,037,178`).
  - *Scope note on empirical supercomputer observations*: The paper's Observations 1–5
    (`main.tex:212-221, 288-322, 336-349, 520-523`), Tables 2–3 (`main.tex:577-671`), and the
    external Karpov–Slinko lower bounds for `n = 23, 24, 25` in Table 4 (`main.tex:845-847`)
    summarize multi-day exhaustive enumerations in the CDL software library and an external
    construction from Karpov–Slinko (2023); they are not exhaustively re-enumerated in Lean,
    while the constructive Table 1 lower bounds (`n = 8..20`), Fishburn bounds (`g(4)..g(9)`), and
    `n = 21, 22` bounds needed for all Section 7 asymptotic theorems are kernel-verified.
- **Section 7 (`Constructions.lean`, `Counterexamples.lean`, `Asymptotics.lean`)**:
  - Construction `S₁` (`1N3`–`3N1`), repaired maximum-width construction `S₂ᵐⁱᵈ`, and Fishburn's
    replacement scheme (`replaceDomain`, `fishburn_replacement_maxCDSize`).
  - **Proposition 1** (`main.tex:701-706`): `e(n + m) ≥ 2 e(n) e(m)` for `f`, `h`, and `g_w`
    (`supermult_maxCDSize`, `supermult_maxPeakPitCDSize`, `supermult_maxWidthCDSize`), together
    with a counterexample showing why the concatenation proof does not yield peak-pit domains for
    `g` (see `## Formalization Notes`).
  - **Proposition 2** (`main.tex:730-747`): preservation of `(k, 2^{k-1})`-abundance for `k ≤ t`
    proved for the repaired construction `S₂ᵐⁱᵈ` (`isAbundant_constructionS2Mid`), alongside
    compiling disproofs of the literal `2N3` specification of `S₂` (see `## Formalization Notes`).
  - **Proposition 3** (`main.tex:751-769`) and peak-pit growth-rate bound (`main.tex:771-772`):
    `liminf_{n → ∞} e(n)^{1/n} ≥ (2 e(k))^{1/k}` (`liminf_maxCDSize_rpow_ge`,
    `liminf_maxPeakPitCDSize_rpow_ge`, `liminf_maxWidthCDSize_rpow_ge`) and
    `2.18902 ≤ liminf_{n → ∞} h(n)^{1/n}` (`liminf_maxPeakPitCDSize_ge_paper`,
    `eventually_maxPeakPitCDSize_ge_paper_real`).
  - **Theorem 1** (`main.tex:779-787`): Fekete existence of `L = lim_{n → ∞} f(n)^{1/n}` in
    `ℝ≥0∞` with `f(k)^{1/(k-1)} ≤ L` (`exists_tendsto_maxCDSize_rpow`),
    `ENNReal.ofReal 2.198139 ≤ L` (`asymptotic_lower_bound_maxCDSize`), eventual real bound
    `2.198139 ≤ (f(n) : ℝ)^{1/n}` (`eventually_asymptotic_lower_bound_maxCDSize_real`), and the
    sharper bound `2.198632 ≤ L` from our `n = 20` domain of size `3,168,833`
    (`asymptotic_lower_bound_maxCDSize_sharp`).

## Main Declarations Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2601_07336.*`) | Module |
| :--- | :--- | :--- |
| Sen's triple characterization (`129-142`) | `isCondorcetDomain_iff_no_cycle`, `isCondorcetDomain_iff_forall_triple_never` | `Defs.lean` |
| Size functions `f, g, h, g_w` (`187-204`) | `maxCDSize`, `maxPeakPitMaxWidthCDSize`, `maxPeakPitCDSize`, `maxWidthCDSize` | `Defs.lean` |
| Triple bound & maximality (`259-266`) | `card_le_four_of_isCondorcetDomain`, `isAmple_of_isCopious`, `isMaximalCD_of_isFullCD_of_isCopious` | `Restrictions.lean` |
| Exact small values (`187-214`, Table 4) | `maxCDSize_{one,two,three}`, `maxPeakPitMaxWidthCDSize_{one,two,three}` | `Restrictions.lean` |
| Inductive extension & Alg. 1 (`365-456`, `1013-1054`) | `AreCompatibleOmit`, `mergeCompatibleOmit`, `ncard_unassignedTriples_mergeCompatibleOmit`, `isPeakPitDomain_of_isCompletionOf`, `pullback_mem_of_isCompletionOf` | `InductiveExtension.lean` |
| Fishburn bounds `g(4)..g(9)` (Table 4) | `maxPeakPitMaxWidthCDSize_{four..nine}_ge` | `TableBoundsSmall.lean` |
| Table 1 bounds `h(8)..h(20)` (`484-508`) | `maxPeakPitCDSize_{eight..twenty}_ge`, `maxCDSize_twenty_ge_paper` | `TableBounds{Small,Medium,}.lean` |
| Table 4 bounds `h(21), h(22)` (`843-844`) | `maxPeakPitCDSize_{twentyOne,twentyTwo}_ge{,_paper}` | `TableBoundsLarge.lean` |
| Construction `S₁` (`683-693`) | `assignmentS1`, `constructionS1`, `isPeakPitDomain_constructionS1`, `two_mul_ncard_le_constructionS1_empty` | `Constructions.lean` |
| Repaired construction `S₂ᵐⁱᵈ` (`695-698`) | `constructionS2Mid`, `isCondorcetDomain_constructionS2Mid`, `hasMaxWidth_constructionS2Mid` | `Constructions.lean` |
| Proposition 1 (`701-726`) | `supermult_maxCDSize`, `supermult_maxPeakPitCDSize`, `supermult_maxWidthCDSize` | `Constructions.lean` |
| Proposition 2, repaired (`730-747`) | `isAbundant_constructionS2Mid` | `Constructions.lean` |
| Fishburn replacement (`783-784`) | `replaceDomain`, `fishburn_replacement_maxCDSize` | `Constructions.lean` |
| Literal `2N3` `S₂` & peak-pit notes (`695-747`) | `not_concatFinRev_mem_constructionS2TwoN3`, `ncard_constructionS2TwoN3_fishburn3_fishburn2_le`, `not_isAbundant_constructionS2TwoN3_fishburn4`, `not_satisfiesPeakPit_of_contains_both_concats` | `Counterexamples.lean` |
| Proposition 3 (`751-769`) | `liminf_rpow_ge_of_supermult`, `liminf_{maxCDSize,maxPeakPitCDSize,maxWidthCDSize}_rpow_ge` | `Asymptotics.lean` |
| Peak-pit bound `2.18902` (`771-772`) | `liminf_maxPeakPitCDSize_ge_paper`, `eventually_maxPeakPitCDSize_ge_paper_real` | `Asymptotics.lean` |
| Theorem 1 (`779-787`) | `exists_tendsto_maxCDSize_rpow`, `asymptotic_lower_bound_maxCDSize`, `eventually_asymptotic_lower_bound_maxCDSize_real`, `asymptotic_lower_bound_maxCDSize_sharp` | `Asymptotics.lean` |
| Joint non-vacuity witnesses | `isAbundant_fishburnDomain_four`, `witness_fishburn4_joint`, `witness_inductiveExtension_joint` | `Counterexamples.lean`, `Asymptotics.lean` |

## Formalization Notes

During formalization of `arXiv:2601.07336`, we recorded four technical points in Section 7 and
verified both the literal counterexamples and the sharp repairs under standard Lean axioms:

1. **Cross-block never condition in `S₂` (`main.tex:695-698`, `main.tex:722-725`,
   `main.tex:730-747`)**: In the source text, `S₂(D₁, D₂)` is stated by assigning the never-bottom
   rule `2N3` to every cross-block triple meeting both `A` and `B`, and the proofs of
   Proposition 1 and Proposition 2 rely on `S₂(D₁, D₂)` containing all reversed concatenations
   `vu` (`u ∈ D₁`, `v ∈ D₂`). Under the standard societal axis `a₁ < a₂ < b` (`A < B`), however,
   the reversed concatenation `vu` places `b` ahead of `{a₁, a₂}`; whenever `a₁` is ranked above
   `a₂` in `u`, the restricted triple order is `b > a₁ > a₂`, which violates `2N3` (`a₂` ranked
   last). Concretely, we formalize the literal `2N3` construction as `constructionS2TwoN3` and
   prove:
   - `not_concatFinRev_mem_constructionS2TwoN3`: on `F₂` and `F₁`, the reversed concatenation `vu`
     fails `2N3` and does not lie in `S₂^{2N3}(F₂, F₁)`.
   - `ncard_constructionS2TwoN3_fishburn3_fishburn2_le`: `|S₂^{2N3}(F₃, F₂)| ≤ 14 < 16 =
     2 |F₃| |F₂|`, violating the `2 |D₁| |D₂|` lower bound.
   - `not_isAbundant_constructionS2TwoN3_fishburn4` (paired with the non-vacuity witness
     `isAbundant_fishburnDomain_four` showing `F₄` is `(k, 2^{k-1})`-abundant for all `k ≤ 4`):
     the restriction of `S₂^{2N3}(F₄, F₄)` to `{0, 1, 2, 4}` has cardinality at most `7 < 8`, so
     literal Proposition 2 fails for `t = 4`.

   *Repair*: Assigning the never-middle rules `3N2` (`b` never middle on `{a₁, a₂, b}`) and `1N2`
   (`a` never middle on `{a, b₁, b₂}`) defines `constructionS2Mid`, which is a Condorcet domain
   containing every `uv` and `vu`, preserves maximum width (`hasMaxWidth_constructionS2Mid`),
   satisfies `|S₂ᵐⁱᵈ(D₁, D₂)| ≥ 2 |D₁| |D₂|` (`two_mul_ncard_le_constructionS2Mid`), and
   satisfies Proposition 2 verbatim (`isAbundant_constructionS2Mid`).

2. **Maximum-width function `g` vs `g_w` in Proposition 1 (`main.tex:701-706`,
   `main.tex:722-725`)**: Proposition 1 is stated for `e ∈ {f, g, h}`, where `g(n)` is restricted
   to *peak-pit* domains of maximum width (`main.tex:195`), while the proof for maximum width uses
   all concatenations `uv` and `vu`. In `Counterexamples.lean`, we prove
   `not_satisfiesPeakPit_of_contains_both_concats`: whenever `|A| ≥ 2`, `D₁` is ample, and
   `B, D₂` are nonempty, no domain on `A ⊕ B` containing all `uv` and `vu` can satisfy any
   never-top or never-bottom condition on `{a₁, a₂, b}` (under any societal axis), because
   `uv` and `vu` realize all six relative positions for the endpoints/middle except never-middle on
   `b`. Accordingly, the concatenation argument establishes `g_w(n + m) ≥ 2 g_w(n) g_w(m)`
   (`supermult_maxWidthCDSize`, where `g_w` is defined at `main.tex:201`), which also aligns with
   Proposition 3 (`main.tex:756`) stating its conclusion for `e ∈ {f, h}` rather than `g`.

3. **Proposition 3 remainder case `b = 0` (`main.tex:761-766`) and Theorem 1 Fekete limit
   (`main.tex:779-787`)**: In the proof of Proposition 3, writing `n = a k + b` with `0 ≤ b < k`
   and applying `e(a k + b) ≥ 2 e(a k) e(b)` requires splitting off `b = 0` (where `e(a k) ≥
   2^{a-1} e(k)^a` already implies `2 e(n) ≥ (2 e(k))^a`, matching the `1 / 2^{1/n} → 1` factor
   handled in `liminf_rpow_ge_of_supermult`). For Theorem 1, `exists_tendsto_maxCDSize_rpow`
   derives the existence of `L = lim_{n → ∞} f(n)^{1/n}` in `ℝ≥0∞` unconditionally from our
   formalized Fishburn replacement inequality `fishburn_replacement_maxCDSize` via Mathlib's
   `Submultiplicative.tendsto_lim` applied to `u(k) = (f(k + 1) : ℝ)⁻¹` (so no external upper
   bound such as Raz's theorem is needed for limit existence), and also proves the eventual
   real-valued lower bound `eventually_asymptotic_lower_bound_maxCDSize_real`.

4. **Constructive `n = 20, 21, 22` peak-pit certificates (`main.tex:505, 771-772, 841-844`)**:
   Our kernel-verified peak-pit certificates for `n = 20, 21, 22` attain sizes `3,168,833`
   (exceeding Table 1's `3,155,366`), `7,001,196` (exceeding Table 4's `6,674,931`), and
   `15,473,752` (exceeding Table 4's `15,037,178`). In `Asymptotics.lean`, Theorem 1 is proved
   directly from the paper's bound `3,155,366^{1/19} > 2.198139` (`asymptotic_lower_bound_maxCDSize`),
   the sharper bound `3,168,833^{1/19} > 2.198632` is recorded alongside it
   (`asymptotic_lower_bound_maxCDSize_sharp`), and the paper's peak-pit asymptotic bound
   `2.18902` (`main.tex:771-772`, obtained in the paper from `24`-alternative data) is proved
   unconditionally from our `n = 22` certificate since `(2 · 15,473,752)^{1/22} > 2.190196 >
   2.18902` (`liminf_maxPeakPitCDSize_ge_paper`).
