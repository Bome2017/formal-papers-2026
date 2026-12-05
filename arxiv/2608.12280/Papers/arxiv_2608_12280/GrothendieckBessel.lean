module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, Mitchell A. Taylor, Peiyang
   Yu, "Grothendieck's theorem for Bessel sequences", arXiv:2608.12280,
   https://arxiv.org/abs/2608.12280v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_12280.BesselGram

import Papers.arxiv_2608_12280.CountableGram
import Papers.arxiv_2608_12280.StepPartition

/-!
# Grothendieck's Theorem for Bessel Sequences and Infinite Contraction Realizations

This module establishes the sharp Grothendieck-type $L^\infty([0, 1])$ correlation theorem for
countable Bessel sequences, its infinite Hermitian contraction matrix-entry corollary, the
pointwise measurable and almost-everywhere strongly measurable formulations on $[0, 1]$, and an
infinite-dimensional non-orthogonal Bessel witness in $\ell^2(\mathbb{N}, \mathbb{C})$ for
Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu, *Grothendieck's theorem for Bessel sequences*
(`arXiv:2608.12280v1`):

1. **Sharp Grothendieck's Theorem for Bessel Sequences**:
   Every countable Bessel sequence $\{x_j\}_{j \in \mathbb{N}}$ with Bessel bound $1$ in an inner
   product space over $\mathbb{R}$ or $\mathbb{C}$ admits a sequence $\{f_j\}_{j \in \mathbb{N}}$
   in the closed unit ball of $L^\infty([0, 1])$ with integrable pairwise correlation products
   satisfying
   $$\langle x_j, x_k \rangle_{\mathrm{paper}} = \langle x_k, x_j \rangle_{\mathbb{K}}
     = \int_0^1 f_j(t)\overline{f_k(t)}\,dt$$
   for all $j, k \in \mathbb{N}$, corresponding to the constant $K = 1$. On every nontrivial inner
   product space — as well as universally across all complex Hilbert spaces — testing a single unit
   vector proves that $K = 1$ is the least admissible positive constant.
2. **Infinite Hermitian Contraction Entry Representation**:
   Every positive continuous linear operator $G$ on $\ell^2(\mathbb{N})$ satisfying $0 \le G \le I$
   has all standard-basis matrix entries realized as $[0, 1]$ correlation integrals of functions in
   the closed unit ball of $L^\infty([0, 1])$ with optimal constant $K = 1$.
3. **Pointwise Measurable Formulations**:
   Pointwise Borel measurable and $\lambda|_{[0, 1]}$-almost-everywhere strongly measurable
   realizations on $[0, 1]$ with uniform bound $\|f_j(t)\| \le 1$, together with pointwise
   optimality of $K = 1$.
4. **Infinite-Dimensional Non-Orthogonal Bessel Witness**:
   The countably infinite, linearly independent, non-orthogonal adjacent-pair sequence
   $x_j = \frac{1}{2}(e_j + e_{j + 1})$ in $\ell^2(\mathbb{N}, \mathbb{C})$ has sharp Bessel
   bound $1$, non-vanishing superdiagonal inner products $\langle x_j, x_{j + 1} \rangle = 1/4$,
   fails orthonormality, and admits a concrete unit-ball $L^\infty([0, 1])$ correlation
   realization.

## Main declarations (`Papers.arxiv_2608_12280.InnerProductSpace`)

- **Sharp Grothendieck's theorem for Bessel sequences and $K = 1$ optimality**:
  `grothendieck_bessel_lpTop_rclike`, `grothendieck_bessel_lpTop`,
  `grothendieck_bessel_exists_const`, `one_le_of_grothendieck_bessel_const_rclike`,
  `one_le_of_grothendieck_bessel_const`, `grothendieck_bessel_const_subsingleton_vacuous`,
  `isLeast_grothendieck_bessel_const_on_space`, `isLeast_grothendieck_bessel_universal_const`.
- **Infinite $\ell^2(\mathbb{N})$ Hermitian contraction entry realization**:
  `exists_lpTop_of_isPositive_le_id_rclike`, `exists_lpTop_entry_of_isPositive_le_id_rclike`,
  `exists_lpTop_of_isPositive_le_id`, `exists_lpTop_entry_of_isPositive_le_id`,
  `exists_measurable_of_isPositive_le_id`, `isLeast_isPositive_le_id_const`.
- **Pointwise measurable and almost-everywhere strongly measurable formulations**:
  `grothendieck_bessel_measurable_rclike`, `grothendieck_bessel_measurable`,
  `grothendieck_bessel_pointwise`, `one_le_of_grothendieck_bessel_pointwise_const`,
  `isLeast_grothendieck_bessel_pointwise_const_on_space`.
- **Infinite-dimensional non-orthogonal Bessel witness**:
  `adjacentBesselSeq`, `adjacentBesselSeq_def`, `adjacentBesselSeq_apply`,
  `isBesselSeqBoundOne_adjacentBesselSeq`, `besselSequenceBoundOne_adjacentBesselSeq`,
  `isLeast_isBesselSeq_adjacentBesselSeq`, `inner_adjacentBesselSeq_self`,
  `inner_adjacentBesselSeq_succ`, `inner_adjacentBesselSeq_succ_ne_zero`,
  `not_orthonormal_adjacentBesselSeq`, `linearIndependent_adjacentBesselSeq`,
  `injective_adjacentBesselSeq`, `exists_lpTop_adjacentBesselSeq`.

## Source correspondence

From `paper.tex` (`arXiv:2608.12280v1`):

- `\label{thm:main1}` (Section 1.3, lines 141–165): `grothendieck_bessel_lpTop_rclike`,
  `grothendieck_bessel_lpTop`, `grothendieck_bessel_exists_const`,
  `one_le_of_grothendieck_bessel_const_rclike`, `one_le_of_grothendieck_bessel_const`,
  `isLeast_grothendieck_bessel_const_on_space`, `isLeast_grothendieck_bessel_universal_const`.
- `\label{Olevskii extension}` (Section 1.5, lines 176–186):
  `exists_lpTop_of_isPositive_le_id_rclike`, `exists_lpTop_entry_of_isPositive_le_id_rclike`,
  `exists_lpTop_of_isPositive_le_id`, `exists_lpTop_entry_of_isPositive_le_id`,
  `exists_measurable_of_isPositive_le_id`, `isLeast_isPositive_le_id_const`.
- `\label{eq:conclusion}` (Appendix Section 3, lines 780–875):
  `grothendieck_bessel_measurable_rclike`, `grothendieck_bessel_measurable`,
  `grothendieck_bessel_pointwise`, `one_le_of_grothendieck_bessel_pointwise_const`,
  `isLeast_grothendieck_bessel_pointwise_const_on_space`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12280

open _root_.InnerProductSpace _root_.MeasureTheory Set ContinuousLinearMap
open scoped ENNReal _root_.InnerProductSpace lp

namespace InnerProductSpace

/-! ### 1. Sharp Grothendieck's Theorem for Bessel Sequences and $K = 1$ Optimality -/

section MainTheorem

/-- **Sharp Grothendieck's theorem for Bessel sequences over `RCLike` fields**: every countable
Bessel sequence `x : ℕ → H` with Bessel bound `1` in an inner product space over an `RCLike` field
`𝕜` admits a sequence `f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc 0 1))` in the closed unit ball of
$L^\infty([0, 1]; \mathbb{K})$ with integrable pairwise correlation products realizing all inner
products `⟪x k, x j⟫_𝕜` on `[0, 1]` with constant `K = 1`. -/
theorem grothendieck_bessel_lpTop_rclike {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {x : ℕ → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      (∀ j k : ℕ, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ℕ,
        ⟪x k, x j⟫_𝕜 = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) := by
  obtain ⟨f, hf_norm, hf_int, hf_eq⟩ := countable_gram_realization_lpTop_rclike
    (isBesselSeqBoundOne_nat_iff_principalSubmatrix.mp hx)
  exact ⟨f, hf_norm, hf_int, fun j k ↦ (paperGram_apply x j k).symm.trans (hf_eq j k)⟩

/-- **Sharp Grothendieck's theorem for complex Bessel sequences**: every countable Bessel sequence
`x : ℕ → H` with Bessel bound `1` in a complex inner product space `H` admits a sequence
`f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc 0 1))` in the closed unit ball of
$L^\infty([0, 1]; \mathbb{C})$ with integrable pairwise correlation products realizing all inner
products `⟪x k, x j⟫_ℂ` on `[0, 1]` with sharp constant `K = 1`. -/
theorem grothendieck_bessel_lpTop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H} (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      (∀ j k : ℕ, IntegrableOn
        (fun t ↦ (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ℕ,
        ⟪x k, x j⟫_ℂ = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) :=
  grothendieck_bessel_lpTop_rclike (besselSequenceBoundOne_iff_isBesselSeqBoundOne.mp hx)

/-- Existential-constant formulation of Grothendieck's theorem for complex Bessel sequences:
for every Bessel sequence `x : ℕ → H` with Bessel bound `1`, there exist a positive constant
`0 < K` and a sequence in the closed unit ball of $L^\infty([0, 1]; \mathbb{C})$ whose `K`-scaled
`[0, 1]` correlation integrals equal `⟪x k, x j⟫_ℂ` for all `j, k : ℕ`. -/
theorem grothendieck_bessel_exists_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H} (hx : BesselSequenceBoundOne x) :
    ∃ K : ℝ, 0 < K ∧ ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j : ℕ, ‖f j‖ ≤ 1) ∧ ∀ j k : ℕ, ⟪x k, x j⟫_ℂ =
        (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, -, hf_eq⟩ := grothendieck_bessel_lpTop hx
  exact ⟨1, zero_lt_one, f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

private lemma exists_unit_single_isBesselSeqBoundOne {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nontrivial H] :
    ∃ x : ℕ → H, IsBesselSeqBoundOne 𝕜 x ∧ ⟪x 0, x 0⟫_𝕜 = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let u : H := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact ⟨fun j ↦ if j = 0 then u else 0, isBesselSeqBoundOne_single_iff.mpr hu_norm.le,
    by simp [inner_self_eq_norm_sq_to_K, hu_norm]⟩

/-- Optimality of `K = 1` on any nontrivial inner product space over an `RCLike` field `𝕜`: if
`0 < K` realizes every Bessel sequence `x : ℕ → H` with Bessel bound `1` via the closed unit ball
of $L^\infty([0, 1]; \mathbb{K})$ with factor `K`, then `1 ≤ K`. -/
theorem one_le_of_grothendieck_bessel_const_rclike {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Nontrivial H] {K : ℝ} (hK : 0 < K)
    (hrep : ∀ x : ℕ → H, IsBesselSeqBoundOne 𝕜 x →
      ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ, ⟪x k, x j⟫_𝕜 =
          (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) :
    1 ≤ K := by
  obtain ⟨x, hx, hx0⟩ := exists_unit_single_isBesselSeqBoundOne (𝕜 := 𝕜) (H := H)
  obtain ⟨f, hf_norm, hf_eq⟩ := hrep x hx
  exact MeasureTheory.one_le_of_unit_diag_integral_lpTop hK (hf_norm 0) (hx0.symm.trans (hf_eq 0 0))

/-- Optimality of `K = 1` on any nontrivial complex inner product space `H`: if `0 < K` realizes
every Bessel sequence `x : ℕ → H` with Bessel bound `1` via the closed unit ball of
$L^\infty([0, 1]; \mathbb{C})$ with factor `K`, then `1 ≤ K`. -/
theorem one_le_of_grothendieck_bessel_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {K : ℝ} (hK : 0 < K)
    (hrep : ∀ x : ℕ → H, BesselSequenceBoundOne x →
      ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ, ⟪x k, x j⟫_ℂ =
          (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)) :
    1 ≤ K :=
  one_le_of_grothendieck_bessel_const_rclike hK fun x hx ↦
    hrep x (besselSequenceBoundOne_iff_isBesselSeqBoundOne.mpr hx)

/-- Hypothesis sharpness of `[Nontrivial H]` in `one_le_of_grothendieck_bessel_const`: on a
subsingleton complex inner product space, every scalar `K : ℝ` (including `0 < K < 1`) satisfies
the unit-ball $L^\infty([0, 1])$ representation condition via the zero family. -/
theorem grothendieck_bessel_const_subsingleton_vacuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Subsingleton H] (K : ℝ) :
    ∀ x : ℕ → H, BesselSequenceBoundOne x →
      ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ, ⟪x k, x j⟫_ℂ =
          (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  intro x _
  refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun j k ↦ ?_⟩
  have hzero : ∫ t in Set.Icc (0 : ℝ) 1,
      ((0 : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) : ℝ → ℂ) t *
        star (((0 : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) : ℝ → ℂ) t) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))] with t ht
    rw [ht]; simp
  rw [Subsingleton.elim (x k) 0, inner_zero_left, hzero, mul_zero]

/-- On any nontrivial complex inner product space `H`, `K = 1` is the least positive constant
realizing all Bessel sequences in `H` of bound `1` via the closed unit ball of
$L^\infty([0, 1]; \mathbb{C})$. -/
theorem isLeast_grothendieck_bessel_const_on_space (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] :
    IsLeast {K : ℝ | 0 < K ∧ ∀ x : ℕ → H, BesselSequenceBoundOne x →
      ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ, ⟪x k, x j⟫_ℂ =
          (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)} 1 := by
  refine ⟨⟨zero_lt_one, fun x hx ↦ ?_⟩, fun K ⟨hK_pos, hK_rep⟩ ↦
    one_le_of_grothendieck_bessel_const hK_pos hK_rep⟩
  obtain ⟨f, hf_norm, -, hf_eq⟩ := grothendieck_bessel_lpTop hx
  exact ⟨f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

/-- Universal optimality of `K = 1` across all complex Hilbert spaces in `Type u`: `1` is the least
positive constant `K` that realizes every Bessel sequence with Bessel bound `1` in every complex
Hilbert space `H : Type u` via the closed unit ball of $L^\infty([0, 1]; \mathbb{C})$. -/
theorem isLeast_grothendieck_bessel_universal_const.{u} :
    IsLeast {K : ℝ | 0 < K ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (x : ℕ → H), BesselSequenceBoundOne x →
        ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
          ∀ j k : ℕ, ⟪x k, x j⟫_ℂ =
            (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)} 1 := by
  refine ⟨⟨zero_lt_one, fun H _ _ _ x hx ↦ ?_⟩, fun K ⟨hK_pos, hK_rep⟩ ↦ ?_⟩
  · obtain ⟨f, hf_norm, -, hf_eq⟩ := grothendieck_bessel_lpTop hx
    exact ⟨f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩
  · let v₀ : lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2 := lp.single 2 (ULift.up (0 : ℕ)) (1 : ℂ)
    have hv₀ : v₀ ≠ 0 := fun h ↦ by
      have h1 : ⟪v₀, v₀⟫_ℂ = 0 := by rw [h, inner_zero_left]
      rw [lp.inner_single_left] at h1
      simp [v₀, lp.single_apply] at h1
    have hnt : Nontrivial (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2) := ⟨⟨0, v₀, hv₀.symm⟩⟩
    exact @one_le_of_grothendieck_bessel_const (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2) _ _ hnt K
      hK_pos (hK_rep (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2))

end MainTheorem

/-! ### 2. Infinite $\ell^2(\mathbb{N})$ Hermitian Contraction Entry Realization -/

section PositiveContractionEntries

/-- For any positive operator `G : ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜)` over an `RCLike` field `𝕜` satisfying
`(id - G).IsPositive`, there exists a sequence `f` in the closed unit ball of
$L^\infty([0, 1]; \mathbb{K})$ with integrable pairwise correlation products realizing the
transposed standard-basis entries `⟪lp.single 2 k 1, G (lp.single 2 j 1)⟫_𝕜` on `[0, 1]`. -/
theorem exists_lpTop_of_isPositive_le_id_rclike {𝕜 : Type*} [RCLike 𝕜]
    {G : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) - G).IsPositive) :
    ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      (∀ j k : ℕ, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ℕ, ⟪lp.single 2 k (1 : 𝕜), G (lp.single 2 j (1 : 𝕜))⟫_𝕜 =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) :=
  countable_gram_realization_lpTop_rclike
    (principalSubmatrix_transpose_loewner_of_isPositive_le_id hG hIdG)

/-- Standard-basis entry orientation of `exists_lpTop_of_isPositive_le_id_rclike`: for any positive
operator `G : ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜)` satisfying `(id - G).IsPositive`, there exists a sequence
`f` in the closed unit ball of $L^\infty([0, 1]; \mathbb{K})$ with integrable pairwise correlation
products realizing `⟪lp.single 2 j 1, G (lp.single 2 k 1)⟫_𝕜` on `[0, 1]`. -/
theorem exists_lpTop_entry_of_isPositive_le_id_rclike {𝕜 : Type*} [RCLike 𝕜]
    {G : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) - G).IsPositive) :
    ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      (∀ j k : ℕ, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ℕ, ⟪lp.single 2 j (1 : 𝕜), G (lp.single 2 k (1 : 𝕜))⟫_𝕜 =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) :=
  countable_gram_realization_lpTop_rclike
    (principalSubmatrix_loewner_of_isPositive_le_id hG hIdG)

/-- **Infinite Hermitian contraction entry representation** (first-slot-linear Gram orientation):
for every positive operator `G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` satisfying `(id - G).IsPositive`, there
exists a sequence `f` in the closed unit ball of $L^\infty([0, 1]; \mathbb{C})$ realizing
`⟪lp.single 2 k 1, G (lp.single 2 j 1)⟫_ℂ` as `[0, 1]` correlation integrals, proved by applying
`grothendieck_bessel_lpTop` to the operator square-root Bessel realization of `G`. -/
theorem exists_lpTop_of_isPositive_le_id {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - G).IsPositive) :
    ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      ∀ j k : ℕ, ⟪lp.single 2 k (1 : ℂ), G (lp.single 2 j (1 : ℂ))⟫_ℂ =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨x, hx, hxk, -⟩ := exists_isBesselSeqBoundOne_of_isPositive_le_id hG hIdG
  obtain ⟨f, hf_norm, -, hf_eq⟩ :=
    grothendieck_bessel_lpTop (besselSequenceBoundOne_iff_isBesselSeqBoundOne.mpr hx)
  exact ⟨f, hf_norm, fun j k ↦ (hxk j k).symm.trans (hf_eq j k)⟩

/-- Standard-basis entry companion to `exists_lpTop_of_isPositive_le_id`: for every positive
operator `G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` satisfying `(id - G).IsPositive`, there exists a sequence
`f` in the closed unit ball of $L^\infty([0, 1]; \mathbb{C})$ realizing
`⟪lp.single 2 j 1, G (lp.single 2 k 1)⟫_ℂ` as `[0, 1]` correlation integrals. -/
theorem exists_lpTop_entry_of_isPositive_le_id
    {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - G).IsPositive) :
    ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      ∀ j k : ℕ, ⟪lp.single 2 j (1 : ℂ), G (lp.single 2 k (1 : ℂ))⟫_ℂ =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, -, hf_eq⟩ := exists_lpTop_entry_of_isPositive_le_id_rclike hG hIdG
  exact ⟨f, hf_norm, hf_eq⟩

/-- Pointwise Borel measurable entry representation for positive contractions `0 ≤ G ≤ I` on
`ℓ²(ℕ, ℂ)`. -/
theorem exists_measurable_of_isPositive_le_id
    {G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hG : G.IsPositive)
    (hIdG : (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - G).IsPositive) :
    ∃ f : ℕ → ℝ → ℂ, (∀ j : ℕ, Measurable (f j)) ∧ (∀ (j : ℕ) (t : ℝ), ‖f j t‖ ≤ 1) ∧
      ∀ j k : ℕ, ⟪lp.single 2 k (1 : ℂ), G (lp.single 2 j (1 : ℂ))⟫_ℂ =
        ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) :=
  countable_gram_realization_measurable
    (principalSubmatrix_transpose_loewner_of_isPositive_le_id hG hIdG)

/-- Sharpness of `K = 1` for infinite positive contractions `0 ≤ G ≤ I` on `ℓ²(ℕ, ℂ)`: `1` is the
least positive constant realizing all standard-basis matrix entries of all positive contractions on
`ℓ²(ℕ, ℂ)` via the closed unit ball of $L^\infty([0, 1]; \mathbb{C})$. -/
theorem isLeast_isPositive_le_id_const :
    IsLeast {K : ℝ | 0 < K ∧ ∀ G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      G.IsPositive → (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - G).IsPositive →
        ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
          ∀ j k : ℕ, ⟪lp.single 2 k (1 : ℂ), G (lp.single 2 j (1 : ℂ))⟫_ℂ =
            (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)} 1 := by
  refine ⟨⟨zero_lt_one, fun G hG hIdG ↦ ?_⟩, fun K ⟨hK_pos, hK_rep⟩ ↦ ?_⟩
  · obtain ⟨f, hf_norm, hf_eq⟩ := exists_lpTop_of_isPositive_le_id hG hIdG
    exact ⟨f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩
  · let I := ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    have hI_sub : (I - I).IsPositive := by rw [sub_self]; exact ContinuousLinearMap.isPositive_zero
    obtain ⟨f, hf_norm, hf_eq⟩ := hK_rep I ContinuousLinearMap.isPositive_id hI_sub
    have hdiag : (1 : ℂ) =
        (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f 0 : ℝ → ℂ) t * star ((f 0 : ℝ → ℂ) t) := by
      simpa [I, lp.inner_single_left, lp.single_apply] using hf_eq 0 0
    exact MeasureTheory.one_le_of_unit_diag_integral_lpTop hK_pos (hf_norm 0) hdiag

end PositiveContractionEntries

/-! ### 3. Pointwise Measurable and Almost-Everywhere Strongly Measurable Formulations -/

section PointwiseFormulations

/-- Pointwise Borel measurable Grothendieck theorem for Bessel sequences over an `RCLike` field
`𝕜`: every countable Bessel sequence `x : ℕ → H` with Bessel bound `1` is realized on `[0, 1]` by
Borel measurable functions `f : ℕ → ℝ → 𝕜` uniformly bounded by `1` everywhere on `ℝ`. -/
theorem grothendieck_bessel_measurable_rclike {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {x : ℕ → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    ∃ f : ℕ → ℝ → 𝕜, (∀ j : ℕ, Measurable (f j)) ∧ (∀ (j : ℕ) (t : ℝ), ‖f j t‖ ≤ 1) ∧
      ∀ j k : ℕ, ⟪x k, x j⟫_𝕜 = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) := by
  obtain ⟨f, hf_meas, hf_norm, hf_eq⟩ := countable_gram_realization_measurable_rclike
    (isBesselSeqBoundOne_nat_iff_principalSubmatrix.mp hx)
  exact ⟨f, hf_meas, hf_norm, fun j k ↦ (paperGram_apply x j k).symm.trans (hf_eq j k)⟩

/-- Pointwise Borel measurable Grothendieck theorem for complex Bessel sequences: every countable
Bessel sequence `x : ℕ → H` with Bessel bound `1` in a complex inner product space admits Borel
measurable functions `f : ℕ → ℝ → ℂ` with `‖f j t‖ ≤ 1` for all `j : ℕ` and `t : ℝ` such that
`⟪x k, x j⟫_ℂ = ∫ t in [0, 1], f j t * star (f k t)` for all `j, k : ℕ`. -/
theorem grothendieck_bessel_measurable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H} (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → ℝ → ℂ, (∀ j : ℕ, Measurable (f j)) ∧ (∀ (j : ℕ) (t : ℝ), ‖f j t‖ ≤ 1) ∧
      ∀ j k : ℕ, ⟪x k, x j⟫_ℂ = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) :=
  grothendieck_bessel_measurable_rclike (besselSequenceBoundOne_iff_isBesselSeqBoundOne.mp hx)

/-- Pointwise almost-everywhere strongly measurable Grothendieck theorem for complex Bessel
sequences on `[0, 1]`: every countable Bessel sequence `x : ℕ → H` with Bessel bound `1` in a
complex inner product space `H` admits functions `f : ℕ → ℝ → ℂ` that are almost-everywhere
strongly measurable with respect to Lebesgue measure restricted to `[0, 1]`, satisfy `‖f j t‖ ≤ 1`
for all `t ∈ [0, 1]`, and satisfy `⟪x k, x j⟫_ℂ = ∫ t in [0, 1], f j t * star (f k t)` for all
`j, k : ℕ`. -/
theorem grothendieck_bessel_pointwise {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H} (hx : BesselSequenceBoundOne x) :
    ∃ f : ℕ → ℝ → ℂ,
      (∀ j : ℕ, AEStronglyMeasurable (f j) (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      (∀ (j : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ‖f j t‖ ≤ 1) ∧
      ∀ j k : ℕ, ⟪x k, x j⟫_ℂ = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) := by
  obtain ⟨f, hf_meas, hf_norm, hf_eq⟩ := grothendieck_bessel_measurable hx
  exact ⟨f, fun j ↦ (hf_meas j).aestronglyMeasurable, fun j t _ ↦ hf_norm j t, hf_eq⟩

/-- Pointwise optimality of `K = 1` on any nontrivial complex inner product space `H`: if `0 < K`
realizes every Bessel sequence `x : ℕ → H` of bound `1` via functions `f : ℕ → ℝ → ℂ` that are
almost-everywhere strongly measurable on `[0, 1]` and pointwise bounded by `1` on `[0, 1]`, then
`1 ≤ K`. -/
theorem one_le_of_grothendieck_bessel_pointwise_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {K : ℝ} (hK : 0 < K)
    (hrep : ∀ x : ℕ → H, BesselSequenceBoundOne x →
      ∃ f : ℕ → ℝ → ℂ,
        (∀ j : ℕ, AEStronglyMeasurable (f j) (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
        (∀ (j : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ‖f j t‖ ≤ 1) ∧
        ∀ j k : ℕ, ⟪x k, x j⟫_ℂ = (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t)) :
    1 ≤ K := by
  obtain ⟨x, hx, hx0⟩ := exists_unit_single_isBesselSeqBoundOne (𝕜 := ℂ) (H := H)
  obtain ⟨f, hf_meas, hf_bound, hf_eq⟩ :=
    hrep x (besselSequenceBoundOne_iff_isBesselSeqBoundOne.mpr hx)
  exact MeasureTheory.one_le_of_unit_diag_integral_measurable hK (hf_meas 0) (hf_bound 0)
    (hx0.symm.trans (hf_eq 0 0))

/-- On any nontrivial complex inner product space `H`, `K = 1` is the least positive constant in
the pointwise almost-everywhere strongly measurable Grothendieck Bessel theorem on `[0, 1]`. -/
theorem isLeast_grothendieck_bessel_pointwise_const_on_space (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] :
    IsLeast {K : ℝ | 0 < K ∧ ∀ x : ℕ → H, BesselSequenceBoundOne x →
      ∃ f : ℕ → ℝ → ℂ,
        (∀ j : ℕ, AEStronglyMeasurable (f j) (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
        (∀ (j : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ‖f j t‖ ≤ 1) ∧
        ∀ j k : ℕ, ⟪x k, x j⟫_ℂ = (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t)} 1 := by
  refine ⟨⟨zero_lt_one, fun x hx ↦ ?_⟩, fun K ⟨hK_pos, hK_rep⟩ ↦
    one_le_of_grothendieck_bessel_pointwise_const hK_pos hK_rep⟩
  obtain ⟨f, hf_meas, hf_bound, hf_eq⟩ := grothendieck_bessel_pointwise hx
  exact ⟨f, hf_meas, hf_bound, fun j k ↦ by simpa using hf_eq j k⟩

end PointwiseFormulations

/-! ### 4. Infinite-Dimensional Non-Orthogonal Adjacent-Pair Bessel Witness -/

section AdjacentBesselWitness

/-- Countably infinite non-orthogonal Bessel sequence `j ↦ 2⁻¹ • (e_j + e_{j+1})` in
`ℓ²(ℕ, ℂ)`. -/
noncomputable def adjacentBesselSeq (j : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (2⁻¹ : ℂ) • (lp.single 2 j 1 + lp.single 2 (j + 1) 1)

/-- Definitional equation for `InnerProductSpace.adjacentBesselSeq`. -/
theorem adjacentBesselSeq_def :
    adjacentBesselSeq = fun j : ℕ ↦
      (2⁻¹ : ℂ) • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j 1 + lp.single 2 (j + 1) 1) := rfl

/-- Evaluation formula for `InnerProductSpace.adjacentBesselSeq`. -/
@[grind =] theorem adjacentBesselSeq_apply (j : ℕ) :
    adjacentBesselSeq j =
      (2⁻¹ : ℂ) • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j 1 + lp.single 2 (j + 1) 1) := rfl

private lemma inner_lp_single_one (j k : ℕ) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)⟫_ℂ = if j = k then 1 else 0 := by
  rw [lp.inner_single_left]
  by_cases hjk : j = k
  · subst hjk; simp [lp.single_apply]
  · simp [lp.single_apply, hjk]

private lemma orthonormal_lp_single_complex :
    Orthonormal ℂ (fun j : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) :=
  orthonormal_iff_ite.mpr inner_lp_single_one

private lemma inner_single_adjacentBesselSeq (n j : ℕ) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), adjacentBesselSeq j⟫_ℂ =
      (2⁻¹ : ℂ) * ((if n = j then 1 else 0) + (if n = j + 1 then 1 else 0)) := by
  rw [adjacentBesselSeq_apply, inner_smul_right, inner_add_right, inner_lp_single_one,
    inner_lp_single_one]

/-- The adjacent-pair sequence `adjacentBesselSeq` in `ℓ²(ℕ, ℂ)` satisfies
`IsBesselSeqBoundOne ℂ adjacentBesselSeq`. -/
theorem isBesselSeqBoundOne_adjacentBesselSeq : IsBesselSeqBoundOne ℂ adjacentBesselSeq := by
  rw [isBesselSeqBoundOne_iff]
  intro F c
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ j ∈ F, c j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ j ∈ F, c j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) (1 : ℂ)
  have hu : ‖u‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 :=
    (orthonormal_isBesselSeqBoundOne orthonormal_lp_single_complex) F c
  have hv : ‖v‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 :=
    ((orthonormal_isBesselSeqBoundOne orthonormal_lp_single_complex).comp_injective
      Nat.succ_injective) F c
  have hpt : ∀ j : ℕ, c j • adjacentBesselSeq j =
      (2⁻¹ : ℂ) • (c j • lp.single (E := fun _ : ℕ ↦ ℂ) 2 j 1 + c j • lp.single 2 (j + 1) 1) :=
    fun j ↦ (smul_smul _ _ _).trans ((congrArg (· • _) (mul_comm _ _)).trans
      (by rw [← smul_smul, smul_add]))
  have hsum : (∑ j ∈ F, c j • adjacentBesselSeq j) = (2⁻¹ : ℂ) • (u + v) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, ← Finset.smul_sum, Finset.sum_add_distrib]
  have htri : ‖(2⁻¹ : ℂ) • (u + v)‖ ≤ (2⁻¹ : ℝ) * (‖u‖ + ‖v‖) := by
    rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_add_le u v) (by positivity)
  have hsq : ‖(2⁻¹ : ℂ) • (u + v)‖ ^ 2 ≤ ((2⁻¹ : ℝ) * (‖u‖ + ‖v‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [hsum]; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- The adjacent-pair sequence `adjacentBesselSeq` is a countable complex Bessel sequence with
Bessel bound `1`. -/
theorem besselSequenceBoundOne_adjacentBesselSeq : BesselSequenceBoundOne adjacentBesselSeq :=
  besselSequenceBoundOne_iff_isBesselSeqBoundOne.mpr isBesselSeqBoundOne_adjacentBesselSeq

/-- Sharpness of the Bessel bound `1` for `adjacentBesselSeq`: `1` is the least real constant `B`
satisfying `IsBesselSeq ℂ adjacentBesselSeq B`. -/
theorem isLeast_isBesselSeq_adjacentBesselSeq :
    IsLeast {B : ℝ | IsBesselSeq ℂ adjacentBesselSeq B} 1 := by
  refine ⟨isBesselSeqBoundOne_adjacentBesselSeq.isBesselSeq, fun B hB ↦ ?_⟩
  by_contra! hlt
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (B / (1 - B))
  have h1B : 0 < 1 - B := sub_pos.mpr hlt
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ j ∈ Finset.range (N + 1), (1 : ℂ) • adjacentBesselSeq j
  let w : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ∑ m ∈ Finset.range N, (1 : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) (1 : ℂ)
  have hu_coord : ∀ m ∈ Finset.range N,
      ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) (1 : ℂ), u⟫_ℂ = 1 := fun m hm ↦ by
    have hmN : m < N := Finset.mem_range.mp hm
    have hm1_er : m ∈ (Finset.range (N + 1)).erase (m + 1) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    simp only [u, one_smul, inner_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega) : m + 1 ∈ _),
      ← Finset.add_sum_erase _ _ hm1_er]
    have hrest : ∑ j ∈ ((Finset.range (N + 1)).erase (m + 1)).erase m,
        ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) (1 : ℂ), adjacentBesselSeq j⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [inner_single_adjacentBesselSeq]
        simp [(Finset.mem_erase.mp hj).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm]
    rw [hrest, add_zero, inner_single_adjacentBesselSeq, inner_single_adjacentBesselSeq]
    have hne1 : m + 1 ≠ m + 1 + 1 := by omega
    have hne2 : m + 1 ≠ m := by omega
    simp only [↓reduceIte, hne1, hne2]; norm_num
  have hinner : ⟪w, u⟫_ℂ = (N : ℂ) := by
    simp only [w, one_smul, sum_inner]; rw [Finset.sum_congr rfl hu_coord]; simp
  have hw_sq : ‖w‖ ^ 2 ≤ (N : ℝ) := by
    simpa [w] using
      ((orthonormal_isBesselSeqBoundOne orthonormal_lp_single_complex).comp_injective
        Nat.succ_injective) (Finset.range N) (fun _ ↦ (1 : ℂ))
  have hu_sq : ‖u‖ ^ 2 ≤ B * ((N : ℝ) + 1) := by
    simpa [u] using hB.norm_sum_sq_le (Finset.range (N + 1)) (fun _ ↦ (1 : ℂ))
  have hcs : (N : ℝ) ≤ ‖w‖ * ‖u‖ := by
    calc (N : ℝ) = ‖(N : ℂ)‖ := by simp
      _ = ‖⟪w, u⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖w‖ * ‖u‖ := norm_inner_le_norm w u
  have hsq_le : (N : ℝ) * (N : ℝ) ≤ (N : ℝ) * (B * ((N : ℝ) + 1)) := by
    calc (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
      _ ≤ (‖w‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hcs 2
      _ = ‖w‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (N : ℝ) * (B * ((N : ℝ) + 1)) :=
        mul_le_mul hw_sq hu_sq (sq_nonneg ‖u‖) (Nat.cast_nonneg N)
  have hlin : (N : ℝ) ≤ B * ((N : ℝ) + 1) :=
    le_of_mul_le_mul_left hsq_le ((div_nonneg hB.nonneg h1B.le).trans_lt hN_gt)
  exact hN_gt.not_ge ((le_div_iff₀ h1B).mpr (by linarith))

/-- Diagonal inner product `⟪adjacentBesselSeq j, adjacentBesselSeq j⟫_ℂ = 2⁻¹`. -/
theorem inner_adjacentBesselSeq_self (j : ℕ) :
    ⟪adjacentBesselSeq j, adjacentBesselSeq j⟫_ℂ = (2⁻¹ : ℂ) := by
  have hne : j ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_self j)
  rw [adjacentBesselSeq_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_add_right, inner_lp_single_one, inner_lp_single_one, inner_lp_single_one,
    inner_lp_single_one]
  simp only [hne, hne.symm, ↓reduceIte, map_inv₀, map_ofNat]; norm_num

/-- Adjacent off-diagonal inner product
`⟪adjacentBesselSeq j, adjacentBesselSeq (j + 1)⟫_ℂ = 4⁻¹`. -/
theorem inner_adjacentBesselSeq_succ (j : ℕ) :
    ⟪adjacentBesselSeq j, adjacentBesselSeq (j + 1)⟫_ℂ = (4⁻¹ : ℂ) := by
  have hne1 : j ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_self j)
  have hne2 : j ≠ j + 1 + 1 := by omega
  have hne3 : j + 1 ≠ j + 1 + 1 := Nat.ne_of_lt (Nat.lt_succ_self (j + 1))
  rw [adjacentBesselSeq_apply, adjacentBesselSeq_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, inner_lp_single_one, inner_lp_single_one,
    inner_lp_single_one, inner_lp_single_one]
  simp only [hne1, hne2, hne3, ↓reduceIte, map_inv₀, map_ofNat]; norm_num

/-- Non-orthogonality of consecutive terms of `adjacentBesselSeq`:
`⟪adjacentBesselSeq j, adjacentBesselSeq (j + 1)⟫_ℂ ≠ 0`. -/
theorem inner_adjacentBesselSeq_succ_ne_zero (j : ℕ) :
    ⟪adjacentBesselSeq j, adjacentBesselSeq (j + 1)⟫_ℂ ≠ 0 := by
  rw [inner_adjacentBesselSeq_succ]; norm_num

/-- The Bessel sequence `adjacentBesselSeq` is not orthonormal. -/
theorem not_orthonormal_adjacentBesselSeq : ¬ Orthonormal ℂ adjacentBesselSeq := fun h ↦
  inner_adjacentBesselSeq_succ_ne_zero 0 (h.2 (Nat.ne_of_lt (Nat.lt_succ_self 0)))

/-- The infinite family `adjacentBesselSeq` is linearly independent over `ℂ`. -/
theorem linearIndependent_adjacentBesselSeq : LinearIndependent ℂ adjacentBesselSeq := by
  rw [linearIndependent_iff]
  intro g hg
  by_contra hne
  have hsupp : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let m : ℕ := g.support.max' hsupp
  have hm_mem : m ∈ g.support := Finset.max'_mem g.support hsupp
  have hinner : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) (1 : ℂ),
      Finsupp.linearCombination ℂ adjacentBesselSeq g⟫_ℂ = 0 := by rw [hg, inner_zero_right]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum] at hinner
  have heval : (∑ j ∈ g.support,
      ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) (1 : ℂ), g j • adjacentBesselSeq j⟫_ℂ) =
      g m * (2⁻¹ : ℂ) := by
    rw [Finset.sum_eq_single m]
    · rw [inner_smul_right, inner_single_adjacentBesselSeq]; simp
    · intro j hj hjm
      have hj_lt : j < m := lt_of_le_of_ne (Finset.le_max' g.support j hj) hjm
      have h1 : m + 1 ≠ j := by omega
      rw [inner_smul_right, inner_single_adjacentBesselSeq]; simp [h1, hjm.symm]
    · exact fun h ↦ (h hm_mem).elim
  rw [heval] at hinner
  exact (Finsupp.mem_support_iff.mp hm_mem) ((mul_eq_zero.mp hinner).resolve_right (by norm_num))

/-- The sequence `adjacentBesselSeq` is injective (`x_j ≠ x_k` for `j ≠ k`). -/
theorem injective_adjacentBesselSeq : Function.Injective adjacentBesselSeq :=
  linearIndependent_adjacentBesselSeq.injective

/-- Concrete unit-ball $L^\infty([0, 1]; \mathbb{C})$ realization of the non-orthogonal
infinite-dimensional Bessel sequence `adjacentBesselSeq` obtained from
`grothendieck_bessel_lpTop`. -/
theorem exists_lpTop_adjacentBesselSeq :
    ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      (∀ j k : ℕ, IntegrableOn
        (fun t ↦ (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ℕ, ⟪adjacentBesselSeq k, adjacentBesselSeq j⟫_ℂ =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) :=
  grothendieck_bessel_lpTop besselSequenceBoundOne_adjacentBesselSeq

end AdjacentBesselWitness

end InnerProductSpace

end Papers.arxiv_2608_12280
