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

public import Papers.arxiv_2608_12280.BesselGram
public import Papers.arxiv_2608_12280.ProbabilityRealization

import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.arxiv_2608_12280.MatrixConvexHull
import Papers.arxiv_2608_12280.StepPartition

/-!
# Finite and Countable Hermitian Contraction Realizations in $L^\infty([0, 1])$

This module formalizes the finite and countable Hermitian Gram matrix realizations in the closed
unit ball of $L^\infty([0, 1])$ and the optimality of the constant $K = 1$ in Section 2 of
Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu, *Grothendieck's theorem for Bessel sequences*
(`arXiv:2608.12280v1`):

1. **Finite Hermitian Contraction and Finite Bessel Realization**:
   Combining the rank-one unit-ball convex hull representation of contractive positive semidefinite
   Hermitian matrices with weighted interval-partition step functions on $[0, 1]$ yields
   unit-ball $L^\infty([0, 1])$ and pointwise Borel measurable realizations with $K = 1$ for every
   Hermitian matrix $G$ satisfying $0 \le G \le I$ and every finite Bessel sequence with bound $1$.
   Testing the identity matrix $G = I_N$ for $N \ge 1$ proves that $K = 1$ is the least admissible
   constant.
2. **Countable Hermitian Family Realization**:
   For an infinite scalar kernel $H = (h_{jk})_{j, k \in \mathbb{N}}$ whose leading $N \times N$
   principal submatrices satisfy $0 \le H_N \le I_N$ for all $N \in \mathbb{N}$, the closed
   pairwise second-moment sets $\mathcal{C}_{jk}(h_{jk})$ in the compact space
   $\mathcal{P}(Z_{\mathbb{K}})$ of Borel probability measures on
   $Z_{\mathbb{K}} = \{z \in \mathbb{K} : \|z\| \le 1\}^{\mathbb{N}}$ satisfy the finite
   intersection property. Compactness produces a common probability measure
   $\nu \in \bigcap_{j, k \in \mathbb{N}} \mathcal{C}_{jk}(h_{jk})$, and Borel realization of $\nu$
   over $([0, 1], \lambda)$ yields functions in the closed unit ball of $L^\infty([0, 1])$
   realizing all entries $h_{jk}$ with optimal constant $K = 1$.

## Main declarations (`Papers.arxiv_2608_12280.InnerProductSpace`)

- **Finite Hermitian contraction and finite Bessel realization**:
  `exists_lpTop_of_isHermitian_posSemidef_le_one`,
  `exists_measurable_of_isHermitian_posSemidef_le_one`, `finite_hermitian_gram_realization`,
  `finite_hermitian_gram_realization_measurable`, `finite_hermitian_gram_realization_exists_const`,
  `exists_lpTop_of_isBesselSeqBoundOne_finite`, `exists_measurable_of_isBesselSeqBoundOne_finite`,
  `finite_bessel_realization_lpTop`, `finite_bessel_realization_exists_const`,
  `one_le_of_finite_hermitian_gram_const_rclike`, `one_le_of_finite_hermitian_gram_const`,
  `finite_hermitian_gram_const_zero_vacuous`, `isLeast_finite_hermitian_gram_const_of_one_le`,
  `isLeast_finite_hermitian_gram_const`, `exists_unit_lpTop_fin_two_not_posSemidef_one_sub`.
- **Countable Hermitian family realization and $K = 1$ optimality**:
  `exists_probabilityMeasure_mem_unitBallMomentSet_of_finset`,
  `exists_probabilityMeasure_mem_unitBallMomentSet`, `countable_gram_realization_lpTop_rclike`,
  `countable_gram_realization_measurable_rclike`, `countable_gram_realization`,
  `countable_gram_realization_measurable`, `countable_gram_realization_exists_const`,
  `countable_gram_realization_identityMinusKernel_lpTop_rclike`,
  `principalSubmatrix_kronecker_eq_one`, `principalSubmatrix_kronecker_loewner`,
  `one_le_of_countable_gram_realization_const_rclike`, `one_le_of_countable_gram_realization_const`,
  `isLeast_countable_gram_realization_const_rclike`, `isLeast_countable_gram_realization_const`.

## Source correspondence

From `paper.tex` (`arXiv:2608.12280v1`, Section 2):

- `\label{thm:main1:finite}` (lines 476–522):
  `exists_lpTop_of_isHermitian_posSemidef_le_one`,
  `exists_measurable_of_isHermitian_posSemidef_le_one`, `finite_hermitian_gram_realization`,
  `finite_hermitian_gram_realization_measurable`, `finite_hermitian_gram_realization_exists_const`,
  `exists_lpTop_of_isBesselSeqBoundOne_finite`, `exists_measurable_of_isBesselSeqBoundOne_finite`,
  `finite_bessel_realization_lpTop`, `finite_bessel_realization_exists_const`,
  `one_le_of_finite_hermitian_gram_const`, `isLeast_finite_hermitian_gram_const_of_one_le`,
  `isLeast_finite_hermitian_gram_const`.
- `\label{thm:countable_gram_realization}` (lines 535–626):
  `exists_probabilityMeasure_mem_unitBallMomentSet_of_finset`,
  `exists_probabilityMeasure_mem_unitBallMomentSet`, `countable_gram_realization_lpTop_rclike`,
  `countable_gram_realization_measurable_rclike`, `countable_gram_realization`,
  `countable_gram_realization_measurable`, `countable_gram_realization_exists_const`,
  `countable_gram_realization_identityMinusKernel_lpTop_rclike`,
  `one_le_of_countable_gram_realization_const`, `isLeast_countable_gram_realization_const`.

## Implementation notes

- In `\label{thm:main1:finite}` (`paper.tex`, lines 477–483), the hypothesis introduces a Hermitian
  matrix $G = (g_{jk})_{1 \le j, k \le N} \in \mathrm{Herm}_N$ with $0 \le G \le I_N$, while the
  displayed equation writes $\langle x_j, x_k \rangle = K \int_0^1 f_j(x)\overline{f_k(x)}\,dx$
  (matching $G_{jk} = \langle z_j, z_k \rangle_H$ at the end of the proof on line 520). Both the
  matrix-entry statement (`finite_hermitian_gram_realization`,
  `finite_hermitian_gram_realization_exists_const`) and the finite Bessel-sequence statement
  (`finite_bessel_realization_lpTop`, `finite_bessel_realization_exists_const`) are provided here;
  for fixed dimension $N$, optimality of $K = 1$ holds for $1 \le N$
  (`one_le_of_finite_hermitian_gram_const`, `finite_hermitian_gram_const_zero_vacuous`).
- In `\label{thm:countable_gram_realization}` (`paper.tex`, line 536), $\{f_j\}_{j \in N}$ denotes
  the countable family $\{f_j\}_{j \in \mathbb{N}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12280

open _root_.InnerProductSpace _root_.Matrix _root_.MeasureTheory Set
open scoped ComplexOrder ENNReal _root_.InnerProductSpace

namespace InnerProductSpace

/-! ### 1. Finite Hermitian Contraction and Finite Bessel Realization in $L^\infty([0, 1])$ -/

section FiniteGramRealization

/-- Every Hermitian positive semidefinite contraction `G : Matrix ι ι 𝕜` (`0 ≤ G ≤ 1`) over an
`RCLike` field `𝕜` and a finite index type `ι` is realized as the $L^2([0, 1])$ correlation matrix
of a family in the closed unit ball of $L^\infty([0, 1]; \mathbb{K})$ with integrable pairwise
correlation products. -/
theorem exists_lpTop_of_isHermitian_posSemidef_le_one
    {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] [DecidableEq ι] {G : Matrix ι ι 𝕜}
    (hG_herm : G.IsHermitian) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    ∃ f : ι → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      (∀ j k, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k, G j k = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) :=
  MeasureTheory.exists_lpTop_of_mem_convexHull_vecMulVec
    (Matrix.mem_convexHull_vecMulVec_closedBall_of_posSemidef_le_one hG_herm hG_psd h1G_psd)

/-- Pointwise Borel measurable finite Hermitian contraction realization: every Hermitian positive
semidefinite matrix `G : Matrix ι ι 𝕜` on a finite index type `ι` satisfying `(1 - G).PosSemidef`
is realized on `[0, 1]` by Borel measurable functions `f : ι → ℝ → 𝕜` uniformly bounded by `1`
everywhere on `ℝ`. -/
theorem exists_measurable_of_isHermitian_posSemidef_le_one
    {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] [DecidableEq ι] {G : Matrix ι ι 𝕜}
    (hG_herm : G.IsHermitian) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    ∃ f : ι → ℝ → 𝕜,
      (∀ j, Measurable (f j)) ∧
      (∀ j t, ‖f j t‖ ≤ 1) ∧
      ∀ j k, G j k = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) :=
  MeasureTheory.exists_measurable_step_of_mem_convexHull_vecMulVec
    (Matrix.mem_convexHull_vecMulVec_closedBall_of_posSemidef_le_one hG_herm hG_psd h1G_psd)

/-- Finite complex Hermitian contraction realization in $L^\infty([0, 1])$ with sharp constant
$K = 1$: for every `G : Matrix (Fin N) (Fin N) ℂ` satisfying `G.IsHermitian`, `G.PosSemidef`, and
`(1 - G).PosSemidef`, there exists `f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc 0 1))` in the
closed unit ball realizing all entries `G j k` as `[0, 1]` correlation integrals. -/
theorem finite_hermitian_gram_realization {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG_herm : G.IsHermitian) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    ∃ f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      ∀ j k, G j k = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, _, hf_eq⟩ :=
    exists_lpTop_of_isHermitian_posSemidef_le_one hG_herm hG_psd h1G_psd
  exact ⟨f, hf_norm, hf_eq⟩

/-- Pointwise Borel measurable complex `Fin N` Hermitian contraction realization on `[0, 1]` with
sharp constant $K = 1$. -/
theorem finite_hermitian_gram_realization_measurable {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG_herm : G.IsHermitian) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    ∃ f : Fin N → ℝ → ℂ,
      (∀ j, Measurable (f j)) ∧
      (∀ j t, ‖f j t‖ ≤ 1) ∧
      ∀ j k, G j k = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) :=
  exists_measurable_of_isHermitian_posSemidef_le_one hG_herm hG_psd h1G_psd

/-- Existential-constant formulation of finite complex Hermitian contraction realization: every
`G : Matrix (Fin N) (Fin N) ℂ` satisfying `G.IsHermitian`, `G.PosSemidef`, and `(1 - G).PosSemidef`
admits a constant `0 < K` and a unit-ball family in $L^\infty([0, 1]; \mathbb{C})$ whose scaled
`[0, 1]` correlations equal `G`. -/
theorem finite_hermitian_gram_realization_exists_const {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG_herm : G.IsHermitian) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∃ f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      ∀ j k,
        G j k = (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, hf_eq⟩ := finite_hermitian_gram_realization hG_herm hG_psd h1G_psd
  exact ⟨1, zero_lt_one, f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

/-- Every finite Bessel sequence `x : ι → H` with Bessel bound `1` in an inner product space over
an `RCLike` field `𝕜` admits a unit-ball $L^\infty([0, 1]; \mathbb{K})$ family realizing all inner
products `⟪x k, x j⟫_𝕜` with integrable pairwise correlation products. -/
theorem exists_lpTop_of_isBesselSeqBoundOne_finite
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Finite ι]
    {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    ∃ f : ι → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      (∀ j k, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ι,
        ⟪x k, x j⟫_𝕜 = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) := by
  classical
  obtain ⟨f, hf_norm, hf_int, hf_eq⟩ := exists_lpTop_of_isHermitian_posSemidef_le_one
    (isHermitian_paperGram (𝕜 := 𝕜) x) (posSemidef_paperGram (𝕜 := 𝕜) x)
    (isBesselSeqBoundOne_fintype_iff_paperGram.mp hx)
  exact ⟨f, hf_norm, hf_int, fun j k ↦ (paperGram_apply x j k).symm.trans (hf_eq j k)⟩

/-- Pointwise Borel measurable realization on `[0, 1]` of any finite Bessel sequence `x : ι → H`
with Bessel bound `1` over an `RCLike` field `𝕜`. -/
theorem exists_measurable_of_isBesselSeqBoundOne_finite
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Finite ι]
    {x : ι → H} (hx : IsBesselSeqBoundOne 𝕜 x) :
    ∃ f : ι → ℝ → 𝕜,
      (∀ j, Measurable (f j)) ∧
      (∀ j t, ‖f j t‖ ≤ 1) ∧
      ∀ j k : ι, ⟪x k, x j⟫_𝕜 = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) := by
  classical
  obtain ⟨f, hf_meas, hf_norm, hf_eq⟩ := exists_measurable_of_isHermitian_posSemidef_le_one
    (isHermitian_paperGram (𝕜 := 𝕜) x) (posSemidef_paperGram (𝕜 := 𝕜) x)
    (isBesselSeqBoundOne_fintype_iff_paperGram.mp hx)
  exact ⟨f, hf_meas, hf_norm, fun j k ↦ (paperGram_apply x j k).symm.trans (hf_eq j k)⟩

/-- Finite complex Bessel sequence realization in the closed unit ball of $L^\infty([0, 1])$ with
sharp constant $K = 1$. -/
theorem finite_bessel_realization_lpTop
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {N : ℕ} {x : Fin N → H}
    (hx : IsBesselSeqBoundOne ℂ x) :
    ∃ f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      ∀ j k : Fin N,
        ⟪x k, x j⟫_ℂ = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, _, hf_eq⟩ := exists_lpTop_of_isBesselSeqBoundOne_finite hx
  exact ⟨f, hf_norm, hf_eq⟩

/-- Existential-constant formulation of finite complex Bessel sequence realization in
$L^\infty([0, 1])$. -/
theorem finite_bessel_realization_exists_const
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {N : ℕ} {x : Fin N → H}
    (hx : IsBesselSeqBoundOne ℂ x) :
    ∃ K : ℝ, 0 < K ∧ ∃ f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      ∀ j k : Fin N,
        ⟪x k, x j⟫_ℂ =
          (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, hf_eq⟩ := finite_bessel_realization_lpTop hx
  exact ⟨1, zero_lt_one, f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

/-- Over any nonempty index type `ι` and `RCLike` field `𝕜`, if `K > 0` realizes every Hermitian
matrix `0 ≤ G ≤ 1` in `Matrix ι ι 𝕜` via a unit-ball $L^\infty([0, 1]; \mathbb{K})$ family, then
`1 ≤ K`. -/
theorem one_le_of_finite_hermitian_gram_const_rclike
    {𝕜 ι : Type*} [RCLike 𝕜] [Nonempty ι] [DecidableEq ι] {K : ℝ} (hK : 0 < K)
    (hrep : ∀ G : Matrix ι ι 𝕜, G.IsHermitian → G.PosSemidef → (1 - G).PosSemidef →
      ∃ f : ι → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∀ j, ‖f j‖ ≤ 1) ∧
        ∀ j k,
          G j k = (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) :
    1 ≤ K := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have h1_sub : (1 - (1 : Matrix ι ι 𝕜)).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
  obtain ⟨f, hf_norm, hf_eq⟩ := hrep 1 Matrix.isHermitian_one Matrix.PosSemidef.one h1_sub
  have hdiag : (1 : 𝕜) =
      (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, (f j₀ : ℝ → 𝕜) t * star ((f j₀ : ℝ → 𝕜) t) := by
    simpa only [Matrix.one_apply_eq] using hf_eq j₀ j₀
  exact MeasureTheory.one_le_of_unit_diag_integral_lpTop hK (hf_norm j₀) hdiag

/-- Fixed-dimension optimality lower bound for finite complex Hermitian contraction realization:
for `1 ≤ N` and `0 < K`, if every Hermitian contraction `0 ≤ G ≤ 1` in `Matrix (Fin N) (Fin N) ℂ`
admits a unit-ball $L^\infty([0, 1])$ representation with factor `K`, then `1 ≤ K`. -/
theorem one_le_of_finite_hermitian_gram_const {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K)
    (hrep : ∀ G : Matrix (Fin N) (Fin N) ℂ, G.IsHermitian → G.PosSemidef → (1 - G).PosSemidef →
      ∃ f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∀ j, ‖f j‖ ≤ 1) ∧
        ∀ j k,
          G j k = (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)) :
    1 ≤ K := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact one_le_of_finite_hermitian_gram_const_rclike hK hrep

/-- Hypothesis sharpness of `1 ≤ N` in `one_le_of_finite_hermitian_gram_const`: in dimension
`N = 0`, every scalar `K : ℝ` (including `0 < K < 1`) vacuously satisfies the unit-ball
$L^\infty([0, 1])$ representation condition on `Matrix (Fin 0) (Fin 0) ℂ`. -/
theorem finite_hermitian_gram_const_zero_vacuous (K : ℝ) :
    ∀ G : Matrix (Fin 0) (Fin 0) ℂ, G.IsHermitian → G.PosSemidef → (1 - G).PosSemidef →
      ∃ f : Fin 0 → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∀ j, ‖f j‖ ≤ 1) ∧
        ∀ j k,
          G j k = (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) :=
  fun _ _ _ _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- For every fixed dimension `N ≥ 1`, `K = 1` is the least positive constant realizing all
Hermitian contractions `0 ≤ G ≤ 1` in `Matrix (Fin N) (Fin N) ℂ` via the closed unit ball of
$L^\infty([0, 1]; \mathbb{C})$. -/
theorem isLeast_finite_hermitian_gram_const_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    IsLeast {K : ℝ | 0 < K ∧ ∀ G : Matrix (Fin N) (Fin N) ℂ,
      G.IsHermitian → G.PosSemidef → (1 - G).PosSemidef →
        ∃ f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j, ‖f j‖ ≤ 1) ∧
          ∀ j k, G j k =
            (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)} 1 := by
  refine ⟨⟨zero_lt_one, fun G hH hP h1G ↦ ?_⟩, fun K ⟨hK_pos, hK_rep⟩ ↦
    one_le_of_finite_hermitian_gram_const hN hK_pos hK_rep⟩
  obtain ⟨f, hf_norm, hf_eq⟩ := finite_hermitian_gram_realization hH hP h1G
  exact ⟨f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

/-- Universal optimality of `K = 1` for finite complex Hermitian contraction realization across all
dimensions `N : ℕ`. -/
theorem isLeast_finite_hermitian_gram_const :
    IsLeast {K : ℝ | 0 < K ∧ ∀ (N : ℕ) (G : Matrix (Fin N) (Fin N) ℂ),
      G.IsHermitian → G.PosSemidef → (1 - G).PosSemidef →
        ∃ f : Fin N → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j, ‖f j‖ ≤ 1) ∧
          ∀ j k, G j k =
            (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)} 1 := by
  refine ⟨⟨zero_lt_one, fun N G hH hP h1G ↦ ?_⟩, fun K ⟨hK_pos, hK_rep⟩ ↦
    one_le_of_finite_hermitian_gram_const (le_refl 1) hK_pos (hK_rep 1)⟩
  obtain ⟨f, hf_norm, hf_eq⟩ := finite_hermitian_gram_realization hH hP h1G
  exact ⟨f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

/-- Strictness of the implication in `finite_hermitian_gram_realization` for `N = 2`: there exists
a unit-ball family `f : Fin 2 → Lp ℂ ⊤ (volume.restrict (Set.Icc 0 1))` whose `[0, 1]` correlation
matrix `G` is Hermitian and positive semidefinite, yet fails `(1 - G).PosSemidef`. -/
theorem exists_unit_lpTop_fin_two_not_posSemidef_one_sub :
    ∃ (f : Fin 2 → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) (G : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, ‖f j‖ ≤ 1) ∧
      (∀ j k, G j k = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)) ∧
      G.IsHermitian ∧ G.PosSemidef ∧ ¬ (1 - G).PosSemidef := by
  let v : Fin 2 → ℂ := fun _ ↦ 1
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v (star v)
  have hv : ∀ j : Fin 2, ‖v j‖ ≤ 1 := fun _ ↦ by simp [v]
  have hmem : G ∈ convexHull ℝ
      {Matrix.vecMulVec ζ (star ζ) | (ζ : Fin 2 → ℂ) (_ : ∀ j, ‖ζ j‖ ≤ 1)} :=
    subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  obtain ⟨f, hf_norm, _, hf_eq⟩ := MeasureTheory.exists_lpTop_of_mem_convexHull_vecMulVec hmem
  have hG_psd : G.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  refine ⟨f, G, hf_norm, hf_eq, hG_psd.isHermitian, hG_psd, fun h1G ↦ ?_⟩
  have hnn : (0 : ℂ) ≤ star v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - G) *ᵥ v :=
    h1G.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - G) *ᵥ v = (-2 : ℂ) := by
    simp only [v, G, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply]
  rw [hval] at hnn
  have hre : (0 : ℝ) ≤ Complex.re (-2 : ℂ) := (Complex.nonneg_iff.mp hnn).1
  norm_num at hre

end FiniteGramRealization

/-! ### 2. Countable Hermitian Family Realization in $L^\infty([0, 1])$ -/

section CountableGramRealization

/-- Finite intersection property for the pairwise second-moment sets $\mathcal{C}_{jk}(h_{jk})$ in
$\mathcal{P}(Z_{\mathbb{K}})$: if all leading principal submatrices of `h : ℕ → ℕ → 𝕜` satisfy
`0 ≤ H_N ≤ I_N`, then for every finite set `S : Finset (ℕ × ℕ)` of index pairs there exists a
Borel probability measure `ν` on `ℕ → Metric.closedBall (0 : 𝕜) 1` belonging to
`MeasureTheory.unitBallMomentSet 𝕜 p.1 p.2 (h p.1 p.2)` for all `p ∈ S`. -/
theorem exists_probabilityMeasure_mem_unitBallMomentSet_of_finset
    {𝕜 : Type*} [RCLike 𝕜] {h : ℕ → ℕ → 𝕜}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef)
    (S : Finset (ℕ × ℕ)) :
    ∃ ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1),
      ∀ p ∈ S, ν ∈ MeasureTheory.unitBallMomentSet 𝕜 p.1 p.2 (h p.1 p.2) := by
  let F : Finset ℕ := S.image Prod.fst ∪ S.image Prod.snd
  obtain ⟨hF_herm, hF_psd, hF_le⟩ :=
    forall_principalSubmatrix_loewner_iff_forall_finsetSubmatrix.mp hh F
  obtain ⟨a, ha_norm, _, ha_int⟩ :=
    exists_lpTop_of_isHermitian_posSemidef_le_one hF_herm hF_psd hF_le
  obtain ⟨ν, hν⟩ := MeasureTheory.exists_mem_unitBallMomentSet_of_finset_lp F h a ha_norm
    fun j k ↦ (ha_int j k).symm.trans (finsetSubmatrix_apply h F j k)
  exact ⟨ν, fun p hp ↦ hν p.1
    (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp)) p.2
    (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp))⟩

/-- Weak-compactness moment realization on the countable unit-ball product space: if every leading
principal submatrix of `h : ℕ → ℕ → 𝕜` satisfies `0 ≤ H_N ≤ I_N`, then there exists a Borel
probability measure `ν` on `ℕ → Metric.closedBall (0 : 𝕜) 1` belonging to
`MeasureTheory.unitBallMomentSet 𝕜 j k (h j k)` simultaneously for all `j, k : ℕ`. -/
theorem exists_probabilityMeasure_mem_unitBallMomentSet
    {𝕜 : Type*} [RCLike 𝕜] {h : ℕ → ℕ → 𝕜}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) :
    ∃ ν : ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1),
      ∀ j k : ℕ, ν ∈ MeasureTheory.unitBallMomentSet 𝕜 j k (h j k) := by
  let C : ℕ × ℕ → Set (ProbabilityMeasure (ℕ → Metric.closedBall (0 : 𝕜) 1)) :=
    fun p ↦ MeasureTheory.unitBallMomentSet 𝕜 p.1 p.2 (h p.1 p.2)
  have hC_closed : ∀ p : ℕ × ℕ, IsClosed (C p) :=
    fun p ↦ MeasureTheory.isClosed_unitBallMomentSet 𝕜 p.1 p.2 (h p.1 p.2)
  have hC_fip : ∀ S : Finset (ℕ × ℕ), (Set.univ ∩ ⋂ p ∈ S, C p).Nonempty := fun S ↦ by
    obtain ⟨ν, hν⟩ := exists_probabilityMeasure_mem_unitBallMomentSet_of_finset hh S
    exact ⟨ν, Set.mem_univ ν, Set.mem_biInter hν⟩
  obtain ⟨ν, -, hν⟩ := isCompact_univ.inter_iInter_nonempty C hC_closed hC_fip
  exact ⟨ν, fun j k ↦ Set.mem_iInter.mp hν (j, k)⟩

/-- Countable `RCLike` Hermitian kernel realization in the closed unit ball of
$L^\infty([0, 1]; \mathbb{K})$: if `h : ℕ → ℕ → 𝕜` satisfies `0 ≤ H_N ≤ I_N` on all leading
`N × N` principal submatrices, then there exists a sequence in the closed unit ball of
$L^\infty([0, 1]; \mathbb{K})$ with integrable pairwise correlation products realizing all entries
`h j k` on `[0, 1]`. -/
theorem countable_gram_realization_lpTop_rclike {𝕜 : Type*} [RCLike 𝕜] {h : ℕ → ℕ → 𝕜}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) :
    ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      (∀ j k : ℕ, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ℕ,
        h j k = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) := by
  obtain ⟨ν, hν⟩ := exists_probabilityMeasure_mem_unitBallMomentSet hh
  obtain ⟨f, hf_norm, hf_int, hf_eq⟩ := MeasureTheory.exists_lp_top_of_probabilityMeasure ν
  exact ⟨f, hf_norm, hf_int, fun j k ↦
    (MeasureTheory.mem_unitBallMomentSet_iff.mp (hν j k)).symm.trans (hf_eq j k).symm⟩

/-- Pointwise Borel measurable countable `RCLike` Hermitian kernel realization on `[0, 1]`: if
every leading `N × N` principal submatrix of `h : ℕ → ℕ → 𝕜` satisfies `0 ≤ H_N ≤ I_N`, then there
exist Borel measurable functions `f : ℕ → ℝ → 𝕜` uniformly bounded by `1` everywhere on `ℝ` whose
`[0, 1]` correlation integrals equal `h j k` for all `j, k : ℕ`. -/
theorem countable_gram_realization_measurable_rclike {𝕜 : Type*} [RCLike 𝕜] {h : ℕ → ℕ → 𝕜}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) :
    ∃ f : ℕ → ℝ → 𝕜,
      (∀ j, Measurable (f j)) ∧
      (∀ j t, ‖f j t‖ ≤ 1) ∧
      ∀ j k : ℕ, h j k = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) := by
  obtain ⟨ν, hν⟩ := exists_probabilityMeasure_mem_unitBallMomentSet hh
  obtain ⟨f, hf_meas, hf_norm, hf_eq⟩ :=
    MeasureTheory.exists_bounded_measurable_of_probabilityMeasure ν
  exact ⟨f, hf_meas, hf_norm, fun j k ↦
    (MeasureTheory.mem_unitBallMomentSet_iff.mp (hν j k)).symm.trans (hf_eq j k).symm⟩

/-- Countable complex Hermitian Gram kernel realization in the closed unit ball of
$L^\infty([0, 1]; \mathbb{C})$ with sharp constant $K = 1$: if every leading `N × N` principal
submatrix of `h : ℕ → ℕ → ℂ` satisfies `0 ≤ H_N ≤ I_N`, then there exists a sequence
`f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc 0 1))` with `‖f j‖ ≤ 1` realizing all `h j k`. -/
theorem countable_gram_realization {h : ℕ → ℕ → ℂ}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) :
    ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      ∀ j k : ℕ,
        h j k = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, _, hf_eq⟩ := countable_gram_realization_lpTop_rclike hh
  exact ⟨f, hf_norm, hf_eq⟩

/-- Pointwise Borel measurable countable complex Hermitian Gram kernel realization on `[0, 1]`
with sharp constant $K = 1$. -/
theorem countable_gram_realization_measurable {h : ℕ → ℕ → ℂ}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) :
    ∃ f : ℕ → ℝ → ℂ,
      (∀ j, Measurable (f j)) ∧
      (∀ j t, ‖f j t‖ ≤ 1) ∧
      ∀ j k : ℕ, h j k = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) :=
  countable_gram_realization_measurable_rclike hh

/-- Existential-constant formulation of countable complex Hermitian Gram kernel realization: if
every leading `N × N` principal submatrix of `h : ℕ → ℕ → ℂ` satisfies `0 ≤ H_N ≤ I_N`, then there
exist a constant `0 < K` and a sequence in the closed unit ball of $L^\infty([0, 1]; \mathbb{C})$
realizing `h` with factor `K`. -/
theorem countable_gram_realization_exists_const {h : ℕ → ℕ → ℂ}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      ∀ j k : ℕ,
        h j k = (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t) := by
  obtain ⟨f, hf_norm, hf_eq⟩ := countable_gram_realization hh
  exact ⟨1, zero_lt_one, f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

/-- Complementary `I - H` countable kernel realization in the closed unit ball of
$L^\infty([0, 1]; \mathbb{K})$: if `h : ℕ → ℕ → 𝕜` satisfies `0 ≤ H_N ≤ I_N` for all `N : ℕ`, then
there exists `f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc 0 1))` with `‖f j‖ ≤ 1` and integrable
pairwise correlation products realizing `(if j = k then 1 else 0) - h j k` for all `j, k : ℕ`. -/
theorem countable_gram_realization_identityMinusKernel_lpTop_rclike
    {𝕜 : Type*} [RCLike 𝕜] {h : ℕ → ℕ → 𝕜}
    (hh : ∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
      (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) :
    ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j : ℕ, ‖f j‖ ≤ 1) ∧
      (∀ j k : ℕ, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k : ℕ, (if j = k then (1 : 𝕜) else 0) - h j k =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) := by
  obtain ⟨f, hf_norm, hf_int, hf_eq⟩ := countable_gram_realization_lpTop_rclike
    (forall_principalSubmatrix_identityMinusKernel_loewner_iff.mpr hh)
  exact ⟨f, hf_norm, hf_int, fun j k ↦ (identityMinusKernel_apply h j k).symm.trans (hf_eq j k)⟩

/-- Every leading `N × N` principal submatrix of the infinite Kronecker delta kernel
`fun j k : ℕ ↦ if j = k then 1 else 0` is the `N × N` identity matrix `1`. -/
theorem principalSubmatrix_kronecker_eq_one {R : Type*} [Zero R] [One R] (N : ℕ) :
    principalSubmatrix (fun j k : ℕ ↦ if j = k then (1 : R) else 0) N = 1 := by
  ext j k
  rw [principalSubmatrix_apply, Matrix.one_apply]
  obtain rfl | hne := eq_or_ne j k
  · simp
  · simp [hne, Fin.val_ne_of_ne hne]

/-- The infinite Kronecker delta kernel `fun j k : ℕ ↦ if j = k then (1 : 𝕜) else 0` satisfies the
principal-submatrix Loewner bounds `0 ≤ H_N ≤ I_N` for every `N : ℕ`. -/
theorem principalSubmatrix_kronecker_loewner {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) :
    (principalSubmatrix (fun j k : ℕ ↦ if j = k then (1 : 𝕜) else 0) N).IsHermitian ∧
      (principalSubmatrix (fun j k : ℕ ↦ if j = k then (1 : 𝕜) else 0) N).PosSemidef ∧
      (1 - principalSubmatrix (fun j k : ℕ ↦ if j = k then (1 : 𝕜) else 0) N).PosSemidef := by
  rw [principalSubmatrix_kronecker_eq_one, sub_self]
  exact ⟨Matrix.isHermitian_one, Matrix.PosSemidef.one, Matrix.PosSemidef.zero⟩

/-- Over any `RCLike` field `𝕜`, if `K > 0` realizes all countable Hermitian kernels satisfying
`∀ N, 0 ≤ H_N ≤ I_N` via unit-ball $L^\infty([0, 1]; \mathbb{K})$ sequences, then `1 ≤ K`. -/
theorem one_le_of_countable_gram_realization_const_rclike
    {𝕜 : Type*} [RCLike 𝕜] {K : ℝ} (hK : 0 < K)
    (hrep : ∀ h : ℕ → ℕ → 𝕜,
      (∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
        (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) →
      ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∀ j, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ,
          h j k = (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) :
    1 ≤ K := by
  obtain ⟨f, hf_norm, hf_eq⟩ := hrep (fun j k ↦ if j = k then (1 : 𝕜) else 0)
    principalSubmatrix_kronecker_loewner
  have hdiag : (1 : 𝕜) =
      (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, (f 0 : ℝ → 𝕜) t * star ((f 0 : ℝ → 𝕜) t) := by
    simpa using hf_eq 0 0
  exact MeasureTheory.one_le_of_unit_diag_integral_lpTop hK (hf_norm 0) hdiag

/-- Optimality lower bound for countable complex Hermitian Gram kernel realization: if `0 < K`
realizes every countable complex kernel `h : ℕ → ℕ → ℂ` satisfying `∀ N, 0 ≤ H_N ≤ I_N` via a
unit-ball $L^\infty([0, 1]; \mathbb{C})$ sequence, then `1 ≤ K`. -/
theorem one_le_of_countable_gram_realization_const {K : ℝ} (hK : 0 < K)
    (hrep : ∀ h : ℕ → ℕ → ℂ,
      (∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
        (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) →
      ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∀ j, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ,
          h j k = (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)) :
    1 ≤ K :=
  one_le_of_countable_gram_realization_const_rclike hK hrep

/-- Over any `RCLike` field `𝕜`, `K = 1` is the least positive constant realizing all countable
Hermitian kernels satisfying `∀ N, 0 ≤ H_N ≤ I_N` via the closed unit ball of
$L^\infty([0, 1]; \mathbb{K})$. -/
theorem isLeast_countable_gram_realization_const_rclike (𝕜 : Type*) [RCLike 𝕜] :
    IsLeast {K : ℝ | 0 < K ∧ ∀ h : ℕ → ℕ → 𝕜,
      (∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
        (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) →
      ∃ f : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ, h j k =
          (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)} 1 := by
  refine ⟨⟨zero_lt_one, fun h hh ↦ ?_⟩, fun K ⟨hK_pos, hK_rep⟩ ↦
    one_le_of_countable_gram_realization_const_rclike hK_pos hK_rep⟩
  obtain ⟨f, hf_norm, _, hf_eq⟩ := countable_gram_realization_lpTop_rclike hh
  exact ⟨f, hf_norm, fun j k ↦ by simpa using hf_eq j k⟩

/-- Sharpness of `K = 1` for countable complex Hermitian Gram kernel realization: `1` is the least
positive constant realizing all countable complex kernels `h : ℕ → ℕ → ℂ` satisfying
`∀ N, 0 ≤ H_N ≤ I_N` via the closed unit ball of $L^\infty([0, 1]; \mathbb{C})$. -/
theorem isLeast_countable_gram_realization_const :
    IsLeast {K : ℝ | 0 < K ∧ ∀ h : ℕ → ℕ → ℂ,
      (∀ N : ℕ, (principalSubmatrix h N).IsHermitian ∧
        (principalSubmatrix h N).PosSemidef ∧ (1 - principalSubmatrix h N).PosSemidef) →
      ∃ f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), (∀ j, ‖f j‖ ≤ 1) ∧
        ∀ j k : ℕ, h j k =
          (K : ℂ) * ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)} 1 :=
  isLeast_countable_gram_realization_const_rclike ℂ

end CountableGramRealization

end InnerProductSpace

end Papers.arxiv_2608_12280
