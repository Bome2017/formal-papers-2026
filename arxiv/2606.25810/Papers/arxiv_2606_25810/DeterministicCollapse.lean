module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jokubas Petkevicius, "Spectral Collapse
   Under Geometric Alignment of Extreme Events", arXiv:2606.25810,
   https://arxiv.org/abs/2606.25810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25810.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Deterministic Spectral Concentration and Collapse Under Geometric Alignment

This module formalizes the deterministic spectral concentration, spectral collapse, determinant
factorization, and converse characterization theorems from J. Petkevicius, *"Spectral Collapse
Under Geometric Alignment of Extreme Events"* (`arXiv:2606.25810v1`), proved in Lean with
standard axioms.

## Main declarations

- **Weighted geometric alignment and jump-matrix spectral concentration**:
  `weightedAlignmentLoss`, `weightedAlignmentLoss_def`, `weightedAlignmentLoss_nonneg`,
  `quadForm_jumpMatrix_eq`, `quadForm_jumpMatrix_eq_trace_sub`,
  `leadingEigenvalue_jumpMatrix_ge_of_unit`, `geometric_alignment_implies_spectral_concentration`,
  `weightedAlignment_of_spectral_concentration`,
  `tendsto_spectralConcentration_iff_weightedAlignment`.
- **Full-system spectral collapse under aligned jumps**:
  `spectral_collapse_under_aligned_jumps`, `subleading_eigenvalue_littleO_of_aligned_jumps`.
- **Determinant criterion**:
  `det_add_eq_det_mul_det_one_add_invSqrt`.
- **Converse analysis and counterexample without background diffuseness**:
  `converse_without_diffuseness_counterexample`,
  `weightedAlignment_of_spectralCollapse_of_traceDominance`,
  `spectralCollapse_converse_of_diffuse`.

## Source correspondence

- Section 5 (Geometric Conditions for Spectral Concentration): `weightedAlignmentLoss`,
  `weightedAlignmentLoss_nonneg`, `quadForm_jumpMatrix_eq`, `quadForm_jumpMatrix_eq_trace_sub`,
  `leadingEigenvalue_jumpMatrix_ge_of_unit`, `geometric_alignment_implies_spectral_concentration`,
  `weightedAlignment_of_spectral_concentration`,
  `tendsto_spectralConcentration_iff_weightedAlignment`.
- Section 6 (Main Theorem: Spectral Collapse of the Full System):
  `spectral_collapse_under_aligned_jumps`, `subleading_eigenvalue_littleO_of_aligned_jumps`.
- Section 10.1 (Determinant Criterion): `det_add_eq_det_mul_det_one_add_invSqrt`.
- Converse characterization: `converse_without_diffuseness_counterexample`,
  `weightedAlignment_of_spectralCollapse_of_traceDominance`,
  `spectralCollapse_converse_of_diffuse`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_25810

open scoped Matrix Topology

/-! ### Private Spectral and Quadratic-Form Helpers -/

private lemma dotProduct_ofLp_eq_inner {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dotProduct x.ofLp y.ofLp = @inner ℝ _ _ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_toEuclideanLin_self_eq_dotProduct {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ _ _ u (A.toEuclideanLin u) = dotProduct u.ofLp (A *ᵥ u.ofLp) := by
  rw [← dotProduct_ofLp_eq_inner]
  rfl

private lemma orderedEigenvalues_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin d) :
    orderedEigenvalues hA k = orderedEigenvalues hB k :=
  congrFun (LinearMap.IsSymmetric.eigenvalues_congr
    (congrArg Matrix.toEuclideanLin hAB)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace) _

private lemma orderedEigenvalues_eq_eigenvalues₀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (k : Fin d) :
    orderedEigenvalues hA k = hA.eigenvalues₀ (k.cast (Fintype.card_fin d).symm) :=
  rfl

private lemma trace_eq_sum_orderedEigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    A.trace = ∑ k : Fin d, orderedEigenvalues hA k := by
  rw [hA.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let φ : Fin d ≃ Fin d := (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv.trans e
  refine (Fintype.sum_equiv φ _ _ fun k ↦ ?_).symm
  rw [orderedEigenvalues_eq_eigenvalues₀]
  exact (hA.eigenvalues_apply_equivOfCardEq (k.cast (Fintype.card_fin d).symm)).symm

private lemma trace_sq_eq_sum_sq_orderedEigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    (A * A).trace = ∑ k : Fin d, orderedEigenvalues hA k ^ 2 := by
  have hspec := hA.spectral_theorem
  have hmul : A * A = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
      hA.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    rw [map_mul, ← hspec]
  rw [hmul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let φ : Fin d ≃ Fin d := (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv.trans e
  refine (Fintype.sum_equiv φ _ _ fun k ↦ ?_).symm
  rw [orderedEigenvalues_eq_eigenvalues₀, ← sq]
  exact congrArg (· ^ 2)
    (hA.eigenvalues_apply_equivOfCardEq (k.cast (Fintype.card_fin d).symm)).symm

private lemma posSemidef_trace_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace := by
  rw [trace_eq_sum_orderedEigenvalues hA.isHermitian]
  exact Finset.sum_nonneg fun k _ ↦ orderedEigenvalues_nonneg hA k

private lemma eventually_trace_jumpMatrix_pos
    {d m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k) :
    ∀ᶠ n in Filter.atTop, 0 < (jumpMatrix (m n) (θ n) (v n)).trace := by
  filter_upwards [hpos] with n hn
  rwa [trace_jumpMatrix (θ n) (hv n)]

private lemma eventually_add_jumpMatrix_trace_pos
    {d : ℕ → ℕ} {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    (hB : ∀ n, (B n).PosSemidef) {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k) :
    ∀ᶠ n in Filter.atTop, 0 < (B n + jumpMatrix (m n) (θ n) (v n)).trace := by
  filter_upwards [eventually_trace_jumpMatrix_pos hv hpos] with n hn
  rw [Matrix.trace_add]
  linarith [posSemidef_trace_nonneg (hB n)]

private lemma eventually_leadingEigenvalue_jumpMatrix_pos
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n) {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (hconc : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1)) :
    ∀ᶠ n in Filter.atTop,
      0 < leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) := by
  have htr := eventually_trace_jumpMatrix_pos hv hpos
  have hgt : ∀ᶠ n in Filter.atTop,
      (0 : ℝ) < leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace :=
    hconc (Ioi_mem_nhds zero_lt_one)
  filter_upwards [htr, hgt] with n htrn hgtn
  exact (div_pos_iff_of_pos_right htrn).mp hgtn

private lemma exists_unit_eigenvector_leadingEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      dotProduct u.ofLp (A *ᵥ u.ofLp) = leadingEigenvalue hA hd := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let j : Fin d := e ⟨0, Fintype.card_pos⟩
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.norm_eq_one j, ?_⟩
  have hmul : A *ᵥ (hA.eigenvectorBasis j).ofLp =
      (hA.eigenvalues j) • (hA.eigenvectorBasis j).ofLp :=
    hA.mulVec_eigenvectorBasis j
  have heig : hA.eigenvalues j = leadingEigenvalue hA hd :=
    hA.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
  have hdot : dotProduct (hA.eigenvectorBasis j).ofLp (hA.eigenvectorBasis j).ofLp = 1 := by
    rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq,
      hA.eigenvectorBasis.norm_eq_one j, one_pow]
  rw [hmul, heig, dotProduct_smul, smul_eq_mul, hdot, mul_one]

private lemma tendsto_effectiveRank_one_of_tendsto_leadingEigenvalue_div_trace
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {A : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hA : ∀ n, (A n).PosSemidef)
    (htr : ∀ᶠ n in Filter.atTop, 0 < (A n).trace)
    (htend : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hA n).isHermitian (hd n) / (A n).trace)
      Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun n ↦ effectiveRank (A n)) Filter.atTop (𝓝 1) := by
  have hlead_pos : ∀ᶠ n in Filter.atTop,
      0 < leadingEigenvalue (hA n).isHermitian (hd n) := by
    have hgt : ∀ᶠ n in Filter.atTop,
        (0 : ℝ) < leadingEigenvalue (hA n).isHermitian (hd n) / (A n).trace :=
      htend (Ioi_mem_nhds zero_lt_one)
    filter_upwards [htr, hgt] with n htrn hgtn
    exact (div_pos_iff_of_pos_right htrn).mp hgtn
  have hle : ∀ᶠ n in Filter.atTop,
      effectiveRank (A n) ≤
        ((A n).trace / leadingEigenvalue (hA n).isHermitian (hd n)) ^ 2 := by
    filter_upwards [hlead_pos] with n hn
    have hAA : leadingEigenvalue (hA n).isHermitian (hd n) ^ 2 ≤ (A n * A n).trace := by
      rw [trace_sq_eq_sum_sq_orderedEigenvalues (hA n).isHermitian]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _)
        (Finset.mem_univ (⟨0, hd n⟩ : Fin (d n)))
    have hAA_pos : 0 < (A n * A n).trace := lt_of_lt_of_le (sq_pos_of_pos hn) hAA
    rw [effectiveRank_def, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hn) hAA
  have hge : ∀ᶠ n in Filter.atTop, (1 : ℝ) ≤ effectiveRank (A n) := by
    filter_upwards [htr] with n hn
    exact one_le_effectiveRank (hA n) hn
  have hinv : Filter.Tendsto
      (fun n ↦ ((A n).trace / leadingEigenvalue (hA n).isHermitian (hd n)) ^ 2)
      Filter.atTop (𝓝 1) := by
    have hrec : Filter.Tendsto
        (fun n ↦ (leadingEigenvalue (hA n).isHermitian (hd n) / (A n).trace)⁻¹)
        Filter.atTop (𝓝 (1 : ℝ)⁻¹) :=
      htend.inv₀ one_ne_zero
    have hpow := hrec.pow 2
    simpa [inv_div] using hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv hge hle

/-! ### 1. Geometric Conditions for Spectral Concentration -/

section GeometricAlignment

/-- Weighted alignment loss `∑ k, θ k * (1 - ⟪v k, u⟫ ^ 2)` measuring misalignment of jump
directions `v` with a candidate unit direction `u` weighted by jump magnitudes `θ`. -/
noncomputable def weightedAlignmentLoss {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin m, θ k * (1 - @inner ℝ _ _ (v k) u ^ 2)

/-- Definitional formula for `weightedAlignmentLoss`. -/
theorem weightedAlignmentLoss_def {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    weightedAlignmentLoss m θ v u = ∑ k : Fin m, θ k * (1 - @inner ℝ _ _ (v k) u ^ 2) :=
  rfl

/-- For nonnegative weights `θ k ≥ 0` and unit vectors `v k`, `u`, the weighted alignment loss
is nonnegative. -/
theorem weightedAlignmentLoss_nonneg {d : ℕ} {m : ℕ} {θ : Fin m → ℝ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ k, 0 ≤ θ k) (hv : ∀ k, ‖v k‖ = 1) (hu : ‖u‖ = 1) :
    0 ≤ weightedAlignmentLoss m θ v u := by
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hθ k) (sub_nonneg.mpr ?_)
  have h1 : @inner ℝ _ _ (v k) u ≤ 1 := by
    simpa [hv k, hu] using real_inner_le_norm (v k) u
  have h2 : -(@inner ℝ _ _ (v k) u) ≤ 1 := by
    simpa [inner_neg_left, norm_neg, hv k, hu] using real_inner_le_norm (-v k) u
  nlinarith

/-- Quadratic form of `jumpMatrix m θ v` along `u`:
`u ⬝ᵥ (jumpMatrix m θ v *ᵥ u) = ∑ k, θ k * ⟪v k, u⟫ ^ 2`. -/
theorem quadForm_jumpMatrix_eq {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp (jumpMatrix m θ v *ᵥ u.ofLp) =
      ∑ k : Fin m, θ k * (@inner ℝ _ _ (v k) u) ^ 2 := by
  rw [jumpMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, op_smul_eq_mul, dotProduct_ofLp_eq_inner (v k) u,
    dotProduct_ofLp_eq_inner u (v k), real_inner_comm u (v k), sq]

/-- Quadratic form of `jumpMatrix m θ v` along `u` expressed as trace minus alignment loss when
all jump directions have unit norm. -/
theorem quadForm_jumpMatrix_eq_trace_sub {d : ℕ} {m : ℕ} (θ : Fin m → ℝ)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : ∀ k, ‖v k‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp (jumpMatrix m θ v *ᵥ u.ofLp) =
      (jumpMatrix m θ v).trace - weightedAlignmentLoss m θ v u := by
  rw [quadForm_jumpMatrix_eq, trace_jumpMatrix θ hv, weightedAlignmentLoss_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Lower bound on the leading eigenvalue of `jumpMatrix m θ v` via any unit direction `u`:
`(jumpMatrix m θ v).trace - weightedAlignmentLoss m θ v u ≤ λ_1(jumpMatrix m θ v)`. -/
theorem leadingEigenvalue_jumpMatrix_ge_of_unit {d : ℕ} {m : ℕ} (θ : Fin m → ℝ)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : ∀ k, ‖v k‖ = 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hd : 0 < d) :
    (jumpMatrix m θ v).trace - weightedAlignmentLoss m θ v u ≤
      leadingEigenvalue (isHermitian_jumpMatrix m θ v) hd := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hray :=
    (isHermitian_jumpMatrix m θ v).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u
  rw [hu, one_pow, mul_one, inner_toEuclideanLin_self_eq_dotProduct,
    quadForm_jumpMatrix_eq_trace_sub θ hv] at hray
  exact hray

/-- **Geometric Alignment Implies Spectral Concentration**: if weighted alignment loss along a
sequence of unit vectors `u n` is `o(∑ k, θ n k)` and total jump magnitude is eventually
positive, then `λ_1(J_n) / tr(J_n) → 1`. -/
theorem geometric_alignment_implies_spectral_concentration
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n) {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (halign : ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
        (fun n ↦ ∑ k : Fin (m n), θ n k)) :
    Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1) := by
  obtain ⟨u, hu, hlittle⟩ := halign
  have htr : ∀ n, (jumpMatrix (m n) (θ n) (v n)).trace = ∑ k : Fin (m n), θ n k :=
    fun n ↦ trace_jumpMatrix (θ n) (hv n)
  have hdiv0 : Filter.Tendsto
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 0) := by
    simpa only [htr] using hlittle.tendsto_div_nhds_zero
  have hlow_tend : Filter.Tendsto
      (fun n ↦ 1 - weightedAlignmentLoss (m n) (θ n) (v n) (u n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
  have hle : ∀ᶠ n in Filter.atTop,
      leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace ≤ 1 := by
    filter_upwards [eventually_trace_jumpMatrix_pos hv hpos] with n hn
    exact (div_le_one hn).mpr
      (leadingEigenvalue_le_trace (posSemidef_jumpMatrix (hθ n) (v n)) (hd n))
  have hge : ∀ᶠ n in Filter.atTop,
      1 - weightedAlignmentLoss (m n) (θ n) (v n) (u n) /
        (jumpMatrix (m n) (θ n) (v n)).trace ≤
      leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace := by
    filter_upwards [eventually_trace_jumpMatrix_pos hv hpos] with n hn
    have hray := leadingEigenvalue_jumpMatrix_ge_of_unit (θ n) (hv n) (hu n) (hd n)
    rw [← div_self hn.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hray hn.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds hge hle

/-- **Converse of Spectral Concentration**: if `λ_1(J_n) / tr(J_n) → 1`, then taking `u n` to be
a unit top eigenvector of `J_n` yields weighted geometric alignment. -/
theorem weightedAlignment_of_spectral_concentration
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n) {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (htend : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1)) :
    ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
        (fun n ↦ ∑ k : Fin (m n), θ n k) := by
  have heig : ∀ n, ∃ u : EuclideanSpace ℝ (Fin (d n)), ‖u‖ = 1 ∧
      dotProduct u.ofLp (jumpMatrix (m n) (θ n) (v n) *ᵥ u.ofLp) =
        leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) :=
    fun n ↦ exists_unit_eigenvector_leadingEigenvalue
      (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n)
  choose u hu hquad using heig
  refine ⟨u, hu, ?_⟩
  have htr : ∀ n, (jumpMatrix (m n) (θ n) (v n)).trace = ∑ k : Fin (m n), θ n k :=
    fun n ↦ trace_jumpMatrix (θ n) (hv n)
  have hloss : ∀ n, weightedAlignmentLoss (m n) (θ n) (v n) (u n) =
      (jumpMatrix (m n) (θ n) (v n)).trace -
        leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) := by
    intro n
    have hq := quadForm_jumpMatrix_eq_trace_sub (θ n) (hv n) (u n)
    linarith [hquad n]
  have hzero : ∀ᶠ n in Filter.atTop,
      (∑ k : Fin (m n), θ n k) = 0 →
        weightedAlignmentLoss (m n) (θ n) (v n) (u n) = 0 := by
    filter_upwards [hpos] with n hn h0
    exact absurd h0 hn.ne'
  refine (Asymptotics.isLittleO_iff_tendsto' hzero).2 ?_
  have hJ_pos := eventually_trace_jumpMatrix_pos hv hpos
  have hge : ∀ᶠ n in Filter.atTop,
      (0 : ℝ) ≤ weightedAlignmentLoss (m n) (θ n) (v n) (u n) /
        (jumpMatrix (m n) (θ n) (v n)).trace := by
    filter_upwards [hJ_pos] with n hn
    exact div_nonneg (weightedAlignmentLoss_nonneg (hθ n) (hv n) (hu n)) hn.le
  have hle : ∀ᶠ n in Filter.atTop,
      weightedAlignmentLoss (m n) (θ n) (v n) (u n) /
        (jumpMatrix (m n) (θ n) (v n)).trace ≤
      1 - leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace := by
    filter_upwards [hJ_pos] with n hn
    rw [hloss n, sub_div, div_self hn.ne']
  have hdiv : Filter.Tendsto
      (fun n ↦ 1 - leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
  have htend0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv hge hle
  simpa only [htr] using htend0

/-- Equivalence between spectral concentration `λ_1(J_n) / tr(J_n) → 1` of the jump matrix
and weighted geometric alignment of the jump directions. -/
theorem tendsto_spectralConcentration_iff_weightedAlignment
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n) {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k) :
    Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1) ↔
      ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
        (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
          (fun n ↦ ∑ k : Fin (m n), θ n k) :=
  ⟨weightedAlignment_of_spectral_concentration hd hv hθ hpos,
    geometric_alignment_implies_spectral_concentration hd hv hθ hpos⟩

end GeometricAlignment

/-! ### 2. Main Theorem: Spectral Collapse of the Full System -/

section SpectralCollapse

open scoped Matrix.Norms.L2Operator

private lemma opNorm_littleO_trace_jumpMatrix
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (hconc : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) /
        (jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1))
    (hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) ^ 2)) :
    (fun n ↦ ‖B n‖) =o[Filter.atTop] (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace) := by
  let J : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
    fun n ↦ jumpMatrix (m n) (θ n) (v n)
  let hJ : ∀ n, (J n).IsHermitian :=
    fun n ↦ isHermitian_jumpMatrix (m n) (θ n) (v n)
  let hJ_psd : ∀ n, (J n).PosSemidef :=
    fun n ↦ posSemidef_jumpMatrix (hθ n) (v n)
  have hJ_tr_pos := eventually_trace_jumpMatrix_pos hv hpos
  have hlead_pos := eventually_leadingEigenvalue_jumpMatrix_pos hd hv hpos hconc
  have hdiv_sq : Filter.Tendsto
      (fun n ↦ (B n * B n).trace / leadingEigenvalue (hJ n) (hd n) ^ 2)
      Filter.atTop (𝓝 0) := hmoment.tendsto_div_nhds_zero
  have hsq_tend : Filter.Tendsto
      (fun n ↦ (‖B n‖ / (J n).trace) ^ 2) Filter.atTop (𝓝 0) := by
    have hge : ∀ᶠ n in Filter.atTop, (0 : ℝ) ≤ (‖B n‖ / (J n).trace) ^ 2 :=
      Filter.Eventually.of_forall fun n ↦ sq_nonneg _
    have hle : ∀ᶠ n in Filter.atTop,
        (‖B n‖ / (J n).trace) ^ 2 ≤
          (B n * B n).trace / leadingEigenvalue (hJ n) (hd n) ^ 2 := by
      filter_upwards [hlead_pos] with n hn
      have h1 : ‖B n‖ ^ 2 ≤ (B n * B n).trace := opNorm_sq_le_trace_mul_self (hB n).isHermitian
      have h2 : leadingEigenvalue (hJ n) (hd n) ^ 2 ≤ (J n).trace ^ 2 :=
        pow_le_pow_left₀ hn.le (leadingEigenvalue_le_trace (hJ_psd n) (hd n)) 2
      rw [div_pow]
      exact div_le_div₀ ((sq_nonneg ‖B n‖).trans h1) h1 (sq_pos_of_pos hn) h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_sq hge hle
  have hsqrt : Filter.Tendsto
      (fun n ↦ Real.sqrt ((‖B n‖ / (J n).trace) ^ 2)) Filter.atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  have hdiv_norm : Filter.Tendsto (fun n ↦ ‖B n‖ / (J n).trace) Filter.atTop (𝓝 0) := by
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hJ_tr_pos] with n hn
    exact Real.sqrt_sq (div_nonneg (norm_nonneg _) hn.le)
  have hzero : ∀ᶠ n in Filter.atTop, (J n).trace = 0 → ‖B n‖ = 0 := by
    filter_upwards [hJ_tr_pos] with n hn h0
    exact absurd h0 hn.ne'
  exact (Asymptotics.isLittleO_iff_tendsto' hzero).2 hdiv_norm

/-- **Spectral Collapse Under Aligned Jumps**: if the jump directions are aligned in weighted
loss, the background trace is `o(tr J_n)`, and the background second moment `tr(B_n^2)` is
`o(λ_1(J_n)^2)`, then `λ_1(Q_n) / tr(Q_n) → 1` and `effectiveRank Q_n → 1`. -/
theorem spectral_collapse_under_aligned_jumps
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (halign : ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
        (fun n ↦ ∑ k : Fin (m n), θ n k))
    (htrace : (fun n ↦ (B n).trace) =o[Filter.atTop]
      (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace))
    (hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) ^ 2)) :
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + jumpMatrix (m n) (θ n) (v n)
    let hQ : ∀ n, (Q n).PosSemidef :=
      fun n ↦ (hB n).add (posSemidef_jumpMatrix (hθ n) (v n))
    Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
      Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) := by
  intro Q hQ
  have hconc := geometric_alignment_implies_spectral_concentration hd hv hθ hpos halign
  have hop := opNorm_littleO_trace_jumpMatrix hd hB hv hθ hpos hconc hmoment
  obtain ⟨u, hu, halign_u⟩ := halign
  let J : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
    fun n ↦ jumpMatrix (m n) (θ n) (v n)
  have htr_J : ∀ n, (J n).trace = ∑ k : Fin (m n), θ n k :=
    fun n ↦ trace_jumpMatrix (θ n) (hv n)
  have hJ_tr_pos := eventually_trace_jumpMatrix_pos hv hpos
  have hQ_tr_pos := eventually_add_jumpMatrix_trace_pos hB hv hpos
  have hW_div : Filter.Tendsto
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n) / (J n).trace)
      Filter.atTop (𝓝 0) := by
    simpa only [htr_J] using halign_u.tendsto_div_nhds_zero
  have hop_div : Filter.Tendsto (fun n ↦ ‖B n‖ / (J n).trace) Filter.atTop (𝓝 0) :=
    hop.tendsto_div_nhds_zero
  have hB_div : Filter.Tendsto (fun n ↦ (B n).trace / (J n).trace) Filter.atTop (𝓝 0) :=
    htrace.tendsto_div_nhds_zero
  have hlow_tend : Filter.Tendsto
      (fun n ↦ (1 - weightedAlignmentLoss (m n) (θ n) (v n) (u n) / (J n).trace -
        ‖B n‖ / (J n).trace) / ((B n).trace / (J n).trace + 1))
      Filter.atTop (𝓝 1) := by
    have hnum_tend : Filter.Tendsto
        (fun n ↦ 1 - weightedAlignmentLoss (m n) (θ n) (v n) (u n) / (J n).trace -
          ‖B n‖ / (J n).trace)
        Filter.atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hW_div).sub hop_div
      simpa only [Pi.sub_def, sub_zero] using h
    have h := hnum_tend.div (hB_div.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    simpa only [Pi.div_def, zero_add, div_one] using h
  have hle : ∀ᶠ n in Filter.atTop,
      leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace ≤ 1 := by
    filter_upwards [hQ_tr_pos] with n hn
    exact (div_le_one hn).mpr (leadingEigenvalue_le_trace (hQ n) (hd n))
  have hge : ∀ᶠ n in Filter.atTop,
      (1 - weightedAlignmentLoss (m n) (θ n) (v n) (u n) / (J n).trace -
        ‖B n‖ / (J n).trace) / ((B n).trace / (J n).trace + 1) ≤
      leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace := by
    filter_upwards [hJ_tr_pos, hQ_tr_pos] with n hJn hQn
    have : Nonempty (Fin (d n)) := ⟨⟨0, hd n⟩⟩
    have hray := (hQ n).isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (u n)
    rw [hu n, one_pow, mul_one, inner_toEuclideanLin_self_eq_dotProduct] at hray
    have hquad_Q : dotProduct (u n).ofLp (Q n *ᵥ (u n).ofLp) =
        dotProduct (u n).ofLp (B n *ᵥ (u n).ofLp) +
          dotProduct (u n).ofLp (J n *ᵥ (u n).ofLp) := by
      simp only [Q, J, Matrix.add_mulVec, dotProduct_add]
    have hB_quad : -‖B n‖ ≤ dotProduct (u n).ofLp (B n *ᵥ (u n).ofLp) :=
      (abs_le.mp (abs_dotProduct_mulVec_le_opNorm (hB n).isHermitian (hu n))).1
    have hJ_quad : dotProduct (u n).ofLp (J n *ᵥ (u n).ofLp) =
        (J n).trace - weightedAlignmentLoss (m n) (θ n) (v n) (u n) :=
      quadForm_jumpMatrix_eq_trace_sub (θ n) (hv n) (u n)
    have hnum : (J n).trace - weightedAlignmentLoss (m n) (θ n) (v n) (u n) - ‖B n‖ ≤
        leadingEigenvalue (hQ n).isHermitian (hd n) := by
      have hlead_eq : (hQ n).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          leadingEigenvalue (hQ n).isHermitian (hd n) := rfl
      linarith
    have hJn' : (J n).trace ≠ 0 := hJn.ne'
    have hQn' : (B n).trace + (J n).trace ≠ 0 := (Matrix.trace_add (B n) (J n)) ▸ hQn.ne'
    have hfrac : (1 - weightedAlignmentLoss (m n) (θ n) (v n) (u n) / (J n).trace -
        ‖B n‖ / (J n).trace) / ((B n).trace / (J n).trace + 1) =
        ((J n).trace - weightedAlignmentLoss (m n) (θ n) (v n) (u n) - ‖B n‖) /
          (Q n).trace := by
      rw [Matrix.trace_add (B n) (J n)]
      field_simp [hJn', hQn']
    rw [hfrac]
    exact div_le_div_of_nonneg_right hnum hQn.le
  have hcoll : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
      Filter.atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds hge hle
  exact ⟨hcoll, tendsto_effectiveRank_one_of_tendsto_leadingEigenvalue_div_trace hd hQ hQ_tr_pos
    hcoll⟩

/-- **Subleading Eigenvalue Decay**: under the conditions of
`spectral_collapse_under_aligned_jumps`, every subleading eigenvalue `λ_k(Q_n)` (`k ≥ 1` in
`0`-based indexing) satisfies `λ_k(Q_n) = o(tr J_n)`. -/
theorem subleading_eigenvalue_littleO_of_aligned_jumps
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (halign : ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
        (fun n ↦ ∑ k : Fin (m n), θ n k))
    (hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) ^ 2))
    (k : ∀ n, Fin (d n)) (hk : ∀ n, 1 ≤ (k n).1) :
    let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ↦ B n + jumpMatrix (m n) (θ n) (v n)
    let hQ : ∀ n, (Q n).PosSemidef :=
      fun n ↦ (hB n).add (posSemidef_jumpMatrix (hθ n) (v n))
    (fun n ↦ orderedEigenvalues (hQ n).isHermitian (k n)) =o[Filter.atTop]
      (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace) := by
  intro Q hQ
  have hconc := geometric_alignment_implies_spectral_concentration hd hv hθ hpos halign
  have hop := opNorm_littleO_trace_jumpMatrix hd hB hv hθ hpos hconc hmoment
  have hJ_tr_pos := eventually_trace_jumpMatrix_pos hv hpos
  let J : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
    fun n ↦ jumpMatrix (m n) (θ n) (v n)
  let hJ : ∀ n, (J n).IsHermitian :=
    fun n ↦ isHermitian_jumpMatrix (m n) (θ n) (v n)
  have hbound : ∀ n, orderedEigenvalues (hQ n).isHermitian (k n) ≤
      ((J n).trace - leadingEigenvalue (hJ n) (hd n)) + ‖B n‖ := by
    intro n
    have : Nonempty (Fin (d n)) := ⟨⟨0, hd n⟩⟩
    have hweyl := weyl_add_le_eigenvalues (hJ n) (hB n).isHermitian (hd n) (k n)
    have hcongr : orderedEigenvalues (hQ n).isHermitian (k n) =
        orderedEigenvalues ((hJ n).add (hB n).isHermitian) (k n) :=
      orderedEigenvalues_congr (add_comm (B n) (J n)) (hQ n).isHermitian
        ((hJ n).add (hB n).isHermitian) (k n)
    have hB_norm : leadingEigenvalue (hB n).isHermitian (hd n) = ‖B n‖ :=
      (Matrix.PosSemidef.l2_opNorm_eq_eigenvalues₀_zero (hB n)).symm
    have hJ_sub : orderedEigenvalues (hJ n) (k n) ≤
        (J n).trace - leadingEigenvalue (hJ n) (hd n) := by
      have hsum : (J n).trace =
          leadingEigenvalue (hJ n) (hd n) +
            ∑ j ∈ Finset.univ.erase ⟨0, hd n⟩, orderedEigenvalues (hJ n) j := by
        rw [trace_eq_sum_orderedEigenvalues (hJ n)]
        exact (Finset.add_sum_erase Finset.univ (orderedEigenvalues (hJ n))
          (Finset.mem_univ ⟨0, hd n⟩)).symm
      have hne : k n ≠ ⟨0, hd n⟩ := by
        intro heq
        have h0 : (k n).1 = 0 := congrArg Fin.val heq
        linarith [hk n]
      have hsingle : orderedEigenvalues (hJ n) (k n) ≤
          ∑ j ∈ Finset.univ.erase ⟨0, hd n⟩, orderedEigenvalues (hJ n) j :=
        Finset.single_le_sum
          (fun j _ ↦ orderedEigenvalues_nonneg (posSemidef_jumpMatrix (hθ n) (v n)) j)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (k n)⟩)
      linarith
    linarith
  have hdiv_tend : Filter.Tendsto
      (fun n ↦ orderedEigenvalues (hQ n).isHermitian (k n) / (J n).trace)
      Filter.atTop (𝓝 0) := by
    have hge : ∀ᶠ n in Filter.atTop,
        (0 : ℝ) ≤ orderedEigenvalues (hQ n).isHermitian (k n) / (J n).trace := by
      filter_upwards [hJ_tr_pos] with n hn
      exact div_nonneg (orderedEigenvalues_nonneg (hQ n) (k n)) hn.le
    have hle : ∀ᶠ n in Filter.atTop,
        orderedEigenvalues (hQ n).isHermitian (k n) / (J n).trace ≤
          (1 - leadingEigenvalue (hJ n) (hd n) / (J n).trace) + ‖B n‖ / (J n).trace := by
      filter_upwards [hJ_tr_pos] with n hn
      have hrhs : (1 - leadingEigenvalue (hJ n) (hd n) / (J n).trace) + ‖B n‖ / (J n).trace =
          (((J n).trace - leadingEigenvalue (hJ n) (hd n)) + ‖B n‖) / (J n).trace := by
        rw [← div_self hn.ne', ← sub_div, ← add_div]
      rw [hrhs]
      exact div_le_div_of_nonneg_right (hbound n) hn.le
    have hrhs_tend : Filter.Tendsto
        (fun n ↦ (1 - leadingEigenvalue (hJ n) (hd n) / (J n).trace) + ‖B n‖ / (J n).trace)
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto
          (fun n ↦ 1 - leadingEigenvalue (hJ n) (hd n) / (J n).trace)
          Filter.atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hconc
      simpa only [add_zero] using h1.add hop.tendsto_div_nhds_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend hge hle
  have hzero : ∀ᶠ n in Filter.atTop,
      (J n).trace = 0 → orderedEigenvalues (hQ n).isHermitian (k n) = 0 := by
    filter_upwards [hJ_tr_pos] with n hn h0
    exact absurd h0 hn.ne'
  exact (Asymptotics.isLittleO_iff_tendsto' hzero).2 hdiv_tend

end SpectralCollapse

/-! ### 3. Determinant Criterion -/

section DeterminantCriterion

open scoped MatrixOrder

/-- **Determinant Criterion**: for a positive-definite real `d × d` matrix `B` and any `d × d`
real matrix `J`, `(B + J).det = B.det * (1 + (CFC.sqrt B)⁻¹ * J * (CFC.sqrt B)⁻¹).det`. -/
theorem det_add_eq_det_mul_det_one_add_invSqrt {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (J : Matrix (Fin d) (Fin d) ℝ) :
    (B + J).det = B.det * (1 + (CFC.sqrt B)⁻¹ * J * (CFC.sqrt B)⁻¹).det := by
  have hunit : IsUnit (CFC.sqrt B) := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hdet : IsUnit (CFC.sqrt B).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hfac : B + J =
      CFC.sqrt B * (1 + (CFC.sqrt B)⁻¹ * J * (CFC.sqrt B)⁻¹) * CFC.sqrt B := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hsq]
    congr 1
    calc J = 1 * J * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (CFC.sqrt B * (CFC.sqrt B)⁻¹) * J * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet]
      _ = CFC.sqrt B * ((CFC.sqrt B)⁻¹ * J * (CFC.sqrt B)⁻¹) * CFC.sqrt B := by
          simp only [Matrix.mul_assoc]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_comm _ (CFC.sqrt B).det, ← mul_assoc,
    ← Matrix.det_mul, hsq]

end DeterminantCriterion

/-! ### 4. Converse Analysis and Counterexample Without Diffuseness -/

section ConverseAnalysis

/-- **Counterexample Showing Necessity of Background Diffuseness**: on `Fin 2`, taking a rank-1
growing background `B_n = (n + 1)^2 e_0 e_0ᵀ` and isotropic jump matrix `J = e_0 e_0ᵀ + e_1 e_1ᵀ`
yields full spectral collapse (`λ_1(Q_n) / tr(Q_n) → 1` and `effectiveRank Q_n → 1`) while
background trace dominates jump trace and every unit vector has `weightedAlignmentLoss = 1`. -/
theorem converse_without_diffuseness_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
    let θ : Fin 2 → ℝ := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun n ↦ ((n + 1 : ℝ) ^ 2) • Matrix.vecMulVec e₀.ofLp e₀.ofLp
    let J : Matrix (Fin 2) (Fin 2) ℝ := jumpMatrix 2 θ v
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ B n + J
    (∀ n, (B n).PosSemidef) ∧
      ∃ hQ : ∀ n, (Q n).PosSemidef,
        (∀ k : Fin 2, ‖v k‖ = 1) ∧
        Filter.Tendsto
          (fun n ↦ leadingEigenvalue (hQ n).isHermitian (by decide : 0 < 2) / (Q n).trace)
          Filter.atTop (𝓝 1) ∧
        Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) ∧
        Filter.Tendsto (fun n ↦ (B n).trace / J.trace) Filter.atTop Filter.atTop ∧
        (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
          weightedAlignmentLoss 2 θ v u = 1) := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  set v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  set θ : Fin 2 → ℝ := fun _ ↦ 1
  set B : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n ↦ ((n + 1 : ℝ) ^ 2) • Matrix.vecMulVec e₀.ofLp e₀.ofLp
  set J : Matrix (Fin 2) (Fin 2) ℝ := jumpMatrix 2 θ v
  set Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ B n + J
  have hv : ∀ k : Fin 2, ‖v k‖ = 1 := by
    intro k
    fin_cases k <;> simp [v, e₀, e₁]
  have hθ : ∀ k : Fin 2, 0 ≤ θ k := fun _ ↦ zero_le_one
  have hB : ∀ n, (B n).PosSemidef := fun n ↦ by
    have h0 : (Matrix.vecMulVec e₀.ofLp e₀.ofLp).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star e₀.ofLp
    exact h0.smul (sq_nonneg (n + 1 : ℝ))
  have hQ : ∀ n, (Q n).PosSemidef :=
    fun n ↦ (hB n).add (posSemidef_jumpMatrix hθ v)
  have hJ_tr : J.trace = 2 := by
    rw [trace_jumpMatrix θ hv]
    simp [θ]
  have hB_tr : ∀ n, (B n).trace = (n + 1 : ℝ) ^ 2 := by
    intro n
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec]
    have hdot : dotProduct e₀.ofLp e₀.ofLp = 1 := by
      rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]
      simp [e₀]
    rw [hdot, mul_one]
  have hQ_tr : ∀ n, (Q n).trace = (n + 1 : ℝ) ^ 2 + 2 := fun n ↦ by
    rw [Matrix.trace_add, hB_tr n, hJ_tr]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hQ_diag : ∀ n, Q n = Matrix.diagonal ![(n + 1 : ℝ) ^ 2 + 1, 1] := by
    intro n
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, B, J, jumpMatrix_apply, v, θ, e₀, e₁, Matrix.vecMulVec_apply,
        Fin.sum_univ_two]
  have hQ_lead : ∀ n,
      leadingEigenvalue (hQ n).isHermitian (by decide : 0 < 2) = (n + 1 : ℝ) ^ 2 + 1 := by
    intro n
    have hlo : (n + 1 : ℝ) ^ 2 + 1 ≤
        leadingEigenvalue (hQ n).isHermitian (by decide : 0 < 2) := by
      have hray := (hQ n).isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
      rw [he₀_norm, one_pow, mul_one, inner_toEuclideanLin_self_eq_dotProduct] at hray
      have hdot : dotProduct e₀.ofLp (Q n *ᵥ e₀.ofLp) = (n + 1 : ℝ) ^ 2 + 1 := by
        rw [hQ_diag n]
        simp [dotProduct, Matrix.mulVec, e₀]
      have hlead_eq : (hQ n).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          leadingEigenvalue (hQ n).isHermitian (by decide : 0 < 2) := rfl
      linarith
    have hhi : leadingEigenvalue (hQ n).isHermitian (by decide : 0 < 2) ≤
        (n + 1 : ℝ) ^ 2 + 1 := by
      obtain ⟨u, hu, hquad⟩ :=
        exists_unit_eigenvector_leadingEigenvalue (hQ n).isHermitian (by decide : 0 < 2)
      have hdot : dotProduct u.ofLp (Q n *ᵥ u.ofLp) =
          ((n + 1 : ℝ) ^ 2 + 1) * u 0 ^ 2 + u 1 ^ 2 := by
        rw [hQ_diag n]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq u
        rw [hu, one_pow, Fin.sum_univ_two] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
      have hu1 : u 1 ^ 2 ≤ ((n + 1 : ℝ) ^ 2 + 1) * u 1 ^ 2 := by
        nlinarith [sq_nonneg (n + 1 : ℝ), sq_nonneg (u 1)]
      nlinarith
    exact le_antisymm hhi hlo
  have hQ_tr_pos : ∀ᶠ n in Filter.atTop, 0 < (Q n).trace :=
    Filter.Eventually.of_forall fun n ↦ by rw [hQ_tr n]; positivity
  have hat2 : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hcoll : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hQ n).isHermitian (by decide : 0 < 2) / (Q n).trace)
      Filter.atTop (𝓝 1) := by
    have hat : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 + 2) Filter.atTop Filter.atTop :=
      hat2.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2 + 2))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hat
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n + 1 : ℝ) ^ 2 + 2))
        Filter.atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    refine hsub.congr fun n ↦ ?_
    rw [hQ_lead n, hQ_tr n]
    have hne : (n + 1 : ℝ) ^ 2 + 2 ≠ 0 := by positivity
    calc (1 : ℝ) - 1 / ((n + 1 : ℝ) ^ 2 + 2)
        = ((n + 1 : ℝ) ^ 2 + 2) / ((n + 1 : ℝ) ^ 2 + 2) - 1 / ((n + 1 : ℝ) ^ 2 + 2) := by
            rw [div_self hne]
      _ = ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + 2) := by
            rw [← sub_div]
            ring
  have herank : Filter.Tendsto (fun n ↦ effectiveRank (Q n)) Filter.atTop (𝓝 1) :=
    tendsto_effectiveRank_one_of_tendsto_leadingEigenvalue_div_trace
      (fun _ ↦ by decide) hQ hQ_tr_pos hcoll
  have hdom : Filter.Tendsto (fun n ↦ (B n).trace / J.trace) Filter.atTop Filter.atTop := by
    simp_rw [hB_tr, hJ_tr]
    exact hat2.atTop_div_const (by norm_num)
  have hloss : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      weightedAlignmentLoss 2 θ v u = 1 := by
    intro u hu
    rw [weightedAlignmentLoss_def, Fin.sum_univ_two]
    have hi0 : @inner ℝ _ _ e₀ u = u 0 := by
      rw [← dotProduct_ofLp_eq_inner]
      simp [dotProduct, e₀]
    have hi1 : @inner ℝ _ _ e₁ u = u 1 := by
      rw [← dotProduct_ofLp_eq_inner]
      simp [dotProduct, e₁]
    have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
    simp only [v, θ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hi0, hi1]
    linarith
  exact ⟨hB, hQ, hv, hcoll, herank, hdom, hloss⟩

/-- **Weighted Alignment From Spectral Collapse and Trace Dominance**: if the full system
collapses (`λ_1(Q_n) / tr(Q_n) → 1`) and the background trace is asymptotically negligible
(`tr(B_n) = o(tr J_n)`), then the jump directions satisfy weighted geometric alignment. -/
theorem weightedAlignment_of_spectralCollapse_of_traceDominance
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (hcoll : Filter.Tendsto
      (fun n ↦ leadingEigenvalue
        ((hB n).add (posSemidef_jumpMatrix (hθ n) (v n))).isHermitian (hd n) /
        (B n + jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1))
    (htrace : (fun n ↦ (B n).trace) =o[Filter.atTop]
      (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace)) :
    ∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
      (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
        (fun n ↦ ∑ k : Fin (m n), θ n k) := by
  have hJ_tr_pos := eventually_trace_jumpMatrix_pos hv hpos
  have hQ_tr_pos := eventually_add_jumpMatrix_trace_pos hB hv hpos
  let J : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
    fun n ↦ jumpMatrix (m n) (θ n) (v n)
  let hJ : ∀ n, (J n).IsHermitian :=
    fun n ↦ isHermitian_jumpMatrix (m n) (θ n) (v n)
  let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ := fun n ↦ B n + J n
  let hQ : ∀ n, (Q n).PosSemidef := fun n ↦ (hB n).add (posSemidef_jumpMatrix (hθ n) (v n))
  change Filter.Tendsto
    (fun n ↦ leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
    Filter.atTop (𝓝 1) at hcoll
  have hB_div : Filter.Tendsto (fun n ↦ (B n).trace / (J n).trace) Filter.atTop (𝓝 0) :=
    htrace.tendsto_div_nhds_zero
  have hlow_tend : Filter.Tendsto
      (fun n ↦ (leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace) *
        ((B n).trace / (J n).trace + 1) - (B n).trace / (J n).trace)
      Filter.atTop (𝓝 1) := by
    have h := (hcoll.mul (hB_div.add (tendsto_const_nhds (x := (1 : ℝ))))).sub hB_div
    simpa only [Pi.sub_def, Pi.mul_def, zero_add, mul_one, sub_zero] using h
  have hle : ∀ᶠ n in Filter.atTop,
      leadingEigenvalue (hJ n) (hd n) / (J n).trace ≤ 1 := by
    filter_upwards [hJ_tr_pos] with n hn
    exact (div_le_one hn).mpr
      (leadingEigenvalue_le_trace (posSemidef_jumpMatrix (hθ n) (v n)) (hd n))
  have hge : ∀ᶠ n in Filter.atTop,
      (leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace) *
        ((B n).trace / (J n).trace + 1) - (B n).trace / (J n).trace ≤
      leadingEigenvalue (hJ n) (hd n) / (J n).trace := by
    filter_upwards [hJ_tr_pos, hQ_tr_pos] with n hJn hQn
    have hweyl := weyl_add_le_eigenvalues (hJ n) (hB n).isHermitian (hd n) ⟨0, hd n⟩
    have hcongr : leadingEigenvalue (hQ n).isHermitian (hd n) =
        leadingEigenvalue ((hJ n).add (hB n).isHermitian) (hd n) :=
      orderedEigenvalues_congr (add_comm (B n) (J n)) (hQ n).isHermitian
        ((hJ n).add (hB n).isHermitian) ⟨0, hd n⟩
    have hB_le : leadingEigenvalue (hB n).isHermitian (hd n) ≤ (B n).trace :=
      leadingEigenvalue_le_trace (hB n) (hd n)
    have hnum : leadingEigenvalue (hQ n).isHermitian (hd n) - (B n).trace ≤
        leadingEigenvalue (hJ n) (hd n) := by
      have h1 : leadingEigenvalue ((hJ n).add (hB n).isHermitian) (hd n) ≤
          leadingEigenvalue (hJ n) (hd n) + leadingEigenvalue (hB n).isHermitian (hd n) := hweyl
      linarith
    have hJn' : (J n).trace ≠ 0 := hJn.ne'
    have hQn' : (B n).trace + (J n).trace ≠ 0 := (Matrix.trace_add (B n) (J n)) ▸ hQn.ne'
    have hfrac : (leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace) *
        ((B n).trace / (J n).trace + 1) - (B n).trace / (J n).trace =
        (leadingEigenvalue (hQ n).isHermitian (hd n) - (B n).trace) / (J n).trace := by
      rw [Matrix.trace_add (B n) (J n)]
      field_simp [hJn', hQn']
    rw [hfrac]
    exact div_le_div_of_nonneg_right hnum hJn.le
  have hJ_conc : Filter.Tendsto
      (fun n ↦ leadingEigenvalue (hJ n) (hd n) / (J n).trace) Filter.atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds hge hle
  exact weightedAlignment_of_spectral_concentration hd hv hθ hpos hJ_conc

/-- **Full Converse Characterization for Diffuse Backgrounds**: if the full system collapses
(`λ_1(Q_n) / tr(Q_n) → 1`) and the background satisfies the diffuseness bound
`λ_1(B_n) ≤ c * tr(B_n)` for some constant `c < 1`, then all three sufficient conditions hold:
(a) `tr(B_n) = o(tr J_n)`, (b) `tr(B_n^2) = o(λ_1(J_n)^2)`, and (c) weighted geometric alignment
of the jump directions. -/
theorem spectralCollapse_converse_of_diffuse
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} (hB : ∀ n, (B n).PosSemidef)
    {m : ℕ → ℕ} {θ : ∀ n, Fin (m n) → ℝ}
    {v : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    (hv : ∀ n k, ‖v n k‖ = 1) (hθ : ∀ n k, 0 ≤ θ n k)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < ∑ k : Fin (m n), θ n k)
    (hcoll : Filter.Tendsto
      (fun n ↦ leadingEigenvalue
        ((hB n).add (posSemidef_jumpMatrix (hθ n) (v n))).isHermitian (hd n) /
        (B n + jumpMatrix (m n) (θ n) (v n)).trace)
      Filter.atTop (𝓝 1))
    (hdiff : ∃ c < (1 : ℝ), ∀ᶠ n in Filter.atTop,
      leadingEigenvalue (hB n).isHermitian (hd n) ≤ c * (B n).trace) :
    (fun n ↦ (B n).trace) =o[Filter.atTop] (fun n ↦ (jumpMatrix (m n) (θ n) (v n)).trace) ∧
      (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
        (fun n ↦ leadingEigenvalue (isHermitian_jumpMatrix (m n) (θ n) (v n)) (hd n) ^ 2) ∧
      (∃ u : ∀ n, EuclideanSpace ℝ (Fin (d n)), (∀ n, ‖u n‖ = 1) ∧
        (fun n ↦ weightedAlignmentLoss (m n) (θ n) (v n) (u n)) =o[Filter.atTop]
          (fun n ↦ ∑ k : Fin (m n), θ n k)) := by
  obtain ⟨c, hc, hdiff_ev⟩ := hdiff
  have hJ_tr_pos := eventually_trace_jumpMatrix_pos hv hpos
  have hQ_tr_pos := eventually_add_jumpMatrix_trace_pos hB hv hpos
  let J : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ :=
    fun n ↦ jumpMatrix (m n) (θ n) (v n)
  let hJ : ∀ n, (J n).IsHermitian :=
    fun n ↦ isHermitian_jumpMatrix (m n) (θ n) (v n)
  let Q : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ := fun n ↦ B n + J n
  let hQ : ∀ n, (Q n).PosSemidef := fun n ↦ (hB n).add (posSemidef_jumpMatrix (hθ n) (v n))
  have hc_pos : 0 < 1 - c := sub_pos.mpr hc
  have hBQ_tend : Filter.Tendsto (fun n ↦ (B n).trace / (Q n).trace) Filter.atTop (𝓝 0) := by
    have hge : ∀ᶠ n in Filter.atTop, (0 : ℝ) ≤ (B n).trace / (Q n).trace := by
      filter_upwards [hQ_tr_pos] with n hn
      exact div_nonneg (posSemidef_trace_nonneg (hB n)) hn.le
    have hle : ∀ᶠ n in Filter.atTop,
        (B n).trace / (Q n).trace ≤
          (1 - c)⁻¹ * (1 - leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace) := by
      filter_upwards [hQ_tr_pos, hdiff_ev] with n hQn hBn
      have hweyl := weyl_add_le_eigenvalues (hB n).isHermitian (hJ n) (hd n) ⟨0, hd n⟩
      have hJ_le : leadingEigenvalue (hJ n) (hd n) ≤ (J n).trace :=
        leadingEigenvalue_le_trace (posSemidef_jumpMatrix (hθ n) (v n)) (hd n)
      have hdiff_tr : (1 - c) * (B n).trace ≤
          (Q n).trace - leadingEigenvalue (hQ n).isHermitian (hd n) := by
        have h1 : leadingEigenvalue (hQ n).isHermitian (hd n) ≤
            leadingEigenvalue (hB n).isHermitian (hd n) + leadingEigenvalue (hJ n) (hd n) :=
          hweyl
        have h2 : (Q n).trace = (B n).trace + (J n).trace := Matrix.trace_add (B n) (J n)
        linarith
      have hdiv_le : (1 - c) * ((B n).trace / (Q n).trace) ≤
          1 - leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace := by
        rw [mul_div_assoc']
        calc (1 - c) * (B n).trace / (Q n).trace
            ≤ ((Q n).trace - leadingEigenvalue (hQ n).isHermitian (hd n)) / (Q n).trace :=
              div_le_div_of_nonneg_right hdiff_tr hQn.le
          _ = 1 - leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace := by
              rw [sub_div, div_self hQn.ne']
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (inv_nonneg.mpr hc_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
    have hrhs : Filter.Tendsto
        (fun n ↦ (1 - c)⁻¹ * (1 - leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace))
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto
          (fun n ↦ 1 - leadingEigenvalue (hQ n).isHermitian (hd n) / (Q n).trace)
          Filter.atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcoll
      simpa only [mul_zero] using (tendsto_const_nhds (x := (1 - c)⁻¹)).mul h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs hge hle
  have hJQ_tend : Filter.Tendsto (fun n ↦ (J n).trace / (Q n).trace) Filter.atTop (𝓝 1) := by
    have hsub : Filter.Tendsto (fun n ↦ (1 : ℝ) - (B n).trace / (Q n).trace)
        Filter.atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hBQ_tend
    refine hsub.congr' ?_
    filter_upwards [hQ_tr_pos] with n hn
    rw [← div_self hn.ne', ← sub_div, Matrix.trace_add (B n) (J n), add_sub_cancel_left]
  have hBJ_tend : Filter.Tendsto (fun n ↦ (B n).trace / (J n).trace) Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto
        (fun n ↦ ((B n).trace / (Q n).trace) / ((J n).trace / (Q n).trace))
        Filter.atTop (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hBQ_tend.div hJQ_tend one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [hQ_tr_pos] with n hQn
    exact div_div_div_cancel_right₀ hQn.ne' _ _
  have hzero_J : ∀ᶠ n in Filter.atTop, (J n).trace = 0 → (B n).trace = 0 := by
    filter_upwards [hJ_tr_pos] with n hn h0
    exact absurd h0 hn.ne'
  have htrace : (fun n ↦ (B n).trace) =o[Filter.atTop] (fun n ↦ (J n).trace) :=
    (Asymptotics.isLittleO_iff_tendsto' hzero_J).2 hBJ_tend
  have halign :=
    weightedAlignment_of_spectralCollapse_of_traceDominance hd hB hv hθ hpos hcoll htrace
  have hJ_conc := geometric_alignment_implies_spectral_concentration hd hv hθ hpos halign
  have hlead_pos := eventually_leadingEigenvalue_jumpMatrix_pos hd hv hpos hJ_conc
  have hmoment : (fun n ↦ (B n * B n).trace) =o[Filter.atTop]
      (fun n ↦ leadingEigenvalue (hJ n) (hd n) ^ 2) := by
    open scoped Matrix.Norms.L2Operator in
    have hBB_nn : ∀ n, 0 ≤ (B n * B n).trace := fun n ↦ by
      rw [trace_sq_eq_sum_sq_orderedEigenvalues (hB n).isHermitian]
      exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hge : ∀ᶠ n in Filter.atTop,
        (0 : ℝ) ≤ (B n * B n).trace / leadingEigenvalue (hJ n) (hd n) ^ 2 := by
      filter_upwards [hlead_pos] with n _
      exact div_nonneg (hBB_nn n) (sq_nonneg _)
    have hle : ∀ᶠ n in Filter.atTop,
        (B n * B n).trace / leadingEigenvalue (hJ n) (hd n) ^ 2 ≤
          (((B n).trace / (J n).trace) / (leadingEigenvalue (hJ n) (hd n) / (J n).trace)) ^ 2 := by
      filter_upwards [hJ_tr_pos, hlead_pos] with n hJn hLn
      have hBB_le : (B n * B n).trace ≤ (B n).trace ^ 2 := by
        calc (B n * B n).trace
            ≤ ‖B n‖ * (B n).trace := (hB n).trace_sq_le_l2_opNorm_mul_trace
          _ ≤ (B n).trace * (B n).trace :=
              mul_le_mul_of_nonneg_right (hB n).l2_opNorm_le_trace
                (posSemidef_trace_nonneg (hB n))
          _ = (B n).trace ^ 2 := (sq _).symm
      have hratio : ((B n).trace / (J n).trace) / (leadingEigenvalue (hJ n) (hd n) / (J n).trace) =
          (B n).trace / leadingEigenvalue (hJ n) (hd n) :=
        div_div_div_cancel_right₀ hJn.ne' _ _
      rw [hratio, div_pow]
      exact div_le_div_of_nonneg_right hBB_le (sq_nonneg _)
    have hrhs : Filter.Tendsto
        (fun n ↦ (((B n).trace / (J n).trace) /
          (leadingEigenvalue (hJ n) (hd n) / (J n).trace)) ^ 2)
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto
          (fun n ↦ ((B n).trace / (J n).trace) / (leadingEigenvalue (hJ n) (hd n) / (J n).trace))
          Filter.atTop (𝓝 0) := by
        simpa only [Pi.div_def, zero_div] using hBJ_tend.div hJ_conc one_ne_zero
      simpa using h1.pow 2
    have htend_mom : Filter.Tendsto
        (fun n ↦ (B n * B n).trace / leadingEigenvalue (hJ n) (hd n) ^ 2)
        Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs hge hle
    have hzero_L : ∀ᶠ n in Filter.atTop,
        leadingEigenvalue (hJ n) (hd n) ^ 2 = 0 → (B n * B n).trace = 0 := by
      filter_upwards [hlead_pos] with n hn h0
      exact absurd h0 (sq_pos_of_pos hn).ne'
    exact (Asymptotics.isLittleO_iff_tendsto' hzero_L).2 htend_mom
  exact ⟨htrace, hmoment, halign⟩

end ConverseAnalysis

end Papers.arxiv_2606_25810
