module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.Topology.Order.DecreasingRearrangement

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Matrix Embedding, Finite-Rank Approximation, and Rank-One Witness Bounds

Infinite-dimensional trace-class `S₁` infrastructure for Step III and the lower bound of Corollary
`cor:scale` in Yong Jiao, Sijie Luo, and Lian Wu, *The Sharp Scale Inequality for the Schatten Trace
Class* (`arXiv:2610.21445`).

Given any complex Hilbert space `H` and linear isometry `ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H`,
conjugation `A ↦ ι ∘L A ∘L ι†` embeds `(Matrix (Fin d) (Fin d) ℂ, Matrix.schattenNorm 1)`
linearly and isometrically into the Schatten trace-class Banach carrier
`((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier`. Using the Schmidt
singular value decomposition (`IsCompactOperator.exists_orthonormal_hasSum_rankOne`) and decreasing
rearrangement summability, any finite family of trace-class operators on `H` can be simultaneously
approximated in trace norm by matrices embedded via a common finite-dimensional subspace isometry.
On the dual side, orthogonal unit rank-one projections `rankOneTraceClass u u` and
`rankOneTraceClass v v` have trace-class distance `2`, and `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`)
admits countable and finite orthonormal families, yielding a non-commuting trace-class witness pair
on an infinite-dimensional Hilbert space.

## Main declarations

- **Matrix-to-`S₁(H)` isometric embedding**: `TauCeti.mem_traceClass_matrixEmbed`,
  `TauCeti.matrixToTraceClass`, `TauCeti.matrixToTraceClass_def`,
  `TauCeti.toContinuousLinearMap_matrixToTraceClass`, `TauCeti.matrixToTraceClass_zero`,
  `TauCeti.matrixToTraceClass_add`, `TauCeti.matrixToTraceClass_sub`,
  `TauCeti.matrixToTraceClass_neg`, `TauCeti.matrixToTraceClass_smul`,
  `TauCeti.matrixToTraceClass_apply_isometry`, `TauCeti.norm_matrixToTraceClass`.
- **Simultaneous SVD finite-rank approximation (Step III)**:
  `TauCeti.summable_of_singularValue_eq_decreasingRearrangement`,
  `TauCeti.nuclearENorm_sub_sum_rankOne_le_tsum`,
  `TauCeti.exists_matrix_approx_of_finite_traceClass`.
- **Rank-one orthogonal projection `S₁` norm and `ℓ²(ℕ, ℂ)` orthonormal witnesses**:
  `TauCeti.mem_traceClass_rankOne`, `TauCeti.rankOneTraceClass`,
  `TauCeti.rankOneTraceClass_def`, `TauCeti.toContinuousLinearMap_rankOneTraceClass`,
  `TauCeti.norm_rankOneTraceClass`, `TauCeti.norm_rankOneTraceClass_sub_self_eq_two`,
  `TauCeti.orthonormal_lp_single_two`, `TauCeti.exists_orthonormal_seq_lp_two`,
  `TauCeti.exists_orthonormal_family_lp_two`.
- **Infinite-dimensional non-vacuity witness**:
  `TauCeti.exists_noncommuting_traceClass_lp_two`.

## Source correspondence

Corresponds to `Schatten-class-geometry-JLW.tex`, Section 6:
- Proof of Theorem `\label{thm:main}`, Step III:
  `TauCeti.matrixToTraceClass`, `TauCeti.norm_matrixToTraceClass`,
  `TauCeti.summable_of_singularValue_eq_decreasingRearrangement`,
  `TauCeti.nuclearENorm_sub_sum_rankOne_le_tsum`,
  `TauCeti.exists_matrix_approx_of_finite_traceClass`.
- Lower bound of Corollary `\label{cor:scale}`:
  `TauCeti.rankOneTraceClass`, `TauCeti.norm_rankOneTraceClass`,
  `TauCeti.norm_rankOneTraceClass_sub_self_eq_two`, `TauCeti.exists_orthonormal_seq_lp_two`,
  `TauCeti.exists_orthonormal_family_lp_two`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Filter Topology InnerProductSpace TauCeti
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder ComplexOrder

/-! ### Isometric Matrix-to-Trace-Class Embedding -/

section MatrixToTraceClass

private lemma singularValue_matrixEmbed_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ}
    (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H) (A : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (ι.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap A.toEuclideanLin ∘L
        ι.toContinuousLinearMap.adjoint).singularValue k =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).singularValue k := by
  let ιL : EuclideanSpace ℂ (Fin d) →L[ℂ] H := ι.toContinuousLinearMap
  let A_clm : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  have hι : ‖ιL‖₊ ≤ 1 := NNReal.coe_le_coe.mp ι.norm_toContinuousLinearMap_le
  have hι_adj : ‖ιL.adjoint‖₊ ≤ 1 := by
    simpa [ContinuousLinearMap.adjoint.nnNorm_map] using hι
  refine le_antisymm ?_ ?_
  · calc (ιL ∘L A_clm ∘L ιL.adjoint).singularValue k
        ≤ ‖ιL‖₊ * A_clm.singularValue k * ‖ιL.adjoint‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le ιL A_clm ιL.adjoint k
      _ ≤ 1 * A_clm.singularValue k * 1 := by gcongr
      _ = A_clm.singularValue k := by rw [one_mul, mul_one]
  · have hcomp : ιL.adjoint ∘L (ιL ∘L A_clm ∘L ιL.adjoint) ∘L ιL = A_clm := by
      apply ContinuousLinearMap.ext
      intro x
      have hid (y : EuclideanSpace ℂ (Fin d)) : ιL.adjoint (ιL y) = y :=
        DFunLike.congr_fun ι.adjoint_comp_self y
      simp [hid]
    calc A_clm.singularValue k
        = (ιL.adjoint ∘L (ιL ∘L A_clm ∘L ιL.adjoint) ∘L ιL).singularValue k := by rw [hcomp]
      _ ≤ ‖ιL.adjoint‖₊ * (ιL ∘L A_clm ∘L ιL.adjoint).singularValue k * ‖ιL‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le ιL.adjoint _ ιL k
      _ ≤ 1 * (ιL ∘L A_clm ∘L ιL.adjoint).singularValue k * 1 := by gcongr
      _ = (ιL ∘L A_clm ∘L ιL.adjoint).singularValue k := by rw [one_mul, mul_one]

private lemma nuclearENorm_toEuclideanLin_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).nuclearENorm =
      ENNReal.ofReal (Matrix.schattenNorm 1 A) := by
  let A_clm := LinearMap.toContinuousLinearMap A.toEuclideanLin
  have hterm (k : ℕ) : (A_clm.singularValue k : ℝ≥0∞) =
      ENNReal.ofReal (A.toEuclideanLin.singularValues k) := by
    rw [← ENNReal.ofReal_coe_nnreal, A_clm.singularValue_eq_linearMap_singularValues k]
    rfl
  change A_clm.nuclearENorm = _
  rw [ContinuousLinearMap.nuclearENorm_def]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range d)]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ A.toEuclideanLin.singularValues_nonneg k,
      ← Fin.sum_univ_eq_sum_range, Matrix.schattenNorm_one]
    congr 1
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin d).symm) _ _ fun _ ↦ rfl
  · intro k hk
    have hge : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) ≤ k := by
      rw [finrank_euclideanSpace_fin]
      exact not_lt.mp (by simpa [Finset.mem_range] using hk)
    rw [A.toEuclideanLin.singularValues_of_finrank_le hge, ENNReal.ofReal_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugating a finite complex matrix `A : Matrix (Fin d) (Fin d) ℂ` by a linear isometry
`ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H` yields an operator in the trace-class submodule of `H`. -/
theorem mem_traceClass_matrixEmbed {d : ℕ}
    (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H) (A : Matrix (Fin d) (Fin d) ℂ) :
    ι.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap A.toEuclideanLin ∘L
        ι.toContinuousLinearMap.adjoint ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_def]
  simp_rw [singularValue_matrixEmbed_eq ι A]
  rw [← ContinuousLinearMap.nuclearENorm_def, nuclearENorm_toEuclideanLin_eq A]
  exact ENNReal.ofReal_lt_top

/-- Embeds a finite complex matrix `A : Matrix (Fin d) (Fin d) ℂ` into the trace-class ideal
`S₁(H)` via conjugation `ι ∘L A ∘L ι†` along a linear isometry
`ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H`. -/
def matrixToTraceClass {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
  ⟨ι.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap A.toEuclideanLin ∘L
      ι.toContinuousLinearMap.adjoint,
    mem_traceClass_matrixEmbed ι A⟩

/-- Definitional expansion of the underlying bounded operator of `TauCeti.matrixToTraceClass`. -/
theorem matrixToTraceClass_def {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (matrixToTraceClass ι A).toContinuousLinearMap =
      ι.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap A.toEuclideanLin ∘L
        ι.toContinuousLinearMap.adjoint := rfl

@[simp, grind =]
theorem toContinuousLinearMap_matrixToTraceClass {d : ℕ}
    (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H) (A : Matrix (Fin d) (Fin d) ℂ) :
    (matrixToTraceClass ι A).toContinuousLinearMap =
      ι.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap A.toEuclideanLin ∘L
        ι.toContinuousLinearMap.adjoint := rfl

/-- The matrix-to-trace-class embedding maps `0` to `0`. -/
@[simp]
theorem matrixToTraceClass_zero {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H) :
    matrixToTraceClass ι (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext x
  simp

/-- Additivity of `TauCeti.matrixToTraceClass`. -/
@[simp]
theorem matrixToTraceClass_add {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixToTraceClass ι (A + B) = matrixToTraceClass ι A + matrixToTraceClass ι B := by
  ext x
  simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]

/-- Subtractivity of `TauCeti.matrixToTraceClass`. -/
@[simp]
theorem matrixToTraceClass_sub {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixToTraceClass ι (A - B) = matrixToTraceClass ι A - matrixToTraceClass ι B := by
  ext x
  simp [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

/-- Negation equivariance of `TauCeti.matrixToTraceClass`. -/
@[simp]
theorem matrixToTraceClass_neg {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixToTraceClass ι (-A) = -matrixToTraceClass ι A := by
  ext x
  simp

/-- Complex scalar homogeneity of `TauCeti.matrixToTraceClass`. -/
@[simp]
theorem matrixToTraceClass_smul {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixToTraceClass ι (c • A) = c • matrixToTraceClass ι A := by
  ext x
  simp

/-- Evaluating `matrixToTraceClass ι A` on an image vector `ι x` equals `ι (A x)`. -/
theorem matrixToTraceClass_apply_isometry {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (A : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) :
    (matrixToTraceClass ι A).toContinuousLinearMap (ι x) = ι (A.toEuclideanLin x) := by
  rw [toContinuousLinearMap_matrixToTraceClass, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hid : ι.toContinuousLinearMap.adjoint (ι x) = x :=
    DFunLike.congr_fun ι.adjoint_comp_self x
  rw [hid]
  rfl

/-- **Trace-norm isometry of `TauCeti.matrixToTraceClass`.** For every linear isometry
`ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H` and complex matrix `A : Matrix (Fin d) (Fin d) ℂ`,
`‖matrixToTraceClass ι A‖ = Matrix.schattenNorm 1 A`. -/
theorem norm_matrixToTraceClass {d : ℕ} (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖matrixToTraceClass ι A‖ = Matrix.schattenNorm 1 A := by
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, toContinuousLinearMap_matrixToTraceClass,
    ContinuousLinearMap.nuclearENorm_def]
  simp_rw [singularValue_matrixEmbed_eq ι A]
  rw [← ContinuousLinearMap.nuclearENorm_def, nuclearENorm_toEuclideanLin_eq A,
    ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg 1 A)]

end MatrixToTraceClass

/-! ### Simultaneous SVD Finite-Rank Approximation (Step III) -/

section SimultaneousApprox

/-- If `T : H →L[ℂ] H` has summable approximation numbers and its approximation numbers equal
the decreasing rearrangement of a bounded nonnegative family `σ : ι → ℝ`, then `σ` is
summable. -/
theorem summable_of_singularValue_eq_decreasingRearrangement
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} {T : H →L[ℂ] H} (hT : Summable T.singularValue)
    {σ : ι → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσ_bdd : BddAbove (Set.range σ))
    (hsing : ∀ k : ℕ, (T.singularValue k : ℝ) = TauCeti.decreasingRearrangement σ k) :
    Summable σ := by
  classical
  have hT_real : Summable (fun k : ℕ ↦ (T.singularValue k : ℝ)) := NNReal.summable_coe.2 hT
  refine summable_of_sum_le hσ₀ (c := ∑' k : ℕ, (T.singularValue k : ℝ)) fun s ↦ ?_
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : Fin s.card → ℝ := fun k ↦ σ (e k)
  let p := Tuple.sortDesc f
  let g : Fin s.card ↪ ι :=
    p.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hgk (k : Fin s.card) : g k = (e (p k) : ι) := by simp [g]
  have hg_anti : Antitone (σ ∘ g) := Tuple.antitone_sortDesc f
  have hle (k : Fin s.card) : σ (g k) ≤ (T.singularValue k.1 : ℝ) := by
    rw [hsing k.1]
    refine TauCeti.le_decreasingRearrangement hσ_bdd (s := (Finset.Iic k).map g) (by simp) ?_
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hg_anti (Finset.mem_Iic.mp hj)
  calc
    ∑ i ∈ s, σ i = ∑ k : Fin s.card, σ (g k) := by
      rw [← Finset.sum_coe_sort s, ← e.sum_comp, ← Equiv.sum_comp p]
      simp only [hgk]
    _ ≤ ∑ k : Fin s.card, (T.singularValue k.1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hle k
    _ = ∑ k ∈ Finset.range s.card, (T.singularValue k : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (T.singularValue k : ℝ)) _
    _ ≤ ∑' k : ℕ, (T.singularValue k : ℝ) :=
        hT_real.sum_le_tsum (Finset.range s.card) fun k _ ↦ NNReal.coe_nonneg _

private lemma nuclearENorm_rankOne_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    (InnerProductSpace.rankOne ℂ u v).nuclearENorm = ‖u‖ₑ * ‖v‖ₑ := by
  rw [InnerProductSpace.rankOne_def, ContinuousLinearMap.nuclearENorm_smulRight, mul_comm,
    ← ofReal_norm (innerSL ℂ v), innerSL_apply_norm, ofReal_norm]

/-- Tail bound for a finite truncation of a Schmidt/SVD rank-one series in the nuclear gauge. -/
theorem nuclearENorm_sub_sum_rankOne_le_tsum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {T : H →L[ℂ] H} {e g : ι → H} {σ : ι → ℝ}
    (he : Orthonormal ℂ e) (hg : Orthonormal ℂ g) (hσ₀ : ∀ i, 0 ≤ σ i)
    (hsum : HasSum (fun i ↦ (σ i : ℂ) • InnerProductSpace.rankOne ℂ (g i) (e i)) T)
    (s : Finset ι) :
    (T - ∑ i ∈ s, (σ i : ℂ) • InnerProductSpace.rankOne ℂ (g i) (e i)).nuclearENorm ≤
      ∑' i : {i : ι // i ∉ s}, ENNReal.ofReal (σ i) := by
  have hcompl := (Finset.hasSum_iff_compl s).mp hsum
  refine (ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum hcompl).trans_eq ?_
  refine tsum_congr fun i ↦ ?_
  rw [ContinuousLinearMap.nuclearENorm_smul, nuclearENorm_rankOne_eq,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hσ₀ i),
    ← ofReal_norm, ← ofReal_norm, hg.1 i, he.1 i, ENNReal.ofReal_one, mul_one, mul_one]

private lemma exists_finset_approx_of_traceClass
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset H) (R : H →L[ℂ] H),
      (T.toContinuousLinearMap - R).nuclearENorm < ENNReal.ofReal ε ∧
      ∀ P : H →L[ℂ] H, P.adjoint = P → (∀ v ∈ S, P v = v) → P ∘L R ∘L P = R := by
  classical
  have hT_ne_top : T.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
    simpa [OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_traceClass] using
      T.gauge_lt_top.ne
  have hT_sum : Summable T.toContinuousLinearMap.singularValue :=
    T.toContinuousLinearMap.nuclearENorm_ne_top_iff_summable.mp hT_ne_top
  have hT_compact : IsCompactOperator T.toContinuousLinearMap :=
    ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top hT_ne_top
  obtain ⟨ι, e, g, σ, -, he, hg, hσ_pos, hσ_null, hsum, hsing⟩ :=
    hT_compact.exists_orthonormal_hasSum_rankOne
  have hσ₀ : ∀ i, 0 ≤ σ i := fun i ↦ (hσ_pos i).le
  have hσ_sum : Summable σ := summable_of_singularValue_eq_decreasingRearrangement
    hT_sum hσ₀ hσ_null.bddAbove_range_of_cofinite hsing
  have hσ_enorm_ne_top : (∑' i, ENNReal.ofReal (σ i)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hσ₀ hσ_sum]
    exact ENNReal.ofReal_ne_top
  obtain ⟨s, hs⟩ :=
    ((ENNReal.tendsto_tsum_compl_atTop_zero hσ_enorm_ne_top).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  let R : H →L[ℂ] H := ∑ i ∈ s, (σ i : ℂ) • InnerProductSpace.rankOne ℂ (g i) (e i)
  refine ⟨s.image e ∪ s.image g, R, ?_, fun P hP_sa hP_fix ↦ ?_⟩
  · exact (nuclearENorm_sub_sum_rankOne_le_tsum he hg hσ₀ hsum s).trans_lt hs
  · have hterm (i : ι) (hi : i ∈ s) (y : H) :
        (P ∘L ((σ i : ℂ) • InnerProductSpace.rankOne ℂ (g i) (e i)) ∘L P) y =
          ((σ i : ℂ) • InnerProductSpace.rankOne ℂ (g i) (e i)) y := by
      have he_fix : P (e i) = e i :=
        hP_fix _ (Finset.mem_union_left _ (Finset.mem_image_of_mem e hi))
      have hg_fix : P (g i) = g i :=
        hP_fix _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hi))
      have hinner : ⟪e i, P y⟫_ℂ = ⟪e i, y⟫_ℂ := by
        calc ⟪e i, P y⟫_ℂ = ⟪P.adjoint (e i), y⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left P y (e i)).symm
          _ = ⟪P (e i), y⟫_ℂ := by rw [hP_sa]
          _ = ⟪e i, y⟫_ℂ := by rw [he_fix]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, InnerProductSpace.rankOne_apply,
        map_smul, hg_fix, hinner]
    apply ContinuousLinearMap.ext
    intro y
    simp only [R, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simpa only [ContinuousLinearMap.comp_apply] using hterm i hi y

/-- **Simultaneous finite-rank matrix approximation in `S₁(H)` (Step III).** Any finite family of
trace-class operators on a complex Hilbert space `H` can be uniformly approximated in trace norm to
arbitrary precision `ε > 0` by `d × d` matrices embedded via a common linear isometry
`ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H`. -/
theorem exists_matrix_approx_of_finite_traceClass
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α : Type*} [Finite α]
    (f : α → ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H) (A : α → Matrix (Fin d) (Fin d) ℂ),
      ∀ x : α, ‖f x - matrixToTraceClass ι (A x)‖ < ε := by
  classical
  choose S_x R_x hR_err hR_proj using fun x : α ↦ exists_finset_approx_of_traceClass (f x) hε
  let S : Set H := ⋃ x : α, (S_x x : Set H)
  have hS_fin : S.Finite := Set.finite_iUnion fun x ↦ (S_x x).finite_toSet
  let V : Submodule ℂ H := Submodule.span ℂ S
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hS_fin
  let d : ℕ := Module.finrank ℂ V
  let b : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
  let ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H := V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let ιL : EuclideanSpace ℂ (Fin d) →L[ℂ] H := ι.toContinuousLinearMap
  let P : H →L[ℂ] H := ιL ∘L ιL.adjoint
  have hP_sa : P.adjoint = P := by
    simp [P, ContinuousLinearMap.adjoint_comp]
  have hP_fix : ∀ x : α, ∀ v ∈ S_x x, P v = v := by
    intro x v hv
    have hvV : v ∈ V := Submodule.subset_span (Set.mem_iUnion.mpr ⟨x, hv⟩)
    let u : EuclideanSpace ℂ (Fin d) := b.repr ⟨v, hvV⟩
    have huv : ι u = v := by
      simp [ι, u]
    calc P v = ιL (ιL.adjoint (ιL u)) := by
          simp only [P, ContinuousLinearMap.comp_apply, ← huv]; rfl
      _ = ιL ((ιL.adjoint ∘L ιL) u) := rfl
      _ = ιL u := by
          rw [ι.adjoint_comp_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      _ = v := huv
  let e : Module.Basis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
  let A : α → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    LinearMap.toMatrix e e
      ((ιL.adjoint ∘L R_x x ∘L ιL : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
        EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
  refine ⟨d, ι, A, fun x ↦ ?_⟩
  have hA_clm :
      LinearMap.toContinuousLinearMap (A x).toEuclideanLin = ιL.adjoint ∘L R_x x ∘L ιL := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change (A x).toEuclideanLin y = (ιL.adjoint ∘L R_x x ∘L ιL) y
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact congrFun (congrArg DFunLike.coe (Matrix.toLin_toMatrix e e _)) y
  have hMat_eq : (matrixToTraceClass ι (A x)).toContinuousLinearMap = R_x x := by
    rw [toContinuousLinearMap_matrixToTraceClass, hA_clm]
    calc ιL ∘L (ιL.adjoint ∘L R_x x ∘L ιL) ∘L ιL.adjoint
        = P ∘L R_x x ∘L P := by simp only [P, ContinuousLinearMap.comp_assoc]
      _ = R_x x := hR_proj x P hP_sa (hP_fix x)
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, OperatorGauge.Carrier.toContinuousLinearMap_sub,
    hMat_eq]
  have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hR_err x)
  rwa [ENNReal.toReal_ofReal hε.le] at hlt

/-- Expresses `‖a - b‖` on the trace-class carrier directly via the trace-class gauge `.toReal`
applied to `a.1 - b.1`. -/
theorem norm_sub_eq_traceClass_gauge_toReal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier) :
    ‖a - b‖ = ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H (a.1 - b.1)).toReal := by
  rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.toContinuousLinearMap_sub]

/-- Simultaneous finite-rank matrix approximation in `S₁(H)` stated directly in terms of the
trace-class gauge `.toReal` on `H →L[ℂ] H`. -/
theorem exists_matrix_approx_gauge_of_finite_traceClass
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α : Type*} [Finite α]
    (f : α → ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H) (A : α → Matrix (Fin d) (Fin d) ℂ),
      ∀ x : α,
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H
          ((f x).1 - (matrixToTraceClass ι (A x)).1)).toReal < ε := by
  obtain ⟨d, ι, A, hA⟩ := exists_matrix_approx_of_finite_traceClass f hε
  exact ⟨d, ι, A, fun x ↦ by simpa only [norm_sub_eq_traceClass_gauge_toReal] using hA x⟩

end SimultaneousApprox

/-! ### Rank-One Projections in `S₁(H)` and Orthonormal Witnesses in `ℓ²(ℕ, ℂ)` -/

section RankOneAndWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any rank-one operator `InnerProductSpace.rankOne ℂ u v` lies in the trace-class submodule
of `H`. -/
theorem mem_traceClass_rankOne (u v : H) :
    InnerProductSpace.rankOne ℂ u v ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, nuclearENorm_rankOne_eq]
  exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top

/-- The rank-one operator `h ↦ ⟪v, h⟫ u` bundled in the trace-class Banach carrier `S₁(H)`. -/
def rankOneTraceClass (u v : H) :
    ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
  ⟨InnerProductSpace.rankOne ℂ u v, mem_traceClass_rankOne u v⟩

/-- Definitional expansion of the underlying bounded operator of `TauCeti.rankOneTraceClass`. -/
theorem rankOneTraceClass_def (u v : H) :
    (rankOneTraceClass u v).toContinuousLinearMap = InnerProductSpace.rankOne ℂ u v := rfl

@[simp, grind =]
theorem toContinuousLinearMap_rankOneTraceClass (u v : H) :
    (rankOneTraceClass u v).toContinuousLinearMap = InnerProductSpace.rankOne ℂ u v := rfl

/-- Exact trace norm of a rank-one operator: `‖rankOneTraceClass u v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_rankOneTraceClass (u v : H) :
    ‖rankOneTraceClass u v‖ = ‖u‖ * ‖v‖ := by
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, toContinuousLinearMap_rankOneTraceClass,
    nuclearENorm_rankOne_eq, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg u),
    ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

/-- **Trace-class distance between orthogonal unit rank-one projections.** Whenever `u, v : H`
are unit vectors with `⟪u, v⟫_ℂ = 0`, `‖rankOneTraceClass u u - rankOneTraceClass v v‖ = 2`. -/
theorem norm_rankOneTraceClass_sub_self_eq_two
    {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    ‖rankOneTraceClass u u - rankOneTraceClass v v‖ = 2 := by
  refine le_antisymm ?_ ?_
  · calc ‖rankOneTraceClass u u - rankOneTraceClass v v‖
        ≤ ‖rankOneTraceClass u u‖ + ‖rankOneTraceClass v v‖ := norm_sub_le _ _
      _ = ‖u‖ * ‖u‖ + ‖v‖ * ‖v‖ := by rw [norm_rankOneTraceClass, norm_rankOneTraceClass]
      _ = 2 := by rw [hu, hv]; norm_num
  · let D := rankOneTraceClass u u - rankOneTraceClass v v
    let T : H →L[ℂ] H := D.toContinuousLinearMap
    let w : Fin 2 → H := ![u, v]
    have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
    have hw : Orthonormal ℂ w := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> simp [w, hu, hv]
      · fin_cases i <;> fin_cases j <;> simp_all [w]
    have hcoercive : ∀ x ∈ Submodule.span ℂ (Set.range w), (1 : ℝ) * ‖x‖ ≤ ‖T x‖ := by
      intro x hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
      have hsum : ∑ i : Fin 2, c i • w i = c 0 • u + c 1 • v := by
        rw [Fin.sum_univ_two]; rfl
      have hT_eval : T (c 0 • u + c 1 • v) = c 0 • u - c 1 • v := by
        simp [T, D, inner_add_right, inner_smul_right, huv, hvu, hu, hv]
      have hnorm_eq : ‖c 0 • u - c 1 • v‖ = ‖c 0 • u + c 1 • v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have horth : ⟪c 0 • u, c 1 • v⟫_ℂ = 0 := by
          simp [inner_smul_left, inner_smul_right, huv]
        rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero,
          add_zero]
      rw [hsum, hT_eval, hnorm_eq, one_mul]
    have hsv1 : (1 : ℝ) ≤ (T.singularValue 1 : ℝ) :=
      T.le_singularValue_of_linearIndependent hw.linearIndependent hcoercive
    have hsv0 : (1 : ℝ) ≤ (T.singularValue 0 : ℝ) :=
      hsv1.trans (NNReal.coe_le_coe.mpr (T.antitone_singularValue (Nat.zero_le 1)))
    have hky : (2 : ℝ) ≤ (T.kyFanGauge 2 : ℝ) := by
      rw [ContinuousLinearMap.kyFanGauge_def, Finset.sum_range_succ, Finset.sum_range_one,
        NNReal.coe_add]
      linarith
    have hky_enorm : (2 : ℝ≥0∞) ≤ T.nuclearENorm := by
      calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        _ ≤ ENNReal.ofReal (T.kyFanGauge 2 : ℝ) := ENNReal.ofReal_le_ofReal hky
        _ = (T.kyFanGauge 2 : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ ≤ T.nuclearENorm := T.kyFanGauge_le_nuclearENorm 2
    have hT_ne_top : T.nuclearENorm ≠ ∞ := by
      simpa [T, D, OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_traceClass]
        using D.gauge_lt_top.ne
    have htoReal := ENNReal.toReal_mono hT_ne_top hky_enorm
    simpa [T, D, OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass] using htoReal

/-- The standard unit coordinate vectors `k ↦ lp.single 2 k 1` form an orthonormal sequence in
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem orthonormal_lp_single_two :
    Orthonormal ℂ (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) := by
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  · dsimp only
    simp [lp.inner_single_left, lp.single_apply, hjk]

/-- `lp (fun _ : ℕ ↦ ℂ) 2` contains an infinite orthonormal sequence. -/
theorem exists_orthonormal_seq_lp_two :
    ∃ u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2, Orthonormal ℂ u :=
  ⟨fun k ↦ lp.single 2 k 1, orthonormal_lp_single_two⟩

/-- Every finite index type `α` admits an orthonormal family in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem exists_orthonormal_family_lp_two {α : Type*} [Finite α] :
    ∃ u : α → lp (fun _ : ℕ ↦ ℂ) 2, Orthonormal ℂ u :=
  let q := @Fintype.equivFin α (Fintype.ofFinite α)
  ⟨fun x ↦ lp.single 2 (q x).1 1,
    orthonormal_lp_single_two.comp _ (Fin.val_injective.comp q.injective)⟩

/-! ### Infinite-Dimensional Non-Vacuity Witness on `ℓ²(ℕ, ℂ)` -/

/-- Non-vacuity witness on the infinite-dimensional Hilbert space `ℓ²(ℕ, ℂ)` exhibiting:
1. `¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`;
2. orthogonal unit vectors `e₀, e₁` with `‖rankOneTraceClass e₀ e₀ - rankOneTraceClass e₁ e₁‖ = 2`;
3. an isometric `Fin 2` matrix embedding `ι` and a non-commuting trace-class pair
   `matrixToTraceClass ι A`, `matrixToTraceClass ι B` with `‖matrixToTraceClass ι A‖ = 1` and
   `‖matrixToTraceClass ι B‖ = 2`. -/
theorem exists_noncommuting_traceClass_lp_two :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ (ι : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (A B : Matrix (Fin 2) (Fin 2) ℂ)
      (e₀ e₁ : lp (fun _ : ℕ ↦ ℂ) 2),
      ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℂ = 0 ∧
      (matrixToTraceClass ι A).toContinuousLinearMap ∘L
        (matrixToTraceClass ι B).toContinuousLinearMap ≠
      (matrixToTraceClass ι B).toContinuousLinearMap ∘L
        (matrixToTraceClass ι A).toContinuousLinearMap ∧
      ‖matrixToTraceClass ι A‖ = 1 ∧
      ‖matrixToTraceClass ι B‖ = 2 ∧
      ‖rankOneTraceClass e₀ e₀ - rankOneTraceClass e₁ e₁‖ = 2 := by
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    intro hfd
    let d := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    let f : Fin (d + 1) → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 i.1 1
    have hli : LinearIndependent ℂ f :=
      (orthonormal_lp_single_two.comp _ Fin.val_injective).linearIndependent
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  let v : Fin 2 → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 i.1 1
  have hv : Orthonormal ℂ v := orthonormal_lp_single_two.comp _ Fin.val_injective
  let ι : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := hv.synthesisMapIsometry
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have he0 : ‖v 0‖ = 1 := hv.1 0
  have he1 : ‖v 1‖ = 1 := hv.1 1
  have he01 : ⟪v 0, v 1⟫_ℂ = 0 := hv.2 (by decide)
  have hnc :
      (matrixToTraceClass ι A).toContinuousLinearMap ∘L
        (matrixToTraceClass ι B).toContinuousLinearMap ≠
      (matrixToTraceClass ι B).toContinuousLinearMap ∘L
        (matrixToTraceClass ι A).toContinuousLinearMap := by
    intro heq
    let u₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have h1 := DFunLike.congr_fun heq (ι u₁)
    simp only [ContinuousLinearMap.comp_apply, matrixToTraceClass_apply_isometry] at h1
    have h2 := ι.injective h1
    have h3 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h2
    simp only [A, B, u₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] at h3
    norm_num at h3
  have hB1 : Matrix.schattenNorm 1 B = 2 := by
    have hB_abs : CFC.abs B = 1 := by
      have hsq : Bᴴ * B = 1 * 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      rw [CFC.abs, Matrix.star_eq_conjTranspose, hsq]
      exact CFC.sqrt_mul_self 1 Matrix.PosSemidef.one.nonneg
    rw [Matrix.schattenNorm_eq_re_trace_rpow, CFC.rpow_one _ (CFC.abs_nonneg B),
      hB_abs, div_one, Real.rpow_one]
    simp
  refine ⟨hinf, ι, A, B, v 0, v 1, he0, he1, he01, hnc, ?_, ?_,
    norm_rankOneTraceClass_sub_self_eq_two he0 he1 he01⟩
  · rw [norm_matrixToTraceClass ι A]
    exact Matrix.schattenNorm_single_zero_one_fin_two zero_lt_one
  · rwa [norm_matrixToTraceClass ι B]

end RankOneAndWitnesses

end Papers.arxiv_2610_21445
