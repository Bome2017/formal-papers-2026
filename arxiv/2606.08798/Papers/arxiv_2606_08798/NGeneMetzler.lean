module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Papers.arxiv_2606_08798.StateFeedback

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local vs Global Comparison and Multi-Gene Metzler State-Feedback Stability

Formalization of Remark `\label{rem:global_ngene}` of Ismail Belgacem,
*"State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form Lyapunov
Certificates, Monostabilization, and Delay-Uniform Stability"* (`arXiv:2606.08798`), covering:

1. **Local vs global stability comparison in two-gene networks**: Hurwitz stability of
   `LogisticGRN.twoGeneClosedLoopJacobian` for all nonnegative gains `K₁, K₂ ≥ 0`, and proof that
   the global quadratic product condition `(κ₁ * κ₂ * lam ^ 2) / 64 < α₁ * α₂` is implied by — and
   strictly weaker than — setpoint-uniform Gershgorin dominance `κ₁ * lam / 4 < α₁` and
   `κ₂ * lam / 4 < α₂`.
2. **General `n`-gene Metzler comparison principle**: canonical `Matrix.IsMetzler` verification for
   `LogisticGRN.metzlerComparisonMatrix`, global nonlinear exponential convergence and equilibrium
   uniqueness for `LogisticGRN.closedLoopField` whenever `metzlerComparisonMatrix` is Hurwitz
   stable, and the explicit row diagonal-dominance sufficient condition
   `LogisticGRN.nGeneGlobalRate` in both coordinatewise `ℓ_∞` and Euclidean `L²` norms.

## Main declarations

- `LogisticGRN.twoGeneClosedLoopJacobian_isHurwitzStable_of_nonneg`
- `LogisticGRN.global_cond_of_uniform_gershgorin`
- `LogisticGRN.exists_global_cond_not_uniform_gershgorin`
- `LogisticGRN.metzlerComparisonMatrix`
- `LogisticGRN.metzlerComparisonMatrix_isMetzler`
- `LogisticGRN.metzlerComparisonMatrix_isHurwitzStable_of_rowDom`
- `LogisticGRN.nGeneGlobalRate`
- `LogisticGRN.nGeneGlobalRate_pos`
- `LogisticGRN.closedLoopField_nGene_globalExpStability`
- `LogisticGRN.closedLoopField_nGene_globalExpStability_of_isHurwitzStable`
- `LogisticGRN.closedLoopField_eq_zero_iff_of_isHurwitzStable`

## Source correspondence

- `Paper_StateFeedback_arxiv.tex` (`arXiv:2606.08798`):
  - Section 3.2:
    `LogisticGRN.twoGeneClosedLoopJacobian_isHurwitzStable_of_nonneg`,
    `LogisticGRN.global_cond_of_uniform_gershgorin`,
    `LogisticGRN.exists_global_cond_not_uniform_gershgorin`,
    `LogisticGRN.metzlerComparisonMatrix`, `LogisticGRN.metzlerComparisonMatrix_isMetzler`,
    `LogisticGRN.metzlerComparisonMatrix_isHurwitzStable_of_rowDom`,
    `LogisticGRN.nGeneGlobalRate`, `LogisticGRN.closedLoopField_nGene_globalExpStability`,
    `LogisticGRN.closedLoopField_nGene_globalExpStability_of_isHurwitzStable`,
    `LogisticGRN.closedLoopField_eq_zero_iff_of_isHurwitzStable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Matrix Real Set
open scoped Topology

section NGeneGlobal

/-- Every `LogisticGRN.twoGeneClosedLoopJacobian` with `0 < κ₁, κ₂, γ₁, γ₂, lam` and nonnegative
feedback gains `0 ≤ K₁, K₂` is Hurwitz stable (even at `K₁ = K₂ = 0`). -/
theorem twoGeneClosedLoopJacobian_isHurwitzStable_of_nonneg
    {κ₁ κ₂ γ₁ γ₂ : ℝ} (θ₁ θ₂ : ℝ) {lam K₁ K₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hlam : 0 < lam)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (xd : EuclideanSpace ℝ (Fin 2)) :
    (twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd).IsHurwitzStable := by
  rw [twoGeneClosedLoopJacobian_eq_signStructMatrix]
  have h1r : 0 < 1 - logisticRep θ₂ lam (xd 1) := sub_pos.mpr (logisticRep_lt_one _ _ _)
  have h1a : 0 < 1 - logisticAct θ₁ lam (xd 0) := sub_pos.mpr (logisticAct_lt_one _ _ _)
  have hrep := logisticRep_pos θ₂ lam (xd 1)
  have hact := logisticAct_pos θ₁ lam (xd 0)
  exact signStructMatrix_isHurwitzStable (by linarith) (by linarith)
    (by positivity) (by positivity)

/-- Setpoint-uniform Gershgorin dominance `κ₁ * lam / 4 < α₁ ∧ κ₂ * lam / 4 < α₂` implies the
product-type global quadratic stability condition `κ₁ * κ₂ * lam ^ 2 / 64 < α₁ * α₂`. -/
theorem global_cond_of_uniform_gershgorin {κ₁ κ₂ lam α₁ α₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hlam : 0 ≤ lam)
    (h₁ : κ₁ * lam / 4 < α₁) (h₂ : κ₂ * lam / 4 < α₂) :
    κ₁ * κ₂ * lam ^ 2 / 64 < α₁ * α₂ := by
  have hc₁ : 0 ≤ κ₁ * lam / 4 := by positivity
  have hc₂ : 0 ≤ κ₂ * lam / 4 := by positivity
  have hmul : (κ₁ * lam / 4) * (κ₂ * lam / 4) < α₁ * α₂ :=
    mul_lt_mul'' h₁ h₂ hc₁ hc₂
  have hquarter : κ₁ * κ₂ * lam ^ 2 / 64 ≤ (κ₁ * lam / 4) * (κ₂ * lam / 4) := by
    have hnn : 0 ≤ κ₁ * κ₂ * lam ^ 2 := by positivity
    linarith
  exact hquarter.trans_lt hmul

/-- The product-type global quadratic condition `κ₁ * κ₂ * lam ^ 2 / 64 < α₁ * α₂` is strictly
weaker than setpoint-uniform Gershgorin dominance `κ₁ * lam / 4 < α₁ ∧ κ₂ * lam / 4 < α₂`: there
exist positive parameters with `α₂ < κ₂ * lam / 4` that nevertheless satisfy the global quadratic
condition. -/
theorem exists_global_cond_not_uniform_gershgorin :
    ∃ κ₁ > (0 : ℝ), ∃ κ₂ > (0 : ℝ), ∃ lam > (0 : ℝ), ∃ α₁ > (0 : ℝ), ∃ α₂ > (0 : ℝ),
      α₂ < κ₂ * lam / 4 ∧ κ₁ * κ₂ * lam ^ 2 / 64 < α₁ * α₂ :=
  ⟨1, by norm_num, 4, by norm_num, 4, by norm_num, 2, by norm_num, 2, by norm_num,
    by norm_num, by norm_num⟩

/-- Metzler comparison matrix for the `n`-gene closed-loop error dynamics: regulator entries equal
`κ i * lam / 4`, shifted on the diagonal by `-(γ i + K i)`. -/
noncomputable def metzlerComparisonMatrix {ι : Type*} [DecidableEq ι] (A R : ι → Finset ι)
    (κ γ : ι → ℝ) (lam : ℝ) (K : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (if j ∈ A i ∪ R i then κ i * lam / 4 else 0) - if i = j then γ i + K i else 0

/-- Unfolding identity for `LogisticGRN.metzlerComparisonMatrix`. -/
theorem metzlerComparisonMatrix_def {ι : Type*} [DecidableEq ι] (A R : ι → Finset ι)
    (κ γ : ι → ℝ) (lam : ℝ) (K : ι → ℝ) :
    metzlerComparisonMatrix A R κ γ lam K =
      Matrix.of fun i j ↦
        (if j ∈ A i ∪ R i then κ i * lam / 4 else 0) - if i = j then γ i + K i else 0 :=
  rfl

/-- Entrywise evaluation of `LogisticGRN.metzlerComparisonMatrix`. -/
@[simp, grind =] theorem metzlerComparisonMatrix_apply {ι : Type*} [DecidableEq ι]
    (A R : ι → Finset ι) (κ γ : ι → ℝ) (lam : ℝ) (K : ι → ℝ) (i j : ι) :
    metzlerComparisonMatrix A R κ γ lam K i j =
      (if j ∈ A i ∪ R i then κ i * lam / 4 else 0) - if i = j then γ i + K i else 0 := rfl

/-- Off-diagonal entries of `LogisticGRN.metzlerComparisonMatrix` are nonnegative when `0 ≤ κ i` and
`0 ≤ lam`. -/
theorem metzlerComparisonMatrix_offDiag_nonneg {ι : Type*} [DecidableEq ι] (A R : ι → Finset ι)
    {κ : ι → ℝ} (γ : ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hlam : 0 ≤ lam) {i j : ι} (hij : i ≠ j) :
    0 ≤ metzlerComparisonMatrix A R κ γ lam K i j := by
  rw [metzlerComparisonMatrix_apply]
  simp only [hij, ↓reduceIte, sub_zero]
  split_ifs
  · have hκi := hκ i
    positivity
  · exact le_rfl

/-- `LogisticGRN.metzlerComparisonMatrix` satisfies the canonical Metzler predicate
`Matrix.IsMetzler` whenever `0 ≤ κ i` and `0 ≤ lam`. -/
theorem metzlerComparisonMatrix_isMetzler {ι : Type*} [DecidableEq ι] (A R : ι → Finset ι)
    {κ : ι → ℝ} (γ : ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hlam : 0 ≤ lam) :
    (metzlerComparisonMatrix A R κ γ lam K).IsMetzler :=
  Matrix.isMetzler_iff.mpr fun _ _ hij ↦
    metzlerComparisonMatrix_offDiag_nonneg A R γ K hκ hlam hij

/-- **Hurwitz stability of the `n`-gene Metzler comparison matrix** under the row
diagonal-dominance gain condition `K i > κ i * lam * #(A i ∪ R i) / 4 - γ i`. -/
theorem metzlerComparisonMatrix_isHurwitzStable_of_rowDom
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A R : ι → Finset ι)
    {κ : ι → ℝ} (γ : ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hlam : 0 ≤ lam)
    (hK : ∀ i, κ i * lam * ((A i ∪ R i).card : ℝ) / 4 - γ i < K i) :
    (metzlerComparisonMatrix A R κ γ lam K).IsHurwitzStable := by
  refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
  rw [Matrix.offDiagRowSum_def, metzlerComparisonMatrix_apply]
  simp only [↓reduceIte]
  have hκi := hκ i
  have hc_nn : 0 ≤ κ i * lam / 4 := by positivity
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖metzlerComparisonMatrix A R κ γ lam K i j‖ =
      (((A i ∪ R i).erase i).card : ℝ) * (κ i * lam / 4) := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, ‖metzlerComparisonMatrix A R κ γ lam K i j‖ =
        ∑ j ∈ Finset.univ.erase i, if j ∈ A i ∪ R i then κ i * lam / 4 else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [metzlerComparisonMatrix_apply]
      simp only [hij, ↓reduceIte, sub_zero, Real.norm_eq_abs]
      split_ifs <;> simp [abs_of_nonneg hc_nn]
    rw [hcongr, ← Finset.sum_filter]
    have hfilt : (Finset.univ.erase i).filter (· ∈ A i ∪ R i) = (A i ∪ R i).erase i := by
      ext j
      simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hoff]
  by_cases hi : i ∈ A i ∪ R i
  · simp only [hi, ↓reduceIte]
    have hcard : (((A i ∪ R i).erase i).card : ℝ) + 1 = ((A i ∪ R i).card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hi
    have hsum_eq : κ i * lam / 4 - (γ i + K i) +
        (((A i ∪ R i).erase i).card : ℝ) * (κ i * lam / 4) =
        κ i * lam * ((A i ∪ R i).card : ℝ) / 4 - γ i - K i := by
      linear_combination (κ i * lam / 4) * hcard
    linarith [hK i, hsum_eq]
  · simp only [hi, ↓reduceIte, zero_sub]
    have herase : (A i ∪ R i).erase i = A i ∪ R i := Finset.erase_eq_of_notMem hi
    rw [herase]
    linarith [hK i]

/-- Uniform `n`-gene row diagonal-dominance decay rate
`μ = ⨅ i, (γ i + K i - κ i * lam * #(A i ∪ R i) / 4)`. -/
noncomputable def nGeneGlobalRate {ι : Type*} [DecidableEq ι]
    (A R : ι → Finset ι) (κ γ : ι → ℝ) (lam : ℝ) (K : ι → ℝ) : ℝ :=
  ⨅ i : ι, (γ i + K i - κ i * lam * ((A i ∪ R i).card : ℝ) / 4)

/-- Unfolding identity for `LogisticGRN.nGeneGlobalRate`. -/
theorem nGeneGlobalRate_def {ι : Type*} [DecidableEq ι]
    (A R : ι → Finset ι) (κ γ : ι → ℝ) (lam : ℝ) (K : ι → ℝ) :
    nGeneGlobalRate A R κ γ lam K =
      ⨅ i : ι, (γ i + K i - κ i * lam * ((A i ∪ R i).card : ℝ) / 4) :=
  rfl

/-- Strict positivity of `LogisticGRN.nGeneGlobalRate` under the row diagonal-dominance gain
condition. -/
theorem nGeneGlobalRate_pos {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    (A R : ι → Finset ι) (κ γ : ι → ℝ) (lam : ℝ) (K : ι → ℝ)
    (hK : ∀ i, κ i * lam * ((A i ∪ R i).card : ℝ) / 4 - γ i < K i) :
    0 < nGeneGlobalRate A R κ γ lam K := by
  rw [nGeneGlobalRate_def]
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun i : ι ↦
    γ i + K i - κ i * lam * ((A i ∪ R i).card : ℝ) / 4)
  rw [← hi₀]
  linarith [hK i₀]

private lemma toEuclideanCLM_map_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  change e (NormedSpace.exp A) = NormedSpace.exp (e A)
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_clm : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (e A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (e A)
  have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      (e.symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (e A) ^ k)) := by
    have h := hsum_clm.hasSum.map e.symm.toAddMonoidHom Matrix.continuous_toEuclideanCLM_symm
    refine h.congr_fun fun k ↦ ?_
    change ((k.factorial : ℝ)⁻¹) • A ^ k = e.symm (((k.factorial : ℝ)⁻¹) • (e A) ^ k)
    rw [map_smul, map_pow, e.symm_apply_apply]
  rw [hhas_mat.tsum_eq, e.apply_symm_apply]

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ j ∈ s, f j t) = ∑ j ∈ s, ∫ t in a..b, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hj_int : IntervalIntegrable (f j) MeasureTheory.volume a b :=
      hf j (Finset.mem_insert_self j s)
    have hs_int : ∀ k ∈ s, IntervalIntegrable (f k) MeasureTheory.volume a b :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ k ∈ s, f k t) MeasureTheory.volume a b := by
      clear hj ih hf hj_int
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s' hk ih' =>
        have hk_int := hs_int k (Finset.mem_insert_self k s')
        have hs'_int := ih' fun m hm ↦ hs_int m (Finset.mem_insert_of_mem hm)
        simpa only [Finset.sum_insert hk] using hk_int.add hs'_int
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hj_int hsum_int, ih hs_int]

private lemma exists_pos_vec_mulVec_neg_of_isMetzler_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hM : C.IsMetzler) (hH : C.IsHurwitzStable) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (C *ᵥ v) i < 0 := by
  let CLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) C
  have hH_clm : CLM.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff C).mpr hH
  obtain ⟨K, α, hK, hα, hdecay⟩ := hH_clm.exists_exp_decay
  let oneVec : ι → ℝ := fun _ ↦ 1
  let oneEuc : EuclideanSpace ℝ ι := WithLp.toLp 2 oneVec
  let M : ℝ := max 1 (2 * K * ‖oneEuc‖)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let T : ℝ := (Real.log M + 1) / α
  have hT_pos : 0 < T := by
    dsimp [T]
    have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge_one
    positivity
  have hexp_comm : ∀ t : ℝ, NormedSpace.exp (t • C) * C = C * NormedSpace.exp (t • C) := by
    intro t
    let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
    apply EquivLike.injective e
    have h1 : e (NormedSpace.exp (t • C) * C) = NormedSpace.exp (t • CLM) * CLM := by
      rw [map_mul]
      congr 1
      rw [toEuclideanCLM_map_exp, map_smul]
    have h2 : e (C * NormedSpace.exp (t • C)) = CLM * NormedSpace.exp (t • CLM) := by
      rw [map_mul]
      congr 1
      rw [toEuclideanCLM_map_exp, map_smul]
    rw [h1, h2]
    exact ((Commute.refl CLM).smul_left t).exp_left
  let f : ι → ℝ → ℝ := fun i t ↦ (NormedSpace.exp (t • C) *ᵥ oneVec) i
  have hf_deriv : ∀ i t,
      HasDerivAt (f i) ((C *ᵥ (NormedSpace.exp (t • C) *ᵥ oneVec)) i) t := by
    intro i t
    have hsum : HasDerivAt (fun u ↦ ∑ j : ι, NormedSpace.exp (u • C) i j)
        (∑ j : ι, (NormedSpace.exp (t • C) * C) i j) t :=
      HasDerivAt.fun_sum fun j _ ↦ Matrix.hasDerivAt_exp_smul_const_apply C t i j
    have hfun : (fun u ↦ ∑ j : ι, NormedSpace.exp (u • C) i j) = f i := by
      funext u
      simp [f, Matrix.mulVec, dotProduct, oneVec]
    have hval : ∑ j : ι, (NormedSpace.exp (t • C) * C) i j =
        (C *ᵥ (NormedSpace.exp (t • C) *ᵥ oneVec)) i := by
      have h1 : ((NormedSpace.exp (t • C) * C) *ᵥ oneVec) i =
          (C *ᵥ (NormedSpace.exp (t • C) *ᵥ oneVec)) i := by
        rw [hexp_comm t, Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct, oneVec] using h1
    rwa [hfun, hval] at hsum
  have hf_cont : ∀ i, Continuous (f i) := fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hf_deriv i t).continuousAt
  let v : ι → ℝ := fun j ↦ ∫ t in (0 : ℝ)..T, f j t
  refine ⟨v, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hnn : ∀ t ∈ Ioc (0 : ℝ) T, 0 ≤ f i t := fun t ht ↦
      (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg C).mp hM t ht.1.le oneVec
        (fun _ ↦ zero_le_one) i
    have hf0 : 0 < f i 0 := by
      dsimp [f]
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
      exact zero_lt_one
    exact intervalIntegral.integral_pos hT_pos (hf_cont i).continuousOn hnn
      ⟨0, ⟨le_rfl, hT_pos.le⟩, hf0⟩
  · have hCv_eq : (C *ᵥ v) i = f i T - 1 := by
      have hmul_sum : (C *ᵥ v) i =
          ∑ j : ι, ∫ t in (0 : ℝ)..T, C i j * f j t := by
        simp only [Matrix.mulVec, dotProduct, v]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (intervalIntegral.integral_const_mul (C i j) (f j)).symm
      rw [hmul_sum, ← intervalIntegral_finset_sum_real Finset.univ (fun j t ↦ C i j * f j t) 0 T
        fun j _ ↦ (continuous_const.mul (hf_cont j)).intervalIntegrable 0 T]
      have hint_eq : (fun t ↦ ∑ j : ι, C i j * f j t) =
          fun t ↦ (C *ᵥ (NormedSpace.exp (t • C) *ᵥ oneVec)) i := by
        funext t
        simp [Matrix.mulVec, dotProduct, f]
      have hint : IntervalIntegrable (fun t ↦ (C *ᵥ (NormedSpace.exp (t • C) *ᵥ oneVec)) i)
          MeasureTheory.volume 0 T := by
        rw [← hint_eq]
        exact (by fun_prop : Continuous fun t ↦ ∑ j : ι, C i j * f j t).intervalIntegrable 0 T
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := T) (f := f i)
        (f' := fun t ↦ (C *ᵥ (NormedSpace.exp (t • C) *ᵥ oneVec)) i)
        (fun t _ ↦ hf_deriv i t) hint]
      have hf0 : f i 0 = 1 := by
        simp [f, Matrix.one_mulVec, oneVec]
      rw [hf0]
    have hfT_le : f i T ≤ 1 / 2 := by
      have heval : f i T =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • C)) oneEuc i := by
        simp [f, Matrix.mulVec, dotProduct, oneEuc, oneVec]
      have hnorm_apply : f i T ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • C)) oneEuc‖ := by
        rw [heval]
        exact (le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • C)) oneEuc) i)
      have hclm_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • C)) =
          NormedSpace.exp (T • CLM) := by
        rw [toEuclideanCLM_map_exp, map_smul]
      have hT_bound : K * Real.exp (-α * T) * ‖oneEuc‖ ≤ 1 / 2 := by
        have harg : -α * T = -(Real.log M + 1) := by dsimp [T]; field_simp [hα.ne']
        have hexp_le : Real.exp (-α * T) ≤ M⁻¹ := by
          rw [harg]
          calc Real.exp (-(Real.log M + 1))
              ≤ Real.exp (-Real.log M) := Real.exp_le_exp.mpr (by linarith)
            _ = M⁻¹ := by rw [Real.exp_neg, Real.exp_log hM_pos]
        have hM_ge : 2 * K * ‖oneEuc‖ ≤ M := le_max_right _ _
        calc K * Real.exp (-α * T) * ‖oneEuc‖
            ≤ K * M⁻¹ * ‖oneEuc‖ := by gcongr
          _ = (K * ‖oneEuc‖) / M := by ring
          _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      calc f i T
          ≤ ‖NormedSpace.exp (T • CLM) oneEuc‖ := by rwa [hclm_eq] at hnorm_apply
        _ ≤ ‖NormedSpace.exp (T • CLM)‖ * ‖oneEuc‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-α * T)) * ‖oneEuc‖ :=
            mul_le_mul_of_nonneg_right (hdecay T hT_pos.le) (norm_nonneg _)
        _ ≤ 1 / 2 := hT_bound
    linarith [hCv_eq, hfT_le]

private lemma closedLoopField_nGene_weightedExpStability
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A R : ι → Finset ι) {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hdisj : ∀ i, Disjoint (A i) (R i)) (hκ : ∀ i, 0 ≤ κ i) (hlam : 0 ≤ lam)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {μ : ℝ}
    (hCv : ∀ i, (metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i ≤ -μ * v i)
    (xd : EuclideanSpace ℝ ι) {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (closedLoopField A R κ γ θ lam K xd (x t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ), ∀ i : ι,
      |x t i - xd i| / v i ≤
        (⨆ j : ι, |x 0 j - xd j| / v j) * Real.exp (-μ * t) := by
  set M₀ : ℝ := ⨆ j : ι, |x 0 j - xd j| / v j
  have hM₀_ge : ∀ j : ι, |x 0 j - xd j| / v j ≤ M₀ := fun j ↦
    le_ciSup (Finite.bddAbove_range fun k : ι ↦ |x 0 k - xd k| / v k) j
  have hle_sup_at : ∀ (u : ℝ) (j : ι),
      |x u j - xd j| / v j ≤ ⨆ k : ι, |x u k - xd k| / v k := fun u j ↦
    le_ciSup (Finite.bddAbove_range fun k : ι ↦ |x u k - xd k| / v k) j
  have hcoord_deriv : ∀ s ≥ (0 : ℝ), ∀ j : ι,
      HasDerivWithinAt (fun u ↦ x u j - xd j)
        (closedLoopField A R κ γ θ lam K xd (x s) j) (Ici 0) s := fun s hs j ↦
    ((EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      s (hx s hs)).sub_const (xd j)
  have hcoord_cont : ∀ j : ι, ContinuousOn (fun u ↦ |x u j - xd j| / v j) (Ici 0) := fun j ↦
    (ContinuousOn.abs fun s hs ↦ (hcoord_deriv s hs j).continuousWithinAt).div_const (v j)
  have hsup_eq : ∀ s : ℝ, (⨆ j : ι, |x s j - xd j| / v j) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x s j - xd j| / v j) := fun s ↦
    le_antisymm
      (ciSup_le fun j ↦ Finset.le_sup' (fun k ↦ |x s k - xd k| / v k) (Finset.mem_univ j))
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hle_sup_at s j)
  have hsup_cont : ContinuousOn (fun s ↦ ⨆ j : ι, |x s j - xd j| / v j) (Ici 0) :=
    (ContinuousOn.finset_sup' Finset.univ_nonempty (f := fun j u ↦ |x u j - xd j| / v j)
      fun j _ ↦ hcoord_cont j).congr fun s _ ↦ by rw [hsup_eq s, Finset.sup'_apply]
  have happrox_le : ∀ {t μ' ε : ℝ}, 0 < t → μ' < μ → 0 < ε → ∀ i : ι,
      (|x t i - xd i| / v i) * Real.exp (μ' * t) ≤ M₀ + ε := by
    intro t μ' ε ht_pos hμ' hε i
    let g : ℝ → ℝ := fun s ↦ (⨆ j : ι, |x s j - xd j| / v j) * Real.exp (μ' * s) - (M₀ + ε)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((hsup_cont.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub
        continuousOn_const
    have hg0 : g 0 < 0 := by dsimp [g]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith
    have hgt_neg : g t < 0 := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ g s}
      have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let tstar : ℝ := sInf S
      have htstar_mem : tstar ∈ S :=
        hS_closed.csInf_mem ⟨t, ⟨ht_pos.le, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
      have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
        have hg_tstar : 0 ≤ g 0 := h0.symm ▸ htstar_mem.2; linarith
      have hbefore : ∀ s ∈ Ico 0 tstar, g s < 0 := fun s hs ↦ by
        by_contra hs_ge; push Not at hs_ge
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hs_ge⟩)
      have hg_tstar_le : g tstar ≤ 0 := by
        have hcont_left : ContinuousWithinAt g (Ico 0 tstar) tstar :=
          (hg_cont tstar htstar_mem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩
        have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
        exact le_of_tendsto hcont_left
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore s hs).le)
      have hg_tstar_eq : g tstar = 0 := le_antisymm hg_tstar_le htstar_mem.2
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun j : ι ↦ |x tstar j - xd j| / v j)
      let Mstar : ℝ := |x tstar i₀ - xd i₀| / v i₀
      have hMstar_pos : 0 < Mstar := by
        have hprod_eq : Mstar * Real.exp (μ' * tstar) = M₀ + ε := by
          dsimp [Mstar, g] at hg_tstar_eq ⊢; rw [← hi₀] at hg_tstar_eq; linarith
        have hM₀_nn : 0 ≤ M₀ := (div_nonneg (abs_nonneg _) (hv i₀).le).trans (hM₀_ge i₀)
        exact pos_of_mul_pos_left (by linarith) (Real.exp_pos _).le
      have hdom : ∀ j : ι, |x tstar j - xd j| ≤ Mstar * v j := fun j ↦ by
        have hdiv : |x tstar j - xd j| / v j ≤ Mstar := by
          dsimp [Mstar]; rw [hi₀]; exact hle_sup_at tstar j
        exact (div_le_iff₀ (hv j)).mp hdiv
      have hdom_eq : |x tstar i₀ - xd i₀| = Mstar * v i₀ :=
        (div_mul_cancel₀ _ (hv i₀).ne').symm
      let σ : ℝ := if 0 ≤ x tstar i₀ - xd i₀ then 1 else -1
      have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have hσ_mul : σ * (x tstar i₀ - xd i₀) = |x tstar i₀ - xd i₀| := by
        dsimp [σ]; split_ifs with hsign
        · rw [one_mul, abs_of_nonneg hsign]
        · push Not at hsign; rw [neg_one_mul, abs_of_neg hsign]
      let φ : ℝ → ℝ := fun s ↦ (σ * (x s i₀ - xd i₀) / v i₀) * Real.exp (μ' * s)
      have hφ_le : ∀ s ∈ Ico 0 tstar, φ s ≤ φ tstar := fun s hs ↦ by
        have h1 : σ * (x s i₀ - xd i₀) / v i₀ ≤ |x s i₀ - xd i₀| / v i₀ :=
          div_le_div_of_nonneg_right
            ((le_abs_self _).trans_eq (by rw [abs_mul, hσ_abs, one_mul])) (hv i₀).le
        have h2 : (|x s i₀ - xd i₀| / v i₀) * Real.exp (μ' * s) < M₀ + ε := by
          have hgs := hbefore s hs; dsimp [g] at hgs
          have hmul_sup := mul_le_mul_of_nonneg_right (hle_sup_at s i₀) (Real.exp_pos (μ' * s)).le
          linarith
        have hφ_tstar : φ tstar = M₀ + ε := by
          dsimp [φ, g] at hg_tstar_eq ⊢; rw [hσ_mul, hi₀]; linarith
        exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
          (h2.le.trans_eq hφ_tstar.symm)
      have he_deriv_tstar : HasDerivAt (fun s ↦ x s i₀ - xd i₀)
          (closedLoopField A R κ γ θ lam K xd (x tstar) i₀) tstar :=
        (hcoord_deriv tstar htstar_mem.1.1 i₀).hasDerivAt (Ici_mem_nhds htstar_pos)
      have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (μ' * s))
          (μ' * Real.exp (μ' * tstar)) tstar :=
        (((hasDerivAt_id tstar).const_mul μ').exp).congr_deriv (by simp only [id_eq]; ring)
      let φ' : ℝ :=
        ((σ * closedLoopField A R κ γ θ lam K xd (x tstar) i₀ +
          μ' * (σ * (x tstar i₀ - xd i₀))) / v i₀) * Real.exp (μ' * tstar)
      have hφ_deriv : HasDerivAt φ φ' tstar :=
        (((he_deriv_tstar.const_mul σ).div_const (v i₀)).mul hexp_deriv).congr_deriv
          (by dsimp [φ']; ring)
      have hφ'_nonneg : 0 ≤ φ' := by
        have hsub_ne : Iio tstar ⊆ ({tstar} : Set ℝ)ᶜ := fun _ (hs : _ < tstar) ↦ ne_of_lt hs
        have hslope :=
          (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left (nhdsWithin_mono tstar hsub_ne)
        have hne : (𝓝[<] tstar).NeBot := inferInstance
        refine ge_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs
        rw [slope_def_field]
        exact div_nonneg_of_nonpos
          (sub_nonpos.mpr (hφ_le s ⟨hs.1.le, hs.2⟩)) (sub_nonpos.mpr hs.2.le)
      have hφ'_neg : φ' < 0 := by
        have hprod_lip := logisticProd_sub_abs_le_union A R θ hlam (hdisj i₀) (x tstar) xd
        have hsum_le : ∑ j ∈ A i₀ ∪ R i₀, |x tstar j - xd j| ≤
            Mstar * ∑ j ∈ A i₀ ∪ R i₀, v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ hdom j
        have hκ0 := hκ i₀
        have hreg : σ * (κ i₀ * (logisticProd A R θ lam i₀ (x tstar) -
            logisticProd A R θ lam i₀ xd)) ≤
            Mstar * ((κ i₀ * lam / 4) * ∑ j ∈ A i₀ ∪ R i₀, v j) := by
          calc σ * (κ i₀ * (logisticProd A R θ lam i₀ (x tstar) - logisticProd A R θ lam i₀ xd))
              ≤ |σ * (κ i₀ * (logisticProd A R θ lam i₀ (x tstar) -
                  logisticProd A R θ lam i₀ xd))| := le_abs_self _
            _ = κ i₀ * |logisticProd A R θ lam i₀ (x tstar) - logisticProd A R θ lam i₀ xd| := by
                rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hκ0]
            _ ≤ κ i₀ * ((lam / 4) * ∑ j ∈ A i₀ ∪ R i₀, |x tstar j - xd j|) :=
                mul_le_mul_of_nonneg_left hprod_lip hκ0
            _ ≤ κ i₀ * ((lam / 4) * (Mstar * ∑ j ∈ A i₀ ∪ R i₀, v j)) := by gcongr
            _ = Mstar * ((κ i₀ * lam / 4) * ∑ j ∈ A i₀ ∪ R i₀, v j) := by ring
        have hCv_sum : (metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i₀ =
            (κ i₀ * lam / 4) * (∑ j ∈ A i₀ ∪ R i₀, v j) - (γ i₀ + K i₀) * v i₀ := by
          simp only [Matrix.mulVec, dotProduct, metzlerComparisonMatrix_apply, sub_mul,
            Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        have hclf : σ * closedLoopField A R κ γ θ lam K xd (x tstar) i₀ +
            μ' * (σ * (x tstar i₀ - xd i₀)) =
            σ * (κ i₀ * (logisticProd A R θ lam i₀ (x tstar) - logisticProd A R θ lam i₀ xd)) -
            (γ i₀ + K i₀ - μ') * (Mstar * v i₀) := by
          rw [closedLoopField_apply, ← hdom_eq]
          linear_combination (μ' - (γ i₀ + K i₀)) * hσ_mul
        have hcoef_neg :
            σ * closedLoopField A R κ γ θ lam K xd (x tstar) i₀ +
              μ' * (σ * (x tstar i₀ - xd i₀)) < 0 := by
          have h1 : σ * closedLoopField A R κ γ θ lam K xd (x tstar) i₀ +
              μ' * (σ * (x tstar i₀ - xd i₀)) ≤
              Mstar * ((metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i₀ + μ' * v i₀) := by
            rw [hclf, hCv_sum]; linarith
          have h2 : (metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i₀ + μ' * v i₀ < 0 := by
            have h3 := hCv i₀
            have h4 : (μ' - μ) * v i₀ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hμ') (hv i₀)
            linarith
          exact h1.trans_lt (mul_neg_of_pos_of_neg hMstar_pos h2)
        exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hcoef_neg (hv i₀)) (Real.exp_pos _)
      linarith
    dsimp [g] at hgt_neg
    have hmul_sup := mul_le_mul_of_nonneg_right (hle_sup_at t i) (Real.exp_pos (μ' * t)).le
    linarith
  intro t ht i
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hM₀_ge i
  · have happrox_ε0 : ∀ μ' < μ, |x t i - xd i| / v i ≤ M₀ * Real.exp (-μ' * t) := fun μ' hμ' ↦ by
      have hprod_le : (|x t i - xd i| / v i) * Real.exp (μ' * t) ≤ M₀ :=
        le_of_forall_pos_le_add fun ε hε ↦ happrox_le ht_pos hμ' hε i
      have hmul := mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos (-μ' * t)).le
      rwa [mul_assoc, ← Real.exp_add, show μ' * t + -μ' * t = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    have htend : Tendsto (fun μ' : ℝ ↦ M₀ * Real.exp (-μ' * t)) (𝓝[<] μ)
        (𝓝 (M₀ * Real.exp (-μ * t))) := by
      have hcont : Continuous (fun μ' : ℝ ↦ M₀ * Real.exp (-μ' * t)) := by fun_prop
      exact (hcont.continuousAt (x := μ)).tendsto.mono_left nhdsWithin_le_nhds
    have hne : (𝓝[<] μ).NeBot := inferInstance
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall happrox_ε0)

/-- **General `n`-gene global nonlinear exponential stability** under row diagonal dominance
`K i > κ i * lam * #(A i ∪ R i) / 4 - γ i`: `nGeneGlobalRate` is strictly positive and every global
trajectory of `LogisticGRN.closedLoopField` converges exponentially to `xd` in both coordinatewise
`ℓ_∞` norm and Euclidean `L²` norm. -/
theorem closedLoopField_nGene_globalExpStability
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A R : ι → Finset ι) {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hdisj : ∀ i, Disjoint (A i) (R i))
    (hκ : ∀ i, 0 ≤ κ i) (hlam : 0 ≤ lam)
    (hK : ∀ i, κ i * lam * ((A i ∪ R i).card : ℝ) / 4 - γ i < K i)
    (xd : EuclideanSpace ℝ ι)
    {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (closedLoopField A R κ γ θ lam K xd (x t)) (Ici 0) t) :
    0 < nGeneGlobalRate A R κ γ lam K ∧
    (∀ t ≥ (0 : ℝ), ∀ i : ι,
      |x t i - xd i| ≤
        (⨆ j : ι, |x 0 j - xd j|) * Real.exp (-nGeneGlobalRate A R κ γ lam K * t)) ∧
    (∀ t ≥ (0 : ℝ),
      ‖x t - xd‖ ≤
        Real.sqrt (Fintype.card ι) * ‖x 0 - xd‖ *
          Real.exp (-nGeneGlobalRate A R κ γ lam K * t)) := by
  set μ : ℝ := nGeneGlobalRate A R κ γ lam K
  have hCv : ∀ i, (metzlerComparisonMatrix A R κ γ lam K *ᵥ (fun _ : ι ↦ (1 : ℝ))) i ≤ -μ * 1 := by
    intro i
    have hμ_le : μ ≤ γ i + K i - κ i * lam * ((A i ∪ R i).card : ℝ) / 4 :=
      ciInf_le (Finite.bddBelow_range _) i
    have hsum : (metzlerComparisonMatrix A R κ γ lam K *ᵥ (fun _ : ι ↦ (1 : ℝ))) i =
        κ i * lam * ((A i ∪ R i).card : ℝ) / 4 - (γ i + K i) := by
      simp only [Matrix.mulVec, dotProduct, metzlerComparisonMatrix_apply, mul_one,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hlinf : ∀ t ≥ (0 : ℝ), ∀ i : ι,
      |x t i - xd i| ≤ (⨆ j : ι, |x 0 j - xd j|) * Real.exp (-μ * t) := by
    simpa only [div_one] using
      closedLoopField_nGene_weightedExpStability A R γ θ K hdisj hκ hlam
        (fun _ ↦ zero_lt_one) hCv xd hx
  refine ⟨nGeneGlobalRate_pos A R κ γ lam K hK, hlinf, fun t ht ↦ ?_⟩
  have hM₀_le_norm : (⨆ j : ι, |x 0 j - xd j|) ≤ ‖x 0 - xd‖ := ciSup_le fun j ↦ by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x 0 - xd) j
  have hsq : ‖x t - xd‖ ^ 2 ≤
      (Real.sqrt (Fintype.card ι) * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : ι, (x t i - xd i) ^ 2 ≤ (‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := fun i ↦ by
      have h1 : |x t i - xd i| ≤ ‖x 0 - xd‖ * Real.exp (-μ * t) :=
        (hlinf t ht i).trans (mul_le_mul_of_nonneg_right hM₀_le_norm (Real.exp_pos _).le)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc ∑ i : ι, (x t - xd) i ^ 2
        = ∑ i : ι, (x t i - xd i) ^ 2 := rfl
      _ ≤ ∑ _i : ι, (‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card ι : ℝ) * (‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Real.sqrt (Fintype.card ι) * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- **General `n`-gene global exponential stability whenever the Metzler comparison matrix is
Hurwitz stable** (Remark `\label{rem:global_ngene}`(iii)): whenever
`(metzlerComparisonMatrix A R κ γ lam K).IsHurwitzStable`, there exist uniform constants
`M > 0` and `μ > 0` such that every trajectory of `LogisticGRN.closedLoopField` on `[0, ∞)`
converges exponentially to `xd` in Euclidean norm. -/
theorem closedLoopField_nGene_globalExpStability_of_isHurwitzStable
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A R : ι → Finset ι) {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hdisj : ∀ i, Disjoint (A i) (R i)) (hκ : ∀ i, 0 ≤ κ i) (hlam : 0 ≤ lam)
    (hH : (metzlerComparisonMatrix A R κ γ lam K).IsHurwitzStable) :
    ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
      ∀ (xd : EuclideanSpace ℝ ι) (x : ℝ → EuclideanSpace ℝ ι),
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt x (closedLoopField A R κ γ θ lam K xd (x t)) (Ici 0) t) →
        ∀ t ≥ (0 : ℝ), ‖x t - xd‖ ≤ M * ‖x 0 - xd‖ * Real.exp (-μ * t) := by
  have hMetz := metzlerComparisonMatrix_isMetzler A R γ K hκ hlam
  obtain ⟨v, hv_pos, hCv_neg⟩ := exists_pos_vec_mulVec_neg_of_isMetzler_isHurwitzStable hMetz hH
  let μ : ℝ := ⨅ i : ι, -(metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i / v i
  have hμ_pos : 0 < μ := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite
      (f := fun i : ι ↦ -(metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i / v i)
    dsimp [μ]
    rw [← hi₀]
    exact div_pos (neg_pos.mpr (hCv_neg i₀)) (hv_pos i₀)
  have hCv : ∀ i, (metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i ≤ -μ * v i := fun i ↦ by
    have hle : μ ≤ -(metzlerComparisonMatrix A R κ γ lam K *ᵥ v) i / v i :=
      ciInf_le (Finite.bddBelow_range _) i
    have hmul := (le_div_iff₀ (hv_pos i)).mp hle
    linarith
  let vmax : ℝ := ⨆ i : ι, v i
  let vmin : ℝ := ⨅ i : ι, v i
  have hvmax_ge : ∀ i, v i ≤ vmax := fun i ↦ le_ciSup (Finite.bddAbove_range v) i
  have hvmin_le : ∀ i, vmin ≤ v i := fun i ↦ ciInf_le (Finite.bddBelow_range v) i
  have hvmin_pos : 0 < vmin := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := v)
    dsimp [vmin]; rw [← hi₀]; exact hv_pos i₀
  have hvmax_pos : 0 < vmax := hvmin_pos.trans_le ((hvmin_le (Classical.arbitrary ι)).trans
    (hvmax_ge (Classical.arbitrary ι)))
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let M : ℝ := Real.sqrt (Fintype.card ι) * (vmax / vmin)
  refine ⟨M, by dsimp [M]; positivity, μ, hμ_pos, fun xd x hx t ht ↦ ?_⟩
  have hwt := closedLoopField_nGene_weightedExpStability A R γ θ K hdisj hκ hlam hv_pos hCv xd hx
  have hsup0 : (⨆ j : ι, |x 0 j - xd j| / v j) ≤ ‖x 0 - xd‖ / vmin := ciSup_le fun j ↦ by
    have hj_norm : |x 0 j - xd j| ≤ ‖x 0 - xd‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x 0 - xd) j
    calc |x 0 j - xd j| / v j
        ≤ ‖x 0 - xd‖ / v j := div_le_div_of_nonneg_right hj_norm (hv_pos j).le
      _ ≤ ‖x 0 - xd‖ / vmin := div_le_div_of_nonneg_left (norm_nonneg _) hvmin_pos (hvmin_le j)
  have hsq : ‖x t - xd‖ ^ 2 ≤ (M * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : ι,
        (x t i - xd i) ^ 2 ≤ ((vmax / vmin) * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := fun i ↦ by
      have h1 : |x t i - xd i| ≤
          v i * ((⨆ j : ι, |x 0 j - xd j| / v j) * Real.exp (-μ * t)) :=
        (div_le_iff₀ (hv_pos i)).mp (hwt t ht i) |> fun h ↦ by linarith
      have h2 : |x t i - xd i| ≤ (vmax / vmin) * ‖x 0 - xd‖ * Real.exp (-μ * t) := by
        calc |x t i - xd i|
            ≤ v i * ((⨆ j : ι, |x 0 j - xd j| / v j) * Real.exp (-μ * t)) := h1
          _ ≤ vmax * ((‖x 0 - xd‖ / vmin) * Real.exp (-μ * t)) := by
              have hle_i : |x 0 i - xd i| / v i ≤ ⨆ j : ι, |x 0 j - xd j| / v j :=
                le_ciSup (Finite.bddAbove_range fun j : ι ↦ |x 0 j - xd j| / v j) i
              have hnn1 : 0 ≤ (⨆ j : ι, |x 0 j - xd j| / v j) * Real.exp (-μ * t) :=
                mul_nonneg ((div_nonneg (abs_nonneg _) (hv_pos i).le).trans hle_i)
                  (Real.exp_pos _).le
              exact mul_le_mul (hvmax_ge i)
                (mul_le_mul_of_nonneg_right hsup0 (Real.exp_pos _).le) hnn1 hvmax_pos.le
          _ = (vmax / vmin) * ‖x 0 - xd‖ * Real.exp (-μ * t) := by ring
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc ∑ i : ι, (x t - xd) i ^ 2
        = ∑ i : ι, (x t i - xd i) ^ 2 := rfl
      _ ≤ ∑ _i : ι, ((vmax / vmin) * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card ι : ℝ) * ((vmax / vmin) * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (M * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 := by
          dsimp [M]
          have hsq_card : (Real.sqrt (Fintype.card ι : ℝ)) ^ 2 = (Fintype.card ι : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          linear_combination
            -((vmax / vmin) * ‖x 0 - xd‖ * Real.exp (-μ * t)) ^ 2 * hsq_card
  exact le_of_sq_le_sq hsq (by dsimp [M]; positivity)

/-- Whenever `(metzlerComparisonMatrix A R κ γ lam K).IsHurwitzStable`, the setpoint `xd` is the
unique equilibrium of `LogisticGRN.closedLoopField`. -/
theorem closedLoopField_eq_zero_iff_of_isHurwitzStable
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A R : ι → Finset ι) {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hdisj : ∀ i, Disjoint (A i) (R i)) (hκ : ∀ i, 0 ≤ κ i) (hlam : 0 ≤ lam)
    (hH : (metzlerComparisonMatrix A R κ γ lam K).IsHurwitzStable)
    (xd x : EuclideanSpace ℝ ι) :
    closedLoopField A R κ γ θ lam K xd x = 0 ↔ x = xd := by
  constructor
  · intro hzero
    obtain ⟨M, _, μ, hμ, hdec⟩ :=
      closedLoopField_nGene_globalExpStability_of_isHurwitzStable A R γ θ K hdisj hκ hlam hH
    have hconst : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun _ : ℝ ↦ x)
          (closedLoopField A R κ γ θ lam K xd x) (Ici 0) t := fun t _ ↦ by
      rw [hzero]; exact hasDerivWithinAt_const t (Ici 0) x
    have hbd : ∀ t ≥ (0 : ℝ), ‖x - xd‖ ≤ M * ‖x - xd‖ * Real.exp (-μ * t) :=
      hdec xd (fun _ ↦ x) hconst
    have htend : Tendsto (fun t : ℝ ↦ M * ‖x - xd‖ * Real.exp (-μ * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
      simpa only [mul_zero] using h1.const_mul (M * ‖x - xd‖)
    have hle0 : ‖x - xd‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_atTop.mpr ⟨0, hbd⟩)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  · rintro rfl
    exact closedLoopField_at_setpoint A R κ γ θ lam K x

end NGeneGlobal

end LogisticGRN

end Papers.arxiv_2606_08798

end
