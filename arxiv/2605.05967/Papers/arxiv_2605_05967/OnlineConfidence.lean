module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2605_05967.Defs

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Online Kernelized Bandit Confidence Bounds and Subdomain Information Gain
Section 4 and Appendix C.1 of `arXiv:2605.05967`
(v1): information gain, variance telescoping, subdomain eigendecay (`N0 = 0` vacuity and
`N0 = 1` witness), subcube rate, adaptive RKHS confidence, and Gaussian counterexample.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_05967
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
/-! ### Sample and Maximal Information Gain -/
section InformationGain
/-- Sample information gain `(1 / 2) * log det(I + lam⁻¹ K_xs)` at regularization `lam`. -/
def sampleInfoGain {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • kernelGramMatrix k xs).det
/-- Definitional equality for `sampleInfoGain`. -/
lemma sampleInfoGain_def {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X) (lam : ℝ) :
    sampleInfoGain k xs lam = (1 / 2 : ℝ) *
      Real.log ((1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • kernelGramMatrix k xs).det := by rfl
/-- On zero sample points, `sampleInfoGain` vanishes. -/
@[simp, grind =] lemma sampleInfoGain_zero {X : Type*} (k : X → X → ℝ) (xs : Fin 0 → X)
    (lam : ℝ) : sampleInfoGain k xs lam = 0 := by
  simp [sampleInfoGain, Subsingleton.elim ((1 : Matrix (Fin 0) (Fin 0) ℝ) + _) 1]
private lemma one_add_inv_smul_eq {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    {lam : ℝ} (hlam : 0 < lam) : (1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • kernelGramMatrix k xs =
      lam⁻¹ • (kernelGramMatrix k xs + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  rw [smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_comm]
private lemma posDef_one_add_of_psd {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.PosSemidef) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) + P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_one.add hP.isHermitian)
    fun x hx ↦ ?_; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun _ _ ↦ by simp [mul_self_nonneg])
    ⟨i, Finset.mem_univ i, by simp [mul_self_pos.mpr hi]⟩) (hP.dotProduct_mulVec_nonneg x)
private lemma log_one_add_inv_smul_det_le {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) {lam B : ℝ} (hlam : 0 < lam) (hN : 0 < N) (hB : P.trace ≤ (N : ℝ) * B) :
    Real.log ((1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • P).det ≤
      (N : ℝ) * Real.log (1 + B / lam) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpd := posDef_one_add_of_psd (hP.smul (inv_nonneg.mpr hlam.le))
  have hdet := Matrix.PosSemidef.det_le_trace_div_card_pow hpd.posSemidef
  rw [Fintype.card_fin] at hdet
  have htr : ((1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • P).trace / (N : ℝ) ≤ 1 + B / lam :=
    (div_le_iff₀' hNp).mpr (by
      rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hlam.le),
        show lam⁻¹ * ((N : ℝ) * B) = (N : ℝ) * (B / lam) by ring])
  exact (Real.log_le_log hpd.det_pos (hdet.trans (pow_le_pow_left₀ (div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ hpd.diag_pos.le) hNp.le) htr N))).trans_eq (Real.log_pow _ N)
/-- Positive definiteness of `I + lam⁻¹ K` when `K` is positive semidefinite and `lam > 0`. -/
theorem posDef_one_add_inv_smul_kernelGramMatrix {X : Type*} (k : X → X → ℝ) {N : ℕ}
    (xs : Fin N → X) {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • kernelGramMatrix k xs).PosDef :=
  posDef_one_add_of_psd (hK.smul (inv_nonneg.mpr hlam.le))
/-- Lower bound `1 ≤ det(I + lam⁻¹ K)` for positive semidefinite `K` and `lam > 0`. -/
theorem one_le_det_one_add_inv_smul_kernelGramMatrix {X : Type*} (k : X → X → ℝ) {N : ℕ}
    (xs : Fin N → X) {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam) :
    1 ≤ ((1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • kernelGramMatrix k xs).det :=
  Matrix.PosSemidef.one_le_det_one_add (hK.smul (inv_nonneg.mpr hlam.le))
/-- Nonnegativity of `sampleInfoGain` when `K` is positive semidefinite and `lam > 0`. -/
theorem sampleInfoGain_nonneg {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam) :
    0 ≤ sampleInfoGain k xs lam :=
  mul_nonneg (by norm_num)
    (Real.log_nonneg (one_le_det_one_add_inv_smul_kernelGramMatrix k xs hK hlam))
/-- Trace upper bound `sampleInfoGain k xs lam ≤ (1 / (2 * lam)) * K.trace`. -/
theorem sampleInfoGain_le_trace {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam) :
    sampleInfoGain k xs lam ≤ (1 / (2 * lam)) * (kernelGramMatrix k xs).trace := by
  have h := Matrix.log_det_le_trace_sub_card (posDef_one_add_inv_smul_kernelGramMatrix k xs hK hlam)
  rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin, smul_eq_mul,
    add_sub_cancel_left] at h
  exact (sampleInfoGain_def k xs lam).trans_le
    ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring))
/-- Linear diagonal bound `sampleInfoGain k xs lam ≤ N * κ / (2 * lam)`. -/
theorem sampleInfoGain_le_div {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X) {lam κ : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam)
    (hdiag : ∀ i, k (xs i) (xs i) ≤ κ) : sampleInfoGain k xs lam ≤ (N : ℝ) * κ / (2 * lam) :=
  (sampleInfoGain_le_trace k xs hK hlam).trans ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    fun i _ ↦ hdiag i).trans_eq (by simp) : (kernelGramMatrix k xs).trace ≤ (N : ℝ) * κ)
    (by positivity)).trans_eq (by ring))
/-- Logarithmic diagonal bound `sampleInfoGain k xs lam ≤ (N / 2) * log (1 + κ / lam)`. -/
theorem sampleInfoGain_le_mul_log {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    {lam κ : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam)
    (hdiag : ∀ i, k (xs i) (xs i) ≤ κ) :
    sampleInfoGain k xs lam ≤ ((N : ℝ) / 2) * Real.log (1 + κ / lam) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have h := log_one_add_inv_smul_det_le hK hlam (Nat.pos_of_ne_zero hN) ((Finset.sum_le_sum
    fun i _ ↦ hdiag i).trans_eq (by simp) : (kernelGramMatrix k xs).trace ≤ (N : ℝ) * κ)
  rw [sampleInfoGain_def]; linarith
/-- Maximal information gain `\gamma_N^A` over `N` query points in `A ⊆ X`. -/
def maxInfoGain {X : Type*} (k : X → X → ℝ) (A : Set X) (lam : ℝ) (N : ℕ) : ℝ :=
  sSup (Set.range fun xs : Fin N → A ↦ sampleInfoGain (fun x y : A ↦ k x y) xs lam)
/-- Definitional equality for `maxInfoGain`. -/
lemma maxInfoGain_def {X : Type*} (k : X → X → ℝ) (A : Set X) (lam : ℝ) (N : ℕ) :
    maxInfoGain k A lam N =
      sSup (Set.range fun xs : Fin N → A ↦ sampleInfoGain (fun x y : A ↦ k x y) xs lam) := by rfl
/-- On `N = 0` queries, `maxInfoGain` vanishes on every subset `A`. -/
@[simp, grind =] theorem maxInfoGain_zero {X : Type*} (k : X → X → ℝ) (A : Set X) (lam : ℝ) :
    maxInfoGain k A lam 0 = 0 := by
  have : Nonempty (Fin 0 → A) := ⟨Fin.elim0⟩
  rw [maxInfoGain_def, show (Set.range fun xs : Fin 0 → A ↦
    sampleInfoGain (fun x y : A ↦ k x y) xs lam) = {0} by ext; simp, csSup_singleton]
/-- Nonnegativity of `maxInfoGain` when finite Gram matrices on `A` are PSD and `lam > 0`. -/
theorem maxInfoGain_nonneg {X : Type*} (k : X → X → ℝ) (A : Set X) {lam : ℝ} (N : ℕ)
    (hpsd : ∀ xs : Fin N → A, Matrix.PosSemidef (kernelGramMatrix (fun x y : A ↦ k x y) xs))
    (hlam : 0 < lam) : 0 ≤ maxInfoGain k A lam N :=
  Real.sSup_nonneg fun _ ⟨xs, hxs⟩ ↦ hxs ▸ sampleInfoGain_nonneg _ xs (hpsd xs) hlam
/-- Pointwise bound `sampleInfoGain ≤ maxInfoGain` for any `N`-tuple in `A`. -/
theorem sampleInfoGain_le_maxInfoGain {X : Type*} (k : X → X → ℝ) (A : Set X) {lam κ : ℝ} {N : ℕ}
    (xs : Fin N → A)
    (hpsd : ∀ xs' : Fin N → A, Matrix.PosSemidef (kernelGramMatrix (fun x y : A ↦ k x y) xs'))
    (hlam : 0 < lam) (hdiag : ∀ x ∈ A, k x x ≤ κ) :
    sampleInfoGain (fun x y : A ↦ k x y) xs lam ≤ maxInfoGain k A lam N :=
  le_csSup ⟨(N : ℝ) * κ / (2 * lam), Set.forall_mem_range.mpr fun ys ↦
    sampleInfoGain_le_div _ ys (hpsd ys) hlam fun i ↦ hdiag (ys i).1 (ys i).2⟩
    (Set.mem_range_self xs)
/-- Pointwise bound `sampleInfoGain k xs lam ≤ maxInfoGain k A lam N` when `∀ i, xs i ∈ A`. -/
theorem sampleInfoGain_le_maxInfoGain_of_mem {X : Type*} (k : X → X → ℝ) (A : Set X)
    {lam κ : ℝ} {N : ℕ} {xs : Fin N → X} (hxs : ∀ i, xs i ∈ A)
    (hpsd : ∀ xs' : Fin N → A, Matrix.PosSemidef (kernelGramMatrix (fun x y : A ↦ k x y) xs'))
    (hlam : 0 < lam) (hdiag : ∀ x ∈ A, k x x ≤ κ) :
    sampleInfoGain k xs lam ≤ maxInfoGain k A lam N :=
  sampleInfoGain_le_maxInfoGain k A (fun i ↦ ⟨xs i, hxs i⟩) hpsd hlam hdiag
private lemma maxInfoGain_le_of_forall {X : Type*} (k : X → X → ℝ) (A : Set X) (lam : ℝ) (N : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ xs : Fin N → A, sampleInfoGain (fun x y : A ↦ k x y) xs lam ≤ B) :
    maxInfoGain k A lam N ≤ B := by
  by_cases hne : (Set.range fun xs : Fin N → A ↦
    sampleInfoGain (fun x y : A ↦ k x y) xs lam).Nonempty
  · exact csSup_le hne (Set.forall_mem_range.mpr hle)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [maxInfoGain_def, hne, hB]
/-- Linear upper bound `maxInfoGain k A lam N ≤ N * κ / (2 * lam)`. -/
theorem maxInfoGain_le_div {X : Type*} (k : X → X → ℝ) (A : Set X) {lam κ : ℝ} (N : ℕ)
    (hpsd : ∀ xs : Fin N → A, Matrix.PosSemidef (kernelGramMatrix (fun x y : A ↦ k x y) xs))
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hdiag : ∀ x ∈ A, k x x ≤ κ) :
    maxInfoGain k A lam N ≤ (N : ℝ) * κ / (2 * lam) :=
  maxInfoGain_le_of_forall k A lam N (by positivity) fun xs ↦
    sampleInfoGain_le_div _ xs (hpsd xs) hlam fun i ↦ hdiag (xs i).1 (xs i).2
/-- Logarithmic upper bound `maxInfoGain k A lam N ≤ (N / 2) * log (1 + κ / lam)`. -/
theorem maxInfoGain_le_mul_log {X : Type*} (k : X → X → ℝ) (A : Set X) {lam κ : ℝ} (N : ℕ)
    (hpsd : ∀ xs : Fin N → A, Matrix.PosSemidef (kernelGramMatrix (fun x y : A ↦ k x y) xs))
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hdiag : ∀ x ∈ A, k x x ≤ κ) :
    maxInfoGain k A lam N ≤ ((N : ℝ) / 2) * Real.log (1 + κ / lam) :=
  maxInfoGain_le_of_forall k A lam N
    (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_nonneg hκ hlam.le])))
    fun xs ↦ sampleInfoGain_le_mul_log _ xs (hpsd xs) hlam fun i ↦ hdiag (xs i).1 (xs i).2
/-- Subset monotonicity of `maxInfoGain`: if `A₁ ⊆ A₂`, `maxInfoGain k A₁ ≤ maxInfoGain k A₂`. -/
theorem maxInfoGain_mono_set {X : Type*} (k : X → X → ℝ) {A₁ A₂ : Set X} (hsub : A₁ ⊆ A₂)
    {lam κ : ℝ} (N : ℕ)
    (hpsd : ∀ xs : Fin N → A₂, Matrix.PosSemidef (kernelGramMatrix (fun x y : A₂ ↦ k x y) xs))
    (hlam : 0 < lam) (hdiag : ∀ x ∈ A₂, k x x ≤ κ) :
    maxInfoGain k A₁ lam N ≤ maxInfoGain k A₂ lam N :=
  maxInfoGain_le_of_forall k A₁ lam N (maxInfoGain_nonneg k A₂ N hpsd hlam) fun xs ↦
    sampleInfoGain_le_maxInfoGain k A₂ (fun i ↦ ⟨(xs i).1, hsub (xs i).2⟩) hpsd hlam hdiag
end InformationGain
/-! ### Schur-Complement Determinant and Posterior Variance Telescoping -/
section VarianceTelescoping
private lemma posSemidef_submatrix_castSucc {X : Type*} (k : X → X → ℝ) {N : ℕ}
    (xs : Fin N → X) (x : X) (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) :
    Matrix.PosSemidef (kernelGramMatrix k xs) := by
  convert hK.submatrix Fin.castSucc; ext i j; simp [Fin.snoc_castSucc]
/-- Exact Schur-complement determinant step for appending `x` to `xs`. -/
theorem det_one_add_inv_smul_kernelGramMatrix_snoc {X : Type*} (k : X → X → ℝ) {N : ℕ}
    (xs : Fin N → X) (x : X) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) (hlam : 0 < lam) :
    ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
        lam⁻¹ • kernelGramMatrix k (Fin.snoc xs x)).det =
      ((1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • kernelGramMatrix k xs).det *
        (1 + lam⁻¹ * unnormPosteriorVar k xs lam x) := by
  have hKs := posSemidef_submatrix_castSucc k xs x hK; set v := kernelEvalVec k xs x
  set A₀ := kernelGramMatrix k xs + lam • (1 : Matrix (Fin N) (Fin N) ℝ)
  set A := (1 : Matrix (Fin N) (Fin N) ℝ) + lam⁻¹ • kernelGramMatrix k xs
  let B := Matrix.of fun (i : Fin N) (_ : Fin 1) ↦ lam⁻¹ * v i
  let C := Matrix.of fun (_ : Fin 1) (j : Fin N) ↦ lam⁻¹ * v j
  let D := Matrix.of fun (_ _ : Fin 1) ↦ 1 + lam⁻¹ * k x x
  have hsy : ∀ j : Fin N, k x (xs j) = k (xs j) x := fun j ↦ by
    simpa [star_trivial] using (hK.isHermitian.apply (Fin.last N) j.castSucc).symm
  let e := finSumFinEquiv (m := N) (n := 1)
  have hel : ∀ i : Fin N, e (Sum.inl i) = i.castSucc :=
    fun i ↦ Fin.ext (by simp [e, finSumFinEquiv_apply_left])
  have her : ∀ i : Fin 1, e (Sum.inr i) = Fin.last N :=
    fun i ↦ Fin.ext (by simp [e, finSumFinEquiv_apply_right, Fin.eq_zero i])
  have hbl : ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
      lam⁻¹ • kernelGramMatrix k (Fin.snoc xs x)).submatrix e e = Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j) <;> simp [A, B, C, D, v, hel, her, Matrix.one_apply,
      Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, hsy]
  let _ := (posDef_one_add_inv_smul_kernelGramMatrix k xs hKs hlam).isUnit.invertible
  have hAi : A⁻¹ = lam • A₀⁻¹ := Matrix.inv_eq_right_inv (by
    rw [show A = lam⁻¹ • A₀ from one_add_inv_smul_eq k xs hlam, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, Matrix.mul_nonsing_inv A₀
      ((Matrix.isUnit_iff_isUnit_det A₀).mp (isUnit_kernelGramMatrix_add_smul k xs hKs hlam))])
  rw [← Matrix.det_submatrix_equiv_self e, hbl, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one]; congr 1
  have hCAB : (C * A⁻¹ * B) 0 0 = lam⁻¹ * (v ⬝ᵥ (A₀⁻¹ *ᵥ v)) := by
    rw [Matrix.mul_assoc, hAi]; simp only [Matrix.mul_apply, B, C, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hlam.ne']
  simp only [Matrix.sub_apply, D, Matrix.of_apply, hCAB, unnormPosteriorVar_apply]; ring
/-- Additive step identity for `sampleInfoGain` upon appending a query point `x`. -/
theorem sampleInfoGain_snoc {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X) (x : X)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) (hlam : 0 < lam) :
    sampleInfoGain k (Fin.snoc xs x) lam = sampleInfoGain k xs lam +
      (1 / 2 : ℝ) * Real.log (1 + lam⁻¹ * unnormPosteriorVar k xs lam x) := by
  have hd1 := (posDef_one_add_inv_smul_kernelGramMatrix k xs
    (posSemidef_submatrix_castSucc k xs x hK) hlam).det_pos
  have hv := unnormPosteriorVar_nonneg k xs x hK hlam
  rw [sampleInfoGain_def, sampleInfoGain_def, det_one_add_inv_smul_kernelGramMatrix_snoc k xs x
    hK hlam, Real.log_mul hd1.ne' (by positivity)]; ring
/-- Monotonicity of `sampleInfoGain` under appending a query point `x`. -/
theorem sampleInfoGain_le_snoc {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X) (x : X)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) (hlam : 0 < lam) :
    sampleInfoGain k xs lam ≤ sampleInfoGain k (Fin.snoc xs x) lam := by
  rw [sampleInfoGain_snoc k xs x hK hlam]; linarith [Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr hlam.le) (unnormPosteriorVar_nonneg k xs x hK hlam)))]
/-- Sample-size monotonicity of `maxInfoGain` on nonempty `A`. -/
theorem maxInfoGain_mono_nat {X : Type*} (k : X → X → ℝ) {A : Set X} (hA : A.Nonempty)
    {lam κ : ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hpsd : ∀ n (xs : Fin n → A), Matrix.PosSemidef (kernelGramMatrix (fun x y : A ↦ k x y) xs))
    (hlam : 0 < lam) (hdiag : ∀ x ∈ A, k x x ≤ κ) :
    maxInfoGain k A lam N₁ ≤ maxInfoGain k A lam N₂ := by
  obtain ⟨x₀, hx₀⟩ := hA; let a₀ : A := ⟨x₀, hx₀⟩
  refine Nat.le_induction le_rfl (fun n _ ih ↦ ih.trans ?_) N₂ hN
  have : Nonempty (Fin n → A) := ⟨fun _ ↦ a₀⟩
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun xs ↦ (sampleInfoGain_le_snoc
    (fun x y : A ↦ k x y) xs a₀ (hpsd (n + 1) (Fin.snoc xs a₀)) hlam).trans
    (sampleInfoGain_le_maxInfoGain k A (Fin.snoc xs a₀) (hpsd (n + 1)) hlam hdiag))
/-- Exact telescoping identity expressing `sampleInfoGain` via sequential posterior variances. -/
theorem sampleInfoGain_eq_half_sum_log {X : Type*} (k : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam) :
    sampleInfoGain k xs lam = (1 / 2 : ℝ) * ∑ s : Fin N, Real.log (1 + lam⁻¹ *
      unnormPosteriorVar k (fun i : Fin s.1 ↦ xs ⟨i.1, i.2.trans s.2⟩) lam (xs s)) := by
  induction N with | zero => simp | succ N ih =>
    let xs₀ : Fin N → X := xs ∘ Fin.castSucc
    have hxq : xs = Fin.snoc xs₀ (xs (Fin.last N)) :=
      funext (Fin.lastCases (by simp [xs₀]) (fun j ↦ by simp [xs₀]))
    rw [hxq, sampleInfoGain_snoc k xs₀ (xs (Fin.last N)) (hxq ▸ hK) hlam, ← hxq,
      ih xs₀ (posSemidef_submatrix_castSucc k xs₀ (xs (Fin.last N)) (hxq ▸ hK)),
      Fin.sum_univ_castSucc, mul_add]; rfl
private lemma le_add_mul_log_var {σ_sq lam κ : ℝ} (hlam : 0 < lam) (hnn : 0 ≤ σ_sq)
    (hle : σ_sq ≤ κ) : σ_sq ≤ (lam + κ) * Real.log (1 + lam⁻¹ * σ_sq) := by
  set u := lam⁻¹ * σ_sq; have hu : 0 ≤ u := mul_nonneg (inv_nonneg.mpr hlam.le) hnn
  have h1u : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at hinv
  have hdiv : u / (1 + u) ≤ Real.log (1 + u) := by
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
    linarith
  have huc : u ≤ κ / lam :=
    (div_eq_inv_mul κ lam).symm ▸ mul_le_mul_of_nonneg_left hle (by positivity)
  have hu_log : u ≤ (1 + κ / lam) * Real.log (1 + u) :=
    (show u = (1 + u) * (u / (1 + u)) by field_simp [h1u.ne']).trans_le
      ((mul_le_mul_of_nonneg_left hdiv h1u.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))))
  nlinarith [mul_le_mul_of_nonneg_left hu_log hlam.le,
    show lam * u = σ_sq by dsimp [u]; field_simp [hlam.ne'],
    show lam * (1 + κ / lam) = lam + κ by field_simp [hlam.ne']]
/-- Sequential posterior variance bound: `∑ s, σ_s^2(xs s) ≤ 2 * (lam + κ) * sampleInfoGain`. -/
theorem sum_unnormPosteriorVar_le_sampleInfoGain {X : Type*} (k : X → X → ℝ) {N : ℕ}
    (xs : Fin N → X) {lam κ : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs))
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hdiag : ∀ s, k (xs s) (xs s) ≤ κ) :
    ∑ s : Fin N, unnormPosteriorVar k (fun i : Fin s.1 ↦ xs ⟨i.1, i.2.trans s.2⟩) lam (xs s) ≤
      2 * (lam + κ) * sampleInfoGain k xs lam := by
  let _ := hκ
  refine (Finset.sum_le_sum (g := fun s : Fin N ↦ (lam + κ) * Real.log (1 + lam⁻¹ *
      unnormPosteriorVar k (fun i : Fin s.1 ↦ xs ⟨i.1, i.2.trans s.2⟩) lam (xs s))) fun s _ ↦
    ?_).trans_eq (by rw [← Finset.mul_sum, sampleInfoGain_eq_half_sum_log k xs hK hlam]; ring)
  let xs_s : Fin s.1 → X := fun i ↦ xs ⟨i.1, i.2.trans s.2⟩
  let g : Fin (s.1 + 1) → Fin N := Fin.snoc (fun i : Fin s.1 ↦ ⟨i.1, i.2.trans s.2⟩) s
  have hKs : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs_s (xs s))) := by
    convert hK.submatrix g using 1; ext i j
    exact Fin.lastCases (Fin.lastCases (by simp [g]) (fun _ ↦ by simp [g, xs_s]) j)
      (fun _ ↦ Fin.lastCases (by simp [g, xs_s]) (fun _ ↦ by simp [g, xs_s]) j) i
  exact le_add_mul_log_var hlam (unnormPosteriorVar_nonneg k xs_s (xs s) hKs hlam)
    ((unnormPosteriorVar_le_diag k xs_s (xs s) hKs hlam).trans (hdiag s))
/-- Specialization of `sum_unnormPosteriorVar_le_sampleInfoGain` when `κ ≤ lam`. -/
theorem sum_unnormPosteriorVar_le_four_mul_sampleInfoGain {X : Type*} (k : X → X → ℝ) {N : ℕ}
    (xs : Fin N → X) {lam κ : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs))
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hκ_le : κ ≤ lam) (hdiag : ∀ s, k (xs s) (xs s) ≤ κ) :
    ∑ s : Fin N, unnormPosteriorVar k (fun i : Fin s.1 ↦ xs ⟨i.1, i.2.trans s.2⟩) lam (xs s) ≤
      4 * lam * sampleInfoGain k xs lam := by
  nlinarith [sum_unnormPosteriorVar_le_sampleInfoGain k xs hK hlam hκ hdiag,
    sampleInfoGain_nonneg k xs hK hlam]
end VarianceTelescoping
/-! ### Subdomain Eigendecay, Vacuity of `N₀ = 0`, and Subcube Information Gain -/
section SubdomainEigendecay
/-- Axis-aligned closed subcube `[c_1, c_1 + rho] × ⋯ × [c_m, c_m + rho]` of `unitCube m`. -/
def IsSubcube {m : ℕ} (A : Set (unitCube m)) (rho : ℝ) : Prop :=
  rho ∈ Set.Ioc 0 1 ∧ ∃ c : Fin m → ℝ, (∀ j, Set.Icc (c j) (c j + rho) ⊆ Set.Icc (-1 : ℝ) 1) ∧
    A = {x : unitCube m | ∀ j, x.1 j ∈ Set.Icc (c j) (c j + rho)}
/-- Definitional equality for `IsSubcube`. -/
lemma isSubcube_def {m : ℕ} (A : Set (unitCube m)) (rho : ℝ) :
    IsSubcube A rho = (rho ∈ Set.Ioc 0 1 ∧ ∃ c : Fin m → ℝ,
      (∀ j, Set.Icc (c j) (c j + rho) ⊆ Set.Icc (-1 : ℝ) 1) ∧
      A = {x : unitCube m | ∀ j, x.1 j ∈ Set.Icc (c j) (c j + rho)}) := by rfl
/-- Characterization of `IsSubcube`. -/
@[simp, grind =] lemma isSubcube_iff {m : ℕ} {A : Set (unitCube m)} {rho : ℝ} :
    IsSubcube A rho ↔ rho ∈ Set.Ioc 0 1 ∧ ∃ c : Fin m → ℝ,
      (∀ j, Set.Icc (c j) (c j + rho) ⊆ Set.Icc (-1 : ℝ) 1) ∧
      A = {x : unitCube m | ∀ j, x.1 j ∈ Set.Icc (c j) (c j + rho)} := by rfl
/-- Every subcube side length `rho` is strictly positive. -/
theorem IsSubcube.rho_pos {m : ℕ} {A : Set (unitCube m)} {rho : ℝ} (h : IsSubcube A rho) :
    0 < rho := h.1.1
/-- Every subcube side length `rho` is at most `1`. -/
theorem IsSubcube.rho_le_one {m : ℕ} {A : Set (unitCube m)} {rho : ℝ} (h : IsSubcube A rho) :
    rho ≤ 1 := h.1.2
/-- Every subcube of `unitCube m` is nonempty. -/
theorem IsSubcube.nonempty {m : ℕ} {A : Set (unitCube m)} {rho : ℝ} (h : IsSubcube A rho) :
    A.Nonempty := by
  obtain ⟨⟨hr, _⟩, c, hc, rfl⟩ := h
  have hm : ∀ j, c j ∈ Set.Icc (c j) (c j + rho) := fun j ↦ ⟨le_rfl, by linarith⟩
  exact ⟨⟨(EuclideanSpace.equiv (Fin m) ℝ).symm c, fun j ↦ by simpa using hc j (hm j)⟩,
    fun j ↦ by simpa using hm j⟩
/-- Every subcube of `unitCube m` is Borel measurable. -/
theorem IsSubcube.measurableSet {m : ℕ} {A : Set (unitCube m)} {rho : ℝ} (h : IsSubcube A rho) :
    MeasurableSet A := by
  obtain ⟨_, c, _, rfl⟩ := h
  rw [show {x : unitCube m | ∀ j, x.1 j ∈ Set.Icc (c j) (c j + rho)} =
    ⋂ j : Fin m, (fun x : unitCube m ↦ x.1 j) ⁻¹' Set.Icc (c j) (c j + rho) by ext; simp]
  exact (isClosed_iInter fun j ↦ isClosed_Icc.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_subtype_val)).measurableSet
/-- Polynomial eigendecay on subcubes (`\defpolysub`) with head threshold `N0`. -/
def HasSubdomainPolyEigendecay {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {D : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho → Measure A}
    (M : ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho),
      MercerDecomposition (fun x y : A ↦ k x.1 y.1) (D A rho hA))
    (N0 : ℕ) (alpha s C3 : ℝ) : Prop :=
  0 < alpha ∧ 0 < s ∧ 0 < C3 ∧ ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho) (i : ℕ),
    N0 ≤ i → (M A rho hA).eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s))
/-- Definitional equality for `HasSubdomainPolyEigendecay`. -/
lemma hasSubdomainPolyEigendecay_def {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {D : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho → Measure A}
    (M : ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho),
      MercerDecomposition (fun x y : A ↦ k x.1 y.1) (D A rho hA)) (N0 : ℕ) (alpha s C3 : ℝ) :
    HasSubdomainPolyEigendecay M N0 alpha s C3 = (0 < alpha ∧ 0 < s ∧ 0 < C3 ∧
      ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho) (i : ℕ), N0 ≤ i →
        (M A rho hA).eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s))) := by rfl
/-- Characterization of `HasSubdomainPolyEigendecay`. -/
@[simp, grind =] lemma hasSubdomainPolyEigendecay_iff {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {D : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho → Measure A}
    {M : ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho),
      MercerDecomposition (fun x y : A ↦ k x.1 y.1) (D A rho hA)} {N0 : ℕ} {alpha s C3 : ℝ} :
    HasSubdomainPolyEigendecay M N0 alpha s C3 ↔ 0 < alpha ∧ 0 < s ∧ 0 < C3 ∧
      ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho) (i : ℕ), N0 ≤ i →
        (M A rho hA).eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s)) := by rfl
/-- Uniformly bounded eigenfunctions on subcubes (`\defbounded`): `0 < C4` and `|φ_i(x)| ≤ C4`. -/
def HasSubdomainBoundedEigenfun {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {D : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho → Measure A}
    (M : ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho),
      MercerDecomposition (fun x y : A ↦ k x.1 y.1) (D A rho hA)) (C4 : ℝ) : Prop :=
  0 < C4 ∧ ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho) (i : ℕ) (x : A),
    |(M A rho hA).eigenfun i x| ≤ C4
/-- Definitional equality for `HasSubdomainBoundedEigenfun`. -/
lemma hasSubdomainBoundedEigenfun_def {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {D : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho → Measure A}
    (M : ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho),
      MercerDecomposition (fun x y : A ↦ k x.1 y.1) (D A rho hA)) (C4 : ℝ) :
    HasSubdomainBoundedEigenfun M C4 = (0 < C4 ∧ ∀ (A : Set (unitCube m)) (rho : ℝ)
      (hA : IsSubcube A rho) (i : ℕ) (x : A), |(M A rho hA).eigenfun i x| ≤ C4) := by rfl
/-- Characterization of `HasSubdomainBoundedEigenfun`. -/
@[simp, grind =] lemma hasSubdomainBoundedEigenfun_iff {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {D : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho → Measure A}
    {M : ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho),
      MercerDecomposition (fun x y : A ↦ k x.1 y.1) (D A rho hA)} {C4 : ℝ} :
    HasSubdomainBoundedEigenfun M C4 ↔ 0 < C4 ∧ ∀ (A : Set (unitCube m)) (rho : ℝ)
      (hA : IsSubcube A rho) (i : ℕ) (x : A), |(M A rho hA).eigenfun i x| ≤ C4 := by rfl
/-- Combined non-vacuous subdomain spectral decay condition with head threshold `N0`. -/
def HasSubdomainSpectralDecay {m : ℕ} (k : unitCube m → unitCube m → ℝ)
    (N0 : ℕ) (alpha s C3 C4 : ℝ) : Prop :=
  0 < alpha ∧ 1 < s ∧ 0 < C3 ∧ 0 < C4 ∧ ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho →
    ∃ (D_A : Measure A) (_ : IsProbabilityMeasure D_A)
      (M_A : MercerDecomposition (fun x y : A ↦ k x.1 y.1) D_A),
      (∀ i ≥ N0, M_A.eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s))) ∧
      (∀ i (x : A), |M_A.eigenfun i x| ≤ C4)
/-- Definitional equality for `HasSubdomainSpectralDecay`. -/
lemma hasSubdomainSpectralDecay_def {m : ℕ} (k : unitCube m → unitCube m → ℝ)
    (N0 : ℕ) (alpha s C3 C4 : ℝ) : HasSubdomainSpectralDecay k N0 alpha s C3 C4 =
      (0 < alpha ∧ 1 < s ∧ 0 < C3 ∧ 0 < C4 ∧ ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho →
        ∃ (D_A : Measure A) (_ : IsProbabilityMeasure D_A)
          (M_A : MercerDecomposition (fun x y : A ↦ k x.1 y.1) D_A),
          (∀ i ≥ N0, M_A.eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s))) ∧
          (∀ i (x : A), |M_A.eigenfun i x| ≤ C4)) := by rfl
/-- Characterization of `HasSubdomainSpectralDecay`. -/
@[simp, grind =] lemma hasSubdomainSpectralDecay_iff {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {N0 : ℕ} {alpha s C3 C4 : ℝ} : HasSubdomainSpectralDecay k N0 alpha s C3 C4 ↔
      0 < alpha ∧ 1 < s ∧ 0 < C3 ∧ 0 < C4 ∧ ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho →
        ∃ (D_A : Measure A) (_ : IsProbabilityMeasure D_A)
          (M_A : MercerDecomposition (fun x y : A ↦ k x.1 y.1) D_A),
          (∀ i ≥ N0, M_A.eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s))) ∧
          (∀ i (x : A), |M_A.eigenfun i x| ≤ C4) := by rfl
/-- Combining `HasSubdomainPolyEigendecay` (`1 < s`) and `HasSubdomainBoundedEigenfun` yields
`HasSubdomainSpectralDecay`. -/
theorem HasSubdomainPolyEigendecay.hasSubdomainSpectralDecay {m : ℕ}
    {k : unitCube m → unitCube m → ℝ}
    {D : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho → Measure A}
    (hProb : ∀ A rho hA, IsProbabilityMeasure (D A rho hA))
    {M : ∀ (A : Set (unitCube m)) (rho : ℝ) (hA : IsSubcube A rho),
      MercerDecomposition (fun x y : A ↦ k x.1 y.1) (D A rho hA)}
    {N0 : ℕ} {alpha s C3 C4 : ℝ} (hs1 : 1 < s)
    (hPoly : HasSubdomainPolyEigendecay M N0 alpha s C3)
    (hBdd : HasSubdomainBoundedEigenfun M C4) : HasSubdomainSpectralDecay k N0 alpha s C3 C4 :=
  ⟨hPoly.1, hs1, hPoly.2.2.1, hBdd.1, fun A rho hA ↦
    ⟨D A rho hA, hProb A rho hA, M A rho hA, hPoly.2.2.2 A rho hA, hBdd.2 A rho hA⟩⟩
private lemma eigenval_mul_eigenfun_sq_le {A : Type*} [MeasurableSpace A] {k : A → A → ℝ}
    {D : Measure A} (M : MercerDecomposition k D) {b C4 : ℝ} (hC4 : 0 ≤ C4)
    {i : ℕ} (hi : M.eigenval i ≤ b) (x : A) (hphi : |M.eigenfun i x| ≤ C4) :
    M.eigenval i * M.eigenfun i x * M.eigenfun i x ≤ b * C4 ^ 2 := by
  rw [mul_assoc]; exact mul_le_mul hi
    (sq (M.eigenfun i x) ▸ sq_le_sq.mpr (by simpa [abs_of_nonneg hC4] using hphi))
    (mul_self_nonneg _) (le_trans (M.eigenval_nonneg i) hi)
private lemma mer_tail_diag_le {A : Type*} [MeasurableSpace A] {k : A → A → ℝ} {Dm : Measure A}
    (M : MercerDecomposition k Dm) {C3 C4 rho alpha s b_lo : ℝ} (hs : 1 < s) (hrho : 0 ≤ rho)
    (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) {N : ℕ} (hN : 0 < N) (hb : b_lo ≤ N) (hbp : 0 < b_lo)
    (hmu : ∀ i ≥ N, M.eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s)))
    (x : A) (hpx : ∀ i, |M.eigenfun i x| ≤ C4) :
    ∑' i : ℕ, M.eigenval (i + N) * M.eigenfun (i + N) x * M.eigenfun (i + N) x ≤
      C3 * rho ^ alpha * C4 ^ 2 * (b_lo ^ (1 - s) / (s - 1)) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (M.eigenval_nonneg _) (mul_self_nonneg _)) fun K ↦ ?_
  have hint : ∀ a b : ℕ, 0 < a → a ≤ b → IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume a b :=
    fun a b ha hab ↦ (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl
      (lt_of_lt_of_le (Nat.cast_pos.mpr ha)
        (by rw [Set.uIcc_of_le (Nat.cast_le.mpr hab)] at ht; exact ht.1)).ne').intervalIntegrable
  have h1 : ∑ i ∈ Finset.range K, ((i + N + 1 : ℕ) : ℝ) ^ (-s) ≤
      ∫ t in (N : ℝ)..((K + N : ℕ) : ℝ), t ^ (-s) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
      simpa [Nat.cast_add, add_comm N K] using intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (f := fun t : ℝ ↦ t ^ (-s)) (a := fun i : ℕ ↦ ((i + N : ℕ) : ℝ)) (n := K)
        fun i _ ↦ hint _ _ (by omega) (by omega))
    simpa [smul_eq_mul, add_assoc, add_comm (1 : ℝ) (N : ℝ),
      show ((i + N + 1 : ℕ) : ℝ) - ((i + N : ℕ) : ℝ) = 1 by push_cast; ring] using
      intervalIntegral.integral_mono_on
        (by exact_mod_cast Nat.le_succ (i + N) : ((i + N : ℕ) : ℝ) ≤ ((i + N + 1 : ℕ) : ℝ))
        intervalIntegrable_const (hint _ _ (by omega) (Nat.le_succ _)) fun t ht ↦
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) ht.1) ht.2 (by linarith)
  rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_left N K)] at h
    linarith [h.1, show (0 : ℝ) < N from Nat.cast_pos.mpr hN]⟩)] at h1
  have hsi : ∑ i ∈ Finset.range K, ((i + N + 1 : ℕ) : ℝ) ^ (-s) ≤
      (N : ℝ) ^ (1 - s) / (s - 1) := by
    have : (((K + N : ℕ) : ℝ) ^ (-s + 1) - (N : ℝ) ^ (-s + 1)) / (-s + 1) =
        ((N : ℝ) ^ (1 - s) - ((K + N : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
      rw [show (-s + 1 : ℝ) = 1 - s by ring]; field_simp [show (1 - s : ℝ) ≠ 0 by linarith]; ring
    linarith [div_le_div_of_nonneg_right (sub_le_self ((N : ℝ) ^ (1 - s))
      (Real.rpow_nonneg (Nat.cast_nonneg (K + N)) (1 - s))) (show (0 : ℝ) ≤ s - 1 by linarith)]
  exact ((Finset.sum_le_sum fun i _ ↦ (eigenval_mul_eigenfun_sq_le M hC4
    (b := C3 * rho ^ alpha * ((i + N + 1 : ℕ) : ℝ) ^ (-s))
    (by convert hmu (i + N) (by omega) using 3; push_cast; ring) x (hpx (i + N))).trans_eq
    (by ring)).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left (hsi.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hbp hb (by linarith)) (by linarith)))
      (by have := Real.rpow_nonneg hrho alpha; positivity))
/-- **Vacuity of unshifted subdomain eigendecay (`N0 = 0`)**: if
`μ_i ≤ C3 * rho^alpha * (i+1)^(-s)` for all `i ≥ 0` on subcubes, stationary `k` vanishes. -/
theorem eq_zero_of_unshifted_subdomain_eigendecay {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {κ alpha s C3 C4 : ℝ} (hk : IsStationaryBoundedKernel k κ) (halpha : 0 < alpha) (hs : 1 < s)
    (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hsub : ∀ (A : Set (unitCube m)) (rho : ℝ), IsSubcube A rho →
      ∃ (D_A : Measure A) (M_A : MercerDecomposition (fun x y : A ↦ k x.1 y.1) D_A),
        (∀ i : ℕ, M_A.eigenval i ≤ C3 * rho ^ alpha * ((i + 1 : ℝ) ^ (-s))) ∧
        (∀ i (x : A), |M_A.eigenfun i x| ≤ C4)) : ∀ x y : unitCube m, k x y = 0 := by
  let x₀ : unitCube m := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  set B : ℝ := C3 * C4 ^ 2 * (1 + 1 / (s - 1)) + 1
  have hB0 : 0 ≤ C3 * C4 ^ 2 * (1 + 1 / (s - 1)) :=
    mul_nonneg (by positivity) (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith)))
  have hBp : 0 < B := by linarith
  have hk0 : ∀ rho ∈ Set.Ioc (0 : ℝ) 1, k x₀ x₀ ≤ (B - 1) * rho ^ alpha := fun rho hrho ↦ by
    obtain ⟨D_A, M_A, hmu, hphi⟩ := hsub {x : unitCube m | ∀ j, x.1 j ∈ Set.Icc 0 rho} rho
      ⟨hrho, fun _ ↦ 0, fun _ t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hrho.2]⟩,
        by ext; simp⟩
    let z₀ : {x : unitCube m | ∀ j, x.1 j ∈ Set.Icc 0 rho} := ⟨x₀, fun _ ↦ ⟨le_rfl, hrho.1.le⟩⟩
    have hf := ((M_A.hasSum_kernel z₀ z₀).summable).sum_add_tsum_nat_add 1
    rw [(M_A.hasSum_kernel z₀ z₀).tsum_eq, Finset.sum_range_one] at hf
    have h0 := eigenval_mul_eigenfun_sq_le M_A hC4 (by simpa using hmu 0) z₀ (hphi 0 z₀)
    have ht := mer_tail_diag_le M_A hs hrho.1.le hC3 hC4 Nat.one_pos (b_lo := 1) (by norm_num)
      zero_lt_one (fun i _ ↦ hmu i) z₀ (fun i ↦ hphi i z₀)
    rw [Real.one_rpow, one_div] at ht; change k z₀.1 z₀.1 ≤ (B - 1) * rho ^ alpha
    nlinarith [show (B - 1) * rho ^ alpha =
      C3 * rho ^ alpha * C4 ^ 2 + C3 * rho ^ alpha * C4 ^ 2 * (s - 1)⁻¹ by dsimp [B]; ring]
  have hke : k x₀ x₀ = 0 := by
    by_contra hne; have hp : 0 < k x₀ x₀ := lt_of_le_of_ne (hk.diag_nonneg x₀) (Ne.symm hne)
    by_cases hbig : 1 ≤ k x₀ x₀ / (2 * B)
    · have h1 := hk0 1 ⟨zero_lt_one, le_rfl⟩; rw [Real.one_rpow, mul_one] at h1
      linarith [(le_div_iff₀ (by positivity)).mp hbig]
    · push Not at hbig; set eps := k x₀ x₀ / (2 * B)
      have heps : 0 < eps := div_pos hp (by positivity)
      have h1 := hk0 (eps ^ (1 / alpha)) ⟨Real.rpow_pos_of_pos heps _,
        Real.rpow_le_one heps.le hbig.le (by positivity)⟩
      rw [← Real.rpow_mul heps.le, one_div_mul_cancel halpha.ne', Real.rpow_one] at h1
      nlinarith [show B * eps = k x₀ x₀ / 2 by dsimp [eps]; field_simp [hBp.ne']]
  obtain ⟨K0, hK0, _⟩ := hk.stationary
  have hdz : ∀ z : unitCube m, k z z = 0 := fun z ↦ by
    rw [hK0 z z, sub_self, ← sub_self (x₀ : EuclideanSpace ℝ (Fin m)), ← hK0 x₀ x₀, hke]
  intro x y; have hq := (hk.posSemidef 2 ![x, y]).dotProduct_mulVec_nonneg ![1, -k x y]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hdz, hk.symm y x] at hq
  nlinarith [sq_nonneg (k x y)]
/-- `HasSubdomainSpectralDecay` with `N0 = 0` forces any stationary bounded kernel to vanish. -/
theorem HasSubdomainSpectralDecay.eq_zero_of_zero {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {κ alpha s C3 C4 : ℝ} (hk : IsStationaryBoundedKernel k κ)
    (hspec : HasSubdomainSpectralDecay k 0 alpha s C3 C4) : ∀ x y : unitCube m, k x y = 0 :=
  eq_zero_of_unshifted_subdomain_eigendecay hk hspec.1 hspec.2.1 hspec.2.2.1.le hspec.2.2.2.1.le
    fun A rho hA ↦ let ⟨D_A, _, M_A, hmu, hphi⟩ := hspec.2.2.2.2 A rho hA
      ⟨D_A, M_A, fun i ↦ hmu i (Nat.zero_le i), hphi⟩
private lemma integral_cos_int_pi_Icc (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  simp only [hm, ↓reduceIte]; rw [intervalIntegral.integral_comp_mul_left Real.cos (a := (0 : ℝ))
    (b := 1) (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero), integral_cos, smul_eq_mul,
    mul_one, mul_zero, Real.sin_zero, Real.sin_int_mul_pi, sub_zero, mul_zero]
private lemma integral_cos_mul_cos_Icc (r q : ℕ) :
    ∫ t in (0 : ℝ)..1, (Real.sqrt 2 * Real.cos (((r + 1 : ℕ) : ℝ) * Real.pi * t)) *
      (Real.sqrt 2 * Real.cos (((q + 1 : ℕ) : ℝ) * Real.pi * t)) = if r = q then 1 else 0 := by
  have hp2 : ∀ t : ℝ, (Real.sqrt 2 * Real.cos (((r + 1 : ℕ) : ℝ) * Real.pi * t)) *
      (Real.sqrt 2 * Real.cos (((q + 1 : ℕ) : ℝ) * Real.pi * t)) =
      Real.cos ((((r + 1 : ℤ) - (q + 1 : ℤ) : ℤ) : ℝ) * Real.pi * t) +
        Real.cos ((((r + 1 : ℤ) + (q + 1 : ℤ) : ℤ) : ℝ) * Real.pi * t) := fun t ↦ by
    have h2 := Real.two_mul_cos_mul_cos (((r + 1 : ℕ) : ℝ) * Real.pi * t)
      (((q + 1 : ℕ) : ℝ) * Real.pi * t)
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos (((r + 1 : ℕ) : ℝ) * Real.pi * t) *
          Real.cos (((q + 1 : ℕ) : ℝ) * Real.pi * t)) := by ring
      _ = 2 * Real.cos (((r + 1 : ℕ) : ℝ) * Real.pi * t) *
          Real.cos (((q + 1 : ℕ) : ℝ) * Real.pi * t) := by rw [hs2]; ring
      _ = _ := by rw [h2]; congr 2 <;> (push_cast; ring)
  simp_rw [hp2]; rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by continuity) 0 1)
    (Continuous.intervalIntegrable (by continuity) 0 1), integral_cos_int_pi_Icc,
    integral_cos_int_pi_Icc]; split_ifs <;> first | omega | norm_num
/-- **Non-vacuity of `HasSubdomainSpectralDecay` for `N0 = 1`**: `k(x, y) = 1` on `unitCube 1`
satisfies `IsStationaryBoundedKernel k 1` and `HasSubdomainSpectralDecay k 1 alpha s 1 √2`. -/
theorem exists_nonzero_hasSubdomainSpectralDecay {alpha s : ℝ} (halpha : 0 < alpha) (hs : 1 < s) :
    let k : unitCube 1 → unitCube 1 → ℝ := fun _ _ ↦ 1
    IsStationaryBoundedKernel k 1 ∧ (∀ x y, k x y = 1) ∧
      HasSubdomainSpectralDecay k 1 alpha s 1 (Real.sqrt 2) := by
  intro k; have hk_stat : IsStationaryBoundedKernel k 1 := by
    refine ⟨fun n _ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext; simp [k]) fun z ↦ ?_,
      ⟨fun _ ↦ 1, fun _ _ ↦ rfl, fun _ _ ↦ by norm_num⟩, le_rfl⟩
    rw [show star z ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ z) = (∑ i : Fin n, z i) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, one_mul,
        ← Finset.sum_mul, sq]]; exact sq_nonneg _
  refine ⟨hk_stat, fun _ _ ↦ rfl, halpha, hs, zero_lt_one, Real.sqrt_pos.mpr zero_lt_two,
    fun A rho ⟨⟨hr0, _⟩, c, hc, hAe⟩ ↦ ?_⟩
  let eV : ℝ → ℝ := fun t ↦ c 0 + rho * (Set.projIcc (0 : ℝ) 1 zero_le_one t).1
  have hem : ∀ t, eV t ∈ Set.Icc (c 0) (c 0 + rho) := fun t ↦
    let h := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    ⟨by dsimp [eV]; nlinarith [h.1], by dsimp [eV]; nlinarith [h.2]⟩
  let emb : ℝ → A := fun t ↦ ⟨⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ eV t),
    fun j ↦ by rw [Fin.eq_zero j]; simpa using hc 0 (hem t)⟩,
    by rw [hAe]; intro j; rw [Fin.eq_zero j]; simpa using hem t⟩
  have hec : Continuous emb := Continuous.subtype_mk (Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦
      continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
        continuous_projIcc)))) _) _
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1); let D_A := Measure.map emb μ₀
  have hP : IsProbabilityMeasure D_A := ⟨by
    rw [Measure.map_apply hec.measurable MeasurableSet.univ, Set.preimage_univ]
    simp [μ₀, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  let ret : A → ℝ := fun x ↦ (x.1.1 0 - c 0) / rho
  have hrc : Continuous ret := (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).div_const rho
  have hmr : Measure.map ret D_A = μ₀ := by
    rw [Measure.map_map hrc.measurable hec.measurable]
    refine (Measure.map_congr (Filter.Eventually.mono (ae_restrict_mem measurableSet_Icc)
      fun t ht ↦ ?_)).trans Measure.map_id
    change (eV t - c 0) / rho = t
    rw [show eV t = c 0 + rho * t by simp [eV, Set.projIcc_of_mem zero_le_one ht]]
    field_simp [hr0.ne']; ring
  let psi : ℕ → ℝ → ℝ
    | 0 => fun _ ↦ 1
    | r + 1 => fun t ↦ Real.sqrt 2 * Real.cos (((r + 1 : ℕ) : ℝ) * Real.pi * t)
  have hpc : ∀ i, Continuous (psi i) := fun
    | 0 => continuous_const | r + 1 => by dsimp only [psi]; continuity
  let ev : ℕ → ℝ | 0 => 1 | _ + 1 => 0; let ef : ℕ → A → ℝ := fun i x ↦ psi i (ret x)
  let M_A : MercerDecomposition (fun x y : A ↦ k x.1 y.1) D_A :=
    { eigenval := ev, eigenfun := ef, eigenval_nonneg := fun | 0 => zero_le_one | _ + 1 => le_rfl
      summable_eigenval := by rw [← summable_nat_add_iff 1]; simp [ev]
      measurable_eigenfun := fun i ↦ ((hpc i).comp hrc).measurable
      orthonormal_eigenfun := fun i j ↦ by
        have h1 := (integral_map hrc.measurable.aemeasurable ((hpc i).mul
          (hpc j)).aestronglyMeasurable (μ := D_A) (f := fun t ↦ psi i t * psi j t)).symm
        have hint : ∫ x, ef i x * ef j x ∂D_A = ∫ t in (0 : ℝ)..1, psi i t * psi j t := by
          dsimp only [ef] at h1 ⊢; rw [h1, hmr, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le zero_le_one]
        rw [hint]; rcases i with _ | r <;> rcases j with _ | q
        · simp [psi]
        · simpa [psi, Nat.cast_add, show (q : ℤ) + 1 ≠ 0 by omega] using (congrArg
            (Real.sqrt 2 * ·) (integral_cos_int_pi_Icc ((q : ℤ) + 1))).trans (mul_zero _)
        · simpa [psi, Nat.cast_add, show (r : ℤ) + 1 ≠ 0 by omega] using (congrArg
            (Real.sqrt 2 * ·) (integral_cos_int_pi_Icc ((r : ℤ) + 1))).trans (mul_zero _)
        · simpa [psi] using integral_cos_mul_cos_Icc r q
      hasSum_kernel := fun x y ↦ by
        have htl : HasSum (fun i : ℕ ↦ ev (i + 1) * ef (i + 1) x * ef (i + 1) y) 0 := by
          convert hasSum_zero using 1; ext i; simp [ev]
        simpa [ev, ef, psi, k] using (hasSum_nat_add_iff 1
          (f := fun i ↦ ev i * ef i x * ef i y)).mp htl }
  refine ⟨D_A, hP, M_A, fun | 0, hi => by omega | _ + 1, _ => by simp only [M_A, ev]; positivity,
    fun | 0, _ => by simp [M_A, ef, psi]
        | _ + 1, _ => by
          simpa [M_A, ef, psi, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] using
            mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)⟩
/-- Closed-form positive constant in `maxInfoGain_subcube_le`. -/
def subdomainInfoGainConst (N0 : ℕ) (s C3 C4 κ lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (C3 * C4 ^ 2 / (lam * (s - 1)) + ((N0 : ℝ) + 1) * (Real.log (1 + κ / lam) + 1))
/-- Definitional equality for `subdomainInfoGainConst`. -/
lemma subdomainInfoGainConst_def (N0 : ℕ) (s C3 C4 κ lam : ℝ) :
    subdomainInfoGainConst N0 s C3 C4 κ lam = (1 / 2 : ℝ) *
      (C3 * C4 ^ 2 / (lam * (s - 1)) + ((N0 : ℝ) + 1) * (Real.log (1 + κ / lam) + 1)) := by rfl
/-- Strict positivity of `subdomainInfoGainConst` under valid spectral and kernel parameters. -/
theorem subdomainInfoGainConst_pos {N0 : ℕ} {s C3 C4 κ lam : ℝ} (hs : 1 < s) (hC3 : 0 < C3)
    (hC4 : 0 < C4) (hκ : 0 ≤ κ) (hlam : 0 < lam) :
    0 < subdomainInfoGainConst N0 s C3 C4 κ lam := by
  rw [subdomainInfoGainConst_def]; have : 0 < s - 1 := by linarith
  have : 0 ≤ Real.log (1 + κ / lam) := Real.log_nonneg (by linarith [div_nonneg hκ hlam.le])
  positivity
private lemma dotProduct_one_add_inv_mulVec_le {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : P.PosSemidef) (v : Fin T → ℝ) :
    v ⬝ᵥ (((1 : Matrix (Fin T) (Fin T) ℝ) + P)⁻¹ *ᵥ v) ≤ v ⬝ᵥ v := by
  have hMp := posDef_one_add_of_psd hP; set w := ((1 : Matrix (Fin T) (Fin T) ℝ) + P)⁻¹ *ᵥ v
  have hvw : w + P *ᵥ w = v := by
    simpa [Matrix.add_mulVec, Matrix.one_mulVec] using (show ((1 : Matrix (Fin T) (Fin T) ℝ) + P)
      *ᵥ w = v by dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hMp.isUnit), Matrix.one_mulVec])
  have hPwn : 0 ≤ w ⬝ᵥ (P *ᵥ w) := by simpa using hP.dotProduct_mulVec_nonneg w
  have hPws : 0 ≤ (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  change v ⬝ᵥ w ≤ v ⬝ᵥ v; rw [← hvw]
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (P *ᵥ w) w]; linarith
private lemma posSemidef_mercer_tail {A : Type*} [MeasurableSpace A] {k : A → A → ℝ}
    {D_A : Measure A} (M : MercerDecomposition k D_A) {T : ℕ} (xs : Fin T → A) (D : ℕ) :
    (Matrix.of fun p q : Fin T ↦ ∑' r : ℕ,
      M.eigenval (r + D) * M.eigenfun (r + D) (xs p) * M.eigenfun (r + D) (xs q)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext p q; simp [mul_comm, mul_assoc])
    fun z ↦ ?_
  have hs : ∀ p q : Fin T, Summable fun r : ℕ ↦
      M.eigenval (r + D) * M.eigenfun (r + D) (xs p) * M.eigenfun (r + D) (xs q) :=
    fun p q ↦ ((M.hasSum_kernel (xs p) (xs q)).summable).comp_injective (add_left_injective D)
  have hin : ∀ p : Fin T, z p * (∑ q : Fin T, (∑' r : ℕ, M.eigenval (r + D) *
      M.eigenfun (r + D) (xs p) * M.eigenfun (r + D) (xs q)) * z q) =
      ∑' r : ℕ, z p * (∑ q : Fin T, M.eigenval (r + D) * M.eigenfun (r + D) (xs p) *
        M.eigenfun (r + D) (xs q) * z q) := fun p ↦ by
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun q _ ↦ (hs p q).mul_right (z q), ← tsum_mul_left]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, hin]
  rw [← Summable.tsum_finsetSum fun p _ ↦
    (summable_sum fun q _ ↦ (hs p q).mul_right (z q)).mul_left (z p)]
  refine tsum_nonneg fun r ↦ ?_
  rw [show (∑ p : Fin T, z p * ∑ q : Fin T, M.eigenval (r + D) *
      M.eigenfun (r + D) (xs p) * M.eigenfun (r + D) (xs q) * z q) =
      M.eigenval (r + D) * (∑ p : Fin T, z p * M.eigenfun (r + D) (xs p)) ^ 2 by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact mul_nonneg (M.eigenval_nonneg (r + D)) (sq_nonneg _)
/-- **Subcube maximal information gain bound (Vakili & Olkhovskaya 2023, Lemma 2)**. -/
theorem maxInfoGain_subcube_le {m : ℕ} {k : unitCube m → unitCube m → ℝ} {κ : ℝ}
    (hk : IsStationaryBoundedKernel k κ) {N0 : ℕ} {alpha s C3 C4 : ℝ}
    (hspec : HasSubdomainSpectralDecay k N0 alpha s C3 C4)
    {A : Set (unitCube m)} {rho : ℝ} (hA : IsSubcube A rho) {lam : ℝ} (hlam : 0 < lam) (T : ℕ) :
    maxInfoGain k A lam T ≤ subdomainInfoGainConst N0 s C3 C4 κ lam *
      ((Real.log (Real.exp 1 + T)) ^ ((s - 1) / s) * (T : ℝ) ^ (1 / s) *
        rho ^ (alpha / s) + Real.log (Real.exp 1 + T)) := by
  obtain ⟨halpha, hs, hC3, hC4, hmercer⟩ := hspec; have hκp := hk.pos_kappa
  have hCig := subdomainInfoGainConst_pos (N0 := N0) hs hC3 hC4 hκp.le hlam
  rcases eq_or_ne T 0 with rfl | hT
  · rw [maxInfoGain_zero, Nat.cast_zero, add_zero, Real.log_exp,
      Real.zero_rpow (one_div_ne_zero (by linarith)), mul_zero, zero_mul, zero_add, mul_one]
    exact hCig.le
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
  obtain ⟨x₀, hx₀⟩ := hA.nonempty
  refine csSup_le ⟨_, ⟨fun _ ↦ ⟨x₀, hx₀⟩, rfl⟩⟩ (Set.forall_mem_range.mpr fun xs ↦ ?_)
  obtain ⟨D_A, _, M_A, hmu, hphi⟩ := hmercer A rho hA; set L : ℝ := Real.log (Real.exp 1 + T)
  have hLg : 1 ≤ L := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hLg; have hrp : 0 < rho := hA.rho_pos
  set u : ℝ := ((T : ℝ) * rho ^ alpha / L) ^ (1 / s)
  have hup : 0 < u :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hTp (Real.rpow_pos_of_pos hrp alpha)) hLp) (1 / s)
  set D₁ : ℕ := Nat.ceil u; set D : ℕ := N0 + D₁
  have hDp : 0 < D := by have := Nat.ceil_pos.mpr hup; omega
  have huD : u ≤ (D : ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast Nat.le_add_left D₁ N0)
  set K := kernelGramMatrix (fun x y : A ↦ k x y) xs
  set Φ :=
    Matrix.of fun (p : Fin T) (r : Fin D) ↦ Real.sqrt (M_A.eigenval r.1) * M_A.eigenfun r.1 (xs p)
  set Kt := Matrix.of fun p q : Fin T ↦ ∑' r : ℕ,
    M_A.eigenval (r + D) * M_A.eigenfun (r + D) (xs p) * M_A.eigenfun (r + D) (xs q)
  have hKs : K = Φ * Φᵀ + Kt := by
    ext p q; have hh : (Φ * Φᵀ) p q = ∑ r ∈ Finset.range D,
        M_A.eigenval r * M_A.eigenfun r (xs p) * M_A.eigenfun r (xs q) := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [Φ, Matrix.of_apply, Matrix.transpose_apply]
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (M_A.eigenval_nonneg r.1)]; ring
    have hf := ((M_A.hasSum_kernel (xs p) (xs q)).summable).sum_add_tsum_nat_add D
    rw [(M_A.hasSum_kernel (xs p) (xs q)).tsum_eq] at hf; simpa [Kt, hh, K] using hf.symm
  have hKt_psd : Kt.PosSemidef := posSemidef_mercer_tail M_A xs D
  set Mt := (1 : Matrix (Fin T) (Fin T) ℝ) + lam⁻¹ • Kt
  have hMtp : Mt.PosDef := posDef_one_add_of_psd (hKt_psd.smul (inv_nonneg.mpr hlam.le))
  set Qm : Matrix (Fin D) (Fin D) ℝ := Φᵀ * Mt⁻¹ * Φ
  have hQp : Qm.PosSemidef := by simpa [Qm] using hMtp.inv.posSemidef.conjTranspose_mul_mul_same Φ
  set Bm := (1 : Matrix (Fin D) (Fin D) ℝ) + lam⁻¹ • Qm
  have hBp : Bm.PosDef := posDef_one_add_of_psd (hQp.smul (inv_nonneg.mpr hlam.le))
  have hds : ((1 : Matrix (Fin T) (Fin T) ℝ) + lam⁻¹ • K).det = Mt.det * Bm.det := by
    rw [show (1 : Matrix (Fin T) (Fin T) ℝ) + lam⁻¹ • K = Mt + (lam⁻¹ • Φ) * Φᵀ by
      rw [hKs, smul_add, ← add_assoc, add_right_comm, Matrix.smul_mul],
      Matrix.det_add_mul (lam⁻¹ • Φ) Φᵀ ((Matrix.isUnit_iff_isUnit_det _).mp hMtp.isUnit)]
    congr 2; simp [Bm, Qm, Matrix.mul_smul, Matrix.mul_assoc]
  set mainT : ℝ := L ^ ((s - 1) / s) * (T : ℝ) ^ (1 / s) * rho ^ (alpha / s)
  have huL : u * L = mainT := by
    have hrn := Real.rpow_nonneg hrp.le alpha; dsimp only [u, mainT]
    rw [Real.div_rpow (mul_nonneg hTp.le hrn) hLp.le (1 / s), Real.mul_rpow hTp.le hrn,
      ← Real.rpow_mul hrp.le, show alpha * (1 / s) = alpha / s by ring, div_eq_mul_inv,
      ← Real.rpow_neg hLp.le, show (T : ℝ) ^ (1 / s) * rho ^ (alpha / s) * L ^ (-(1 / s)) * L =
        (L ^ (-(1 / s)) * L ^ (1 : ℝ)) * (T : ℝ) ^ (1 / s) * rho ^ (alpha / s) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hLp]; congr 3
    field_simp [show s ≠ 0 by linarith]; ring
  have hTru : (T : ℝ) * rho ^ alpha * u ^ (1 - s) = mainT := by
    have hus : u ^ s = (T : ℝ) * rho ^ alpha / L := by dsimp only [u]; rw [← Real.rpow_mul
      (div_nonneg (mul_nonneg hTp.le (Real.rpow_nonneg hrp.le alpha)) hLp.le),
      one_div_mul_cancel (by linarith), Real.rpow_one]
    rw [(div_eq_iff hLp.ne').mp hus.symm, show u ^ s * L * u ^ (1 - s) = (u ^ s * u ^ (1 - s)) *
      L by ring, ← Real.rpow_add hup, show s + (1 - s) = 1 by ring, Real.rpow_one, huL]
  set c₁ := C3 * C4 ^ 2 / (lam * (s - 1)); set c₂ := Real.log (1 + κ / lam) + 1
  have hlogMt : Real.log Mt.det ≤ c₁ * mainT := by
    have hlt := Matrix.log_det_le_trace_sub_card hMtp
    rw [show Mt.trace - Fintype.card (Fin T) = lam⁻¹ * Kt.trace by
      simp [Mt, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]] at hlt
    have htr : Kt.trace ≤ (T : ℝ) * (C3 * rho ^ alpha * C4 ^ 2 * (u ^ (1 - s) / (s - 1))) :=
      (Finset.sum_le_sum fun p _ ↦ mer_tail_diag_le M_A hs hrp.le hC3.le hC4.le hDp huD hup
        (fun i hi ↦ hmu i (by omega)) (xs p) (fun i ↦ hphi i (xs p))).trans_eq (by simp)
    exact (hlt.trans (mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hlam.le))).trans_eq
      (by dsimp [c₁]; rw [← hTru]; field_simp [show s - 1 ≠ 0 by linarith, hlam.ne'])
  have hQtr : Qm.trace ≤ (T : ℝ) * κ := by
    have h1 : Qm.trace ≤ (Φᵀ * Φ).trace := Finset.sum_le_sum fun r _ ↦ by
      simpa [Qm, Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec] using
        dotProduct_one_add_inv_mulVec_le (hKt_psd.smul (inv_nonneg.mpr hlam.le)) (fun p ↦ Φ p r)
    have h3 : (Φ * Φᵀ).trace ≤ (T : ℝ) * κ :=
      (Finset.sum_le_sum (g := fun _ : Fin T ↦ κ) fun p _ ↦ by
        have hkp := congrArg (fun M ↦ M p p) hKs; simp only [Matrix.add_apply, K,
          kernelGramMatrix_apply] at hkp; dsimp only [Matrix.diag_apply]
        linarith [hKt_psd.diag_nonneg (i := p), hk.diag_le (xs p).1]).trans_eq (by simp)
    linarith [Matrix.trace_mul_comm Φᵀ Φ]
  have hkl0 : 0 ≤ Real.log (1 + κ / lam) :=
    Real.log_nonneg (by linarith [div_nonneg hκp.le hlam.le])
  have hlogB : Real.log Bm.det ≤ c₂ * (((N0 : ℝ) + 1) * L + mainT) := by
    have hl1 := log_one_add_inv_smul_det_le hQp hlam hDp (B := (T : ℝ) * κ)
      (hQtr.trans (le_mul_of_one_le_left (mul_nonneg hTp.le hκp.le) (by exact_mod_cast hDp)))
    have hltk : Real.log (1 + (T : ℝ) * κ / lam) ≤ c₂ * L := by
      have hll := Real.log_le_log (by positivity)
        (show 1 + (T : ℝ) * κ / lam ≤ (1 + κ / lam) * (Real.exp 1 + T) by
          linarith [Real.add_one_lt_exp one_ne_zero, mul_nonneg (div_nonneg hκp.le hlam.le)
            (Real.exp_pos 1).le, show (T : ℝ) * κ / lam = (κ / lam) * T by ring])
      rw [Real.log_mul (by positivity) (by positivity)] at hll
      have hlL := le_mul_of_one_le_right hkl0 hLg; dsimp only [c₂, L] at hlL ⊢; linarith
    have hDl : (D : ℝ) ≤ (N0 : ℝ) + 1 + u := by
      have : (D : ℝ) = (N0 : ℝ) + D₁ := by push_cast [D]; ring
      linarith [Nat.ceil_lt_add_one hup.le]
    exact (hl1.trans (mul_le_mul_of_nonneg_left hltk (Nat.cast_nonneg D))).trans
      ((mul_le_mul_of_nonneg_right hDl (mul_nonneg (by linarith : 0 ≤ c₂) hLp.le)).trans_eq
        (by rw [← huL]; ring))
  rw [sampleInfoGain_def, hds, Real.log_mul hMtp.det_pos.ne' hBp.det_pos.ne',
    subdomainInfoGainConst_def]
  have hs1 : 0 < s - 1 := by linarith
  have hrem : 0 ≤ c₁ * L + (N0 : ℝ) * c₂ * mainT := by dsimp [c₁, c₂]; positivity
  have hexp : (c₁ + ((N0 : ℝ) + 1) * c₂) * (mainT + L) -
      (c₁ * mainT + c₂ * (((N0 : ℝ) + 1) * L + mainT)) = c₁ * L + (N0 : ℝ) * c₂ * mainT := by ring
  dsimp only [c₁, c₂, L, mainT] at hlogMt hlogB hrem hexp ⊢; linarith
end SubdomainEigendecay
end Papers.arxiv_2605_05967
end
