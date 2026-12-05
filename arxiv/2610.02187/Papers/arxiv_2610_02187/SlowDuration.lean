module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.MinimumDuration
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.RecordMargin
public import Papers.arxiv_2610_02187.SlowAttainment
public import Papers.arxiv_2610_02187.SlowHoldGramian
public import Papers.arxiv_2610_02187.SlowObstruction
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Matrix.RealSpectralSplitting
import PaperLib.Optimization.Control.Controllability.Gramian
import Papers.arxiv_2610_02187.RecordDuality
import Papers.arxiv_2610_02187.SlowAttainmentEuler
import Papers.arxiv_2610_02187.SpectralFloor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Slow-Plant Data-Based Certificate Reconstruction and Duration Law

Data-only certificate reconstruction (`slowHoldDataCert`, `slowHoldDataCert_isCertificate`,
`slowHoldDataCert_succeeds_small`) and Theorem 4 (`theorem_duration`) from
Section 5 (`main.tex` line 54) and Appendix H (`\label{app:duration}`, `main.tex` lines 101–103) of
Peregudin and Dinh (`arXiv:2610.02187v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Data-Based Certificate Reconstruction -/

section DataReconstruction

private lemma l2OpNorm_submatrix_finSumFinEquiv_symm {r n m : ℕ}
    (M : Matrix (Fin r) (Fin n ⊕ Fin m) ℝ) :
    ‖M.submatrix id finSumFinEquiv.symm‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine l2OpNorm_le_of_mulVec (norm_nonneg M) fun x ↦ ?_
    let y : EuclideanSpace ℝ (Fin n ⊕ Fin m) := WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv)
    have hy : ‖y‖ = ‖x‖ := by
      have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact finSumFinEquiv.sum_comp fun k ↦ ‖x k‖ ^ 2
      nlinarith [norm_nonneg y, norm_nonneg x]
    have hmul : M.submatrix id finSumFinEquiv.symm *ᵥ x.ofLp = M *ᵥ y.ofLp := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, y]
      simpa using (finSumFinEquiv.sum_comp fun k ↦ M i (finSumFinEquiv.symm k) * x k).symm
    simpa only [hmul, hy] using M.l2_opNorm_mulVec y
  · refine l2OpNorm_le_of_mulVec (norm_nonneg _) fun x ↦ ?_
    let y : EuclideanSpace ℝ (Fin (n + m)) := WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv.symm)
    have hy : ‖y‖ = ‖x‖ := by
      have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact finSumFinEquiv.symm.sum_comp fun k ↦ ‖x k‖ ^ 2
      nlinarith [norm_nonneg y, norm_nonneg x]
    have hmul : M *ᵥ x.ofLp = M.submatrix id finSumFinEquiv.symm *ᵥ y.ofLp := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, y]
      rw [← finSumFinEquiv.symm.sum_comp]; simp
    simpa only [hmul, hy] using (M.submatrix id finSumFinEquiv.symm).l2_opNorm_mulVec y

/-- Data-only scaled hold regressor matrix `Z̃_N = [h_N X̃; holdInput m N]` with `h_N = 1 / N`. -/
def slowHoldDataReg {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin (m * N)) ℝ :=
  Matrix.fromRows (((1 : ℝ) / (N : ℝ)) • prevBlock xTilde) (holdInput m N)

lemma slowHoldDataReg_def {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    slowHoldDataReg xTilde =
      Matrix.fromRows (((1 : ℝ) / (N : ℝ)) • prevBlock xTilde) (holdInput m N) := by rfl

/-- Data-only least-squares continuous-time drift estimate `Ĝ` from `[(next - prev) Z̃_N†]`. -/
def slowHoldDataGhat {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((nextBlock xTilde - prevBlock xTilde) * (slowHoldDataReg xTilde).pinv).submatrix id Sum.inl

lemma slowHoldDataGhat_def {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    slowHoldDataGhat xTilde = ((nextBlock xTilde - prevBlock xTilde) *
      (slowHoldDataReg xTilde).pinv).submatrix id Sum.inl := by rfl

/-- Data-only least-squares input-matrix estimate `B̂` from `[(next - prev) Z̃_N†]`. -/
def slowHoldDataBhat {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  ((nextBlock xTilde - prevBlock xTilde) * (slowHoldDataReg xTilde).pinv).submatrix id Sum.inr

lemma slowHoldDataBhat_def {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    slowHoldDataBhat xTilde = ((nextBlock xTilde - prevBlock xTilde) *
      (slowHoldDataReg xTilde).pinv).submatrix id Sum.inr := by rfl

private lemma fromCols_slowHoldDataGhat_Bhat {n m N : ℕ}
    (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    Matrix.fromCols (slowHoldDataGhat xTilde) (slowHoldDataBhat xTilde) =
      (nextBlock xTilde - prevBlock xTilde) * (slowHoldDataReg xTilde).pinv := by
  ext i (j | j) <;> simp [slowHoldDataGhat_def, slowHoldDataBhat_def]

/-- Data-only parameter-ball radius `η_h = (δ_w + (2 + h_N ‖Ĝ‖) δ_v) / (s - h_N δ_v)`. -/
def slowHoldDataRadius {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ)
    (δw δv : ℝ) : ℝ :=
  let hN := (1 : ℝ) / (N : ℝ); let s := Matrix.leastSingularValue (slowHoldDataReg xTilde)
  (δw + (2 + hN * ‖slowHoldDataGhat xTilde‖) * δv) / (s - hN * δv)

lemma slowHoldDataRadius_def {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ)
    (δw δv : ℝ) : slowHoldDataRadius xTilde δw δv =
      (δw + (2 + ((1 : ℝ) / (N : ℝ)) * ‖slowHoldDataGhat xTilde‖) * δv) /
        (Matrix.leastSingularValue (slowHoldDataReg xTilde) - ((1 : ℝ) / (N : ℝ)) * δv) := by rfl

/-- Synthetic state block `X_a = [I 0]` for algebraic coefficient-ball certification. -/
def slowHoldDataXa (n m : ℕ) : Matrix (Fin n) (Fin (n + m)) ℝ :=
  (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ)
    (0 : Matrix (Fin n) (Fin m) ℝ)).submatrix id finSumFinEquiv.symm

lemma slowHoldDataXa_def (n m : ℕ) : slowHoldDataXa n m = (Matrix.fromCols
    (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ)).submatrix id
    finSumFinEquiv.symm := by rfl

/-- Synthetic input block `U_a = [0 I]` for algebraic coefficient-ball certification. -/
def slowHoldDataUa (n m : ℕ) : Matrix (Fin m) (Fin (n + m)) ℝ :=
  (Matrix.fromCols (0 : Matrix (Fin m) (Fin n) ℝ)
    (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix id finSumFinEquiv.symm

lemma slowHoldDataUa_def (n m : ℕ) : slowHoldDataUa n m = (Matrix.fromCols
    (0 : Matrix (Fin m) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix id
    finSumFinEquiv.symm := by rfl

/-- Synthetic successor block `Y_a = [I + h_N Ĝ, h_N B̂]` for algebraic certification. -/
def slowHoldDataYa {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    Matrix (Fin n) (Fin (n + m)) ℝ :=
  (Matrix.fromCols (1 + ((1 : ℝ) / (N : ℝ)) • slowHoldDataGhat xTilde)
    (((1 : ℝ) / (N : ℝ)) • slowHoldDataBhat xTilde)).submatrix id finSumFinEquiv.symm

lemma slowHoldDataYa_def {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    slowHoldDataYa xTilde = (Matrix.fromCols (1 + ((1 : ℝ) / (N : ℝ)) • slowHoldDataGhat xTilde)
      (((1 : ℝ) / (N : ℝ)) • slowHoldDataBhat xTilde)).submatrix id
      finSumFinEquiv.symm := by rfl

/-- Data-only slow-plant certificate constructor (`main.tex` line 102): takes only `xTilde` and
error bounds `(δ_w, δ_v)` (zero plant parameters), checks `0 ≤ δ_w`, `0 ≤ δ_v`, `h_N δ_v < s`,
and `h_N η_h < r_{\mathrm{rec}}(X_a, Y_a)`, returning `some (h_N • K_a,
  P_a)` from `lemma_margin`. -/
def slowHoldDataCert {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ)
    (δw δv : ℝ) : Option (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  let hN := (1 : ℝ) / (N : ℝ); let s := Matrix.leastSingularValue (slowHoldDataReg xTilde)
  let ηh := slowHoldDataRadius xTilde δw δv
  let Xa := slowHoldDataXa n m; let Ua := slowHoldDataUa n m; let Ya := slowHoldDataYa xTilde
  if 0 ≤ δw ∧ 0 ≤ δv ∧ hN * δv < s ∧ hN * ηh < recordMargin Xa Ya then
    let kp := exactRecordCertificate Xa Ya Ua (hN * ηh); some (hN • kp.1, kp.2)
  else none

lemma slowHoldDataCert_def {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) (δw δv : ℝ) :
    slowHoldDataCert xTilde δw δv =
      let hN := (1 : ℝ) / (N : ℝ); let s := Matrix.leastSingularValue (slowHoldDataReg xTilde)
      let ηh := slowHoldDataRadius xTilde δw δv
      let Xa := slowHoldDataXa n m; let Ua := slowHoldDataUa n m; let Ya := slowHoldDataYa xTilde
      if 0 ≤ δw ∧ 0 ≤ δv ∧ hN * δv < s ∧ hN * ηh < recordMargin Xa Ya then
        let kp := exactRecordCertificate Xa Ya Ua (hN * ηh); some (hN • kp.1, kp.2)
      else none := by rfl

private lemma slowHoldData_N_pos_of_lt {n m N : ℕ} [NeZero n]
    {xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ} {δv : ℝ}
    (hlt : ((1 : ℝ) / (N : ℝ)) * δv < Matrix.leastSingularValue (slowHoldDataReg xTilde)) :
    0 < N := by
  by_contra hN0; have hNeq : N = 0 := by omega
  subst hNeq
  have hZ0 : slowHoldDataReg xTilde * (slowHoldDataReg xTilde)ᵀ = 0 := by
    ext p q; simp [Matrix.mul_apply]
  have hs0 : Matrix.leastSingularValue (slowHoldDataReg xTilde) = 0 := by
    by_contra hs_ne
    have hs_pos : 0 < Matrix.leastSingularValue (slowHoldDataReg xTilde) :=
      lt_of_le_of_ne (Matrix.leastSingularValue_nonneg _) (Ne.symm hs_ne)
    have hpd := (Matrix.leastSingularValue_pos_iff_posDef_mul_transpose _).mp hs_pos
    rw [hZ0] at hpd
    have h0 := hpd.dotProduct_mulVec_pos (x := fun (_ : Fin n ⊕ Fin m) ↦ (1 : ℝ)) fun h ↦
      one_ne_zero (congrFun h (Sum.inl 0))
    simp at h0
  rw [hs0] at hlt; simp at hlt

private lemma slowHoldDataYa_sub_eq {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    slowHoldDataYa xTilde - A * slowHoldDataXa n m - B * slowHoldDataUa n m =
      (Matrix.fromCols (1 + ((1 : ℝ) / (N : ℝ)) • slowHoldDataGhat xTilde - A)
        (((1 : ℝ) / (N : ℝ)) • slowHoldDataBhat xTilde - B)).submatrix id
        finSumFinEquiv.symm := by
  ext i k
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [slowHoldDataYa_def, slowHoldDataXa_def, slowHoldDataUa_def, Matrix.mul_apply,
      Matrix.one_apply]

private lemma slowHoldDataYa_exactFit {n m N : ℕ} (xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ) :
    slowHoldDataYa xTilde =
      (1 + ((1 : ℝ) / (N : ℝ)) • slowHoldDataGhat xTilde) * slowHoldDataXa n m +
        (((1 : ℝ) / (N : ℝ)) • slowHoldDataBhat xTilde) * slowHoldDataUa n m := by
  have h := slowHoldDataYa_sub_eq xTilde
    (1 + ((1 : ℝ) / (N : ℝ)) • slowHoldDataGhat xTilde)
    (((1 : ℝ) / (N : ℝ)) • slowHoldDataBhat xTilde)
  rw [sub_self, sub_self] at h
  have h0 : slowHoldDataYa xTilde - (1 + ((1 : ℝ) / (N : ℝ)) • slowHoldDataGhat xTilde) *
      slowHoldDataXa n m - (((1 : ℝ) / (N : ℝ)) • slowHoldDataBhat xTilde) *
      slowHoldDataUa n m = 0 := h.trans (by ext i k; simp)
  rw [sub_eq_zero] at h0; rw [← h0]; abel

/-- Algebraic ball enclosure (`main.tex` line 102): whenever `0 ≤ δ_v` and `0 < s - h_N δ_v`, every
compatible pair `(A', B') ∈ Σ_{δ_w, δ_v}(x̃, holdInput m N)` satisfies
`‖fromCols (h_N⁻¹ • (A' - 1) - Ĝ) (B' - B̂)‖ ≤ η_h`, and hence
`(A', h_N • B') ∈ algCompatibilitySet (h_N * η_h) X_a Y_a U_a`. -/
theorem slow_hold_ball_enclosure {n m N : ℕ} [NeZero n]
    {xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ} {δw δv : ℝ} (hδv : 0 ≤ δv)
    (hden : 0 < Matrix.leastSingularValue (slowHoldDataReg xTilde) -
      ((1 : ℝ) / (N : ℝ)) * δv)
    {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    (hmem : (A', B') ∈ compatibilitySet δw δv xTilde (holdInput m N)) :
    let hN := (1 : ℝ) / (N : ℝ)
    let ηh := slowHoldDataRadius xTilde δw δv
    ‖Matrix.fromCols (hN⁻¹ • (A' - 1) - slowHoldDataGhat xTilde)
        (B' - slowHoldDataBhat xTilde)‖ ≤ ηh ∧
      (A', hN • B') ∈ algCompatibilitySet (hN * ηh)
        (slowHoldDataXa n m) (slowHoldDataYa xTilde) (slowHoldDataUa n m) := by
  intro hN ηh
  have hN_pos : 0 < N := slowHoldData_N_pos_of_lt (sub_pos.mp hden)
  have hhN_pos : 0 < hN := by dsimp [hN]; positivity
  set Z := slowHoldDataReg xTilde; set s := Matrix.leastSingularValue Z
  have hs_pos : 0 < s := by linarith [mul_nonneg hhN_pos.le hδv]
  have hZpinv : Z * Z.pinv = 1 := mul_pinv_eq_one_of_pos_sa hs_pos
  obtain ⟨x', W', V', _, hdyn', hxT', hW', hV'⟩ := mem_compatibilitySet_iff.mp hmem
  have hδw : 0 ≤ δw := (norm_nonneg W').trans hW'
  let Vm := prevBlock V'; let Vp := nextBlock V'
  have hVm : ‖Vm‖ ≤ δv := (l2OpNorm_prevBlock_le V').trans hV'
  have hVp : ‖Vp‖ ≤ δv := (l2OpNorm_nextBlock_le V').trans hV'
  have hprev_eq : prevBlock x' = prevBlock xTilde - Vm := by
    have h := congrArg prevBlock hxT'; rw [prevBlock_add] at h; exact eq_sub_of_add_eq h.symm
  have hnext_eq : nextBlock x' = nextBlock xTilde - Vp := by
    have h := congrArg nextBlock hxT'; rw [nextBlock_add] at h; exact eq_sub_of_add_eq h.symm
  let G' := hN⁻¹ • (A' - 1)
  let Δ := Matrix.fromCols (G' - slowHoldDataGhat xTilde) (B' - slowHoldDataBhat xTilde)
  have hA'_eq : hN • G' = A' - 1 := by
    dsimp [G']; rw [smul_smul, mul_inv_cancel₀ hhN_pos.ne', one_smul]
  have hΔ_eq : Δ = ((A' - 1) * Vm + Vm - Vp - W') * Z.pinv := by
    have hABhatZ : Matrix.fromCols (slowHoldDataGhat xTilde) (slowHoldDataBhat xTilde) * Z =
        (nextBlock xTilde - prevBlock xTilde) * (Z.pinv * Z) := by
      rw [fromCols_slowHoldDataGhat_Bhat, Matrix.mul_assoc]
    have hGBZ : Matrix.fromCols G' B' * Z =
        ((A' - 1) * prevBlock xTilde + B' * holdInput m N) * (Z.pinv * Z) := by
      calc Matrix.fromCols G' B' * Z
          = (Matrix.fromCols G' B' * Z * Z.pinv) * Z := by
            rw [Matrix.mul_assoc _ Z Z.pinv, hZpinv, Matrix.mul_one]
        _ = ((A' - 1) * prevBlock xTilde + B' * holdInput m N) * (Z.pinv * Z) := by
            rw [Matrix.mul_assoc (Matrix.fromCols G' B' * Z) Z.pinv Z,
              show Z = Matrix.fromRows (hN • prevBlock xTilde) (holdInput m N) from rfl,
              Matrix.fromCols_mul_fromRows, Matrix.mul_smul, ← Matrix.smul_mul, hA'_eq]
    have hres : ((A' - 1) * prevBlock xTilde + B' * holdInput m N) -
        (nextBlock xTilde - prevBlock xTilde) = (A' - 1) * Vm + Vm - Vp - W' := by
      have hdyn_sub : nextBlock xTilde - Vp =
          A' * (prevBlock xTilde - Vm) + B' * holdInput m N + W' := by rwa [← hnext_eq, ← hprev_eq]
      rw [Matrix.mul_sub] at hdyn_sub
      have hnext_eq2 : nextBlock xTilde =
          A' * prevBlock xTilde - A' * Vm + B' * holdInput m N + W' + Vp :=
        eq_add_of_sub_eq hdyn_sub
      simp only [hnext_eq2, Matrix.sub_mul, Matrix.one_mul]; abel
    have hΔZ : Δ * Z = ((A' - 1) * Vm + Vm - Vp - W') * (Z.pinv * Z) := by
      have hΔ_diff : Δ = Matrix.fromCols G' B' -
          Matrix.fromCols (slowHoldDataGhat xTilde) (slowHoldDataBhat xTilde) := by
        ext i (j | j) <;> simp [Δ]
      rw [hΔ_diff, Matrix.sub_mul, hGBZ, hABhatZ, ← Matrix.sub_mul, hres]
    calc Δ = (Δ * Z) * Z.pinv := by rw [Matrix.mul_assoc, hZpinv, Matrix.mul_one]
      _ = ((A' - 1) * Vm + Vm - Vp - W') * (Z.pinv * Z * Z.pinv) := by rw [hΔZ, Matrix.mul_assoc]
      _ = ((A' - 1) * Vm + Vm - Vp - W') * Z.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hG'_norm : ‖G'‖ ≤ ‖slowHoldDataGhat xTilde‖ + ‖Δ‖ := by
    have h1 := (l2OpNorm_fromCols_bounds_sa (G' - slowHoldDataGhat xTilde)
      (B' - slowHoldDataBhat xTilde)).1
    have htri := norm_add_le (slowHoldDataGhat xTilde) (G' - slowHoldDataGhat xTilde)
    rw [add_sub_cancel] at htri; exact htri.trans (add_le_add le_rfl h1)
  have hres_le : ‖(A' - 1) * Vm + Vm - Vp - W'‖ ≤
      δw + (2 + hN * ‖slowHoldDataGhat xTilde‖) * δv + hN * δv * ‖Δ‖ := by
    have hA1 : ‖A' - 1‖ ≤ hN * ‖slowHoldDataGhat xTilde‖ + hN * ‖Δ‖ := by
      rw [← hA'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hhN_pos]
      exact (mul_le_mul_of_nonneg_left hG'_norm hhN_pos.le).trans_eq (by ring)
    have htri := (norm_sub_le _ W').trans (add_le_add
      ((norm_sub_le _ Vp).trans (add_le_add
        ((norm_add_le _ Vm).trans (add_le_add
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA1 hVm (norm_nonneg _)
            (by positivity))) hVm)) hVp)) hW')
    linarith
  have hΔ_le_div : ‖Δ‖ ≤ (δw + (2 + hN * ‖slowHoldDataGhat xTilde‖) * δv + hN * δv * ‖Δ‖) / s := by
    rw [div_eq_mul_inv]
    calc ‖Δ‖ = ‖((A' - 1) * Vm + Vm - Vp - W') * Z.pinv‖ := by rw [hΔ_eq]
      _ ≤ ‖(A' - 1) * Vm + Vm - Vp - W'‖ * ‖Z.pinv‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := mul_le_mul hres_le (Matrix.l2OpNorm_pinv_le_inv_leastSingularValue hs_pos)
            (norm_nonneg _) (by positivity)
  have hΔ_bd : ‖Δ‖ ≤ ηh := by
    dsimp [ηh]; rw [slowHoldDataRadius_def, le_div_iff₀ hden]
    have hs_mul := (le_div_iff₀ hs_pos).mp hΔ_le_div; nlinarith
  refine ⟨hΔ_bd, ?_⟩; rw [mem_algCompatibilitySet_iff]
  have hYa_res : slowHoldDataYa xTilde - A' * slowHoldDataXa n m - (hN • B') * slowHoldDataUa n m =
      ((-hN) • Δ).submatrix id finSumFinEquiv.symm := by
    rw [slowHoldDataYa_sub_eq]; ext i k; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Δ]
      have hA_entry := congrFun (congrFun hA'_eq i) j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hA_entry
      have hadd1 : (1 + ((1 : ℝ) / (N : ℝ)) • slowHoldDataGhat xTilde) i j =
          (1 : Matrix (Fin n) (Fin n) ℝ) i j + hN * slowHoldDataGhat xTilde i j := rfl
      rw [hadd1]; linarith
    · simp [Δ, hN, sub_eq_add_neg, mul_comm, mul_add]
  rw [hYa_res, l2OpNorm_submatrix_finSumFinEquiv_symm, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos hhN_pos]
  exact mul_le_mul_of_nonneg_left hΔ_bd hhN_pos.le

/-- Soundness of `slowHoldDataCert`: whenever `slowHoldDataCert xTilde δ_w δ_v = some (K, P)`,
`(K, P)` certifies `compatibilitySet δ_w δ_v xTilde (holdInput m N)`. -/
theorem slowHoldDataCert_isCertificate {n m N : ℕ} [NeZero n]
    {xTilde : Matrix (Fin n) (Fin (m * N + 1)) ℝ} {δw δv : ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcert : slowHoldDataCert xTilde δw δv = some (K, P)) :
    IsCertificate (compatibilitySet δw δv xTilde (holdInput m N)) K P := by
  rw [slowHoldDataCert_def] at hcert; dsimp only at hcert
  split_ifs at hcert with hcond
  cases hcert; obtain ⟨hδw, hδv, hlt_s, hη_lt⟩ := hcond
  let hN := (1 : ℝ) / (N : ℝ); let ηh := slowHoldDataRadius xTilde δw δv
  let Xa := slowHoldDataXa n m; let Ua := slowHoldDataUa n m; let Ya := slowHoldDataYa xTilde
  have hden : 0 < Matrix.leastSingularValue (slowHoldDataReg xTilde) - hN * δv := sub_pos.mpr hlt_s
  have hη_nn : 0 ≤ ηh := div_nonneg (by positivity) hden.le
  have hhN_nn : 0 ≤ hN := by dsimp [hN]; positivity
  have hne : (algCompatibilitySet (hN * ηh) Xa Ya Ua).Nonempty := by
    refine ⟨(1 + hN • slowHoldDataGhat xTilde, hN • slowHoldDataBhat xTilde), ?_⟩
    rw [mem_algCompatibilitySet_iff]; dsimp only [hN, Xa, Ua, Ya]
    rw [slowHoldDataYa_exactFit xTilde, add_sub_cancel_left, sub_self, norm_zero]
    exact mul_nonneg hhN_nn hη_nn
  have hKP_alg := ((lemma_margin Xa Ya Ua).1 hne (mul_nonneg hhN_nn hη_nn) hη_lt).1
  rw [isCertificate_iff] at hKP_alg ⊢
  refine ⟨hKP_alg.1, fun ⟨A', B'⟩ hmem ↦ ?_⟩
  have hlyap := hKP_alg.2 (A', hN • B') (slow_hold_ball_enclosure hδv hden hmem).2
  have hcl : A' + B' * (hN • (exactRecordCertificate Xa Ya Ua (hN * ηh)).1) =
      A' + (hN • B') * (exactRecordCertificate Xa Ya Ua (hN * ηh)).1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rwa [hcl]

private lemma slowHoldDataReg_smin_ge {n m : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {α₁ h₁ : ℝ} (hα₁ : 0 < α₁)
    (hlow : ∀ h : ℝ, 0 < h → h ≤ h₁ →
      α₁ / Real.sqrt h ≤ Matrix.leastSingularValue (slowHoldData G B h))
    {h : ℝ} (hh0 : 0 < h) (hh_h1 : h ≤ h₁) (hh1 : h ≤ 1) :
    let β₀ := 2 * (m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖) + 1
    let C_x0 := Real.sqrt (2 * (m : ℝ)) * (2 * (m : ℝ) * ‖B‖ * Real.exp (2 * (m : ℝ) * ‖G‖))
    let C_Z := (β₀ + 1) * Real.sqrt (2 * (m : ℝ)) + C_x0 + 1
    ∀ {εw εv : ℝ}, 0 ≤ εw → 0 ≤ εv → εw + εv + h ≤ α₁ / (2 * C_Z) →
      let N := Nat.ceil (1 / h); let T := m * N
      ∀ {W : Matrix (Fin n) (Fin T) ℝ} {V x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ},
        (∀ i : Fin n, x i 0 = 0) →
        nextBlock x = slowStateMatrix G h * prevBlock x + B * holdInput m N + W →
        xTilde = x + V → ‖W‖ ≤ εw * Real.sqrt T → ‖V‖ ≤ εv * Real.sqrt T →
        α₁ / (2 * Real.sqrt h) ≤ Matrix.leastSingularValue (slowHoldDataReg xTilde) := by
  intro β₀ C_x0 C_Z εw εv hεw hεv hsum N T W V x xTilde hx0 hdyn hxT hW hV
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h1_le_hN : 1 ≤ h * (N : ℝ) :=
    (mul_one_div_cancel hh0.ne').symm ▸ mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / h)) hh0.le
  have hhN_lt : h * (N : ℝ) < 1 + h :=
    (mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity)) hh0).trans_eq
      (by rw [mul_add, mul_one_div_cancel hh0.ne', mul_one])
  have hhN_sub : |h * (N : ℝ) - 1| ≤ h := by rw [abs_of_nonneg (by linarith)]; linarith
  let hN := (1 : ℝ) / (N : ℝ); have hhN_pos : 0 < hN := by dsimp [hN]; positivity
  have hhN_le_h : hN ≤ h := (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith [h1_le_hN])
  have hTh := hold_T_mul_h_le (m := m) hh0 hh1; have hsqrtT := sqrt_hold_T_le (m := m) hh0 hh1
  let X0 := prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0)
  have hX0_bd := l2OpNorm_h_smul_prevBlock_hold_le G B hh0 hh1; dsimp only at hX0_bd
  have htraj := (slow_hold_traj_perturb_le G B hh0 hTh hx0 hdyn).1
  let Z0 := slowHoldData G B h; let Z := slowHoldDataReg xTilde
  have hZ0_eq : Z0 = Matrix.fromRows (h • X0) (holdInput m N) := by
    simp [Z0, slowHoldData_def, X0, N]
  have hsub : Z - Z0 = Matrix.fromRows
      (hN • (prevBlock x - X0) + hN • prevBlock V + (hN - h) • X0)
      (0 : Matrix (Fin m) (Fin T) ℝ) := by
    rw [hZ0_eq]; ext (i | i) t
    · simp only [Z, slowHoldDataReg_def, hxT, prevBlock_add, Matrix.sub_apply,
        Matrix.fromRows_apply_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp [Z, slowHoldDataReg_def]
  have h1 : ‖hN • (prevBlock x - X0)‖ ≤ β₀ * εw * Real.sqrt T := by
    rw [show hN = (hN / h) * h by field_simp [hh0.ne'], ← smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hhN_pos.le hh0.le)]
    calc (hN / h) * ‖h • (prevBlock x - X0)‖ ≤ 1 * (β₀ * ‖W‖) :=
          mul_le_mul ((div_le_one hh0).mpr hhN_le_h) htraj (norm_nonneg _) zero_le_one
      _ ≤ β₀ * (εw * Real.sqrt T) := by rw [one_mul]; gcongr
      _ = β₀ * εw * Real.sqrt T := by ring
  have h2 : ‖hN • prevBlock V‖ ≤ εv * Real.sqrt T := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhN_pos]
    exact (mul_le_mul (hhN_le_h.trans hh1) ((l2OpNorm_prevBlock_le V).trans hV)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h3 : ‖(hN - h) • X0‖ ≤ C_x0 * h / Real.sqrt h := by
    have hratio : |(hN - h) / h| ≤ h := by
      have heq : (hN - h) / h = (1 - h * (N : ℝ)) / (h * (N : ℝ)) := by
        dsimp [hN]; field_simp [hh0.ne', (Nat.cast_pos.mpr hN_pos).ne']
      rw [heq, abs_div, abs_of_pos (show 0 < h * (N : ℝ) by linarith)]
      exact div_le_of_le_mul₀ (by linarith) (by positivity) (by
        rw [abs_sub_comm]; calc |h * (N : ℝ) - 1| ≤ h := hhN_sub
          _ ≤ h * (h * (N : ℝ)) := le_mul_of_one_le_right hh0.le h1_le_hN)
    rw [show hN - h = (hN - h) / h * h by field_simp [hh0.ne'], ← smul_smul, norm_smul,
      Real.norm_eq_abs]
    calc |(hN - h) / h| * ‖h • X0‖ ≤ h * (C_x0 / Real.sqrt h) :=
          mul_le_mul hratio (by simpa only [X0, N] using hX0_bd) (norm_nonneg _) hh0.le
      _ = C_x0 * h / Real.sqrt h := by ring
  have htri : ‖Z - Z0‖ ≤ ‖hN • (prevBlock x - X0)‖ + ‖hN • prevBlock V‖ + ‖(hN - h) • X0‖ :=
    hsub ▸ (l2OpNorm_fromRows_zero_left _).trans
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  have h4 : (β₀ * εw + εv) * Real.sqrt T ≤
      (β₀ + 1) * Real.sqrt (2 * (m : ℝ)) * (εw + εv) / Real.sqrt h :=
    (mul_le_mul (show β₀ * εw + εv ≤ (β₀ + 1) * (εw + εv) by
        nlinarith [show (0 : ℝ) ≤ β₀ by positivity])
      hsqrtT (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hZ_diff : ‖Z - Z0‖ ≤ (α₁ / 2) / Real.sqrt h := by
    have hCZ : 0 < C_Z := by positivity
    have h5 : (β₀ + 1) * Real.sqrt (2 * (m : ℝ)) * (εw + εv) + C_x0 * h ≤
        C_Z * (εw + εv + h) := by
      dsimp [C_Z]; nlinarith [show (0 : ℝ) ≤ (β₀ + 1) * Real.sqrt (2 * (m : ℝ)) by positivity,
        show (0 : ℝ) ≤ C_x0 by positivity, hεw, hεv, hh0.le]
    have h6 : ‖Z - Z0‖ ≤ C_Z * (εw + εv + h) / Real.sqrt h := by
      calc ‖Z - Z0‖ ≤ ‖hN • (prevBlock x - X0)‖ + ‖hN • prevBlock V‖ + ‖(hN - h) • X0‖ := htri
        _ ≤ ((β₀ + 1) * Real.sqrt (2 * (m : ℝ)) * (εw + εv) + C_x0 * h) / Real.sqrt h := by
            rw [add_div]; linarith
        _ ≤ C_Z * (εw + εv + h) / Real.sqrt h := div_le_div_of_nonneg_right h5 (Real.sqrt_nonneg h)
    refine h6.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg h))
    exact (mul_le_mul_of_nonneg_left hsum hCZ.le).trans_eq (by field_simp [hCZ.ne'])
  have habs := Matrix.abs_leastSingularValue_sub_le_l2OpNorm Z0 (Z - Z0)
  rw [add_sub_cancel] at habs
  have hZ0 := hlow h hh0 hh_h1
  change |Matrix.leastSingularValue Z - Matrix.leastSingularValue Z0| ≤ ‖Z - Z0‖ at habs
  linarith [(abs_le.mp habs).1,
    show α₁ / (2 * Real.sqrt h) = α₁ / Real.sqrt h - (α₁ / 2) / Real.sqrt h by ring]

private lemma slowHoldDataGhat_norm_le {n m : ℕ} [NeZero m]
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {α₁ h : ℝ} (hα₁ : 0 < α₁) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {εw εv : ℝ} (hεw : 0 ≤ εw) (hεv : 0 ≤ εv) (hsum_1 : εw + εv ≤ 1)
    {W : Matrix (Fin n) (Fin (m * Nat.ceil (1 / h))) ℝ}
    {V x xTilde : Matrix (Fin n) (Fin (m * Nat.ceil (1 / h) + 1)) ℝ}
    (hdyn : nextBlock x =
      slowStateMatrix G h * prevBlock x + B * holdInput m (Nat.ceil (1 / h)) + W)
    (hxT : xTilde = x + V)
    (hW : ‖W‖ ≤ εw * Real.sqrt (m * Nat.ceil (1 / h) : ℕ))
    (hV : ‖V‖ ≤ εv * Real.sqrt (m * Nat.ceil (1 / h) : ℕ))
    (hs_ge : α₁ / (2 * Real.sqrt h) ≤ Matrix.leastSingularValue (slowHoldDataReg xTilde)) :
    ‖slowHoldDataGhat xTilde‖ ≤
      2 * ‖G‖ + ‖B‖ + (3 + ‖G‖) * Real.sqrt (2 * (m : ℝ)) * (2 / α₁) + 1 := by
  let N := Nat.ceil (1 / h); let sq2m := Real.sqrt (2 * (m : ℝ))
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hhN_le2 : h * (N : ℝ) ≤ 2 := by
    have hlt : (N : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhN_lt : h * (N : ℝ) < 1 + h := (mul_lt_mul_of_pos_left hlt hh0).trans_eq
      (by rw [mul_add, mul_one_div_cancel hh0.ne', mul_one])
    linarith
  let hN := (1 : ℝ) / (N : ℝ); have hhN_pos : 0 < hN := by dsimp [hN]; positivity
  have hh_div_hN : h / hN = h * (N : ℝ) := by dsimp [hN]; rw [div_div_eq_mul_div, div_one]
  have hsqrtT := sqrt_hold_T_le (m := m) hh0 hh1
  let Z := slowHoldDataReg xTilde
  have hs_pos : 0 < Matrix.leastSingularValue Z := lt_of_lt_of_le (by positivity) hs_ge
  have hpinv_Z : Z * Z.pinv = 1 := mul_pinv_eq_one_of_pos_sa hs_pos
  have hpinv_le : ‖Z.pinv‖ ≤ 2 * Real.sqrt h / α₁ :=
    (Matrix.l2OpNorm_pinv_le_inv_leastSingularValue hs_pos).trans
      ((inv_anti₀ (by positivity) hs_ge).trans_eq (inv_div _ _))
  have hres_id : nextBlock xTilde - prevBlock xTilde =
      Matrix.fromCols ((h / hN) • G) B * Z +
        (nextBlock V - prevBlock V - h • (G * prevBlock V) + W) := by
    have h1 : Matrix.fromCols ((h / hN) • G) B * Z =
        h • (G * prevBlock xTilde) + B * holdInput m N := by
      rw [show Z = Matrix.fromRows (hN • prevBlock xTilde) (holdInput m N) from rfl,
        Matrix.fromCols_mul_fromRows, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        mul_div_cancel₀ _ hhN_pos.ne']
    have h2 : nextBlock x - prevBlock x = h • (G * prevBlock x) + B * holdInput m N + W := by
      rw [hdyn, slowStateMatrix_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]; abel
    have h3 : nextBlock xTilde - prevBlock xTilde =
        nextBlock x - prevBlock x + (nextBlock V - prevBlock V) := by
      rw [hxT, nextBlock_add, prevBlock_add]; abel
    have h4 : h • (G * prevBlock x) = h • (G * prevBlock xTilde) - h • (G * prevBlock V) := by
      rw [hxT, prevBlock_add, Matrix.mul_add, smul_add]; abel
    rw [h1, h3, h2, h4]; abel
  have hABhat : Matrix.fromCols (slowHoldDataGhat xTilde) (slowHoldDataBhat xTilde) =
      Matrix.fromCols ((h / hN) • G) B +
        (nextBlock V - prevBlock V - h • (G * prevBlock V) + W) * Z.pinv := by
    rw [fromCols_slowHoldDataGhat_Bhat, hres_id, Matrix.add_mul, Matrix.mul_assoc, hpinv_Z,
      Matrix.mul_one]
  have hterm1 : ‖Matrix.fromCols ((h / hN) • G) B‖ ≤ 2 * ‖G‖ + ‖B‖ := by
    refine (l2OpNorm_fromCols_le_add _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hh0.le hhN_pos.le), hh_div_hN]
    exact mul_le_mul_of_nonneg_right hhN_le2 (norm_nonneg G)
  have hV_norm : ‖V‖ ≤ sq2m / Real.sqrt h :=
    hV.trans ((mul_le_mul (by linarith) hsqrtT (Real.sqrt_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hW_norm : ‖W‖ ≤ sq2m / Real.sqrt h :=
    hW.trans ((mul_le_mul (by linarith) hsqrtT (Real.sqrt_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hGV : ‖h • (G * prevBlock V)‖ ≤ ‖G‖ * (sq2m / Real.sqrt h) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    exact (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) hh0.le).trans
      ((mul_le_mul hh1 (mul_le_mul_of_nonneg_left ((l2OpNorm_prevBlock_le V).trans hV_norm)
        (norm_nonneg G)) (by positivity) zero_le_one).trans_eq (one_mul _))
  have hterm2 : ‖nextBlock V - prevBlock V - h • (G * prevBlock V) + W‖ ≤
      (3 + ‖G‖) * sq2m / Real.sqrt h :=
    ((norm_add_le _ W).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((l2OpNorm_nextBlock_le V).trans hV_norm)
        ((l2OpNorm_prevBlock_le V).trans hV_norm))) hGV)) hW_norm)).trans_eq (by ring)
  have hprod : ‖(nextBlock V - prevBlock V - h • (G * prevBlock V) + W) * Z.pinv‖ ≤
      (3 + ‖G‖) * sq2m * (2 / α₁) :=
    ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hterm2 hpinv_le (norm_nonneg _) (by positivity))).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr hh0).ne'])
  have hAB_bd : ‖Matrix.fromCols (slowHoldDataGhat xTilde) (slowHoldDataBhat xTilde)‖ ≤
      2 * ‖G‖ + ‖B‖ + (3 + ‖G‖) * sq2m * (2 / α₁) + 1 := by
    rw [hABhat]; exact (norm_add_le _ _).trans (by linarith)
  exact (l2OpNorm_fromCols_bounds_sa (slowHoldDataGhat xTilde) (slowHoldDataBhat xTilde)).1.trans
    hAB_bd

/-- Uniform small-noise certification by `slowHoldDataCert`: for controllable `(G, B)` with
`n ≥ 1`, sufficiently small `h > 0`, and sufficiently small `ε_w + ε_v`, `slowHoldDataCert`
succeeds on every admissible physical record `(xTilde, δ_w, δ_v)` and returns a valid certificate
without using any plant parameters. -/
theorem slowHoldDataCert_succeeds_small {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ (h₀ ε₀ : ℝ), 0 < h₀ ∧ 0 < ε₀ ∧
      ∀ (h : ℝ), 0 < h → h ≤ h₀ →
        let N := Nat.ceil (1 / h)
        let T := m * N
        ∀ (εw εv : ℝ), 0 ≤ εw → 0 ≤ εv → εw + εv ≤ ε₀ →
          ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
            (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ),
            IsPhysicalRun (predeterminedPolicy (holdInput m N)) (slowStateMatrix G h) B
              W V x xTilde U →
            ‖W‖ ≤ εw * Real.sqrt T → ‖V‖ ≤ εv * Real.sqrt T →
            ∃ K P, slowHoldDataCert xTilde (εw * Real.sqrt T) (εv * Real.sqrt T) = some (K, P) ∧
              IsCertificate
                (compatibilitySet (εw * Real.sqrt T) (εv * Real.sqrt T) xTilde (holdInput m N))
                K P := by
  have : NeZero m := neZero_m_of_isControllable hctrl
  obtain ⟨Kct, P, hP, hQ⟩ := exists_continuous_stabilizing_certificate hctrl
  obtain ⟨r_ct, h_ct, hr_ct, hh_ct, hball⟩ := discrete_lyapunov_from_ct_ball hP hQ
  obtain ⟨α₁, h₁, hα₁, hh₁, hlow⟩ := leastSingularValue_fromRows_hold_lower hctrl
  let sq2m := Real.sqrt (2 * (m : ℝ))
  let C_x0 := sq2m * (2 * (m : ℝ) * ‖B‖ * Real.exp (2 * (m : ℝ) * ‖G‖))
  let β₀ := 2 * (m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖) + 1
  let C_Z := (β₀ + 1) * sq2m + C_x0 + 1
  let M_G := 2 * ‖G‖ + ‖B‖ + (3 + ‖G‖) * sq2m * (2 / α₁) + 1
  let C_η := 4 * sq2m * (2 + M_G) / α₁ + 1
  have hCZ : 0 < C_Z := by positivity
  have hMG : 0 < M_G := by positivity
  have hCη : 0 < C_η := by positivity
  let h₀ := min (min h₁ 1) (min h_ct (min (α₁ / (4 * C_Z)) (r_ct / (2 * (‖G‖ + 1)))))
  let ε₀ := min (min (α₁ / (4 * C_Z)) (α₁ / (4 * sq2m + 1))) (min 1 (r_ct / (8 * C_η)))
  refine ⟨h₀, ε₀, by positivity, by positivity, ?_⟩
  intro h hh0 hh_le N T εw εv hεw hεv hsum W V x xTilde U hrun hW hV
  obtain ⟨⟨hh_h1, hh1⟩, hh_hct, hh_Z, hh_G⟩ := by simpa only [h₀, le_min_iff] using hh_le
  obtain ⟨⟨hsum_Z, hsum_s⟩, hsum_1, hsum_η⟩ := by simpa only [ε₀, le_min_iff] using hsum
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  let hN := (1 : ℝ) / (N : ℝ); have hhN_pos : 0 < hN := by dsimp [hN]; positivity
  have h1_le_hN : 1 ≤ h * (N : ℝ) :=
    (mul_one_div_cancel hh0.ne').symm ▸ mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / h)) hh0.le
  have hhN_lt : h * (N : ℝ) < 1 + h :=
    (mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity)) hh0).trans_eq
      (by rw [mul_add, mul_one_div_cancel hh0.ne', mul_one])
  have hhN_sub : |h * (N : ℝ) - 1| ≤ h := by rw [abs_of_nonneg (by linarith)]; linarith
  have hhN_le_h : hN ≤ h := (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith [h1_le_hN])
  have hsqrtT := sqrt_hold_T_le (m := m) hh0 hh1
  have hrun' := isPhysicalRun_iff.mp hrun
  have hU : U = holdInput m N := hrun'.2.2.1.trans (predeterminedPolicy_apply _ _)
  have hdyn : nextBlock x = slowStateMatrix G h * prevBlock x + B * holdInput m N + W :=
    hU ▸ hrun'.2.2.2
  have hs_ge : α₁ / (2 * Real.sqrt h) ≤ Matrix.leastSingularValue (slowHoldDataReg xTilde) :=
    slowHoldDataReg_smin_ge hα₁ hlow hh0 hh_h1 hh1 hεw hεv (by
      change εw + εv + h ≤ α₁ / (2 * C_Z)
      calc εw + εv + h ≤ α₁ / (4 * C_Z) + α₁ / (4 * C_Z) := add_le_add hsum_Z hh_Z
        _ = α₁ / (2 * C_Z) := by ring) hrun'.1 hdyn hrun'.2.1 hW hV
  have hGhat_bd : ‖slowHoldDataGhat xTilde‖ ≤ M_G :=
    slowHoldDataGhat_norm_le G B hα₁ hh0 hh1 hεw hεv hsum_1 hdyn hrun'.2.1 hW hV hs_ge
  let s := Matrix.leastSingularValue (slowHoldDataReg xTilde)
  let δw := εw * Real.sqrt T; let δv := εv * Real.sqrt T
  have hδv : 0 ≤ δv := mul_nonneg hεv (Real.sqrt_nonneg _)
  have hhN_δv : hN * δv ≤ α₁ / (4 * Real.sqrt h) := by
    calc hN * (εv * Real.sqrt T) ≤ 1 * ((εw + εv) * (sq2m / Real.sqrt h)) :=
          mul_le_mul (hhN_le_h.trans hh1) (mul_le_mul (by linarith) hsqrtT (Real.sqrt_nonneg _)
            (add_nonneg hεw hεv)) (by positivity) zero_le_one
      _ = ((εw + εv) * sq2m) / Real.sqrt h := by ring
      _ ≤ (α₁ / 4) / Real.sqrt h := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg h)
          calc (εw + εv) * sq2m ≤ (α₁ / (4 * sq2m + 1)) * sq2m :=
                mul_le_mul_of_nonneg_right hsum_s (Real.sqrt_nonneg _)
            _ ≤ α₁ / 4 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith [hα₁, Real.sqrt_nonneg (2 * (m : ℝ))]
      _ = α₁ / (4 * Real.sqrt h) := by ring
  have hden_ge : α₁ / (4 * Real.sqrt h) ≤ s - hN * δv := by
    linarith [show α₁ / (2 * Real.sqrt h) - α₁ / (4 * Real.sqrt h) = α₁ / (4 * Real.sqrt h) by
      ring]
  have hden_pos : 0 < s - hN * δv := lt_of_lt_of_le (by positivity) hden_ge
  let ηh := slowHoldDataRadius xTilde δw δv
  have hηh_le : ηh ≤ C_η * (εw + εv) := by
    dsimp [ηh]; rw [slowHoldDataRadius_def]
    have hnum_le : δw + (2 + hN * ‖slowHoldDataGhat xTilde‖) * δv ≤
        sq2m * (2 + M_G) * (εw + εv) / Real.sqrt h := by
      have hεwT : 0 ≤ εw * Real.sqrt T := mul_nonneg hεw (Real.sqrt_nonneg _)
      have hεvT : 0 ≤ εv * Real.sqrt T := mul_nonneg hεv (Real.sqrt_nonneg _)
      calc εw * Real.sqrt T + (2 + hN * ‖slowHoldDataGhat xTilde‖) * (εv * Real.sqrt T)
          ≤ εw * Real.sqrt T + (2 + 1 * M_G) * (εv * Real.sqrt T) := by
            gcongr; exact hhN_le_h.trans hh1
        _ ≤ (2 + M_G) * ((εw + εv) * Real.sqrt T) := by nlinarith [hMG]
        _ ≤ (2 + M_G) * ((εw + εv) * (sq2m / Real.sqrt h)) := by gcongr
        _ = sq2m * (2 + M_G) * (εw + εv) / Real.sqrt h := by ring
    have hdiv_le := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hsimp : (sq2m * (2 + M_G) * (εw + εv) / Real.sqrt h) / (α₁ / (4 * Real.sqrt h)) =
        (4 * sq2m * (2 + M_G) / α₁) * (εw + εv) := by
      field_simp [(Real.sqrt_pos.mpr hh0).ne', hα₁.ne']
    exact hdiv_le.trans (hsimp.symm ▸ mul_le_mul_of_nonneg_right
      (by dsimp [C_η]; linarith) (add_nonneg hεw hεv))
  have hmem_true : (slowStateMatrix G h, B) ∈ compatibilitySet δw δv xTilde (holdInput m N) := by
    rw [← hU]; exact hrun.mem_compatibilitySet hW hV
  have henc_true := (slow_hold_ball_enclosure hδv hden_pos hmem_true).1
  have htrue_diff : ‖Matrix.fromCols (slowHoldDataGhat xTilde - G)
      (slowHoldDataBhat xTilde - B)‖ ≤ ηh + h * ‖G‖ := by
    have heq : Matrix.fromCols (slowHoldDataGhat xTilde - G) (slowHoldDataBhat xTilde - B) =
        -Matrix.fromCols (hN⁻¹ • (slowStateMatrix G h - 1) - slowHoldDataGhat xTilde)
          (B - slowHoldDataBhat xTilde) +
        Matrix.fromCols ((h * (N : ℝ) - 1) • G) (0 : Matrix (Fin n) (Fin m) ℝ) := by
      ext i (j | j)
      · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.fromCols_apply_inl,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, slowStateMatrix_apply]
        have hhN_inv : hN⁻¹ = (N : ℝ) := by dsimp [hN]; simp
        rw [hhN_inv]; ring
      · simp [sub_eq_add_neg]
    rw [heq]; refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact henc_true) ?_)
    refine (l2OpNorm_fromCols_le_add _ _).trans ?_
    rw [norm_zero, add_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hhN_sub (norm_nonneg G)
  let Xa := slowHoldDataXa n m; let Ua := slowHoldDataUa n m; let Ya := slowHoldDataYa xTilde
  have hηh_nn : 0 ≤ ηh := by
    dsimp [ηh]; rw [slowHoldDataRadius_def]; exact div_nonneg (by positivity) hden_pos.le
  have hcert_alg : IsCertifiable (algCompatibilitySet (hN * ηh) Xa Ya Ua) := by
    refine isCertifiable_iff.mpr ⟨⟨(1 + hN • slowHoldDataGhat xTilde, hN • slowHoldDataBhat xTilde),
      by rw [mem_algCompatibilitySet_iff]; dsimp only [hN, Xa, Ua, Ya]
         rw [slowHoldDataYa_exactFit xTilde, add_sub_cancel_left, sub_self, norm_zero]
         exact mul_nonneg hhN_pos.le hηh_nn⟩,
      Kct, P, isCertificate_iff.mpr ⟨hP, fun ⟨Aa, Ba⟩ hmem_a ↦ ?_⟩⟩
    rw [mem_algCompatibilitySet_iff] at hmem_a
    let Ga := hN⁻¹ • (Aa - 1); let Ba' := hN⁻¹ • Ba
    have hAa_eq : Aa = 1 + hN • Ga := by
      dsimp [Ga]; rw [smul_smul, mul_inv_cancel₀ hhN_pos.ne', one_smul]; abel
    have hBa_eq : Ba = hN • Ba' := by
      dsimp [Ba']; rw [smul_smul, mul_inv_cancel₀ hhN_pos.ne', one_smul]
    have hdiff_a : ‖Matrix.fromCols (Ga - slowHoldDataGhat xTilde)
        (Ba' - slowHoldDataBhat xTilde)‖ ≤ ηh := by
      have hres : Ya - Aa * Xa - Ba * Ua =
          ((-hN) • Matrix.fromCols (Ga - slowHoldDataGhat xTilde)
            (Ba' - slowHoldDataBhat xTilde)).submatrix id finSumFinEquiv.symm := by
        dsimp [Ya, Xa, Ua]; rw [slowHoldDataYa_sub_eq]
        ext i k; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
        · simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
            Matrix.fromCols_apply_inl, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, hAa_eq, hN]; ring
        · simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
            Matrix.fromCols_apply_inr, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hBa_eq, hN]
          ring
      rw [hres, l2OpNorm_submatrix_finSumFinEquiv_symm, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_pos hhN_pos] at hmem_a
      exact le_of_mul_le_mul_left hmem_a hhN_pos
    have hball_bd : ‖Matrix.fromCols (Ga - G) (Ba' - B)‖ ≤ r_ct := by
      have hsplit : Matrix.fromCols (Ga - G) (Ba' - B) =
          Matrix.fromCols (Ga - slowHoldDataGhat xTilde) (Ba' - slowHoldDataBhat xTilde) +
          Matrix.fromCols (slowHoldDataGhat xTilde - G) (slowHoldDataBhat xTilde - B) := by
        ext i (j | j) <;> simp
      have h1 := (hsplit ▸ norm_add_le _ _).trans (add_le_add hdiff_a htrue_diff)
      have hCη_bd : C_η * (εw + εv) ≤ r_ct / 8 :=
        (mul_le_mul_of_nonneg_left hsum_η hCη.le).trans_eq (by field_simp [hCη.ne'])
      have hh_r : h * ‖G‖ ≤ r_ct / 2 := by
        calc h * ‖G‖ ≤ (r_ct / (2 * (‖G‖ + 1))) * (‖G‖ + 1) :=
              mul_le_mul hh_G (by linarith) (norm_nonneg G) (by positivity)
          _ = r_ct / 2 := by field_simp [(by positivity : 0 < ‖G‖ + 1).ne']
      linarith
    have hlyap := hball hhN_pos (hhN_le_h.trans hh_hct) hball_bd
    have hcl_eq : Aa + Ba * Kct = (1 + hN • Ga) + hN • Ba' * Kct := by
      rw [hAa_eq, hBa_eq, Matrix.smul_mul]
    rwa [hcl_eq]
  have hmargin_lt : hN * ηh < recordMargin Xa Ya :=
    (isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit
      (mul_nonneg hhN_pos.le hηh_nn) (slowHoldDataYa_exactFit xTilde)).mp hcert_alg
  have hcond : 0 ≤ δw ∧ 0 ≤ δv ∧ hN * δv < s ∧ hN * ηh < recordMargin Xa Ya :=
    ⟨mul_nonneg hεw (Real.sqrt_nonneg _), hδv, lt_of_lt_of_le (by linarith) (le_refl _), hmargin_lt⟩
  let kp := exactRecordCertificate Xa Ya Ua (hN * ηh)
  have hsome : slowHoldDataCert xTilde δw δv = some (hN • kp.1, kp.2) := by
    rw [slowHoldDataCert_def]; dsimp only; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot
  exact ⟨hN • kp.1, kp.2, hsome, slowHoldDataCert_isCertificate hsome⟩

end DataReconstruction

/-! ### 2. Main Theorem: Necessary and Sufficient Duration Order -/

section MainDurationTheorem

private lemma realSpectralRadius_le_l2OpNorm_sa {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.realSpectralRadius ≤ ‖A‖ := by
  by_cases h0 : A.realSpectralRadius ≤ 0
  · exact h0.trans (norm_nonneg A)
  · push Not at h0
    obtain ⟨μ, hμ_spec, hμ_norm⟩ := Matrix.exists_mem_spectrum_norm_eq_realSpectralRadius h0
    have hev : (A.map Complex.ofRealHom).charpoly.eval μ = 0 :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ_spec
    rw [Matrix.eval_charpoly] at hev
    have hneg : Matrix.scalar (Fin n) μ - A.map Complex.ofRealHom =
        -(A.map Complex.ofRealHom - μ • 1) := by ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hneg, Matrix.det_neg, mul_eq_zero] at hev
    have hdet : (A.map Complex.ofRealHom - μ • 1).det = 0 :=
      hev.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_eig : (A.map Complex.ofRealHom) *ᵥ v = μ • v :=
      sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] using hv_ker)
    have hnorm : l2VecNormC ((A.map (algebraMap ℝ ℂ)) *ᵥ v) = ‖μ‖ * l2VecNormC v := by
      rw [show A.map (algebraMap ℝ ℂ) = A.map Complex.ofRealHom from rfl, hv_eig,
        l2VecNormC_def, l2VecNormC_def]
      change ‖μ • WithLp.toLp 2 v‖ = _; rw [norm_smul]
    rw [← hμ_norm]
    exact le_of_mul_le_mul_right (hnorm ▸ l2VecNormC_map_ofReal_mulVec_le A v)
      (l2VecNormC_pos_of_ne_zero hv_ne)

/-- Theorem 4 (`\label{thm:duration}`, `main.tex` line 54): for any controllable pair `(G, B)` with
`n, m ≥ 1`, controllability depth `\nu ≥ 2`, and error ratio `\kappa ≥ 0`, as `h \downarrow 0`
for `A_h = I + h G`:
1. `\sigma_{\min}(\mathcal{C}(A_h, B)) \asymp h^{\nu - 1}`,
2. `E_{\mathrm{exact}}(A_h, B) \asymp h^{\nu - 1}` and `E_{\mathrm{meas}}^\kappa(A_h, B) \asymp
   h^{\nu - 1}`,
3. `\Gamma(A_h, B) \asymp 1`,
4. Causal obstruction `\eqref{eq:slow-causal}`: `\varepsilon_T^\kappa(\pi; A_h, B) \le
   \beta \min\{1, (h T)^{\nu - 1}\}` for all `T \ge 1` and all causal policies `\pi`,
5. Attaining hold sequence of duration `m \lceil 1 / h \rceil`: its tolerance is bounded below by
   a positive constant `c_{\mathrm{att}} > 0` uniformly for `h \in (0, h_0]`, and every admissible
   physical record at level `\varepsilon < c_{\mathrm{att}}` is certified by the data-only
   procedure `slowHoldDataCert`. -/
theorem theorem_duration {n m : ℕ} [NeZero n] [NeZero m]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) (hν : 2 ≤ controllabilityDepth G B)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (c₁ C₁ c₂ C₂ c₃ C₃ c_att C_Γ β h₀ : ℝ),
      0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < c₃ ∧ 0 < C₃ ∧
      0 < c_att ∧ 0 < C_Γ ∧ 0 < β ∧ 0 < h₀ ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        let A_h := slowStateMatrix G h
        let ν := controllabilityDepth G B
        let N := Nat.ceil (1 / h)
        let T_hold := m * N
        (c₁ * h ^ (ν - 1) ≤ Matrix.leastSingularValue (Matrix.controllabilityMatrix A_h B) ∧
          Matrix.leastSingularValue (Matrix.controllabilityMatrix A_h B) ≤ C₁ * h ^ (ν - 1)) ∧
        (c₂ * h ^ (ν - 1) ≤ exactPulseTolerance A_h B ∧
          exactPulseTolerance A_h B ≤ C₂ * h ^ (ν - 1)) ∧
        (c₃ * h ^ (ν - 1) ≤ measPulseTolerance κ A_h B ∧
          measPulseTolerance κ A_h B ≤ C₃ * h ^ (ν - 1)) ∧
        (c_att ≤ oracleTolerance A_h B ∧ oracleTolerance A_h B ≤ C_Γ) ∧
        (∀ (T : ℕ) (_hT : 1 ≤ T)
            (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ),
            IsCausalPolicy π → tolerance κ T π A_h B ≤ β * min 1 ((h * T) ^ (ν - 1))) ∧
        c_att ≤ tolerance κ T_hold (predeterminedPolicy (holdInput m N)) A_h B ∧
        (∀ (eps : ℝ), 0 ≤ eps → eps < c_att →
          ∀ (W : Matrix (Fin n) (Fin T_hold) ℝ) (V : Matrix (Fin n) (Fin (T_hold + 1)) ℝ)
            (x xTilde : Matrix (Fin n) (Fin (T_hold + 1)) ℝ) (U : Matrix (Fin m) (Fin T_hold) ℝ),
            IsPhysicalRun (predeterminedPolicy (holdInput m N)) A_h B W V x xTilde U →
            ‖W‖ ≤ eps * Real.sqrt T_hold → ‖V‖ ≤ κ * eps * Real.sqrt T_hold →
            ∃ K P, slowHoldDataCert xTilde (eps * Real.sqrt T_hold)
                (κ * eps * Real.sqrt T_hold) = some (K, P) ∧
              IsCertificate
                (compatibilitySet (eps * Real.sqrt T_hold) (κ * eps * Real.sqrt T_hold)
                  xTilde (holdInput m N)) K P) := by
  obtain ⟨c₁, hc₁, h₁, hh₁, hsmin_low⟩ := leastSingularValue_controllabilityMatrix_slow_lower hctrl
  obtain ⟨C₁, hC₁, h₁', hh₁', hsmin_up⟩ := leastSingularValue_controllabilityMatrix_slow_upper hctrl
  obtain ⟨α, hα, hfloor⟩ := short_experiment_floor n m (M := 1 + ‖G‖) (by positivity)
  obtain ⟨C₂, hC₂, hex_up⟩ := exactPulseTolerance_slow_le hctrl hν
  obtain ⟨C₃, hC₃, hm_up⟩ := measPulseTolerance_slow_le hctrl hν
  obtain ⟨β, hβ, hobs⟩ := slow_causal_obstruction hctrl hν
  obtain ⟨c_att₁, h_att, hc_att₁, hh_att, hatt⟩ := slow_hold_attainment hctrl hκ
  obtain ⟨h_dc, ε_dc, hh_dc, hε_dc, hdc⟩ := slowHoldDataCert_succeeds_small hctrl
  let c_att := min c_att₁ (ε_dc / (1 + κ))
  let h₀ := min (min h₁ h₁') (min 1 (min h_att h_dc))
  let C_Γ := Real.sqrt m * ‖B‖ + 1
  refine ⟨c₁, C₁, α * c₁, C₂, α * c₁ / max 1 κ, C₃, c_att, C_Γ, β, h₀,
    hc₁, hC₁, by positivity, hC₂, by positivity, hC₃, by positivity, by positivity, hβ,
    by positivity, ?_⟩
  intro h ⟨hh0, hh_le⟩ A_h ν N T_hold
  obtain ⟨⟨hh_h1, hh_h1'⟩, hh_1, hh_hatt, hh_hdc⟩ := by simpa only [h₀, le_min_iff] using hh_le
  have hs_low := hsmin_low h ⟨hh0, hh_h1⟩; have hs_up := hsmin_up h ⟨hh0, hh_h1'⟩
  have hAh_ctrl : A_h.IsControllable B := by
    rw [Matrix.isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin,
      ← controllabilityMatrix_mul_transpose]
    exact (Matrix.leastSingularValue_pos_iff_posDef_mul_transpose _).mp
      (lt_of_lt_of_le (mul_pos hc₁ (pow_pos hh0 _)) hs_low)
  have hAh_rho : A_h.realSpectralRadius ≤ 1 + ‖G‖ := by
    refine (realSpectralRadius_le_l2OpNorm_sa A_h).trans ?_
    rw [show A_h = 1 + h • G from slowStateMatrix_def G h]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    exact add_le_add Matrix.l2_opNorm_one_le (mul_le_of_le_one_left (norm_nonneg G) hh_1)
  have hfl := hfloor hκ A_h B hAh_ctrl hAh_rho
  have hex_low : α * c₁ * h ^ (ν - 1) ≤ exactPulseTolerance A_h B := by
    calc α * c₁ * h ^ (ν - 1) = α * (c₁ * h ^ (ν - 1)) := by ring
      _ ≤ α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A_h B) :=
          mul_le_mul_of_nonneg_left hs_low hα.le
      _ ≤ exactPulseTolerance A_h B := hfl.1
  have hm_low : α * c₁ / max 1 κ * h ^ (ν - 1) ≤ measPulseTolerance κ A_h B := by
    calc α * c₁ / max 1 κ * h ^ (ν - 1) = α * (c₁ * h ^ (ν - 1)) / max 1 κ := by ring
      _ ≤ α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A_h B) / max 1 κ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_low hα.le) (by positivity)
      _ ≤ measPulseTolerance κ A_h B := hfl.2.1
  obtain ⟨htol_att, hΓ_att⟩ := hatt h ⟨hh0, hh_hatt⟩
  refine ⟨⟨hs_low, hs_up⟩, ⟨hex_low, hex_up h hh0⟩, ⟨hm_low, hm_up κ hκ h hh0⟩,
    ⟨(min_le_left _ _).trans hΓ_att, (oracleTolerance_slow_le_const G B h).trans (by
      dsimp [C_Γ]; linarith)⟩,
    fun T hT π hπ ↦ hobs κ hκ h hh0 T hT π hπ, (min_le_left _ _).trans htol_att, ?_⟩
  intro eps heps0 heps W V x xTilde U hrun hW hV
  have hsum : eps + κ * eps ≤ ε_dc := by
    calc eps + κ * eps = (1 + κ) * eps := by ring
      _ ≤ (1 + κ) * c_att := mul_le_mul_of_nonneg_left heps.le (by linarith)
      _ ≤ (1 + κ) * (ε_dc / (1 + κ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ε_dc := mul_div_cancel₀ ε_dc (by linarith)
  have hW' : ‖W‖ ≤ eps * Real.sqrt T_hold := hW
  have hV' : ‖V‖ ≤ (κ * eps) * Real.sqrt T_hold := by simpa only [mul_assoc] using hV
  have hres := hdc h hh0 hh_hdc eps (κ * eps) heps0 (mul_nonneg hκ heps0) hsum W V x xTilde U
    hrun hW' hV'
  simpa only [mul_assoc] using hres

end MainDurationTheorem

end Papers.arxiv_2610_02187
