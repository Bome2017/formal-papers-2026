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
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.SlowHoldGramian
public import Papers.arxiv_2610_02187.SlowObstruction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Slow-Plant Hold Trajectory Euler Convergence and Gramian Lower Bound

Uniform `O(h)` Euler convergence of `h • x_t^0` to `ctHoldTraj G B (j + h * k)`, convergence
`h • (Z_h^0 * (Z_h^0)ᵀ) → ctHoldGramian G B` as `h ↓ 0`, and the least singular value lower
bound `α₁ / √h ≤ σ_min(Z_h^0)` (`main.tex`, Appendix H, "Attainment", line 100).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix Filter Topology MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Matrix Exponential Local Taylor Bound and Discrete Propagator Estimates -/

section PropagatorAndEuler

private lemma l2OpNorm_pow_le_euler {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero => simpa using (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

private lemma l2VecNorm_add_le {k : Type*} [Fintype k] (u v : k → ℝ) :
    l2VecNorm (u + v) ≤ l2VecNorm u + l2VecNorm v := by
  simp only [l2VecNorm_def]
  exact (show WithLp.toLp 2 (u + v) = WithLp.toLp 2 u + WithLp.toLp 2 v by ext i; simp) ▸
    norm_add_le _ _

private lemma l2VecNorm_sum_le {k ι : Type*} [Fintype k] (s : Finset ι) (f : ι → k → ℝ) :
    l2VecNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2VecNorm (f i) := by
  simp only [l2VecNorm_def]
  exact (show WithLp.toLp 2 (∑ i ∈ s, f i) = ∑ i ∈ s, WithLp.toLp 2 (f i) by ext j; simp) ▸
    norm_sum_le s _

private lemma l2VecNorm_integral_le_of_le {n : ℕ} {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → Fin n → ℝ} (hf : IntervalIntegrable f volume a b)
    (hbd : ∀ r ∈ Set.Ioc a b, l2VecNorm (f r) ≤ C) :
    l2VecNorm (∫ r in a..b, f r) ≤ C * (b - a) := by
  rw [l2VecNorm_def]
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have he : ∀ v : Fin n → ℝ, e v = WithLp.toLp 2 v := fun _ ↦ rfl
  rw [← he, ← e.intervalIntegral_comp_comm hf]
  have hnorm : ‖∫ r in a..b, e (f r)‖ ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
      rw [Set.uIoc_of_le hab] at hr; simpa only [he, l2VecNorm_def] using hbd r hr
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm

private lemma l2VecNorm_pi_single_one {m : ℕ} (j : Fin m) :
    l2VecNorm (Pi.single j (1 : ℝ)) = 1 := by
  have hsq : l2VecNorm (Pi.single j (1 : ℝ)) ^ 2 = 1 := by rw [l2VecNorm_sq]; simp [Pi.single_apply]
  nlinarith [l2VecNorm_nonneg (Pi.single j (1 : ℝ))]

private lemma l2VecNorm_colVec_holdInput_eq_one {m N : ℕ} (t : Fin (m * N)) :
    l2VecNorm (colVec (holdInput m N) t) = 1 := by
  have hN : 0 < N := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)
  let j : Fin m := ⟨t.1 / N, Nat.div_lt_of_lt_mul (mul_comm m N ▸ t.isLt)⟩
  have hdiv : j.1 * N + t.1 % N = t.1 := by rw [mul_comm]; exact Nat.div_add_mod t.1 N
  rw [show t = ⟨j.1 * N + t.1 % N, by rw [hdiv]; exact t.isLt⟩ from Fin.ext hdiv.symm,
    colVec_holdInput_eq_single hN j (t.1 % N) (Nat.mod_lt t.1 hN)]
  exact l2VecNorm_pi_single_one j

private lemma continuous_exp_smul_mulVec_euler {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : Continuous fun s : ℝ ↦ NormedSpace.exp (s • G) *ᵥ v := by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mulVec
    continuous_const

private lemma l2OpNorm_exp_smul_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    ‖NormedSpace.exp (s • G)‖ ≤ Real.exp (|s| * ‖G‖) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  simpa only [Real.norm_eq_abs, mul_comm ‖G‖ |s|] using
    TauCeti.norm_exp_smul_le (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)) G s

private lemma l2OpNorm_exp_sub_partialSum_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : ℕ) :
    ‖NormedSpace.exp (s • G) - ∑ k ∈ Finset.range p, (k.factorial⁻¹ : ℝ) • (s • G) ^ k‖ ≤
      s ^ p * ‖G‖ ^ p * Real.exp ‖G‖ := by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • G)
  have hsplit := hsum.summable.sum_add_tsum_nat_add p; rw [hsum.tsum_eq] at hsplit
  rw [show NormedSpace.exp (s • G) - ∑ k ∈ Finset.range p, (k.factorial⁻¹ : ℝ) • (s • G) ^ k =
      ∑' k : ℕ, ((k + p).factorial⁻¹ : ℝ) • (s • G) ^ (k + p) by rw [← hsplit, add_sub_cancel_left]]
  refine tsum_of_norm_bounded (by rw [Real.exp_eq_exp_ℝ]; exact
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖G‖).mul_left (s ^ p * ‖G‖ ^ p)) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_pow, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 _), smul_eq_mul]
  have hspow : s ^ (k + p) ≤ s ^ p :=
    (pow_add s k p).symm ▸ mul_le_of_le_one_left (pow_nonneg hs0 p) (pow_le_one₀ hs0 hs1)
  have hfac : ((k + p).factorial⁻¹ : ℝ) ≤ (k.factorial⁻¹ : ℝ) := inv_anti₀
    (Nat.cast_pos.mpr (Nat.factorial_pos k)) (by exact_mod_cast Nat.factorial_le (by omega))
  exact (mul_le_mul hfac (mul_le_mul hspow (l2OpNorm_pow_le_euler G (k + p))
    (norm_nonneg _) (pow_nonneg hs0 p)) (by positivity) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

/-- Uniform exponential bound on powers of `slowStateMatrix G h = 1 + h • G`. -/
theorem l2OpNorm_pow_slowStateMatrix_le_exp {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    ‖slowStateMatrix G h ^ k‖ ≤ Real.exp ((k : ℝ) * h * ‖G‖) := by
  have hstep : ‖slowStateMatrix G h‖ ≤ Real.exp (h * ‖G‖) := by
    rw [slowStateMatrix_def]
    have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ) + h • G‖ ≤ 1 + h * ‖G‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add Matrix.l2_opNorm_one_le le_rfl)
    linarith [Real.add_one_le_exp (h * ‖G‖)]
  exact (l2OpNorm_pow_le_euler _ k).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hstep k).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf))

private lemma colVec_stateTrajMat_zero_sum_euler {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (k : ℕ) (hk : k < T + 1) :
    colVec (stateTrajMat A B U 0) ⟨k, hk⟩ =
      ∑ s ∈ Finset.range k,
        (A ^ (k - 1 - s) * B) *ᵥ (if hs : s < T then colVec U ⟨s, hs⟩ else 0) := by
  induction k with
  | zero => ext i; simp [colVec_apply, stateTrajMat_zero]
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_lt_succ hk; let t : Fin T := ⟨k, hk_lt⟩
    have hsucc := stateTrajMat_col_succ A B U 0 t
    rw [show colVec (0 : Matrix (Fin n) (Fin T) ℝ) t = 0 by ext; simp [colVec_apply],
      add_zero] at hsucc
    have hprev := ih (Nat.lt_trans hk_lt (Nat.lt_succ_self T))
    change colVec (stateTrajMat A B U 0) t.succ = ∑ s ∈ Finset.range (k + 1),
      (A ^ (k + 1 - 1 - s) * B) *ᵥ (if hs : s < T then colVec U ⟨s, hs⟩ else 0)
    rw [hsucc, show t.castSucc = ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self T)⟩ from rfl,
      hprev, Matrix.mulVec_sum, Finset.sum_range_succ
      (fun s ↦ (A ^ (k + 1 - 1 - s) * B) *ᵥ (if hs : s < T then colVec U ⟨s, hs⟩ else 0)) k]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, hk_lt, ↓reduceDIte]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s < k := Finset.mem_range.mp hs
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show k - 1 - s + 1 = k - s by omega]

/-- Uniform operator-norm bound `‖h • prevBlock (stateTrajMat (1 + h • G) B (holdInput m N) 0)‖ ≤
C / √h` for `h ∈ (0, 1]` and `N = ⌈1 / h⌉`. -/
theorem l2OpNorm_h_smul_prevBlock_hold_le {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    let N := Nat.ceil (1 / h)
    let X0 := prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0)
    ‖h • X0‖ ≤ (Real.sqrt (2 * m : ℝ) * (2 * m * ‖B‖ * Real.exp (2 * m * ‖G‖))) / Real.sqrt h := by
  intro N X0
  have hN_le : (N : ℝ) ≤ 2 / h := by
    have hlt : (N : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1h : 1 ≤ 1 / h := (one_le_div hh0).mpr hh1
    linarith [show 1 / h + 1 / h = 2 / h by ring]
  have hhN : h * (N : ℝ) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hN_le hh0.le).trans_eq (mul_div_cancel₀ 2 hh0.ne')
  set C : ℝ := 2 * (m : ℝ) * ‖B‖ * Real.exp (2 * (m : ℝ) * ‖G‖)
  have hcol_bd : ∀ t : Fin (m * N), l2VecNorm (colVec X0 t) ≤ C / h := fun t ↦ by
    have hX0_col : colVec X0 t = colVec (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0)
        t.castSucc := by ext i; simp [X0, colVec_apply, prevBlock_apply]
    have hsum := hX0_col ▸ colVec_stateTrajMat_zero_sum_euler
      (slowStateMatrix G h) B (holdInput m N) t.1 (Nat.lt_trans t.isLt (Nat.lt_succ_self (m * N)))
    refine (hsum ▸ l2VecNorm_sum_le (Finset.range t.1) _).trans ?_
    have hterm : ∀ s ∈ Finset.range t.1, l2VecNorm ((slowStateMatrix G h ^ (t.1 - 1 - s) * B) *ᵥ
        (if hs : s < m * N then colVec (holdInput m N) ⟨s, hs⟩ else 0)) ≤
        ‖B‖ * Real.exp (2 * m * ‖G‖) := fun s hs ↦ by
      have hsT : s < m * N := Nat.lt_trans (Finset.mem_range.mp hs) t.isLt
      simp only [hsT, ↓reduceDIte]
      have hpow : ‖slowStateMatrix G h ^ (t.1 - 1 - s)‖ ≤ Real.exp (2 * m * ‖G‖) := by
        have hk_le : ((t.1 - 1 - s : ℕ) : ℝ) ≤ (m : ℝ) * (N : ℝ) :=
          by exact_mod_cast (by omega : t.1 - 1 - s ≤ m * N)
        have h1 : ((t.1 - 1 - s : ℕ) : ℝ) * h ≤ (m : ℝ) * 2 := by nlinarith
        exact (l2OpNorm_pow_slowStateMatrix_le_exp G hh0.le _).trans (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right h1 (norm_nonneg G)).trans_eq (by ring)))
      exact ((l2VecNorm_mulVec_le _ _).trans (mul_le_mul
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg B)))
        (l2VecNorm_colVec_holdInput_eq_one _).le (l2VecNorm_nonneg _) (by positivity))).trans_eq
        (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have ht_le : (t.1 : ℝ) ≤ (m : ℝ) * (2 / h) := (by exact_mod_cast Nat.le_of_lt t.isLt :
      (t.1 : ℝ) ≤ (m : ℝ) * (N : ℝ)).trans (mul_le_mul_of_nonneg_left hN_le (Nat.cast_nonneg m))
    exact (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans_eq (by dsimp only [C]; ring)
  have hsmul_col : ∀ t : Fin (m * N), l2VecNorm (colVec (h • X0) t) ≤ C := fun t ↦ by
    have hcol : colVec (h • X0) t = h • colVec X0 t := by ext i; simp [colVec_apply]
    rw [hcol, l2VecNorm_smul, abs_of_pos hh0]
    exact (mul_le_mul_of_nonneg_left (hcol_bd t) hh0.le).trans_eq (mul_div_cancel₀ C hh0.ne')
  refine (l2OpNorm_le_frobeniusNorm (h • X0)).trans
    (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
  rw [frobeniusNorm_sq, Finset.sum_comm, show (∑ t : Fin (m * N), ∑ i : Fin n, (h • X0) i t ^ 2) =
    ∑ t : Fin (m * N), l2VecNorm (colVec (h • X0) t) ^ 2 from
    Finset.sum_congr rfl fun t _ ↦ by simp only [l2VecNorm_sq, colVec_apply]]
  refine (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (l2VecNorm_nonneg _)
    (hsmul_col t) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le (Nat.cast_nonneg m))
    (sq_nonneg C)).trans_eq (by
      rw [div_pow, mul_pow (Real.sqrt (2 * (m : ℝ))) C, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hh0.le]; ring)

end PropagatorAndEuler

/-! ### 2. Uniform `O(h)` Euler Convergence on Hold Blocks -/

section EulerConvergence

private def ySeg {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (τ : ℝ) : Fin n → ℝ :=
  NormedSpace.exp (τ • G) *ᵥ ctHoldStep G B j.1 +
    ∫ r in (0 : ℝ)..τ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)

private lemma ctHoldTraj_add_eq_ySeg {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ctHoldTraj G B ((j : ℝ) + τ) = ySeg G B j τ := by
  have hj : ctHoldTraj G B (j : ℝ) = ctHoldStep G B j.1 := by
    rw [ctHoldTraj_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.cast_nonneg j.1) h)]
    simp [Nat.floor_natCast]
  rcases eq_or_lt_of_le hτ1 with rfl | hlt
  · rw [ctHoldTraj_add_one_nat_cast, hj]; rfl
  · rw [ctHoldTraj_add_nat_cast G B j hτ0 hlt, hj]; rfl

private lemma exp_smul_mulVec_integral {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (c a b : ℝ) {f : ℝ → Fin n → ℝ} (hf : IntervalIntegrable f volume a b) :
    NormedSpace.exp (c • G) *ᵥ (∫ r in a..b, f r) =
      ∫ r in a..b, NormedSpace.exp (c • G) *ᵥ f r := let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toLinearMap := Matrix.mulVecLin (NormedSpace.exp (c • G))
      cont := continuous_const.matrix_mulVec continuous_id }
  (L.intervalIntegral_comp_comm hf).symm

private lemma ySeg_add {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (τ δ : ℝ) :
    ySeg G B j (τ + δ) = NormedSpace.exp (δ • G) *ᵥ ySeg G B j τ +
      ∫ r in (0 : ℝ)..δ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1) := by
  let f : ℝ → Fin n → ℝ := fun r ↦ NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)
  have hf_int : ∀ x y : ℝ, IntervalIntegrable f volume x y :=
    fun x y ↦ (continuous_exp_smul_mulVec_euler G _).intervalIntegrable x y
  have hexp : NormedSpace.exp ((τ + δ) • G) *ᵥ ctHoldStep G B j.1 =
      NormedSpace.exp (δ • G) *ᵥ (NormedSpace.exp (τ • G) *ᵥ ctHoldStep G B j.1) := by
    rw [add_comm τ δ, add_smul, Matrix.exp_add_of_commute (δ • G) (τ • G)
      (((Commute.refl G).smul_left δ).smul_right τ), ← Matrix.mulVec_mulVec]
  have hint_shift : (∫ r in δ..(τ + δ), f r) =
      NormedSpace.exp (δ • G) *ᵥ ∫ r in (0 : ℝ)..τ, f r := by
    have hcomp := intervalIntegral.integral_comp_add_left f δ (a := (0 : ℝ)) (b := τ)
    rw [add_zero, add_comm δ τ] at hcomp
    rw [← hcomp, exp_smul_mulVec_integral G δ 0 τ (hf_int 0 τ)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_; dsimp only [f]
    rw [add_smul, Matrix.exp_add_of_commute (δ • G) (r • G)
      (((Commute.refl G).smul_left δ).smul_right r), ← Matrix.mulVec_mulVec]
  dsimp only [ySeg]
  rw [hexp, ← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 δ) (hf_int δ (τ + δ)),
    hint_shift, Matrix.mulVec_add]; abel

private lemma l2VecNorm_integral_exp_mulVec_single_le {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m)
    {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδM : δ ≤ M) :
    l2VecNorm (∫ r in (0 : ℝ)..δ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)) ≤
      Real.exp (M * ‖G‖) * ‖B‖ * δ := by
  have hint := (continuous_exp_smul_mulVec_euler G
    (B *ᵥ Pi.single j 1)).intervalIntegrable (μ := volume) 0 δ
  refine (l2VecNorm_integral_le_of_le (C := Real.exp (M * ‖G‖) * ‖B‖) hδ0 hint fun r hr ↦ ?_
    ).trans_eq (by ring)
  have hexp : ‖NormedSpace.exp (r • G)‖ ≤ Real.exp (M * ‖G‖) := by
    refine (l2OpNorm_exp_smul_le G r).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hr.1.le]; exact mul_le_mul_of_nonneg_right (hr.2.trans hδM) (norm_nonneg G)
  exact ((l2VecNorm_mulVec_le _ _).trans (mul_le_mul hexp (l2VecNorm_mulVec_le B _)
    (l2VecNorm_nonneg _) (by positivity))).trans_eq (by rw [l2VecNorm_pi_single_one, mul_one])

private lemma l2VecNorm_ctHoldStep_le {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {j : ℕ} (hj : j ≤ m) :
    l2VecNorm (ctHoldStep G B j) ≤ (m : ℝ) * ‖B‖ * Real.exp ((m + 1 : ℕ) * ‖G‖) := by
  have hind : ∀ k : ℕ, k ≤ m →
      l2VecNorm (ctHoldStep G B k) ≤ (k : ℝ) * ‖B‖ * Real.exp ((k + 1 : ℕ) * ‖G‖) := by
    intro k; induction k with
    | zero => intro _; simp [ctHoldStep_zero]
    | succ k ih =>
      intro hk; have hlt : k < m := Nat.lt_of_succ_le hk; let jFin : Fin m := ⟨k, hlt⟩
      have hsucc : ctHoldStep G B (k + 1) = NormedSpace.exp ((1 : ℝ) • G) *ᵥ ctHoldStep G B k +
          ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • G) *ᵥ (B *ᵥ Pi.single jFin 1) := by
        rw [ctHoldStep_succ]; simp only [hlt, ↓reduceDIte, jFin]
      have htri := hsucc ▸ l2VecNorm_add_le (NormedSpace.exp ((1 : ℝ) • G) *ᵥ ctHoldStep G B k)
        (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • G) *ᵥ (B *ᵥ Pi.single jFin 1))
      have h1 : l2VecNorm (NormedSpace.exp ((1 : ℝ) • G) *ᵥ ctHoldStep G B k) ≤
          Real.exp ‖G‖ * l2VecNorm (ctHoldStep G B k) := (l2VecNorm_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right (by simpa using l2OpNorm_exp_smul_le G 1) (l2VecNorm_nonneg _))
      have h2 : l2VecNorm (∫ s in (0 : ℝ)..1,
          NormedSpace.exp (s • G) *ᵥ (B *ᵥ Pi.single jFin 1)) ≤ Real.exp ‖G‖ * ‖B‖ := by
        simpa using l2VecNorm_integral_exp_mulVec_single_le G B jFin zero_le_one le_rfl
      have ihk := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (Real.exp_nonneg ‖G‖)
      have hexp_le : Real.exp ‖G‖ ≤ Real.exp (((k + 1) + 1 : ℕ) * ‖G‖) := Real.exp_le_exp.mpr
        (le_mul_of_one_le_left (norm_nonneg G) (by exact_mod_cast (by omega : 1 ≤ k + 2)))
      have hterm2 := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg B)
      have hexp_mul : Real.exp ‖G‖ * Real.exp ((k + 1 : ℕ) * ‖G‖) =
          Real.exp (((k + 1) + 1 : ℕ) * ‖G‖) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      have hring : Real.exp ‖G‖ * ((k : ℝ) * ‖B‖ * Real.exp ((k + 1 : ℕ) * ‖G‖)) +
          Real.exp (((k + 1) + 1 : ℕ) * ‖G‖) * ‖B‖ =
          ((k + 1 : ℕ) : ℝ) * ‖B‖ * Real.exp (((k + 1) + 1 : ℕ) * ‖G‖) := by
        rw [← hexp_mul]; push_cast; ring
      linarith
  have hj_cast : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  have hj1_cast : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  exact (hind j hj).trans (by gcongr)

private lemma l2VecNorm_ySeg_le {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) :
    l2VecNorm (ySeg G B j τ) ≤ (m + 2 : ℝ) * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖) := by
  have hexp_τ : ‖NormedSpace.exp (τ • G)‖ ≤ Real.exp (2 * ‖G‖) := by
    refine (l2OpNorm_exp_smul_le G τ).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hτ0]; exact mul_le_mul_of_nonneg_right hτ2 (norm_nonneg G)
  have hexp_le : Real.exp (2 * ‖G‖) ≤ Real.exp ((m + 3 : ℕ) * ‖G‖) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ m + 3)) (norm_nonneg G))
  have h1 : l2VecNorm (NormedSpace.exp (τ • G) *ᵥ ctHoldStep G B j.1) ≤
      (m : ℝ) * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖) :=
    ((l2VecNorm_mulVec_le _ _).trans (mul_le_mul hexp_τ (l2VecNorm_ctHoldStep_le G B j.isLt.le)
      (l2VecNorm_nonneg _) (by positivity))).trans_eq (by
      rw [mul_comm (Real.exp (2 * ‖G‖)), mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring)
  have h2 : l2VecNorm (∫ r in (0 : ℝ)..τ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)) ≤
      2 * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖) :=
    ((l2VecNorm_integral_exp_mulVec_single_le G B j hτ0 hτ2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg B)) hτ0)).trans
      (by have := mul_le_mul_of_nonneg_left hτ2
            (by positivity : 0 ≤ Real.exp ((m + 3 : ℕ) * ‖G‖) * ‖B‖); linarith)
  rw [ySeg]; exact (l2VecNorm_add_le _ _).trans (by linarith)

private lemma l2VecNorm_ySeg_sub_le {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 2) (hdiff : τ₂ - τ₁ ≤ 1) :
    let Y_max : ℝ := (m + 2 : ℝ) * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖)
    l2VecNorm (ySeg G B j τ₂ - ySeg G B j τ₁) ≤
      ((‖G‖ * Y_max + ‖B‖) * Real.exp ‖G‖) * (τ₂ - τ₁) := by
  intro Y_max; set δ : ℝ := τ₂ - τ₁; have hδ0 : 0 ≤ δ := sub_nonneg.mpr h12
  rw [show τ₂ = τ₁ + δ by dsimp only [δ]; ring, ySeg_add G B j τ₁ δ,
    show (NormedSpace.exp (δ • G) *ᵥ ySeg G B j τ₁ +
      ∫ r in (0 : ℝ)..δ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)) - ySeg G B j τ₁ =
      (NormedSpace.exp (δ • G) - 1) *ᵥ ySeg G B j τ₁ +
      ∫ r in (0 : ℝ)..δ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1) by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel]
  have h1 : l2VecNorm ((NormedSpace.exp (δ • G) - 1) *ᵥ ySeg G B j τ₁) ≤
      (δ * ‖G‖ * Real.exp ‖G‖) * Y_max := (l2VecNorm_mulVec_le _ _).trans (mul_le_mul
    (by simpa using l2OpNorm_exp_sub_partialSum_le G hδ0 hdiff 1)
    (l2VecNorm_ySeg_le G B j hτ₁ (h12.trans hτ₂)) (l2VecNorm_nonneg _) (by positivity))
  have h2 : l2VecNorm (∫ r in (0 : ℝ)..δ, NormedSpace.exp (r • G) *ᵥ (B *ᵥ Pi.single j 1)) ≤
      Real.exp ‖G‖ * ‖B‖ * δ := by
    simpa using l2VecNorm_integral_exp_mulVec_single_le G B j hδ0 hdiff
  exact (l2VecNorm_add_le _ _).trans (by linarith)

private lemma l2VecNorm_euler_one_step_le {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) {h τ : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (z : Fin n → ℝ) :
    let Y_max : ℝ := (m + 2 : ℝ) * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖)
    let K_loc : ℝ := (‖G‖ ^ 2 * Y_max + ‖G‖ * ‖B‖) * Real.exp ‖G‖
    l2VecNorm (((1 + h • G) *ᵥ z + h • (B *ᵥ Pi.single j 1)) - ySeg G B j (τ + h)) ≤
      (1 + h * ‖G‖) * l2VecNorm (z - ySeg G B j τ) + K_loc * h ^ 2 := by
  intro Y_max K_loc; rw [ySeg_add G B j τ h]; let bj : Fin n → ℝ := B *ᵥ Pi.single j 1
  have hint_diff : h • bj - (∫ r in (0 : ℝ)..h, NormedSpace.exp (r • G) *ᵥ bj) =
      ∫ r in (0 : ℝ)..h, (1 - NormedSpace.exp (r • G)) *ᵥ bj := by
    rw [show h • bj = ∫ _r in (0 : ℝ)..h, bj by rw [intervalIntegral.integral_const, sub_zero],
      ← intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_exp_smul_mulVec_euler G bj).intervalIntegrable (μ := volume) 0 h)]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [show ((1 + h • G) *ᵥ z + h • bj) - (NormedSpace.exp (h • G) *ᵥ ySeg G B j τ +
        ∫ r in (0 : ℝ)..h, NormedSpace.exp (r • G) *ᵥ bj) =
      ((1 + h • G) *ᵥ (z - ySeg G B j τ) +
        ((1 + h • G) - NormedSpace.exp (h • G)) *ᵥ ySeg G B j τ) +
      (h • bj - ∫ r in (0 : ℝ)..h, NormedSpace.exp (r • G) *ᵥ bj) by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec]; abel, hint_diff]
  have htri1 := l2VecNorm_add_le
    ((1 + h • G) *ᵥ (z - ySeg G B j τ) + ((1 + h • G) - NormedSpace.exp (h • G)) *ᵥ ySeg G B j τ)
    (∫ r in (0 : ℝ)..h, (1 - NormedSpace.exp (r • G)) *ᵥ bj)
  have htri2 := l2VecNorm_add_le
    ((1 + h • G) *ᵥ (z - ySeg G B j τ)) (((1 + h • G) - NormedSpace.exp (h • G)) *ᵥ ySeg G B j τ)
  have h1 : l2VecNorm ((1 + h • G) *ᵥ (z - ySeg G B j τ)) ≤
      (1 + h * ‖G‖) * l2VecNorm (z - ySeg G B j τ) := by
    refine (l2VecNorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (l2VecNorm_nonneg _))
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    exact add_le_add Matrix.l2_opNorm_one_le le_rfl
  have hexp2 : ‖(1 + h • G) - NormedSpace.exp (h • G)‖ ≤ h ^ 2 * ‖G‖ ^ 2 * Real.exp ‖G‖ := by
    have hp := l2OpNorm_exp_sub_partialSum_le G hh0.le hh1 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_smul] at hp
    rwa [norm_sub_rev]
  have h2 : l2VecNorm (((1 + h • G) - NormedSpace.exp (h • G)) *ᵥ ySeg G B j τ) ≤
      (h ^ 2 * ‖G‖ ^ 2 * Real.exp ‖G‖) * Y_max := (l2VecNorm_mulVec_le _ _).trans
    (mul_le_mul hexp2 (l2VecNorm_ySeg_le G B j hτ0 (by linarith)) (l2VecNorm_nonneg _)
      (by positivity))
  have h3 : l2VecNorm (∫ r in (0 : ℝ)..h, (1 - NormedSpace.exp (r • G)) *ᵥ bj) ≤
      (h * ‖G‖ * Real.exp ‖G‖ * ‖B‖) * (h - 0) := by
    have hcont : Continuous fun r : ℝ ↦ (1 - NormedSpace.exp (r • G)) *ᵥ bj := by
      let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
      exact (continuous_const.sub (NormedSpace.exp_continuous.comp
        (continuous_id.smul continuous_const))).matrix_mulVec continuous_const
    refine l2VecNorm_integral_le_of_le hh0.le (hcont.intervalIntegrable (μ := volume) 0 h)
      fun r hr ↦ ?_
    have hp1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ) - NormedSpace.exp (r • G)‖ ≤
        r * ‖G‖ * Real.exp ‖G‖ := by
      simpa [norm_sub_rev] using l2OpNorm_exp_sub_partialSum_le G hr.1.le (hr.2.trans hh1) 1
    have hnorm_sub : ‖(1 : Matrix (Fin n) (Fin n) ℝ) - NormedSpace.exp (r • G)‖ ≤
        h * ‖G‖ * Real.exp ‖G‖ := hp1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg G)) (Real.exp_nonneg _))
    exact ((l2VecNorm_mulVec_le _ _).trans (mul_le_mul hnorm_sub (l2VecNorm_mulVec_le B _)
      (l2VecNorm_nonneg _) (by positivity))).trans_eq (by rw [l2VecNorm_pi_single_one, mul_one])
  dsimp only [K_loc]; linarith

private lemma mul_natCast_le_one_of_lt_ceil {h : ℝ} (hh0 : 0 < h) {k : ℕ}
    (hk : k < Nat.ceil (1 / h)) : h * (k : ℝ) ≤ 1 :=
  (mul_lt_mul_of_pos_left (Nat.lt_ceil.mp hk) hh0).le.trans_eq (mul_one_div_cancel hh0.ne')

private lemma euler_within_block_le {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hhN2 : h * (Nat.ceil (1 / h) : ℝ) ≤ 2) (j : Fin m) :
    let N := Nat.ceil (1 / h)
    let X := stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0
    let Y_max : ℝ := (m + 2 : ℝ) * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖)
    let K_loc : ℝ := (‖G‖ ^ 2 * Y_max + ‖G‖ * ‖B‖) * Real.exp ‖G‖
    ∀ (k : ℕ), k ≤ N → ∀ (hkm : j.1 * N + k < m * N + 1) (h0m : j.1 * N < m * N + 1),
      l2VecNorm (h • colVec X ⟨j.1 * N + k, hkm⟩ - ySeg G B j (h * (k : ℝ))) ≤
        Real.exp (2 * ‖G‖) *
          (l2VecNorm (h • colVec X ⟨j.1 * N, h0m⟩ - ctHoldStep G B j.1) + 2 * K_loc * h) := by
  intro N X Y_max K_loc k hk hkm h0m
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hKloc_nn : 0 ≤ K_loc := by positivity
  let z : ∀ r : ℕ, j.1 * N + r < m * N + 1 → (Fin n → ℝ) :=
    fun r hr ↦ h • colVec X ⟨j.1 * N + r, hr⟩
  have hpow_ind : ∀ r : ℕ, r ≤ N → ∀ (hrm : j.1 * N + r < m * N + 1),
      l2VecNorm (z r hrm - ySeg G B j (h * (r : ℝ))) ≤
        (1 + h * ‖G‖) ^ r *
          (l2VecNorm (z 0 h0m - ctHoldStep G B j.1) + (r : ℝ) * (K_loc * h ^ 2)) := by
    intro r; induction r with
    | zero =>
      intro _ hrm; simp only [z, Nat.cast_zero, mul_zero, ySeg, zero_smul, NormedSpace.exp_zero,
        Matrix.one_mulVec, intervalIntegral.integral_same, add_zero, pow_zero, one_mul, zero_mul,
        le_refl]
    | succ r ih =>
      intro hr1 hrm; have hr_lt : r < N := by omega
      have ih' := ih hr_lt.le (by omega)
      have ht' : j.1 * N + r < m * N := by nlinarith [j.isLt]
      let s : Fin (m * N) := ⟨j.1 * N + r, ht'⟩
      have hsucc := stateTrajMat_col_succ (slowStateMatrix G h) B (holdInput m N) 0 s
      rw [show colVec (0 : Matrix (Fin n) (Fin (m * N)) ℝ) s = 0 by ext; simp [colVec_apply],
        add_zero, colVec_holdInput_eq_single hN_pos j r hr_lt ht'] at hsucc
      have hstep_eq : z (r + 1) hrm = (1 + h • G) *ᵥ z r (by omega) + h • (B *ᵥ Pi.single j 1) := by
        change h • colVec X s.succ = (1 + h • G) *ᵥ (h • colVec X s.castSucc) +
          h • (B *ᵥ Pi.single j 1)
        rw [hsucc, smul_add, Matrix.mulVec_smul]; dsimp only [X]; rw [slowStateMatrix_def]
      rw [hstep_eq, show h * ((r + 1 : ℕ) : ℝ) = h * (r : ℝ) + h by push_cast; ring]
      have honestep := l2VecNorm_euler_one_step_le G B j hh0 hh1 (by positivity)
        (mul_natCast_le_one_of_lt_ceil hh0 hr_lt) (z r (by omega))
      have hterm1 := mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 1 + h * ‖G‖)
      have h1G : (1 : ℝ) ≤ 1 + h * ‖G‖ := by linarith [mul_nonneg hh0.le (norm_nonneg G)]
      have hterm2 := le_mul_of_one_le_left (by positivity : 0 ≤ K_loc * h ^ 2)
        (one_le_pow₀ (n := r + 1) h1G)
      have hrw : (1 + h * ‖G‖) * ((1 + h * ‖G‖) ^ r *
          (l2VecNorm (z 0 h0m - ctHoldStep G B j.1) + (r : ℝ) * (K_loc * h ^ 2))) +
          (1 + h * ‖G‖) ^ (r + 1) * (K_loc * h ^ 2) =
          (1 + h * ‖G‖) ^ (r + 1) * (l2VecNorm (z 0 h0m - ctHoldStep G B j.1) +
            ((r + 1 : ℕ) : ℝ) * (K_loc * h ^ 2)) := by push_cast; rw [pow_succ']; ring
      linarith
  have hk_le_N : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
  have hpow_exp : (1 + h * ‖G‖) ^ k ≤ Real.exp (2 * ‖G‖) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * ‖G‖)]) k).trans
      ((Real.exp_nat_mul (h * ‖G‖) k).symm ▸ Real.exp_le_exp.mpr (((mul_le_mul_of_nonneg_right
        hk_le_N (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hhN2
        (norm_nonneg G))))
  have hk_term : (k : ℝ) * (K_loc * h ^ 2) ≤ 2 * K_loc * h :=
    ((mul_le_mul_of_nonneg_right hk_le_N (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhN2 hKloc_nn) hh0.le)
  exact (hpow_ind k hk hkm).trans (mul_le_mul hpow_exp (add_le_add_right hk_term _)
    (add_nonneg (l2VecNorm_nonneg _) (by positivity)) (Real.exp_nonneg _))

/-- Uniform `O(h)` Euler discretization error bound between the scaled discrete hold trajectory
`h • x_{j N + k}^0` and the continuous-time hold trajectory `ctHoldTraj G B (j + h * k)` for
`h ∈ (0, 1]`, `N = ⌈1 / h⌉`, `j : Fin m`, and `k < N`. -/
theorem slowHoldTraj_sub_ctHoldTraj_norm_le {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ∃ C > 0, ∀ (h : ℝ), 0 < h → h ≤ 1 →
      let N := Nat.ceil (1 / h)
      let X0 := prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0)
      ∀ (j : Fin m) (k : ℕ), k < N → ∀ (ht : j.1 * N + k < m * N),
        l2VecNorm (h • colVec X0 ⟨j.1 * N + k, ht⟩ -
          ctHoldTraj G B ((j : ℝ) + h * (k : ℝ))) ≤ C * h := by
  let Y_max : ℝ := (m + 2 : ℝ) * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖)
  let K_loc : ℝ := (‖G‖ ^ 2 * Y_max + ‖G‖ * ‖B‖) * Real.exp ‖G‖
  let K_ov : ℝ := (‖G‖ * Y_max + ‖B‖) * Real.exp ‖G‖
  let B_blk : ℝ := 2 * Real.exp (2 * ‖G‖) * K_loc + K_ov
  let C : ℝ :=
    Real.exp (2 * ‖G‖) * ((m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖) * B_blk + 2 * K_loc) + 1
  have hKov_nn : 0 ≤ K_ov := by positivity
  have hBblk_nn : 0 ≤ B_blk := by positivity
  refine ⟨C, by positivity, fun h hh0 hh1 ↦ ?_⟩
  intro N X0 j k hk ht
  have h1_le_hN : 1 ≤ h * (N : ℝ) :=
    (mul_one_div_cancel hh0.ne').symm ▸ mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / h)) hh0.le
  have hhN_lt : h * (N : ℝ) < 1 + h :=
    (mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity)) hh0).trans_eq
      (by rw [mul_add, mul_one_div_cancel hh0.ne', mul_one])
  have hhN_le2 : h * (N : ℝ) ≤ 2 := by linarith
  let X := stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0
  let xStart : ∀ j' : ℕ, j' ≤ m → (Fin n → ℝ) := fun j' hj' ↦
    h • colVec X ⟨j' * N, Nat.lt_succ_of_le (Nat.mul_le_mul_right N hj')⟩
  have hblk_start : ∀ j' : ℕ, ∀ hj' : j' ≤ m, l2VecNorm (xStart j' hj' - ctHoldStep G B j') ≤
      (j' : ℝ) * Real.exp (2 * (j' : ℝ) * ‖G‖) * B_blk * h := by intro j'; induction j' with
    | zero =>
      intro hj'
      have hx0 : colVec X ⟨0 * N, Nat.lt_succ_of_le (Nat.mul_le_mul_right N hj')⟩ = 0 := by
        ext i; simp [X, colVec_apply, stateTrajMat_zero]
      dsimp only [xStart]; rw [hx0, smul_zero, zero_sub, ctHoldStep_zero, neg_zero, l2VecNorm_zero]
      norm_num
    | succ j' ih =>
      intro hj1; have hj_lt : j' < m := Nat.lt_of_succ_le hj1; let jFin : Fin m := ⟨j', hj_lt⟩
      have h0m : jFin.1 * N < m * N + 1 := Nat.lt_succ_of_le (Nat.mul_le_mul_right N hj_lt.le)
      have hNm : jFin.1 * N + N < m * N + 1 := by nlinarith
      have hy1 : ySeg G B jFin 1 = ctHoldStep G B (jFin.1 + 1) := by
        rw [ctHoldStep_succ]; simp [ySeg, jFin.isLt]
      have htri : l2VecNorm (xStart (j' + 1) hj1 - ctHoldStep G B (j' + 1)) ≤
          l2VecNorm (h • colVec X ⟨jFin.1 * N + N, hNm⟩ - ySeg G B jFin (h * (N : ℝ))) +
            l2VecNorm (ySeg G B jFin (h * (N : ℝ)) - ySeg G B jFin 1) := by
        have hx_eq : xStart (j' + 1) hj1 = h • colVec X ⟨jFin.1 * N + N, hNm⟩ := by
          dsimp only [xStart]; congr 2; ext; dsimp [jFin]; ring
        rw [hx_eq, ← hy1]
        exact (show h • colVec X ⟨jFin.1 * N + N, hNm⟩ - ySeg G B jFin 1 =
          (h • colVec X ⟨jFin.1 * N + N, hNm⟩ - ySeg G B jFin (h * (N : ℝ))) +
            (ySeg G B jFin (h * (N : ℝ)) - ySeg G B jFin 1) by abel) ▸ l2VecNorm_add_le _ _
      have hov : l2VecNorm (ySeg G B jFin (h * (N : ℝ)) - ySeg G B jFin 1) ≤ K_ov * h :=
        (l2VecNorm_ySeg_sub_le G B jFin zero_le_one h1_le_hN hhN_le2 (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hKov_nn)
      have hwin := euler_within_block_le G B hh0 hh1 hhN_le2 jFin N le_rfl hNm h0m
      have ihj := mul_le_mul_of_nonneg_left (ih hj_lt.le) (Real.exp_nonneg (2 * ‖G‖))
      have hblk_le := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hBblk_nn
        (Real.one_le_exp (by positivity : 0 ≤ 2 * ((j' + 1 : ℕ) : ℝ) * ‖G‖))) hh0.le
      have hexp_rw : Real.exp (2 * ((j' + 1 : ℕ) : ℝ) * ‖G‖) = Real.exp (2 * ‖G‖) *
          Real.exp (2 * (j' : ℝ) * ‖G‖) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      dsimp only [B_blk] at hblk_le ⊢; rw [hexp_rw] at hblk_le ⊢; push_cast; nlinarith
  rw [ctHoldTraj_add_eq_ySeg G B j (by positivity) (mul_natCast_le_one_of_lt_ceil hh0 hk),
    show colVec X0 ⟨j.1 * N + k, ht⟩ =
      colVec X ⟨j.1 * N + k, Nat.lt_trans ht (Nat.lt_succ_self (m * N))⟩ from by
      ext i; simp [X0, X, colVec_apply, prevBlock_apply]]
  have h0m : j.1 * N < m * N + 1 := Nat.lt_succ_of_le (Nat.mul_le_mul_right N j.isLt.le)
  have hwin := euler_within_block_le G B hh0 hh1 hhN_le2 j k hk.le
    (Nat.lt_trans ht (Nat.lt_succ_self (m * N))) h0m
  have hstart_m : l2VecNorm (xStart j.1 j.isLt.le - ctHoldStep G B j.1) ≤
      (m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖) * B_blk * h :=
    (hblk_start j.1 j.isLt.le).trans (by
      have hj_cast : (j.1 : ℝ) ≤ m := Nat.cast_le.mpr j.isLt.le; gcongr)
  dsimp only [C]; nlinarith [Real.exp_nonneg (2 * ‖G‖), hh0]

end EulerConvergence

/-! ### 3. Discrete Hold Gramian Convergence and Singular Value Lower Bound -/

section DiscreteHoldGramian

/-- Stacked slow-plant hold data matrix `Z_h^0 = [h X_h^0; holdInput m ⌈1 / h⌉]`
for step size `h : ℝ` (`main.tex` line 100). -/
def slowHoldData {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin (m * Nat.ceil (1 / h))) ℝ := fromRows
    (h • prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m (Nat.ceil (1 / h))) 0))
    (holdInput m (Nat.ceil (1 / h)))

lemma slowHoldData_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ) : slowHoldData G B h = fromRows
      (h • prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m (Nat.ceil (1 / h))) 0))
      (holdInput m (Nat.ceil (1 / h))) := by rfl

@[simp] lemma slowHoldData_apply_inl {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) (i : Fin n) (t : Fin (m * Nat.ceil (1 / h))) :
    slowHoldData G B h (Sum.inl i) t = h * prevBlock (stateTrajMat (slowStateMatrix G h) B
      (holdInput m (Nat.ceil (1 / h))) 0) i t := by rfl

@[simp] lemma slowHoldData_apply_inr {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) (r : Fin m) (t : Fin (m * Nat.ceil (1 / h))) :
    slowHoldData G B h (Sum.inr r) t = holdInput m (Nat.ceil (1 / h)) r t := by rfl

/-- Discrete slow-plant hold Gramian `M_h = h • (Z_h^0 * (Z_h^0)ᵀ)` (`main.tex` line 100). -/
def slowHoldGramian {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  h • (slowHoldData G B h * (slowHoldData G B h)ᵀ)

lemma slowHoldGramian_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : ℝ) : slowHoldGramian G B h = h • (slowHoldData G B h * (slowHoldData G B h)ᵀ) := by rfl

private lemma l2VecNorm_sumElim_le {n m : ℕ} (a : Fin n → ℝ) (c : Fin m → ℝ) :
    l2VecNorm (a ⊕ᵥ c) ≤ l2VecNorm a + l2VecNorm c := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (l2VecNorm_nonneg a) (l2VecNorm_nonneg c)) ?_
  rw [l2VecNorm_sq, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← l2VecNorm_sq a, ← l2VecNorm_sq c]; nlinarith [l2VecNorm_nonneg a, l2VecNorm_nonneg c]

private lemma l2VecNorm_sumElim_sub_sumElim_right {n m : ℕ}
    (a₁ a₂ : Fin n → ℝ) (c : Fin m → ℝ) :
    l2VecNorm ((a₁ ⊕ᵥ c) - (a₂ ⊕ᵥ c)) = l2VecNorm (a₁ - a₂) := by
  refine le_antisymm ?_ ?_ <;>
  · refine le_of_pow_le_pow_left₀ two_ne_zero (l2VecNorm_nonneg _) ?_
    rw [l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]; simp

private lemma l2OpNorm_vecMulVec_le {κ : Type*} [Fintype κ] [DecidableEq κ] (x y : κ → ℝ) :
    ‖Matrix.vecMulVec x y‖ ≤ l2VecNorm x * l2VecNorm y := by
  refine (l2OpNorm_le_frobeniusNorm (Matrix.vecMulVec x y)).trans (le_of_pow_le_pow_left₀
    two_ne_zero (mul_nonneg (l2VecNorm_nonneg x) (l2VecNorm_nonneg y)) ?_)
  rw [frobeniusNorm_sq, mul_pow, l2VecNorm_sq, l2VecNorm_sq, Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.vecMulVec_apply]; ring

private lemma l2OpNorm_vecMulVec_self_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u v : κ → ℝ) :
    ‖Matrix.vecMulVec u u - Matrix.vecMulVec v v‖ ≤
      (l2VecNorm u + l2VecNorm v) * l2VecNorm (u - v) := by
  rw [show Matrix.vecMulVec u u - Matrix.vecMulVec v v =
      Matrix.vecMulVec (u - v) u + Matrix.vecMulVec v (u - v) by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
      ring]
  refine (norm_add_le _ _).trans ?_
  linarith [l2OpNorm_vecMulVec_le (u - v) u, l2OpNorm_vecMulVec_le v (u - v)]

private lemma mul_transpose_eq_sum_vecMulVec {r c : Type*} [Fintype c] (M : Matrix r c ℝ) :
    M * Mᵀ = ∑ t : c, Matrix.vecMulVec (colVec M t) (colVec M t) := by
  ext p q; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, colVec_apply]

private lemma continuousOn_ctHoldGramian_integrand_euler {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ContinuousOn (fun τ : ℝ ↦
      Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
        (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)) (Set.Icc (0 : ℝ) 1) := by
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ (j : ℝ) + τ) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) m) := by
    intro τ hτ; have hj1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    exact ⟨add_nonneg (Nat.cast_nonneg j.1) hτ.1, by linarith [hτ.2]⟩
  have htraj := (continuousOn_ctHoldTraj G B).comp
    (continuous_const.add continuous_id).continuousOn hmaps
  have hvec : ContinuousOn (fun τ : ℝ ↦ ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
      (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]; rintro (i | r)
    · exact (continuous_apply i).comp_continuousOn htraj
    · exact continuousOn_const
  change ContinuousOn (fun τ : ℝ ↦ fun p q : Fin n ⊕ Fin m ↦
    (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) p *
      (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1) q) (Set.Icc (0 : ℝ) 1)
  rw [continuousOn_pi]; intro p; rw [continuousOn_pi]; intro q
  exact ((continuous_apply p).comp_continuousOn hvec).mul
    ((continuous_apply q).comp_continuousOn hvec)

private lemma hold_block_idx_lt {m N : ℕ} (j : Fin m) {k : ℕ} (hk : k < N) :
    j.1 * N + k < m * N := by nlinarith [j.isLt]

private def holdDiscVec {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) (j : Fin m) (k : ℕ) : Fin n ⊕ Fin m → ℝ :=
  (if hk : k < Nat.ceil (1 / h) then h • colVec (prevBlock (stateTrajMat (slowStateMatrix G h) B
    (holdInput m (Nat.ceil (1 / h))) 0)) ⟨j.1 * Nat.ceil (1 / h) + k, hold_block_idx_lt j hk⟩
  else 0) ⊕ᵥ Pi.single j 1

private lemma slowHoldGramian_eq_block_sum {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {h : ℝ} (hh0 : 0 < h) :
    slowHoldGramian G B h =
      ∑ j : Fin m, ∑ k ∈ Finset.range (Nat.ceil (1 / h)),
        h • Matrix.vecMulVec (holdDiscVec G B h j k) (holdDiscVec G B h j k) := by
  let N := Nat.ceil (1 / h); have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  rw [slowHoldGramian_def, mul_transpose_eq_sum_vecMulVec (slowHoldData G B h),
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
  have hcol_eq : ∀ k : Fin N,
      colVec (slowHoldData G B h) (finProdFinEquiv (j, k)) = holdDiscVec G B h j k.1 := fun k ↦ by
    let t : Fin (m * N) := finProdFinEquiv (j, k)
    have ht_eq : t = ⟨j.1 * N + k.1, hold_block_idx_lt j k.isLt⟩ := by
      ext; simp [t, Nat.add_comm, Nat.mul_comm]
    have hkN : k.1 < Nat.ceil (1 / h) := k.isLt
    ext (i | r)
    · simp only [colVec_apply, slowHoldData_apply_inl, holdDiscVec, hkN, ↓reduceDIte,
        Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
      exact congrArg (fun c ↦ h * prevBlock (stateTrajMat (slowStateMatrix G h) B
        (holdInput m N) 0) i c) ht_eq
    · have hhold := congrFun (colVec_holdInput_eq_single hN_pos j k.1 k.isLt
        (hold_block_idx_lt j k.isLt)) r
      rw [colVec_apply] at hhold
      simp only [colVec_apply, slowHoldData_apply_inr, holdDiscVec, Sum.elim_inr]
      change holdInput m N r t = (Pi.single j 1 : Fin m → ℝ) r; rwa [ht_eq]
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [hcol_eq k]]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ h • Matrix.vecMulVec (holdDiscVec G B h j k) (holdDiscVec G B h j k)) N

private lemma holdGramian_block_sub_norm_le {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ∃ C_blk > 0, ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (j : Fin m),
      ‖(∑ k ∈ Finset.range (Nat.ceil (1 / h)),
          h • Matrix.vecMulVec (holdDiscVec G B h j k) (holdDiscVec G B h j k)) -
        ∫ τ in (0 : ℝ)..1, Matrix.vecMulVec (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)
          (ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1)‖ ≤ C_blk * h := by
  obtain ⟨C_euler, hC_euler_pos, heuler⟩ := slowHoldTraj_sub_ctHoldTraj_norm_le G B
  let Y_max : ℝ := (m + 2 : ℝ) * ‖B‖ * Real.exp ((m + 3 : ℕ) * ‖G‖)
  let K_ov : ℝ := (‖G‖ * Y_max + ‖B‖) * Real.exp ‖G‖
  let U_max : ℝ := Y_max + C_euler + 1
  let C_blk : ℝ := 2 * U_max * (C_euler + K_ov) + U_max * U_max
  have hKov_nn : 0 ≤ K_ov := by positivity
  have hU_nn : 0 ≤ U_max := by positivity
  refine ⟨C_blk, by positivity, fun h hh0 hh1 j ↦ ?_⟩
  let N := Nat.ceil (1 / h)
  have hhN_sub : (N : ℝ) * h - 1 ≤ h := by
    have := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h))
      hh0).trans_eq (by rw [add_mul, one_div_mul_cancel hh0.ne', one_mul])
    linarith
  let uCont : ℝ → (Fin n ⊕ Fin m → ℝ) := fun τ ↦ ctHoldTraj G B ((j : ℝ) + τ) ⊕ᵥ Pi.single j 1
  let FDisc : ℕ → Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    fun k ↦ Matrix.vecMulVec (holdDiscVec G B h j k) (holdDiscVec G B h j k)
  let FCont : ℝ → Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    fun τ ↦ Matrix.vecMulVec (uCont τ) (uCont τ)
  let b : ℕ → ℝ := fun k ↦ min ((k : ℝ) * h) 1
  have hb0 : b 0 = 0 := by simp [b]
  have hbN : b N = 1 := min_eq_right
    ((one_div_mul_cancel hh0.ne').symm ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / h)) hh0.le)
  have hb_mono : ∀ k : ℕ, b k ≤ b (k + 1) := fun k ↦ min_le_min_right 1 (by push_cast; nlinarith)
  have hb_mem : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1 :=
    fun k ↦ ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hb_lt : ∀ {k : ℕ}, k < N → b k = (k : ℝ) * h := fun hk ↦
    min_eq_left (by rw [mul_comm]; exact mul_natCast_le_one_of_lt_ceil hh0 hk)
  have hb_step_le : ∀ {k : ℕ}, k < N → b (k + 1) - b k ≤ h := fun {k} hk ↦ by
    rw [hb_lt hk]; have h1 : b (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * h := min_le_left _ _
    push_cast at h1; linarith
  have hFCont_int : ∀ k < N, IntervalIntegrable FCont volume (b k) (b (k + 1)) := fun k _ ↦
    ((continuousOn_ctHoldGramian_integrand_euler G B j).mono
      (Set.Icc_subset_Icc (hb_mem k).1 (hb_mem (k + 1)).2)).intervalIntegrable_of_Icc (hb_mono k)
  have huCont_bd : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → l2VecNorm (uCont τ) ≤ Y_max + 1 := fun {τ} h0 h1 ↦ by
    refine (l2VecNorm_sumElim_le _ _).trans ?_
    rw [ctHoldTraj_add_eq_ySeg G B j h0 h1, l2VecNorm_pi_single_one]
    have hy := l2VecNorm_ySeg_le G B j h0 (by linarith); dsimp only [Y_max]; linarith
  have hdisc_euler : ∀ {k : ℕ} (hk : k < N),
      l2VecNorm (holdDiscVec G B h j k - uCont (h * (k : ℝ))) ≤ C_euler * h := fun {k} hk ↦ by
    dsimp only [holdDiscVec, uCont]; simp only [show k < Nat.ceil (1 / h) from hk, ↓reduceDIte]
    rw [l2VecNorm_sumElim_sub_sumElim_right]; exact heuler h hh0 hh1 j k hk (hold_block_idx_lt j hk)
  have huDisc_bd : ∀ {k : ℕ}, k < N → l2VecNorm (holdDiscVec G B h j k) ≤ U_max := fun {k} hk ↦ by
    have htri := (show uCont (h * (k : ℝ)) + (holdDiscVec G B h j k - uCont (h * (k : ℝ))) =
      holdDiscVec G B h j k by abel) ▸ l2VecNorm_add_le (uCont (h * (k : ℝ)))
      (holdDiscVec G B h j k - uCont (h * (k : ℝ)))
    have huc := huCont_bd (by positivity) (mul_natCast_le_one_of_lt_ceil hh0 hk)
    have hce : C_euler * h ≤ C_euler := mul_le_of_le_one_right hC_euler_pos.le hh1
    have hek := hdisc_euler hk; dsimp only [U_max]; linarith
  have hsum_split : (∑ k ∈ Finset.range N, h • FDisc k) - (∫ τ in (0 : ℝ)..1, FCont τ) =
      (∑ k ∈ Finset.range N, ∫ τ in (b k)..(b (k + 1)), (FDisc k - FCont τ)) +
        ∑ k ∈ Finset.range N, (h - (b (k + 1) - b k)) • FDisc k := by
    rw [show (∫ τ in (0 : ℝ)..1, FCont τ) =
        ∑ k ∈ Finset.range N, ∫ τ in (b k)..(b (k + 1)), FCont τ by
        rw [← hb0, ← hbN, ← intervalIntegral.sum_integral_adjacent_intervals hFCont_int],
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < N := Finset.mem_range.mp hk
    have hconst : (b (k + 1) - b k) • FDisc k = ∫ _τ in (b k)..(b (k + 1)), FDisc k := by
      rw [intervalIntegral.integral_const]
    have hsub_int : (∫ _τ in (b k)..(b (k + 1)), FDisc k) - (∫ τ in (b k)..(b (k + 1)), FCont τ) =
        ∫ τ in (b k)..(b (k + 1)), (FDisc k - FCont τ) :=
      (intervalIntegral.integral_sub intervalIntegrable_const (hFCont_int k hk')).symm
    rw [← hsub_int, ← hconst, sub_add_eq_add_sub, ← add_smul]; congr 2; ring
  have hterm_int_bd : ∀ k ∈ Finset.range N, ‖∫ τ in (b k)..(b (k + 1)), (FDisc k - FCont τ)‖ ≤
      (2 * U_max * (C_euler + K_ov)) * h * (b (k + 1) - b k) := fun k hk ↦ by
    have hk' : k < N := Finset.mem_range.mp hk
    rw [← abs_of_nonneg (sub_nonneg.mpr (hb_mono k))]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le (hb_mono k)] at hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hb_mem k).1.trans hτ.1.le, hτ.2.trans (hb_mem (k + 1)).2⟩
    have hbk_eq : b k = h * (k : ℝ) := by rw [hb_lt hk', mul_comm]
    have hτ_ge : h * (k : ℝ) ≤ τ := hbk_eq ▸ hτ.1.le
    have hτ_diff : τ - h * (k : ℝ) ≤ h := by linarith [hb_step_le hk', hτ.2, hbk_eq]
    have hysub : l2VecNorm (uCont τ - uCont (h * (k : ℝ))) ≤ K_ov * h := by
      dsimp only [uCont]
      rw [l2VecNorm_sumElim_sub_sumElim_right, ctHoldTraj_add_eq_ySeg G B j hτ_mem.1 hτ_mem.2,
        ctHoldTraj_add_eq_ySeg G B j (by positivity) (hτ_ge.trans hτ_mem.2)]
      exact (l2VecNorm_ySeg_sub_le G B j (by positivity) hτ_ge (by linarith [hτ_mem.2])
        (hτ_diff.trans hh1)).trans (mul_le_mul_of_nonneg_left hτ_diff hKov_nn)
    have hu_diff : l2VecNorm (holdDiscVec G B h j k - uCont τ) ≤ (C_euler + K_ov) * h := by
      have htri := (show holdDiscVec G B h j k - uCont τ =
        (holdDiscVec G B h j k - uCont (h * (k : ℝ))) + -(uCont τ - uCont (h * (k : ℝ))) by
        abel) ▸ l2VecNorm_add_le (holdDiscVec G B h j k - uCont (h * (k : ℝ)))
        (-(uCont τ - uCont (h * (k : ℝ))))
      rw [l2VecNorm_neg] at htri; linarith [hdisc_euler hk']
    have huc := huCont_bd hτ_mem.1 hτ_mem.2; have hud := huDisc_bd hk'
    refine (l2OpNorm_vecMulVec_self_sub_le (holdDiscVec G B h j k) (uCont τ)).trans ?_
    dsimp only [U_max] at huc hud ⊢; nlinarith [l2VecNorm_nonneg (holdDiscVec G B h j k - uCont τ)]
  have hsum1_bd : ‖∑ k ∈ Finset.range N, ∫ τ in (b k)..(b (k + 1)), (FDisc k - FCont τ)‖ ≤
      (2 * U_max * (C_euler + K_ov)) * h :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_int_bd).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_range_sub b N, hbN, hb0, sub_zero, mul_one]))
  have hsum2_bd :
      ‖∑ k ∈ Finset.range N, (h - (b (k + 1) - b k)) • FDisc k‖ ≤ (U_max * U_max) * h := by
    refine (norm_sum_le _ _).trans ?_
    have hterm2 : ∀ k ∈ Finset.range N,
        ‖(h - (b (k + 1) - b k)) • FDisc k‖ ≤ (h - (b (k + 1) - b k)) * (U_max * U_max) :=
      fun k hk ↦ by
        have hk' : k < N := Finset.mem_range.mp hk
        have hdiff_nn : 0 ≤ h - (b (k + 1) - b k) := sub_nonneg.mpr (hb_step_le hk')
        have hF : ‖FDisc k‖ ≤ U_max * U_max := (l2OpNorm_vecMulVec_le _ _).trans
          (mul_le_mul (huDisc_bd hk') (huDisc_bd hk') (l2VecNorm_nonneg _) hU_nn)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_left hF hdiff_nn
    refine (Finset.sum_le_sum hterm2).trans ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_range_sub b N, hbN, hb0, sub_zero]
    exact (mul_le_mul_of_nonneg_right hhN_sub (mul_nonneg hU_nn hU_nn)).trans_eq (by ring)
  rw [hsum_split]; refine (norm_add_le _ _).trans ?_; dsimp only [C_blk]; linarith

/-- Convergence of the discrete slow-plant hold Gramian `h • (Z_h^0 * (Z_h^0)ᵀ)` to the
continuous-time hold Gramian `ctHoldGramian G B` as `h ↓ 0` (`main.tex` line 100). -/
theorem slowHoldGramian_tendsto_ctHoldGramian {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Tendsto (slowHoldGramian G B) (𝓝[>] 0) (𝓝 (ctHoldGramian G B)) := by
  obtain ⟨C_blk, hC_blk_pos, hblk⟩ := holdGramian_block_sub_norm_le G B
  let C : ℝ := (m : ℝ) * C_blk + 1; have hC_pos : 0 < C := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun h hh0 hh_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hh_dist
  have hh1 : h ≤ 1 := (hh_dist.trans_le (min_le_left _ _)).le
  rw [dist_eq_norm, slowHoldGramian_eq_block_sum G B hh0, ctHoldGramian_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum fun j _ ↦ hblk h hh0 hh1 j).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : (m : ℝ) * (C_blk * h) ≤ C * h := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hh0.le
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (hh_dist.trans_le (min_le_right _ _))
    hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))

/-- Uniform least singular value lower bound `α₁ / √h ≤ σ_min([h X_h^0; holdInput m ⌈1 / h⌉])`
for controllable `(G, B)` and sufficiently small `h > 0` (`main.tex` line 100). -/
theorem leastSingularValue_fromRows_hold_lower {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ α₁ h₀ : ℝ, 0 < α₁ ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      α₁ / Real.sqrt h ≤ Matrix.leastSingularValue (slowHoldData G B h) := by
  let _ : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hpd : (ctHoldGramian G B).PosDef := posDef_ctHoldGramian hctrl
  set c : ℝ := hpd.isHermitian.minEigenvalue; have hc_pos : 0 < c := hpd.minEigenvalue_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (slowHoldGramian_tendsto_ctHoldGramian G B) (c / 2) (by positivity)
  refine ⟨Real.sqrt (c / 2), δ / 2, Real.sqrt_pos.mpr (by positivity), by positivity,
    fun h hh0 hh_le ↦ ?_⟩
  have hh_dist : dist h 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  have hgram_dist : ‖ctHoldGramian G B - slowHoldGramian G B h‖ ≤ (1 / 2 : ℝ) * c := by
    have h1 := hδ hh0 hh_dist; rw [dist_eq_norm, norm_sub_rev] at h1; linarith
  have hsymm : (slowHoldGramian G B h).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, slowHoldGramian_def,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hmin_eig : (c / 2) ≤ hsymm.minEigenvalue := by
    linarith [hpd.one_sub_mul_minEigenvalue_le hsymm hgram_dist]
  refine Matrix.le_leastSingularValue_of_forall_mul_norm_le (slowHoldData G B h) fun w ↦ ?_
  have hdot_le : (c / 2) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (slowHoldGramian G B h *ᵥ w) :=
    (mul_le_mul_of_nonneg_right hmin_eig
      (by rw [← l2VecNorm_sq_eq_dotProduct]; exact sq_nonneg _)).trans
      (hsymm.minEigenvalue_mul_dotProduct_le w)
  have hquad : w ⬝ᵥ (slowHoldGramian G B h *ᵥ w) =
      h * ‖WithLp.toLp 2 ((slowHoldData G B h)ᵀ *ᵥ w)‖ ^ 2 := by
    rw [slowHoldGramian_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; congr 1
    rw [← l2VecNorm_sq_eq_dotProduct, l2VecNorm_def]
  rw [hquad, show w ⬝ᵥ w = ‖WithLp.toLp 2 w‖ ^ 2 by
    rw [← l2VecNorm_sq_eq_dotProduct, l2VecNorm_def]] at hdot_le
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hh0.le]
  calc (c / 2) / h * ‖WithLp.toLp 2 w‖ ^ 2 = ((c / 2) * ‖WithLp.toLp 2 w‖ ^ 2) / h := by ring
    _ ≤ (h * ‖WithLp.toLp 2 ((slowHoldData G B h)ᵀ *ᵥ w)‖ ^ 2) / h :=
        div_le_div_of_nonneg_right hdot_le hh0.le
    _ = ‖WithLp.toLp 2 ((slowHoldData G B h)ᵀ *ᵥ w)‖ ^ 2 := mul_div_cancel_left₀ _ hh0.ne'

end DiscreteHoldGramian

end Papers.arxiv_2610_02187
