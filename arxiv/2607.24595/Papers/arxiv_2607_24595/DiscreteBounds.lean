module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_24595.DiscreteDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time Closed-Loop Trajectories, Remark 8 Bounds, and Appendix A2 Estimates

Causal closed-loop trajectory existence and uniqueness, Remark 8 computable small-gain
thresholds and convergence-rate divergence, and Appendix A2 period-transition and contraction
window inequalities for `arXiv:2607.24595v3`.

## Main declarations

* `dtClosedLoopTraj`, `dtClosedLoopTraj_zero`, `dtClosedLoopTraj_succ`,
  `isDtSol_dtClosedLoopTraj`, `isDtSol_dtClosedLoopTraj_const`, `dtClosedLoopTraj_unique`,
  `dtClosedLoopTraj_unique_const`: causal trajectory construction and uniqueness.
* `dtThetaConst`, `dtThetaConst_pos`, `norm_dtThetaBlock_le`, `dtMd`, `dtEtaBar`, `dtAlpha1Bar`,
  `remark8_sufficient_bounds`, `remark8_exists_small_thresholds`,
  `remark8_decay_rate_tendsto_atTop`: Remark 8 computable perturbation bounds, sufficient
  contraction region, and decay-rate divergence.
* `dtLambda1`, `norm_dtLambda1_le`, `dtSol_eq_waiting`, `dtSol_eq_waiting_of_le`, `dtPiW`,
  `norm_dtPiW_le`, `dtSol_eq_excitation_general`, `dtSol_eq_excitation`,
  `dtSol_period_succ_general`, `dtSol_period_succ`, `norm_dtSol_period_iter`,
  `norm_dtSol_in_period_le`, `norm_dtSol_delay_contraction_window_general`,
  `norm_dtSol_delay_contraction_window`, `norm_dtSol_delay_contraction_window_shift`:
  Appendix A2 step-by-step period identities and local-disturbance contraction bounds.
-/

public section

namespace Papers.arxiv_2607_24595

open scoped Matrix Matrix.Norms.L2Operator

private lemma sub_matMulVec {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (M - N) x = matMulVec M x - matMulVec N x := by
  rw [sub_eq_add_neg, add_matMulVec, sub_eq_add_neg]; congr 1
  ext i; simp [matMulVec_def, Matrix.neg_mulVec]

private lemma dtMeasConst_eq_dtMeasVarying {n : ℕ} (d₀ : ℕ)
    (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) :
    dtMeasConst d₀ x wd₂ = dtMeasVarying (fun _ ↦ d₀) x wd₂ := by
  ext k; rw [dtMeasConst_def, dtMeasVarying_def]

private lemma matMulVec_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset ℕ) (v : ℕ → EuclideanSpace ℝ (Fin n)) :
    matMulVec M (∑ i ∈ S, v i) = ∑ i ∈ S, matMulVec M (v i) := by
  induction S using Finset.induction_on with
  | empty => simp [matMulVec_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, matMulVec_add]

private lemma dtControl_dtMeasVarying_congr {n m : ℕ} (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) (d : ℕ → ℕ)
    {x₁ x₂ wd₂ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hx : ∀ j ≤ k, x₁ j = x₂ j) :
    dtControl Ad Bd₀ h (dtMeasVarying d x₁ wd₂) k =
      dtControl Ad Bd₀ h (dtMeasVarying d x₂ wd₂) k := by
  rw [dtControl_def, dtControl_def]
  by_cases hkh : k < h
  · simp [hkh]
  · simp only [hkh, ↓reduceIte]; congr 2; rw [dtMeasVarying_def, dtMeasVarying_def]
    by_cases hkd : k - h < d (k - h)
    · simp [hkd]
    · simp only [hkd, ↓reduceIte]; congr 1; exact hx _ (by omega)

section TrajectoryExistence
variable {n m : ℕ}

/-- Recursive discrete-time closed-loop trajectory for an arbitrary initial state `x₀` and delay
sequence `d : ℕ → ℕ`. -/
noncomputable def dtClosedLoopTraj (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) (d : ℕ → ℕ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ _k : ℕ, EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
    let xPrev : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
      if _hj : j < k + 1 then dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀ j else 0
    let u_k := dtControl Ad Bd₀ h (dtMeasVarying d xPrev wd₂) k
    matMulVec Ad (xPrev k) + matMulVec Bd u_k + fd k (xPrev k) + wd₁ k

/-- Initial condition of `dtClosedLoopTraj` at `k = 0`. -/
@[simp] theorem dtClosedLoopTraj_zero (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) (d : ℕ → ℕ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀ 0 = x₀ := by simp [dtClosedLoopTraj]

/-- One-step recurrence of `dtClosedLoopTraj`. -/
theorem dtClosedLoopTraj_succ (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) (d : ℕ → ℕ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀ (k + 1) =
      matMulVec Ad (dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀ k) +
        matMulVec Bd (dtControl Ad Bd₀ h
          (dtMeasVarying d (dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀) wd₂) k) +
        fd k (dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀ k) + wd₁ k := by
  rw [dtClosedLoopTraj]; dsimp only
  have hu := dtControl_dtMeasVarying_congr Ad Bd₀ h d (wd₂ := wd₂) (k := k)
    (x₁ := fun j ↦
      if _hj : j < k + 1 then dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀ j else 0)
    (x₂ := dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀) fun j hj ↦ dite_eq_left (by omega)
  rw [dite_eq_left (Nat.lt_succ_self k), hu]

/-- `dtClosedLoopTraj` satisfies `IsDtSol` with time-varying delayed measurement
`dtMeasVarying d`. -/
theorem isDtSol_dtClosedLoopTraj (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) (d : ℕ → ℕ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsDtSol Ad Bd (dtControl Ad Bd₀ h
        (dtMeasVarying d (dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀) wd₂))
      fd wd₁ (dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀) := by
  rw [isDtSol_iff]; exact dtClosedLoopTraj_succ Ad Bd₀ Bd h d fd wd₁ wd₂ x₀

/-- `dtClosedLoopTraj` with constant delay `d₀` satisfies `IsDtSol` with `dtMeasConst d₀`. -/
theorem isDtSol_dtClosedLoopTraj_const (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsDtSol Ad Bd (dtControl Ad Bd₀ h
        (dtMeasConst d₀ (dtClosedLoopTraj Ad Bd₀ Bd h (fun _ ↦ d₀) fd wd₁ wd₂ x₀) wd₂))
      fd wd₁ (dtClosedLoopTraj Ad Bd₀ Bd h (fun _ ↦ d₀) fd wd₁ wd₂ x₀) := by
  rw [dtMeasConst_eq_dtMeasVarying]
  exact isDtSol_dtClosedLoopTraj Ad Bd₀ Bd h (fun _ ↦ d₀) fd wd₁ wd₂ x₀

/-- Uniqueness of closed-loop solutions with initial state `x₀` under time-varying delayed
measurement `dtMeasVarying d`. -/
theorem dtClosedLoopTraj_unique {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ} {h : ℕ} {d : ℕ → ℕ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 = x₀)
    (hx : IsDtSol Ad Bd (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x) :
    x = dtClosedLoopTraj Ad Bd₀ Bd h d fd wd₁ wd₂ x₀ := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [hx0, dtClosedLoopTraj_zero]
    | succ j =>
      rw [(isDtSol_iff Ad Bd _ fd wd₁ x).mp hx j, dtClosedLoopTraj_succ]
      have hu := dtControl_dtMeasVarying_congr Ad Bd₀ h d (wd₂ := wd₂) (k := j)
        fun i hi ↦ ih i (by omega)
      rw [ih j (Nat.lt_succ_self j), hu]

/-- Uniqueness of closed-loop solutions with initial state `x₀` under constant delayed
measurement `dtMeasConst d₀`. -/
theorem dtClosedLoopTraj_unique_const {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ} {h d₀ : ℕ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 = x₀)
    (hx : IsDtSol Ad Bd (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x) :
    x = dtClosedLoopTraj Ad Bd₀ Bd h (fun _ ↦ d₀) fd wd₁ wd₂ x₀ := by
  rw [dtMeasConst_eq_dtMeasVarying] at hx; exact dtClosedLoopTraj_unique hx0 hx

end TrajectoryExistence

section Remark8SmallGain
variable {n m : ℕ}

/-- Uniform perturbation sensitivity constant `c_{Θ_d}` from Remark 8
(`paper.tex:1183-1199`). -/
noncomputable def dtThetaConst (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (DM h : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc 0 DM ×ˢ Finset.Icc (2 * h) (3 * h - 1))
    ⟨(0, 2 * h), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    fun p ↦ ∑ r ∈ Finset.Icc (2 * h) p.2,
      ‖Ad ^ (p.2 - r)‖ *
        ‖Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - p.1)‖

/-- Defining equation for `dtThetaConst`. -/
theorem dtThetaConst_def (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (DM h : ℕ) :
    dtThetaConst Ad Bd₀ DM h =
      Finset.sup' (Finset.Icc 0 DM ×ˢ Finset.Icc (2 * h) (3 * h - 1))
        ⟨(0, 2 * h), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
        fun p ↦ ∑ r ∈ Finset.Icc (2 * h) p.2,
          ‖Ad ^ (p.2 - r)‖ *
            ‖Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - p.1)‖ := by
  rfl

private lemma le_dtThetaConst (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ j : ℕ} (hd₀ : d₀ ≤ DM)
    (hj : j ∈ Finset.Icc (2 * h) (3 * h - 1)) :
    (∑ r ∈ Finset.Icc (2 * h) j, ‖Ad ^ (j - r)‖ *
      ‖Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - d₀)‖) ≤
      dtThetaConst Ad Bd₀ DM h := by
  have hmem : (d₀, j) ∈ Finset.Icc 0 DM ×ˢ Finset.Icc (2 * h) (3 * h - 1) :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd₀⟩, hj⟩
  rw [dtThetaConst_def]
  exact Finset.le_sup' (f := fun p : ℕ × ℕ ↦ ∑ r ∈ Finset.Icc (2 * h) p.2,
    ‖Ad ^ (p.2 - r)‖ *
      ‖Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - p.1)‖) hmem

/-- Nonnegativity of `dtThetaConst`. -/
theorem dtThetaConst_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (DM h : ℕ) : 0 ≤ dtThetaConst Ad Bd₀ DM h :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_dtThetaConst Ad Bd₀ (Nat.zero_le DM) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

private lemma mul_eq_zero_of_isUnit_right {A : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) (hAX : A * X = 0) : A = 0 := by
  obtain ⟨u, rfl⟩ := hX
  rw [← Matrix.mul_one A, ← Units.mul_inv u, ← Matrix.mul_assoc, hAX, Matrix.zero_mul]

/-- Strict positivity of `dtThetaConst` under `DtNominalAssump` and `max DM n ≤ h`. -/
theorem dtThetaConst_pos {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {DM h : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hh : max DM n ≤ h) :
    0 < dtThetaConst Ad Bd₀ DM h := by
  obtain ⟨_, hn⟩ := hass.pos_index
  obtain ⟨hctrl, _, _, _⟩ := (dtNominalAssump_iff qd Ad Bd₀).mp hass
  have hnh : n ≤ h := le_trans (le_max_right DM n) hh
  let M : Matrix (Fin m) (Fin n) ℝ :=
    Bd₀ᵀ * (Ad ^ (3 * h - 2 * h - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - 0)
  have hle : ‖M‖ ≤ dtThetaConst Ad Bd₀ DM h := by
    have hs := le_dtThetaConst Ad Bd₀ (Nat.zero_le DM)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 2 * h ∈ Finset.Icc (2 * h) (3 * h - 1))
    simpa [M, l2_opNorm_one_eq_one hn] using hs
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hunitA : IsUnit Ad := hass.isUnit_Ad
    have hunitAT : IsUnit (Ad ^ (3 * h - 2 * h - 1))ᵀ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp (hunitA.pow _))
    have hinvW : IsUnit (dtGramian Ad Bd₀ h)⁻¹ :=
      ⟨⟨_, _, inv_mul_dtGramian hnh hctrl, dtGramian_mul_inv hnh hctrl⟩, rfl⟩
    have h1 : Bd₀ᵀ * (Ad ^ (3 * h - 2 * h - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ = 0 :=
      mul_eq_zero_of_isUnit_right (hunitA.pow (4 * h - 0)) hM0
    have h2 : Bd₀ᵀ * (Ad ^ (3 * h - 2 * h - 1))ᵀ = 0 := mul_eq_zero_of_isUnit_right hinvW h1
    have h3 : Bd₀ᵀ = 0 := mul_eq_zero_of_isUnit_right hunitAT h2
    have hB0 : Bd₀ = 0 := by simpa using congrArg Matrix.transpose h3
    have hW0 : dtGramian Ad Bd₀ h = 0 := by
      rw [dtGramian_eq_sum_mul_transpose_pow, hB0]; simp
    have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      simpa [hW0] using (dtGramian_mul_inv hnh hctrl).symm
    have hentry := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N ⟨0, hn⟩ ⟨0, hn⟩) h10
    simp at hentry
  exact lt_of_lt_of_le (norm_pos_iff.mpr hM_ne) hle

/-- Pointwise bound on `‖dtThetaBlock ... j‖` by `dtThetaConst * ‖dBd‖` (`paper.tex:1169-1179`). -/
theorem norm_dtThetaBlock_le (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ j : ℕ}
    (hd₀ : d₀ ≤ DM) (hd₀h : d₀ ≤ h) (hj : j < 3 * h) :
    ‖dtThetaBlock Ad Bd₀ dBd h d₀ j‖ ≤ dtThetaConst Ad Bd₀ DM h * ‖dBd‖ := by
  by_cases hj2 : j < 2 * h
  · rw [dtThetaBlock_of_lt Ad Bd₀ dBd hj2, norm_zero]
    exact mul_nonneg (dtThetaConst_nonneg Ad Bd₀ DM h) (norm_nonneg dBd)
  · rw [dtThetaBlock_def, norm_neg]
    have hterm : ∑ r ∈ Finset.Icc (2 * h) j,
          ‖Ad ^ (j - r) * dBd * dtGainBlock Ad Bd₀ h r * Ad ^ (r - d₀ - h)‖ ≤
        (∑ r ∈ Finset.Icc (2 * h) j, ‖Ad ^ (j - r)‖ *
          ‖Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - d₀)‖) *
          ‖dBd‖ := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
      have hpow : Ad ^ (5 * h - r) * Ad ^ (r - d₀ - h) = Ad ^ (4 * h - d₀) := by
        rw [← pow_add]; congr 1; omega
      have hcore : Ad ^ (j - r) * dBd * dtGainBlock Ad Bd₀ h r * Ad ^ (r - d₀ - h) =
          Ad ^ (j - r) * dBd *
            (Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - d₀)) := by
        rw [dtGainBlock_def]; simp only [Matrix.mul_assoc, hpow]
      rw [hcore]
      have h1 := Matrix.l2_opNorm_mul (Ad ^ (j - r) * dBd)
        (Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - d₀))
      have h2 := Matrix.l2_opNorm_mul (Ad ^ (j - r)) dBd
      nlinarith [norm_nonneg
        (Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - d₀))]
    exact (norm_sum_le _ _).trans (hterm.trans (mul_le_mul_of_nonneg_right
      (le_dtThetaConst Ad Bd₀ hd₀ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (norm_nonneg dBd)))

/-- Remark 8 uniform nominal period-map bound `M_d = 1 + max_{d₀ ∈ [0, DM]} ‖F_{d0}(d₀)‖`
(`paper.tex:1221-1228`). -/
noncomputable def dtMd (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (DM h : ℕ) : ℝ :=
  1 + Finset.sup' (Finset.Icc 0 DM) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩⟩
    fun d₀ ↦ ‖dtFd Ad Bd₀ 0 h d₀‖

/-- Defining equation for `dtMd`. -/
theorem dtMd_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (DM h : ℕ) :
    dtMd Ad Bd₀ DM h =
      1 + Finset.sup' (Finset.Icc 0 DM) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩⟩
        fun d₀ ↦ ‖dtFd Ad Bd₀ 0 h d₀‖ := by rfl

/-- Lower bound `1 ≤ dtMd`. -/
theorem one_le_dtMd (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (DM h : ℕ) : 1 ≤ dtMd Ad Bd₀ DM h := by
  have hle := Finset.le_sup' (f := fun d₀ ↦ ‖dtFd Ad Bd₀ 0 h d₀‖)
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩)
  rw [dtMd_def]; linarith [norm_nonneg (dtFd Ad Bd₀ 0 h 0)]

/-- Bound on nominal `dtFd` by `dtMd` for `d₀ ≤ DM`. -/
theorem norm_dtFd_zero_le_dtMd (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    {DM h d₀ : ℕ} (hd₀ : d₀ ≤ DM) : ‖dtFd Ad Bd₀ 0 h d₀‖ ≤ dtMd Ad Bd₀ DM h := by
  have hle := Finset.le_sup' (f := fun j ↦ ‖dtFd Ad Bd₀ 0 h j‖)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd₀⟩)
  rw [dtMd_def]; linarith

/-- Bound on perturbed `dtFd` by `dtMd` when `c_{Θ_d} * ‖dBd‖ ≤ 1` (`paper.tex:1230-1239`). -/
theorem norm_dtFd_le_dtMd (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    {DM h d₀ : ℕ} (hh : 1 ≤ h) (hd₀ : d₀ ≤ DM) (hd₀h : d₀ ≤ h)
    (hdBd : dtThetaConst Ad Bd₀ DM h * ‖dBd‖ ≤ 1) :
    ‖dtFd Ad Bd₀ dBd h d₀‖ ≤ dtMd Ad Bd₀ DM h := by
  have hFd : dtFd Ad Bd₀ dBd h d₀ =
      dtFd Ad Bd₀ 0 h d₀ + dtThetaBlock Ad Bd₀ dBd h d₀ (3 * h - 1) := by
    rw [dtFd_def, dtFd_zero_dBd]
  have hθ := (norm_dtThetaBlock_le Ad Bd₀ dBd hd₀ hd₀h (by omega : 3 * h - 1 < 3 * h)).trans hdBd
  have h0 := Finset.le_sup' (f := fun j ↦ ‖dtFd Ad Bd₀ 0 h j‖)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd₀⟩)
  rw [hFd, dtMd_def]; exact (norm_add_le _ _).trans (by linarith)

/-- Remark 8 computable uniform upper bound `\bar{η}_d` (`paper.tex:1301-1307`). -/
noncomputable def dtEtaBar (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (DM h : ℕ) : ℝ :=
  1 + Finset.sup' (Finset.Icc 0 DM) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩⟩
    fun d₀ ↦ dtEta Ad Bd₀ 0 h d₀

/-- Defining equation for `dtEtaBar`. -/
theorem dtEtaBar_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (DM h : ℕ) :
    dtEtaBar Ad Bd₀ DM h =
      1 + Finset.sup' (Finset.Icc 0 DM) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩⟩
        fun d₀ ↦ dtEta Ad Bd₀ 0 h d₀ := by rfl

/-- Lower bound `1 ≤ dtEtaBar`. -/
theorem one_le_dtEtaBar (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (DM h : ℕ) : 1 ≤ dtEtaBar Ad Bd₀ DM h := by
  have hle := Finset.le_sup' (f := fun d₀ ↦ dtEta Ad Bd₀ 0 h d₀)
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩)
  rw [dtEtaBar_def]; linarith [dtEta_nonneg Ad Bd₀ 0 h 0]

/-- Uniform upper bound `dtEta ≤ dtEtaBar` for `d₀ ≤ DM` and `c_{Θ_d} * ‖dBd‖ ≤ 1`. -/
theorem dtEta_le_dtEtaBar (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    {DM h d₀ : ℕ} (hh : 1 ≤ h) (hd₀ : d₀ ≤ DM) (hd₀h : d₀ ≤ h)
    (hdBd : dtThetaConst Ad Bd₀ DM h * ‖dBd‖ ≤ 1) :
    dtEta Ad Bd₀ dBd h d₀ ≤ dtEtaBar Ad Bd₀ DM h := by
  have hsup : dtEta Ad Bd₀ 0 h d₀ + 1 ≤ dtEtaBar Ad Bd₀ DM h := by
    have hle := Finset.le_sup' (f := fun j ↦ dtEta Ad Bd₀ 0 h j)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd₀⟩)
    rw [dtEtaBar_def]; linarith
  refine dtEta_le Ad Bd₀ dBd hh (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · exact (le_dtEta_wait Ad Bd₀ 0 hr).trans (by linarith)
  · have hact0 := le_dtEta_act Ad Bd₀ 0 (d₀ := d₀) hr
    rw [dtThetaBlock_zero_dBd, norm_zero, add_zero] at hact0
    have hr_lt : r < 3 * h := by rw [Finset.mem_Icc] at hr; omega
    have hθ := (norm_dtThetaBlock_le Ad Bd₀ dBd hd₀ hd₀h hr_lt).trans hdBd
    linarith

/-- Remark 8 computable uniform upper bound `\bar{α}_{d1}` (`paper.tex:1301-1307`). -/
noncomputable def dtAlpha1Bar (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (DM h : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc 0 DM ×ˢ Finset.Icc (2 * h) (3 * h - 1))
    ⟨(0, 2 * h), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    fun p ↦ (∑ i ∈ Finset.range (p.2 + 1), ‖Ad ^ i‖) +
      ∑ i ∈ Finset.Icc (2 * h) p.2,
        ‖Ad ^ (p.2 - i)‖ * (‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹) *
          ‖dtGainBlock Ad Bd₀ h i‖ *
          ∑ s ∈ Finset.range (i - p.1 - h), ‖Ad ^ (i - p.1 - h - 1 - s)‖

/-- Defining equation for `dtAlpha1Bar`. -/
theorem dtAlpha1Bar_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (DM h : ℕ) :
    dtAlpha1Bar Ad Bd₀ DM h =
      Finset.sup' (Finset.Icc 0 DM ×ˢ Finset.Icc (2 * h) (3 * h - 1))
        ⟨(0, 2 * h), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le DM⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
        fun p ↦ (∑ i ∈ Finset.range (p.2 + 1), ‖Ad ^ i‖) +
          ∑ i ∈ Finset.Icc (2 * h) p.2,
            ‖Ad ^ (p.2 - i)‖ * (‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹) *
              ‖dtGainBlock Ad Bd₀ h i‖ *
              ∑ s ∈ Finset.range (i - p.1 - h), ‖Ad ^ (i - p.1 - h - 1 - s)‖ := by rfl

private lemma le_dtAlpha1Bar (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ r : ℕ} (hd₀ : d₀ ≤ DM)
    (hr : r ∈ Finset.Icc (2 * h) (3 * h - 1)) :
    (∑ i ∈ Finset.range (r + 1), ‖Ad ^ i‖) +
      ∑ i ∈ Finset.Icc (2 * h) r,
        ‖Ad ^ (r - i)‖ * (‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹) *
          ‖dtGainBlock Ad Bd₀ h i‖ *
          ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖ ≤
      dtAlpha1Bar Ad Bd₀ DM h := by
  have hmem : (d₀, r) ∈ Finset.Icc 0 DM ×ˢ Finset.Icc (2 * h) (3 * h - 1) :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd₀⟩, hr⟩
  rw [dtAlpha1Bar_def]
  exact Finset.le_sup' (f := fun p : ℕ × ℕ ↦ (∑ i ∈ Finset.range (p.2 + 1), ‖Ad ^ i‖) +
    ∑ i ∈ Finset.Icc (2 * h) p.2,
      ‖Ad ^ (p.2 - i)‖ * (‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹) * ‖dtGainBlock Ad Bd₀ h i‖ *
        ∑ s ∈ Finset.range (i - p.1 - h), ‖Ad ^ (i - p.1 - h - 1 - s)‖) hmem

/-- Lower bound `1 ≤ dtAlpha1Bar` whenever `1 ≤ n` and `1 ≤ h`. -/
theorem one_le_dtAlpha1Bar (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (DM h : ℕ) (hn : 1 ≤ n) (hh : 1 ≤ h) : 1 ≤ dtAlpha1Bar Ad Bd₀ DM h := by
  have h0 : ‖Ad ^ 0‖ ≤ ∑ i ∈ Finset.range (2 * h + 1), ‖Ad ^ i‖ :=
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (Ad ^ i)) (Finset.mem_range.mpr (Nat.succ_pos _))
  have h1 : (1 : ℝ) = ‖Ad ^ 0‖ := by rw [pow_zero, l2_opNorm_one_eq_one hn]
  have hc := dtThetaConst_nonneg Ad Bd₀ DM h
  have hnn : 0 ≤ ∑ i ∈ Finset.Icc (2 * h) (2 * h),
      ‖Ad ^ (2 * h - i)‖ * (‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹) * ‖dtGainBlock Ad Bd₀ h i‖ *
        ∑ s ∈ Finset.range (i - 0 - h), ‖Ad ^ (i - 0 - h - 1 - s)‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [le_dtAlpha1Bar Ad Bd₀ (Nat.zero_le DM)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 2 * h ∈ Finset.Icc (2 * h) (3 * h - 1))]

/-- Uniform upper bound `dtAlpha1 ≤ dtAlpha1Bar` for `d₀ ≤ DM` and
`‖dBd‖ ≤ (dtThetaConst Ad Bd₀ DM h)⁻¹`. -/
theorem dtAlpha1_le_dtAlpha1Bar (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ : ℕ} (hh : 1 ≤ h) (hd₀ : d₀ ≤ DM)
    (hdBd : ‖dBd‖ ≤ (dtThetaConst Ad Bd₀ DM h)⁻¹) :
    dtAlpha1 Ad Bd₀ (Bd₀ + dBd) h d₀ ≤ dtAlpha1Bar Ad Bd₀ DM h := by
  refine dtAlpha1_le Ad Bd₀ (Bd₀ + dBd) hh fun r hr ↦ ?_
  have hB : ‖Bd₀ + dBd‖ ≤ ‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹ := by
    calc ‖Bd₀ + dBd‖ ≤ ‖Bd₀‖ + ‖dBd‖ := norm_add_le Bd₀ dBd
      _ ≤ ‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹ := by gcongr
  have hsum : ∑ i ∈ Finset.Icc (2 * h) r,
        ‖Ad ^ (r - i) * (Bd₀ + dBd) * dtGainBlock Ad Bd₀ h i‖ *
          ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖ ≤
      ∑ i ∈ Finset.Icc (2 * h) r,
        ‖Ad ^ (r - i)‖ * (‖Bd₀‖ + (dtThetaConst Ad Bd₀ DM h)⁻¹) * ‖dtGainBlock Ad Bd₀ h i‖ *
          ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖ := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) (norm_nonneg _))
  exact (add_le_add le_rfl hsum).trans (le_dtAlpha1Bar Ad Bd₀ hd₀ hr)

private lemma norm_add_pow_sub_pow_le {R : Type*} [NormedRing R] (F₀ E : R) {C : ℝ}
    (hC1 : 1 ≤ C) (hF₀ : ‖F₀‖ ≤ C) (hFE : ‖F₀ + E‖ ≤ C) :
    ∀ k : ℕ, 1 ≤ k → ‖(F₀ + E) ^ k - F₀ ^ k‖ ≤ (k : ℝ) * C ^ (k - 1) * ‖E‖
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := norm_add_pow_sub_pow_le F₀ E hC1 hF₀ hFE (k + 1) (by omega)
    have hsplit : (F₀ + E) ^ (k + 2) - F₀ ^ (k + 2) =
        (F₀ + E) * ((F₀ + E) ^ (k + 1) - F₀ ^ (k + 1)) + E * F₀ ^ (k + 1) := by
      rw [pow_succ' (F₀ + E) (k + 1), pow_succ' F₀ (k + 1)]; noncomm_ring
    have h1 : ‖(F₀ + E) * ((F₀ + E) ^ (k + 1) - F₀ ^ (k + 1))‖ ≤
        C * (((k + 1 : ℕ) : ℝ) * C ^ k * ‖E‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hFE ih (norm_nonneg _) (by positivity))
    have h2 : ‖E * F₀ ^ (k + 1)‖ ≤ ‖E‖ * C ^ (k + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_pow_le' F₀ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg F₀) hF₀ (k + 1)))
        (norm_nonneg E))
    rw [hsplit]; refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast; rw [pow_succ' C k]; ring

private lemma norm_mat_pow_le_of_pow_qd_le {F : Matrix (Fin n) (Fin n) ℝ} {qd : ℕ}
    (hn : 1 ≤ n) (hqd : 1 ≤ qd) {q C : ℝ} (hq : 0 ≤ q) (hFqd : ‖F ^ qd‖ ≤ q) (hC1 : 1 ≤ C)
    (hFC : ‖F‖ ≤ C) (k : ℕ) : ‖F ^ k‖ ≤ q ^ (k / qd) * C ^ (qd - 1) := by
  have hdiv : F ^ k = (F ^ qd) ^ (k / qd) * F ^ (k % qd) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h1 : ‖(F ^ qd) ^ (k / qd)‖ ≤ q ^ (k / qd) := by
    rcases Nat.eq_zero_or_pos (k / qd) with h0 | hpos
    · simp only [h0, pow_zero]; exact (l2_opNorm_one_eq_one hn).le
    · exact (norm_pow_le' (F ^ qd) hpos).trans (pow_le_pow_left₀ (norm_nonneg _) hFqd (k / qd))
  have h2 : ‖F ^ (k % qd)‖ ≤ C ^ (qd - 1) := by
    rcases Nat.eq_zero_or_pos (k % qd) with h0 | hpos
    · simp only [h0, pow_zero]; exact (l2_opNorm_one_eq_one hn).le.trans (one_le_pow₀ hC1)
    · exact ((norm_pow_le' F hpos).trans (pow_le_pow_left₀ (norm_nonneg F) hFC (k % qd))).trans
        (pow_le_pow_right₀ hC1 (Nat.le_pred_of_lt (Nat.mod_lt k (by omega))))
  rw [hdiv]; exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hq _))

private lemma sum_mat_range_pow_le_of_pow_qd_le {F : Matrix (Fin n) (Fin n) ℝ} {qd : ℕ}
    (hn : 1 ≤ n) (hqd : 1 ≤ qd) {C : ℝ} (hFqd : ‖F ^ qd‖ ≤ 1 / 2) (hC1 : 1 ≤ C)
    (hFC : ‖F‖ ≤ C) (N : ℕ) :
    ∑ i ∈ Finset.range N, ‖F ^ i‖ ≤ 2 * ∑ j ∈ Finset.range qd, C ^ j := by
  have hblock : ∀ M : ℕ, ∑ i ∈ Finset.range (qd * M), ‖F ^ i‖ =
      ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range qd, ‖F ^ (qd * m + r)‖ := by
    intro M; induction M with
    | zero => simp
    | succ M ih => rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
  have hsub : ∑ i ∈ Finset.range N, ‖F ^ i‖ ≤ ∑ i ∈ Finset.range (qd * N), ‖F ^ i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_left N (by omega)))
      fun _ _ _ ↦ norm_nonneg _
  have hnorm_r : ∀ r : ℕ, ‖F ^ r‖ ≤ C ^ r := fun r ↦ by
    cases r with
    | zero => simp [l2_opNorm_one_eq_one hn]
    | succ r =>
      exact (norm_pow_le' F (Nat.succ_pos r)).trans (pow_le_pow_left₀ (norm_nonneg _) hFC _)
  have hinner : ∀ m ∈ Finset.range N,
      ∑ r ∈ Finset.range qd, ‖F ^ (qd * m + r)‖ ≤
        (1 / 2 : ℝ) ^ m * ∑ r ∈ Finset.range qd, C ^ r := by
    intro m _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_; rw [pow_add, pow_mul]
    have hpow_m : ‖(F ^ qd) ^ m‖ ≤ (1 / 2 : ℝ) ^ m := by
      cases m with
      | zero => simp [l2_opNorm_one_eq_one hn]
      | succ m =>
        exact (norm_pow_le' (F ^ qd) (Nat.succ_pos m)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hFqd _)
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hpow_m (hnorm_r r) (norm_nonneg _)
      (by positivity))
  have hgeom : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m ≤ 2 := by
    have hsum := (summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)] at hsum
    linarith
  exact ((hsub.trans_eq (hblock N)).trans (Finset.sum_le_sum hinner)).trans (by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans_eq
      (by rw [mul_comm]))

private lemma remark8_D_pos {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {DM h : ℕ}
    (hqd : 1 ≤ qd) (hn : 1 ≤ n) (hh : 1 ≤ h) :
    0 < 2 * dtEtaBar Ad Bd₀ DM h * dtAlpha1Bar Ad Bd₀ DM h *
        (∑ j ∈ Finset.range qd, dtMd Ad Bd₀ DM h ^ j) +
      ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ + dtAlpha1Bar Ad Bd₀ DM h := by
  have hM := one_le_dtMd Ad Bd₀ DM h
  have hη := one_le_dtEtaBar Ad Bd₀ DM h
  have hα := one_le_dtAlpha1Bar Ad Bd₀ DM h hn hh
  have hS : 1 ≤ ∑ j ∈ Finset.range qd, dtMd Ad Bd₀ DM h ^ j :=
    (pow_zero (dtMd Ad Bd₀ DM h)).symm.le.trans
      (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hqd))
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hη hα) hS
  have hA : 0 ≤ ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

private lemma remark8_linear_bound {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {DM h d₀ : ℕ} {εd fd₀ : ℝ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hε_lt : εd < 1 / (2 * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) * dtThetaConst Ad Bd₀ DM h))
    (hfd₀_nn : 0 ≤ fd₀) (dBd : Matrix (Fin n) (Fin m) ℝ) (hdBd : ‖dBd‖ ≤ εd) :
    ‖dtFd Ad Bd₀ dBd h d₀ ^ qd‖ < 1 / 2 ∧
    Summable (fun i : ℕ ↦ ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) ∧
    ∀ l : ℕ, qd ≤ l →
      dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ l ≤
        dtEtaBar Ad Bd₀ DM h * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (2 * qd - 2) *
          dtThetaConst Ad Bd₀ DM h * εd +
        (2 * dtEtaBar Ad Bd₀ DM h * dtAlpha1Bar Ad Bd₀ DM h *
            (∑ j ∈ Finset.range qd, dtMd Ad Bd₀ DM h ^ j) +
          ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ + dtAlpha1Bar Ad Bd₀ DM h) * fd₀ := by
  obtain ⟨hqd, hn⟩ := hass.pos_index
  obtain ⟨_, _, hAqd, _⟩ := (dtNominalAssump_iff qd Ad Bd₀).mp hass
  have hh1 : 1 ≤ h := hn.trans (le_trans (le_max_right DM n) hh)
  have hd₀h : d₀ ≤ h := hd₀.trans (le_trans (le_max_left DM n) hh)
  have hcΘ_pos : 0 < dtThetaConst Ad Bd₀ DM h := dtThetaConst_pos hass hh
  have hM_one : 1 ≤ dtMd Ad Bd₀ DM h := one_le_dtMd Ad Bd₀ DM h
  have hε_cΘ : εd < (dtThetaConst Ad Bd₀ DM h)⁻¹ := by
    have hden1 : 1 ≤ 2 * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) := by
      have : (1 : ℝ) ≤ qd := by exact_mod_cast hqd
      nlinarith [one_le_pow₀ (n := qd - 1) hM_one]
    exact hε_lt.trans_le ((one_div_le_one_div_of_le hcΘ_pos
      (le_mul_of_one_le_left hcΘ_pos.le hden1)).trans_eq (one_div _))
  have hcΘ_dBd : dtThetaConst Ad Bd₀ DM h * ‖dBd‖ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hdBd.trans hε_cΘ.le) hcΘ_pos.le
    exact h1.trans_eq (mul_inv_cancel₀ hcΘ_pos.ne')
  let F₀ := dtFd Ad Bd₀ 0 h d₀
  have hFd_eq : dtFd Ad Bd₀ dBd h d₀ = F₀ + dtThetaBlock Ad Bd₀ dBd h d₀ (3 * h - 1) := by
    dsimp only [F₀]; rw [dtFd_def, dtFd_zero_dBd]
  have hFd_le := norm_dtFd_le_dtMd Ad Bd₀ dBd hh1 hd₀ hd₀h hcΘ_dBd
  have hE_le := norm_dtThetaBlock_le Ad Bd₀ dBd hd₀ hd₀h (by omega : 3 * h - 1 < 3 * h)
  have hFqd_le : ‖dtFd Ad Bd₀ dBd h d₀ ^ qd‖ ≤
      (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) * dtThetaConst Ad Bd₀ DM h * εd := by
    have hdiff := norm_add_pow_sub_pow_le F₀ _ hM_one (norm_dtFd_zero_le_dtMd Ad Bd₀ hd₀)
      (by rwa [← hFd_eq]) qd hqd
    rw [← hFd_eq, dtFd_zero_dBd_pow_eq_zero Bd₀ hAqd le_rfl, sub_zero] at hdiff
    have h1 := mul_le_mul_of_nonneg_left
      (hE_le.trans (mul_le_mul_of_nonneg_left hdBd hcΘ_pos.le))
      (by positivity : 0 ≤ (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1))
    exact hdiff.trans (h1.trans_eq (by ring))
  have hFqd_lt : ‖dtFd Ad Bd₀ dBd h d₀ ^ qd‖ < 1 / 2 := by
    have hden_pos : 0 < 2 * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) * dtThetaConst Ad Bd₀ DM h :=
      by positivity
    linarith [(lt_div_iff₀ hden_pos).mp hε_lt]
  have hsum_bound := sum_mat_range_pow_le_of_pow_qd_le (F := dtFd Ad Bd₀ dBd h d₀)
    hn hqd hFqd_lt.le hM_one hFd_le
  refine ⟨hFqd_lt, summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_bound, fun l hl ↦ ?_⟩
  have hη_le := dtEta_le_dtEtaBar Ad Bd₀ dBd hh1 hd₀ hd₀h hcΘ_dBd
  have hα1_le := dtAlpha1_le_dtAlpha1Bar Ad Bd₀ dBd hh1 hd₀ (hdBd.trans hε_cΘ.le)
  have hsSup_le : sSup ((fun k : ℕ ↦ ∑ i ∈ Finset.range k,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) ≤
      2 * ∑ j ∈ Finset.range qd, dtMd Ad Bd₀ DM h ^ j :=
    csSup_le ⟨_, ⟨0, Set.mem_univ 0, rfl⟩⟩ fun _ ⟨k, _, hk_eq⟩ ↦ hk_eq ▸ hsum_bound k
  have hsSup_nn : 0 ≤ sSup ((fun k : ℕ ↦ ∑ i ∈ Finset.range k,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hη_nn : 0 ≤ dtEtaBar Ad Bd₀ DM h := (one_le_dtEtaBar Ad Bd₀ DM h).trans' zero_le_one
  have hα_nn : 0 ≤ dtAlpha1Bar Ad Bd₀ DM h :=
    zero_le_one.trans (one_le_dtAlpha1Bar Ad Bd₀ DM h hn hh1)
  have hρ1_le : dtRho1 Ad Bd₀ (Bd₀ + dBd) dBd h d₀ ≤
      2 * dtEtaBar Ad Bd₀ DM h * dtAlpha1Bar Ad Bd₀ DM h *
          (∑ j ∈ Finset.range qd, dtMd Ad Bd₀ DM h ^ j) +
        ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ + dtAlpha1Bar Ad Bd₀ DM h := by
    rw [dtRho1_def]
    have h1 := mul_le_mul (mul_le_mul hη_le hα1_le (dtAlpha1_nonneg _ _ _ _ _) hη_nn)
      hsSup_le hsSup_nn (mul_nonneg hη_nn hα_nn)
    linarith
  have hρ0_le : dtRho0 Ad Bd₀ dBd h d₀ l ≤
      dtEtaBar Ad Bd₀ DM h * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (2 * qd - 2) *
        dtThetaConst Ad Bd₀ DM h * εd := by
    rw [dtRho0_def]
    have hdiv_ge : 1 ≤ l / qd := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hl)
    have hFl := norm_mat_pow_le_of_pow_qd_le (F := dtFd Ad Bd₀ dBd h d₀) hn hqd
      (norm_nonneg _) le_rfl hM_one hFd_le l
    have hpow_le : ‖dtFd Ad Bd₀ dBd h d₀ ^ qd‖ ^ (l / qd) ≤ ‖dtFd Ad Bd₀ dBd h d₀ ^ qd‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg _) (by linarith) hdiv_ge
    have hpow_M : dtMd Ad Bd₀ DM h ^ (qd - 1) * dtMd Ad Bd₀ DM h ^ (qd - 1) =
        dtMd Ad Bd₀ DM h ^ (2 * qd - 2) := by rw [← pow_add]; congr 1; omega
    have hFl' : ‖dtFd Ad Bd₀ dBd h d₀ ^ l‖ ≤
        (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (2 * qd - 2) * dtThetaConst Ad Bd₀ DM h * εd := by
      have h1 := (hFl.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))).trans
        (mul_le_mul_of_nonneg_right hFqd_le (by positivity))
      exact h1.trans_eq (by rw [← hpow_M]; ring)
    exact (mul_le_mul hη_le hFl' (norm_nonneg _) hη_nn).trans_eq (by ring)
  rw [dtRho_def]; exact add_le_add hρ0_le (mul_le_mul_of_nonneg_right hρ1_le hfd₀_nn)

private lemma dtRho_pos_of_pos_fd0 {n m : ℕ} (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) {h d₀ l : ℕ} {fd₀ : ℝ}
    (hn : 1 ≤ n) (hh : 1 ≤ h) (hfd₀ : 0 < fd₀) :
    0 < dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ l := by
  have hα1 := one_le_dtAlpha1 Ad Bd₀ (Bd₀ + dBd) (d₀ := d₀) hn hh
  have hsSup_nn : 0 ≤ sSup ((fun k : ℕ ↦ ∑ i ∈ Finset.range k,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hρ1_pos : 0 < dtRho1 Ad Bd₀ (Bd₀ + dBd) dBd h d₀ := by
    rw [dtRho1_def]
    have h1 := mul_nonneg (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀)
      (dtAlpha1_nonneg Ad Bd₀ (Bd₀ + dBd) h d₀)) hsSup_nn
    linarith [Finset.sum_nonneg (s := Finset.range (3 * h)) fun i _ ↦ norm_nonneg (Ad ^ i)]
  rw [dtRho_def]
  exact add_pos_of_nonneg_of_pos (dtRho0_nonneg Ad Bd₀ dBd h d₀ l) (mul_pos hρ1_pos hfd₀)

/-- **Remark 8 (`paper.tex:1334-1386`)**: Under Assumption 3 (`DtNominalAssump qd Ad Bd₀`) and
`max DM n ≤ h`, the explicit computable bounds on `εd` and `fd₀` guarantee `‖dtFd ^ qd‖ < 1 / 2`,
geometric summability of `‖dtFd ^ i‖`, and `dtRho l < 1` uniformly for all `d₀ ≤ DM`,
`‖dBd‖ ≤ εd`, and `l ≥ qd`. -/
theorem remark8_sufficient_bounds {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {DM h : ℕ} {εd fd₀ : ℝ}
    (hass : DtNominalAssump qd Ad Bd₀) (hh : max DM n ≤ h)
    (hε_lt : εd < min
      (1 / (2 * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) * dtThetaConst Ad Bd₀ DM h))
      (1 / (dtEtaBar Ad Bd₀ DM h * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (2 * qd - 2) *
        dtThetaConst Ad Bd₀ DM h)))
    (hfd₀_nn : 0 ≤ fd₀)
    (hfd₀_lt : fd₀ <
      (1 - dtEtaBar Ad Bd₀ DM h * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (2 * qd - 2) *
        dtThetaConst Ad Bd₀ DM h * εd) /
        (2 * dtEtaBar Ad Bd₀ DM h * dtAlpha1Bar Ad Bd₀ DM h *
            (∑ j ∈ Finset.range qd, dtMd Ad Bd₀ DM h ^ j) +
          ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ + dtAlpha1Bar Ad Bd₀ DM h)) :
    ∀ {d₀ : ℕ} (dBd : Matrix (Fin n) (Fin m) ℝ), d₀ ≤ DM → ‖dBd‖ ≤ εd →
      ‖dtFd Ad Bd₀ dBd h d₀ ^ qd‖ < 1 / 2 ∧
      Summable (fun i : ℕ ↦ ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) ∧
      ∀ l : ℕ, qd ≤ l → dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ l < 1 := by
  obtain ⟨hqd, hn⟩ := hass.pos_index
  have hD_pos := remark8_D_pos (Ad := Ad) (Bd₀ := Bd₀) (DM := DM) hqd hn
    (hn.trans (le_trans (le_max_right DM n) hh))
  intro d₀ dBd hd₀ hdBd
  have hlin := remark8_linear_bound hass hd₀ hh (hε_lt.trans_le (min_le_left _ _)) hfd₀_nn
    dBd hdBd
  refine ⟨hlin.1, hlin.2.1, fun l hl ↦ ?_⟩
  linarith [hlin.2.2 l hl, (lt_div_iff₀ hD_pos).mp hfd₀_lt]

private lemma remark8_exists_target {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    {target : ℝ} (htarget_pos : 0 < target) :
    ∃ εd₀ > 0, ∃ fd₀_max > 0,
      ∀ (dBd : Matrix (Fin n) (Fin m) ℝ) (fd₀ : ℝ),
        ‖dBd‖ ≤ εd₀ → 0 < fd₀ → fd₀ ≤ fd₀_max →
          Summable (fun i : ℕ ↦ ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) ∧
          ∀ l : ℕ, qd ≤ l →
            0 < dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ l ∧
            dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ l ≤ target := by
  obtain ⟨hqd, hn⟩ := hass.pos_index
  have hh1 : 1 ≤ h := hn.trans (le_trans (le_max_right DM n) hh)
  have hcΘ_pos : 0 < dtThetaConst Ad Bd₀ DM h := dtThetaConst_pos hass hh
  have hM_one : 1 ≤ dtMd Ad Bd₀ DM h := one_le_dtMd Ad Bd₀ DM h
  have hη_one : 1 ≤ dtEtaBar Ad Bd₀ DM h := one_le_dtEtaBar Ad Bd₀ DM h
  let Kε : ℝ := dtEtaBar Ad Bd₀ DM h * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (2 * qd - 2) *
    dtThetaConst Ad Bd₀ DM h
  have hKε_pos : 0 < Kε := by positivity
  let D : ℝ := 2 * dtEtaBar Ad Bd₀ DM h * dtAlpha1Bar Ad Bd₀ DM h *
      (∑ j ∈ Finset.range qd, dtMd Ad Bd₀ DM h ^ j) +
    ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ + dtAlpha1Bar Ad Bd₀ DM h
  have hD_pos : 0 < D := remark8_D_pos hqd hn hh1
  let ε₀ := 1 / (4 * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) * dtThetaConst Ad Bd₀ DM h)
  let εd₀ : ℝ := min ε₀ (target / (2 * Kε))
  let fd₀_max : ℝ := target / (2 * D)
  have hε_lt : εd₀ < 1 / (2 * (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) *
      dtThetaConst Ad Bd₀ DM h) := by
    refine (min_le_left _ _).trans_lt ?_
    dsimp only [ε₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (qd : ℝ) * dtMd Ad Bd₀ DM h ^ (qd - 1) * dtThetaConst Ad Bd₀ DM h := by positivity
    linarith
  refine ⟨εd₀, lt_min (div_pos one_pos (by positivity)) (div_pos htarget_pos (by positivity)),
    fd₀_max, div_pos htarget_pos (by positivity), fun dBd fd₀ hdBd hfd₀_pos hfd₀_le ↦ ?_⟩
  have hlin := remark8_linear_bound hass hd₀ hh hε_lt hfd₀_pos.le dBd hdBd
  refine ⟨hlin.2.1, fun l hl ↦ ⟨dtRho_pos_of_pos_fd0 Ad Bd₀ dBd hn hh1 hfd₀_pos, ?_⟩⟩
  have hKε_prod : Kε * εd₀ ≤ target / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hKε_pos.le).trans
      (by field_simp [hKε_pos.ne']; rfl)
  have hD_prod : D * fd₀ ≤ target / 2 :=
    (mul_le_mul_of_nonneg_left hfd₀_le hD_pos.le).trans
      (by dsimp only [fd₀_max]; field_simp [hD_pos.ne']; rfl)
  exact (hlin.2.2 l hl).trans (by dsimp only [Kε, D] at hKε_prod hD_prod; linarith)

/-- Existence of positive perturbation thresholds `εd₀ > 0` and `fd₀_max > 0` under Assumption 3
ensuring geometric summability of `‖dtFd ^ i‖` and `dtRho l ∈ (0, 1 / 2]` for `l ≥ qd`. -/
theorem remark8_exists_small_thresholds {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h) :
    ∃ εd₀ > 0, ∃ fd₀_max > 0,
      ∀ (dBd : Matrix (Fin n) (Fin m) ℝ) (fd₀ : ℝ),
        ‖dBd‖ ≤ εd₀ → 0 < fd₀ → fd₀ ≤ fd₀_max →
          Summable (fun i : ℕ ↦ ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) ∧
          ∀ l : ℕ, qd ≤ l →
            0 < dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ l ∧
            dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ l ≤ 1 / 2 :=
  remark8_exists_target Bd₀ hass hd₀ hh (by norm_num)

/-- Almost fixed-time decay-rate divergence (`paper.tex:1419-1424`): for any target rate `R`,
sufficiently small positive uncertainty bounds `εd₀ > 0` and `fd₀_max > 0` force
`0 < dtRho ... qd < 1` and `R ≤ -Real.log (dtRho ... qd) / (3 * (qd + 1) * h)`. -/
theorem remark8_decay_rate_tendsto_atTop {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h) (R : ℝ) :
    ∃ εd₀ > 0, ∃ fd₀_max > 0,
      ∀ (dBd : Matrix (Fin n) (Fin m) ℝ) (fd₀ : ℝ),
        ‖dBd‖ ≤ εd₀ → 0 < fd₀ → fd₀ ≤ fd₀_max →
          0 < dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd ∧
          dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd < 1 ∧
          R ≤ -Real.log (dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) /
            ((3 * (qd + 1) * h : ℕ) : ℝ) := by
  obtain ⟨hqd, hn⟩ := hass.pos_index
  have hh1 : 1 ≤ h := hn.trans (le_trans (le_max_right DM n) hh)
  let W : ℝ := ((3 * (qd + 1) * h : ℕ) : ℝ)
  have hW_pos : 0 < W := by dsimp only [W]; positivity
  let target : ℝ := Real.exp (-max R 1 * W)
  have htarget_lt_one : target < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [le_max_right R 1])
  obtain ⟨εd₀, hε_pos, fd₀_max, hfd_pos, hspec⟩ :=
    remark8_exists_target Bd₀ hass hd₀ hh (Real.exp_pos _)
  refine ⟨εd₀, hε_pos, fd₀_max, hfd_pos, fun dBd fd₀ hdBd hfd₀_pos hfd₀_le ↦ ?_⟩
  obtain ⟨hρ_pos, hρ_le⟩ := (hspec dBd fd₀ hdBd hfd₀_pos hfd₀_le).2 qd le_rfl
  have hlog : Real.log (dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) ≤ -max R 1 * W :=
    (Real.log_le_log hρ_pos hρ_le).trans_eq (Real.log_exp _)
  refine ⟨hρ_pos, hρ_le.trans_lt htarget_lt_one, ?_⟩
  rw [le_div_iff₀ hW_pos]; nlinarith [le_max_left R 1]

end Remark8SmallGain

section AppendixA2StepBounds
variable {n m : ℕ}

private lemma sum_matMulVec {p q : ℕ} (S : Finset ℕ) (M : ℕ → Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    (∑ i ∈ S, matMulVec (M i) v) = matMulVec (∑ i ∈ S, M i) v := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, add_matMulVec]

private lemma sum_Icc_rev_norm (Ad : Matrix (Fin n) (Fin n) ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, ‖Ad ^ (b - i)‖ = ∑ j ∈ Finset.range (b - a + 1), ‖Ad ^ j‖ :=
  Finset.sum_bij' (fun i _ ↦ b - i) (fun j _ ↦ b - j)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; exact ⟨by omega, by omega⟩))
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; omega) (fun _ _ ↦ rfl)

/-- Combined nonlinear perturbation and process disturbance `λ_{d1}(k) = fd(k, x(k)) + wd₁(k)`
(`paper.tex:1942`). -/
def dtLambda1 (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  fd k (x k) + wd₁ k

/-- Defining equation for `dtLambda1`. -/
theorem dtLambda1_def (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dtLambda1 fd wd₁ x k = fd k (x k) + wd₁ k := by rfl

/-- Pointwise norm bound on `dtLambda1` under sector and disturbance bounds. -/
theorem norm_dtLambda1_le {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)} {fd₀ wd₁Max : ℝ} {k : ℕ}
    (hfd : ‖fd k (x k)‖ ≤ fd₀ * ‖x k‖) (hwd₁ : ‖wd₁ k‖ ≤ wd₁Max) :
    ‖dtLambda1 fd wd₁ x k‖ ≤ fd₀ * ‖x k‖ + wd₁Max := by
  rw [dtLambda1_def]; exact (norm_add_le _ _).trans (add_le_add hfd hwd₁)

/-- **Appendix A2 (`\label{x_k11}`, `paper.tex:1952-1959`)**: On the waiting subinterval
`k ∈ [3 * h * l, 3 * h * l + 2 * h - 1]`, `u = 0` and `x (k + 1)` evolves purely under `Ad`
and `dtLambda1`. -/
theorem dtSol_eq_waiting {Ad : Matrix (Fin n) (Fin n) ℝ} {Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ y x : ℕ → EuclideanSpace ℝ (Fin n)} {h l k : ℕ} (hh : 0 < h)
    (hx : IsDtSol Ad Bd (dtControl Ad Bd₀ h y) fd wd₁ x)
    (hk : k ∈ Finset.Icc (3 * h * l) (3 * h * l + 2 * h - 1)) :
    x (k + 1) = matMulVec (Ad ^ (k + 1 - 3 * h * l)) (x (3 * h * l)) +
      ∑ i ∈ Finset.Icc (3 * h * l) k, matMulVec (Ad ^ (k - i)) (dtLambda1 fd wd₁ x i) := by
  have hk_bounds := Finset.mem_Icc.mp hk
  rw [hx.eq_sum_succ hk_bounds.1]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_bounds := Finset.mem_Icc.mp hi
  rw [dtControl_eq_zero_of_mem Ad Bd₀ y hh (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩),
    matMulVec_zero, zero_add, dtLambda1_def]

/-- Waiting-interval formula for `x m` at any `m ∈ [3 * h * l, 3 * h * l + 2 * h]`. -/
theorem dtSol_eq_waiting_of_le {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ y x : ℕ → EuclideanSpace ℝ (Fin n)} {h l m : ℕ} (hh : 0 < h)
    (hx : IsDtSol Ad Bd (dtControl Ad Bd₀ h y) fd wd₁ x)
    (hm₁ : 3 * h * l ≤ m) (hm₂ : m ≤ 3 * h * l + 2 * h) :
    x m = matMulVec (Ad ^ (m - 3 * h * l)) (x (3 * h * l)) +
      ∑ i ∈ Finset.Ico (3 * h * l) m,
        matMulVec (Ad ^ (m - 1 - i)) (dtLambda1 fd wd₁ x i) := by
  rw [hx.eq_sum hm₁]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_bounds := Finset.mem_Ico.mp hi
  rw [dtControl_eq_zero_of_mem Ad Bd₀ y hh (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩),
    matMulVec_zero, zero_add, dtLambda1_def]

/-- Combined disturbance input `Π_{dw}(k)` over `[3 * h * l, k]` on the excitation subinterval
`k ∈ [3 * h * l + 2 * h, 3 * h * l + 3 * h - 1]` (`paper.tex:1985-2008`). -/
noncomputable def dtPiW (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)) (d : ℕ → ℕ) (h l k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (∑ i ∈ Finset.Icc (3 * h * l) k, matMulVec (Ad ^ (k - i)) (dtLambda1 fd wd₁ x i)) -
    (∑ i' ∈ Finset.Icc (2 * h) (k - 3 * h * l),
      matMulVec (Ad ^ (k - 3 * h * l - i') * Bd * dtGainBlock Ad Bd₀ h i')
        (∑ s' ∈ Finset.range (i' - h - d (3 * h * l + i' - h)),
          matMulVec (Ad ^ (i' - h - d (3 * h * l + i' - h) - 1 - s'))
            (dtLambda1 fd wd₁ x (3 * h * l + s')))) -
    (∑ i' ∈ Finset.Icc (2 * h) (k - 3 * h * l),
      matMulVec (Ad ^ (k - 3 * h * l - i') * Bd * dtGainBlock Ad Bd₀ h i')
        (wd₂ (3 * h * l + i' - h)))

/-- Defining equation for `dtPiW`. -/
theorem dtPiW_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)) (d : ℕ → ℕ) (h l k : ℕ) :
    dtPiW Ad Bd₀ Bd fd wd₁ wd₂ x d h l k =
      (∑ i ∈ Finset.Icc (3 * h * l) k, matMulVec (Ad ^ (k - i)) (dtLambda1 fd wd₁ x i)) -
        (∑ i' ∈ Finset.Icc (2 * h) (k - 3 * h * l),
          matMulVec (Ad ^ (k - 3 * h * l - i') * Bd * dtGainBlock Ad Bd₀ h i')
            (∑ s' ∈ Finset.range (i' - h - d (3 * h * l + i' - h)),
              matMulVec (Ad ^ (i' - h - d (3 * h * l + i' - h) - 1 - s'))
                (dtLambda1 fd wd₁ x (3 * h * l + s')))) -
        (∑ i' ∈ Finset.Icc (2 * h) (k - 3 * h * l),
          matMulVec (Ad ^ (k - 3 * h * l - i') * Bd * dtGainBlock Ad Bd₀ h i')
            (wd₂ (3 * h * l + i' - h))) := by rfl

/-- **Appendix A2 (`paper.tex:2009-2020`)**: Local-window disturbance bound on `‖dtPiW ... k‖`. -/
theorem norm_dtPiW_le (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)) {d : ℕ → ℕ} {h d₀ l k : ℕ} {wd₂Max : ℝ}
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hwd₂ : ∀ j ∈ Finset.Icc (3 * h * l) k, ‖wd₂ j‖ ≤ wd₂Max) (hwd₂Max : 0 ≤ wd₂Max)
    (hd_sum : ∀ (j m : ℕ), 2 * h ≤ m →
      ∑ s' ∈ Finset.range (m - h - d j), ‖Ad ^ (m - h - d j - 1 - s')‖ ≤
        ∑ s' ∈ Finset.range (m - d₀ - h), ‖Ad ^ (m - d₀ - h - 1 - s')‖)
    (hk : k ∈ Finset.Icc (3 * h * l + 2 * h) (3 * h * l + 3 * h - 1)) :
    ‖dtPiW Ad Bd₀ Bd fd wd₁ wd₂ x d h l k‖ ≤
      dtAlpha1 Ad Bd₀ Bd h d₀ * dtIntervalSup (dtLambda1 fd wd₁ x) (3 * h * l) k +
        dtAlpha2 Ad Bd₀ Bd h * wd₂Max := by
  have hk_bounds := Finset.mem_Icc.mp hk
  let r : ℕ := k - 3 * h * l
  have hr_mem : r ∈ Finset.Icc (2 * h) (3 * h - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let lam := dtLambda1 fd wd₁ x
  let Mlam := dtIntervalSup lam (3 * h * l) k
  have hMlam_nn : 0 ≤ Mlam := dtIntervalSup_nonneg _ _ _
  let G : ℕ → Matrix (Fin n) (Fin n) ℝ := fun i' ↦ Ad ^ (r - i') * Bd * dtGainBlock Ad Bd₀ h i'
  let deff : ℕ → ℕ := fun i' ↦ i' - h - d (3 * h * l + i' - h)
  rw [dtPiW_def, show k - 3 * h * l = r from rfl]
  let S1 := ∑ i ∈ Finset.Icc (3 * h * l) k, matMulVec (Ad ^ (k - i)) (lam i)
  let S2 := ∑ i' ∈ Finset.Icc (2 * h) r,
    matMulVec (G i') (∑ s' ∈ Finset.range (deff i'), matMulVec (Ad ^ (deff i' - 1 -
      s')) (lam (3 * h * l + s')))
  let S3 := ∑ i' ∈ Finset.Icc (2 * h) r, matMulVec (G i') (wd₂ (3 * h * l + i' - h))
  have h1 : ‖S1‖ ≤ (∑ j ∈ Finset.range (r + 1), ‖Ad ^ j‖) * Mlam := by
    have hsum1 : ∑ i ∈ Finset.Icc (3 * h * l) k, ‖matMulVec (Ad ^ (k - i)) (lam i)‖ ≤
        ∑ i ∈ Finset.Icc (3 * h * l) k, ‖Ad ^ (k - i)‖ * Mlam :=
      Finset.sum_le_sum fun i hi ↦ (norm_matMulVec_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_le_dtIntervalSup _ hi) (norm_nonneg _))
    rw [← Finset.sum_mul, sum_Icc_rev_norm Ad (by omega : 3 * h * l ≤ k),
      show k - 3 * h * l = r from rfl] at hsum1
    exact (norm_sum_le _ _).trans hsum1
  have h2 : ‖S2‖ ≤ (∑ i' ∈ Finset.Icc (2 * h) r, ‖G i'‖ *
        ∑ s' ∈ Finset.range (i' - d₀ - h), ‖Ad ^ (i' - d₀ - h - 1 - s')‖) * Mlam := by
    have hsum_i' : ∑ i' ∈ Finset.Icc (2 * h) r,
          ‖matMulVec (G i') (∑ s' ∈ Finset.range (deff i'),
            matMulVec (Ad ^ (deff i' - 1 - s')) (lam (3 * h * l + s')))‖ ≤
        ∑ i' ∈ Finset.Icc (2 * h) r,
          ‖G i'‖ * ((∑ s' ∈ Finset.range (i' - d₀ - h), ‖Ad ^ (i' - d₀ - h - 1 - s')‖) * Mlam) := by
      refine Finset.sum_le_sum fun i' hi' ↦ ?_; rw [Finset.mem_Icc] at hi'
      have hdi : d (3 * h * l + i' - h) ≤ h := hd_le _
      have hsum_s : ∑ s' ∈ Finset.range (deff i'),
            ‖matMulVec (Ad ^ (deff i' - 1 - s')) (lam (3 * h * l + s'))‖ ≤
          (∑ s' ∈ Finset.range (deff i'), ‖Ad ^ (deff i' - 1 - s')‖) * Mlam := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s' hs' ↦ ?_; rw [Finset.mem_range] at hs'
        exact (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_dtIntervalSup _
          (Finset.mem_Icc.mpr ⟨by omega, by dsimp only [deff] at hs'; omega⟩)) (norm_nonneg _))
      exact (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (hsum_s.trans (mul_le_mul_of_nonneg_right (hd_sum _ i' hi'.1) hMlam_nn))) (norm_nonneg _))
    exact (norm_sum_le _ _).trans
      (hsum_i'.trans_eq (by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
  have h3 : ‖S3‖ ≤ dtAlpha2 Ad Bd₀ Bd h * wd₂Max := by
    have hsum3 : ∑ i' ∈ Finset.Icc (2 * h) r, ‖matMulVec (G i') (wd₂ (3 * h * l + i' - h))‖ ≤
        ∑ i' ∈ Finset.Icc (2 * h) r, ‖G i'‖ * wd₂Max := by
      refine Finset.sum_le_sum fun i' hi' ↦ ?_; rw [Finset.mem_Icc] at hi'
      exact (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_left
        (hwd₂ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (norm_nonneg _))
    rw [← Finset.sum_mul] at hsum3
    exact (norm_sum_le _ _).trans
      (hsum3.trans (mul_le_mul_of_nonneg_right (le_dtAlpha2_of_mem Ad Bd₀ Bd hr_mem) hwd₂Max))
  have hα1 := mul_le_mul_of_nonneg_right (le_dtAlpha1_of_mem Ad Bd₀ Bd (d₀ := d₀) hr_mem) hMlam_nn
  have htri := (norm_sub_le (S1 - S2) S3).trans (add_le_add_left (norm_sub_le S1 S2) _)
  linarith

/-- **Appendix A2 (`\label{x_k_1_2}`, `paper.tex:1978-1981`)**: Unified excitation-interval
transition covering both constant delay and fast-varying scalar delay under `(Ad - 1) ^ qd = 0`. -/
theorem dtSol_eq_excitation_general {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {d : ℕ → ℕ} {h d₀ l k : ℕ}
    (hh : 1 ≤ h) (hd₀ : d₀ ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hd_pow : ∀ (j m : ℕ), h ≤ m → Ad ^ (m - h - d j) = Ad ^ (m - d₀ - h))
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    (hk : k ∈ Finset.Icc (3 * h * l + 2 * h) (3 * h * l + 3 * h - 1)) :
    x (k + 1) =
      matMulVec (Ad ^ (k + 1 - 3 * h * l) * dtDeltaBlock Ad Bd₀ h d₀ (k - 3 * h * l) +
        dtThetaBlock Ad Bd₀ dBd h d₀ (k - 3 * h * l)) (x (3 * h * l)) +
      dtPiW Ad Bd₀ (Bd₀ + dBd) fd wd₁ wd₂ x d h l k := by
  have hh_pos : 0 < h := by omega
  have hk_bounds := Finset.mem_Icc.mp hk
  let r : ℕ := k - 3 * h * l
  let Bd := Bd₀ + dBd
  let lam := dtLambda1 fd wd₁ x
  let meas := dtMeasVarying d x wd₂
  rw [hx.eq_sum_succ (by omega : 3 * h * l ≤ k)]
  have hsplit_sum : ∑ i ∈ Finset.Icc (3 * h * l) k,
        matMulVec (Ad ^ (k - i)) (matMulVec Bd (dtControl Ad Bd₀ h meas i) + fd i (x i) + wd₁ i) =
      (∑ i ∈ Finset.Icc (3 * h * l) k, matMulVec (Ad ^ (k - i)) (lam i)) +
        ∑ i ∈ Finset.Icc (3 * h * l + 2 * h) k,
          matMulVec (Ad ^ (k - i) * Bd) (dtControl Ad Bd₀ h meas i) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [show matMulVec Bd (dtControl Ad Bd₀ h meas i) + fd i (x i) + wd₁ i =
        lam i + matMulVec Bd (dtControl Ad Bd₀ h meas i) by
          dsimp only [lam]; rw [dtLambda1_def]; abel, matMulVec_add, matMulVec_matMulVec],
      Finset.sum_add_distrib]
    congr 1
    have hdisj : Disjoint (Finset.Icc (3 * h * l) (3 * h * l + 2 * h - 1))
        (Finset.Icc (3 * h * l + 2 * h) k) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    rw [show Finset.Icc (3 * h * l) k = Finset.Icc (3 * h * l) (3 * h * l + 2 * h - 1) ∪
          Finset.Icc (3 * h * l + 2 * h) k by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union hdisj, Finset.sum_eq_zero fun i hi ↦ by
        rw [dtControl_eq_zero_of_mem Ad Bd₀ _ hh_pos hi, matMulVec_zero], zero_add]
  let G : ℕ → Matrix (Fin n) (Fin n) ℝ := fun i' ↦ Ad ^ (r - i') * Bd * dtGainBlock Ad Bd₀ h i'
  have hshift_exc : ∑ i ∈ Finset.Icc (3 * h * l + 2 * h) k,
        matMulVec (Ad ^ (k - i) * Bd) (dtControl Ad Bd₀ h meas i) =
      ∑ i' ∈ Finset.Icc (2 * h) r, -matMulVec (G i') (meas (3 * h * l + i' - h)) := by
    refine Finset.sum_bij' (fun i _ ↦ i - 3 * h * l) (fun i' _ ↦ 3 * h * l + i')
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun i' hi' ↦ by rw [Finset.mem_Icc] at hi' ⊢; omega)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega) (fun _ _ ↦ by omega) fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    conv_lhs => rw [show i = 3 * h * l + (i - 3 * h * l) by omega]
    rw [dtControl_eq_block Ad Bd₀ _ (by omega : 2 * h ≤ i - 3 * h * l)
      (by omega : i - 3 * h * l < 3 * h), matMulVec_neg, matMulVec_matMulVec,
      show k - (3 * h * l + (i - 3 * h * l)) = r - (i - 3 * h * l) by omega]
  let deff : ℕ → ℕ := fun i' ↦ i' - h - d (3 * h * l + i' - h)
  have hexpand_exc : ∑ i' ∈ Finset.Icc (2 * h) r,
        -matMulVec (G i') (meas (3 * h * l + i' - h)) =
      -matMulVec (∑ i' ∈ Finset.Icc (2 * h) r, G i' * Ad ^ (i' - d₀ - h)) (x (3 * h * l)) -
      (∑ i' ∈ Finset.Icc (2 * h) r, matMulVec (G i')
        (∑ s' ∈ Finset.range (deff i'),
          matMulVec (Ad ^ (deff i' - 1 - s')) (lam (3 * h * l + s')))) -
      (∑ i' ∈ Finset.Icc (2 * h) r, matMulVec (G i') (wd₂ (3 * h * l + i' - h))) := by
    have hterm : ∀ i' ∈ Finset.Icc (2 * h) r,
        -matMulVec (G i') (meas (3 * h * l + i' - h)) =
        -matMulVec (G i' * Ad ^ (i' - d₀ - h)) (x (3 * h * l)) +
        (-matMulVec (G i') (∑ s' ∈ Finset.range (deff i'),
            matMulVec (Ad ^ (deff i' - 1 - s')) (lam (3 * h * l + s'))) +
          -matMulVec (G i') (wd₂ (3 * h * l + i' - h))) := by
      intro i' hi'; rw [Finset.mem_Icc] at hi'
      let di := d (3 * h * l + i' - h)
      have hdi : di ≤ h := hd_le _
      rw [show meas (3 * h * l + i' - h) =
          x (3 * h * l + i' - h - di) + wd₂ (3 * h * l + i' - h) from
          dtMeasVarying_of_le x wd₂ (by omega : di ≤ 3 * h * l + i' - h),
        dtSol_eq_waiting_of_le (Ad := Ad) (Bd₀ := Bd₀) (Bd := Bd) (y := meas) hh_pos hx
          (by omega : 3 * h * l ≤ 3 * h * l + i' - h - di)
          (by omega : 3 * h * l + i' - h - di ≤ 3 * h * l + 2 * h),
        show (3 * h * l + i' - h - di) - 3 * h * l = deff i' by dsimp only [deff]; omega,
        show Ad ^ deff i' = Ad ^ (i' - d₀ - h) from hd_pow (3 * h * l + i' - h) i' (by omega),
        show ∑ s ∈ Finset.Ico (3 * h * l) (3 * h * l + i' - h - di),
              matMulVec (Ad ^ (3 * h * l + i' - h - di - 1 - s)) (dtLambda1 fd wd₁ x s) =
            ∑ s' ∈ Finset.range (deff i'),
              matMulVec (Ad ^ (deff i' - 1 - s')) (lam (3 * h * l + s')) by
          refine Finset.sum_bij' (fun s _ ↦ s - 3 * h * l) (fun s' _ ↦ 3 * h * l + s')
            (fun s hs ↦ Finset.mem_range.mpr
              (by rw [Finset.mem_Ico] at hs; dsimp only [deff]; omega))
            (fun s' hs' ↦ Finset.mem_Ico.mpr
              (by rw [Finset.mem_range] at hs'; dsimp only [deff] at hs'; exact ⟨by omega,
                by omega⟩))
            (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega) (fun _ _ ↦ by omega) fun s hs ↦ ?_
          rw [Finset.mem_Ico] at hs; dsimp only [deff, lam]; congr 2 <;> omega,
        matMulVec_add, matMulVec_add, matMulVec_matMulVec]
      abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, sum_matMulVec]
    abel
  have hsum_split : (∑ i' ∈ Finset.Icc (2 * h) r, G i' * Ad ^ (i' - d₀ - h)) =
      (∑ i' ∈ Finset.Icc (2 * h) r,
        Ad ^ (r - i') * Bd₀ * dtGainBlock Ad Bd₀ h i' * Ad ^ (i' - d₀ - h)) +
      (∑ i' ∈ Finset.Icc (2 * h) r,
        Ad ^ (r - i') * dBd * dtGainBlock Ad Bd₀ h i' * Ad ^ (i' - d₀ - h)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i' _ ↦ by
      dsimp only [G, Bd]; simp only [Matrix.mul_add, Matrix.add_mul]
  have hmat_id : Ad ^ (r + 1) - ∑ i' ∈ Finset.Icc (2 * h) r, G i' * Ad ^ (i' - d₀ - h) =
      Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r + dtThetaBlock Ad Bd₀ dBd h d₀ r := by
    rw [hsum_split, pow_mul_dtDeltaBlock_eq Bd₀ hA hd₀ (by omega : r < 3 * h), dtThetaBlock_def]
    abel
  rw [hsplit_sum, hshift_exc, hexpand_exc, dtPiW_def,
    show k - 3 * h * l = r from rfl, show k + 1 - 3 * h * l = r + 1 by omega,
    ← hmat_id, sub_matMulVec]
  abel

/-- **Appendix A2 (`\label{x_k_1_2}`, `paper.tex:1978-1981`)**: Constant-delay excitation-interval
transition identity. -/
theorem dtSol_eq_excitation {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {h d₀ l k : ℕ}
    (hh : 1 ≤ h) (hd₀ : d₀ ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    (hk : k ∈ Finset.Icc (3 * h * l + 2 * h) (3 * h * l + 3 * h - 1)) :
    x (k + 1) =
      matMulVec (Ad ^ (k + 1 - 3 * h * l) * dtDeltaBlock Ad Bd₀ h d₀ (k - 3 * h * l) +
        dtThetaBlock Ad Bd₀ dBd h d₀ (k - 3 * h * l)) (x (3 * h * l)) +
      dtPiW Ad Bd₀ (Bd₀ + dBd) fd wd₁ wd₂ x (fun _ ↦ d₀) h l k := by
  rw [dtMeasConst_eq_dtMeasVarying] at hx
  exact dtSol_eq_excitation_general hh hd₀ hA (fun _ ↦ hd₀) (fun _ m _ ↦ by congr 1; omega) hx hk

/-- **Appendix A2 (`\label{x_3lh}`, `paper.tex:2022-2025`)**: Period-to-period transition equation
for time-varying delay. -/
theorem dtSol_period_succ_general {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {d : ℕ → ℕ} {h d₀ : ℕ}
    (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hh : 1 ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hd_pow : ∀ (j m : ℕ), h ≤ m → Ad ^ (m - h - d j) = Ad ^ (m - d₀ - h))
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    (l : ℕ) :
    x (3 * h * (l + 1)) =
      matMulVec (dtFd Ad Bd₀ dBd h d₀) (x (3 * h * l)) +
        dtPiW Ad Bd₀ (Bd₀ + dBd) fd wd₁ wd₂ x d h l (3 * h * l + 3 * h - 1) := by
  have hexc := dtSol_eq_excitation_general hh hd₀ hA hd_le hd_pow hx
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ :
      3 * h * l + 3 * h - 1 ∈ Finset.Icc (3 * h * l + 2 * h) (3 * h * l + 3 * h - 1))
  have h3hl : 3 * h * l + 3 * h - 1 + 1 = 3 * h * (l + 1) := by
    have := (show 3 * h * (l + 1) = 3 * h * l + 3 * h by ring); omega
  rw [show 3 * h * l + 3 * h - 1 + 1 - 3 * h * l = 3 * h by omega, h3hl,
    show 3 * h * l + 3 * h - 1 - 3 * h * l = 3 * h - 1 by omega,
    dtDeltaBlock_three_mul_sub_one hA hnh hd₀ hh hctrl, ← dtFd_def] at hexc
  exact hexc

/-- Constant-delay period-to-period transition equation. -/
theorem dtSol_period_succ {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {h d₀ : ℕ}
    (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hh : 1 ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    (l : ℕ) :
    x (3 * h * (l + 1)) =
      matMulVec (dtFd Ad Bd₀ dBd h d₀) (x (3 * h * l)) +
        dtPiW Ad Bd₀ (Bd₀ + dBd) fd wd₁ wd₂ x (fun _ ↦ d₀) h l (3 * h * l + 3 * h - 1) := by
  rw [dtMeasConst_eq_dtMeasVarying] at hx
  exact dtSol_period_succ_general hnh hd₀ hh hA hctrl (fun _ ↦ hd₀)
    (fun _ m _ ↦ by congr 1; omega) hx l

private lemma dtSol_period_iter_eq {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {d : ℕ → ℕ} {h d₀ : ℕ}
    (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hh : 1 ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hd_pow : ∀ (j m : ℕ), h ≤ m → Ad ^ (m - h - d j) = Ad ^ (m - d₀ - h))
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    (l₀ : ℕ) :
    ∀ p : ℕ, x (3 * h * (l₀ + p)) =
      matMulVec (dtFd Ad Bd₀ dBd h d₀ ^ p) (x (3 * h * l₀)) +
        ∑ i ∈ Finset.range p,
          matMulVec (dtFd Ad Bd₀ dBd h d₀ ^ (p - 1 - i))
            (dtPiW Ad Bd₀ (Bd₀ + dBd) fd wd₁ wd₂ x d h (l₀ + i)
              (3 * h * (l₀ + i) + 3 * h - 1))
  | 0 => by simp [one_matMulVec]
  | p + 1 => by
    set F := dtFd Ad Bd₀ dBd h d₀
    set W := fun i ↦ dtPiW Ad Bd₀ (Bd₀ + dBd) fd wd₁ wd₂ x d h (l₀ + i) (3 * h * (l₀ + i) +
      3 * h - 1)
    rw [show l₀ + (p + 1) = (l₀ + p) + 1 by omega,
      dtSol_period_succ_general hnh hd₀ hh hA hctrl hd_le hd_pow hx (l₀ + p),
      dtSol_period_iter_eq hnh hd₀ hh hA hctrl hd_le hd_pow hx l₀ p,
      matMulVec_add, matMulVec_matMulVec, ← pow_succ', matMulVec_sum]
    have hsum_step : (∑ i ∈ Finset.range p, matMulVec F (matMulVec (F ^ (p - 1 - i)) (W i))) =
        ∑ i ∈ Finset.range p, matMulVec (F ^ (p - i)) (W i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [matMulVec_matMulVec, ← pow_succ', show p - 1 - i + 1 = p - i by omega]
    rw [hsum_step, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, one_matMulVec, add_assoc]

/-- Iterated `p`-period norm bound starting from period index `l₀` (`paper.tex:2032-2048`). -/
theorem norm_dtSol_period_iter {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {d : ℕ → ℕ} {h d₀ : ℕ} {wd₂Max : ℝ}
    (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hh : 1 ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hd_pow : ∀ (j m : ℕ), h ≤ m → Ad ^ (m - h - d j) = Ad ^ (m - d₀ - h))
    (hd_sum : ∀ (j m : ℕ), 2 * h ≤ m →
      ∑ s' ∈ Finset.range (m - h - d j), ‖Ad ^ (m - h - d j - 1 - s')‖ ≤
        ∑ s' ∈ Finset.range (m - d₀ - h), ‖Ad ^ (m - d₀ - h - 1 - s')‖)
    (l₀ p : ℕ)
    (hwd₂ : ∀ j ∈ Finset.Icc (3 * h * l₀) (3 * h * (l₀ + p) - 1), ‖wd₂ j‖ ≤ wd₂Max)
    (hwd₂Max : 0 ≤ wd₂Max)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x) :
    ‖x (3 * h * (l₀ + p))‖ ≤
      ‖dtFd Ad Bd₀ dBd h d₀ ^ p‖ * ‖x (3 * h * l₀)‖ +
        (∑ i ∈ Finset.range p, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) *
          (dtAlpha1 Ad Bd₀ (Bd₀ + dBd) h d₀ *
              dtIntervalSup (dtLambda1 fd wd₁ x) (3 * h * l₀) (3 * h * (l₀ + p) - 1) +
            dtAlpha2 Ad Bd₀ (Bd₀ + dBd) h * wd₂Max) := by
  set F := dtFd Ad Bd₀ dBd h d₀; set Bd := Bd₀ + dBd
  rw [dtSol_period_iter_eq hnh hd₀ hh hA hctrl hd_le hd_pow hx l₀ p]
  let D := dtAlpha1 Ad Bd₀ Bd h d₀ *
      dtIntervalSup (dtLambda1 fd wd₁ x) (3 * h * l₀) (3 * h * (l₀ + p) - 1) +
    dtAlpha2 Ad Bd₀ Bd h * wd₂Max
  have hsum_rev : ∑ i ∈ Finset.range p, ‖F ^ (p - 1 - i)‖ = ∑ j ∈ Finset.range p, ‖F ^ j‖ :=
    Finset.sum_bij' (fun i _ ↦ p - 1 - i) (fun j _ ↦ p - 1 - j)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; omega) (fun _ _ ↦ rfl)
  have hsum_terms : ∑ i ∈ Finset.range p, ‖matMulVec (F ^ (p - 1 - i))
        (dtPiW Ad Bd₀ Bd fd wd₁ wd₂ x d h (l₀ + i) (3 * h * (l₀ + i) + 3 * h - 1))‖ ≤
      ∑ i ∈ Finset.range p, ‖F ^ (p - 1 - i)‖ * D := by
    refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    have h_up : 3 * h * (l₀ + i) + 3 * h ≤ 3 * h * (l₀ + p) := by
      nlinarith [show l₀ + i + 1 ≤ l₀ + p by omega]
    have hsub_icc : Finset.Icc (3 * h * (l₀ + i)) (3 * h * (l₀ + i) + 3 * h - 1) ⊆
        Finset.Icc (3 * h * l₀) (3 * h * (l₀ + p) - 1) :=
      Finset.Icc_subset_Icc (by nlinarith) (by omega)
    have hpi := norm_dtPiW_le Ad Bd₀ Bd fd wd₁ wd₂ x (k := 3 * h * (l₀ + i) + 3 * h - 1)
      hd_le (fun j hj ↦ hwd₂ j (hsub_icc hj)) hwd₂Max hd_sum (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hmul := mul_le_mul_of_nonneg_left (dtIntervalSup_mono (dtLambda1 fd wd₁ x) (by omega)
      hsub_icc) (dtAlpha1_nonneg Ad Bd₀ Bd h d₀)
    exact (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith)
      (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add (norm_matMulVec_le _ _)
    ((norm_sum_le _ _).trans (hsum_terms.trans_eq (by rw [← Finset.sum_mul, hsum_rev]))))

/-- Pointwise norm bound on `‖x k‖` within period `l` (`k ∈ [3 * h * l, 3 * h * l + 3 * h - 1]`,
`paper.tex:2049-2082`). -/
theorem norm_dtSol_in_period_le {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {d : ℕ → ℕ} {h d₀ l k : ℕ} {wd₂Max : ℝ}
    (hn : 1 ≤ n) (hh : 1 ≤ h) (hd₀ : d₀ ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hd_pow : ∀ (j m : ℕ), h ≤ m → Ad ^ (m - h - d j) = Ad ^ (m - d₀ - h))
    (hd_sum : ∀ (j m : ℕ), 2 * h ≤ m →
      ∑ s' ∈ Finset.range (m - h - d j), ‖Ad ^ (m - h - d j - 1 - s')‖ ≤
        ∑ s' ∈ Finset.range (m - d₀ - h), ‖Ad ^ (m - d₀ - h - 1 - s')‖)
    (hwd₂ : ∀ j ∈ Finset.Icc (3 * h * l) k, ‖wd₂ j‖ ≤ wd₂Max) (hwd₂Max : 0 ≤ wd₂Max)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    (hk : k ∈ Finset.Icc (3 * h * l) (3 * h * l + 3 * h - 1)) :
    ‖x k‖ ≤
      dtEta Ad Bd₀ dBd h d₀ * ‖x (3 * h * l)‖ +
        ((∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖) + dtAlpha1 Ad Bd₀ (Bd₀ + dBd) h d₀) *
          dtIntervalSup (dtLambda1 fd wd₁ x) (3 * h * l) k +
        dtAlpha2 Ad Bd₀ (Bd₀ + dBd) h * wd₂Max := by
  have hk_bounds := Finset.mem_Icc.mp hk; set Bd := Bd₀ + dBd; set lam := dtLambda1 fd wd₁ x
  let Mlam := dtIntervalSup lam (3 * h * l) k
  have hMlam_nn : 0 ≤ Mlam := dtIntervalSup_nonneg _ _ _
  have hα1_nn := dtAlpha1_nonneg Ad Bd₀ Bd h d₀
  have hα2_nn := dtAlpha2_nonneg Ad Bd₀ Bd h
  rcases eq_or_lt_of_le hk_bounds.1 with rfl | hk_gt
  · have hx_le := le_mul_of_one_le_left (norm_nonneg (x (3 * h * l)))
      (one_le_dtEta (Ad := Ad) (d₀ := d₀) Bd₀ dBd hn hh hA)
    have hrest : 0 ≤ ((∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖) + dtAlpha1 Ad Bd₀ Bd h d₀) * Mlam +
        dtAlpha2 Ad Bd₀ Bd h * wd₂Max := by positivity
    linarith
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; let r := k' - 3 * h * l
    by_cases hk'_wait : k' ≤ 3 * h * l + 2 * h - 1
    · rw [dtSol_eq_waiting (Ad := Ad) (Bd₀ := Bd₀) (Bd := Bd) (y := dtMeasVarying d x wd₂)
        (by omega) hx (Finset.mem_Icc.mpr ⟨by omega, hk'_wait⟩),
        show k' + 1 - 3 * h * l = r + 1 by omega]
      have hsum_terms : ∑ i ∈ Finset.Icc (3 * h * l) k', ‖matMulVec (Ad ^ (k' - i)) (lam i)‖ ≤
          ∑ i ∈ Finset.Icc (3 * h * l) k', ‖Ad ^ (k' - i)‖ * Mlam :=
        Finset.sum_le_sum fun i hi ↦ (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_left
          (norm_le_dtIntervalSup _ (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ k')⟩))
          (norm_nonneg _))
      have hsum_A : ‖∑ i ∈ Finset.Icc (3 * h * l) k', matMulVec (Ad ^ (k' - i)) (lam i)‖ ≤
          (∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖) * Mlam := by
        refine (norm_sum_le _ _).trans (hsum_terms.trans ?_)
        rw [← Finset.sum_mul, sum_Icc_rev_norm Ad (by omega : 3 * h * l ≤ k'),
          show k' - 3 * h * l = r from rfl]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun _ _ _ ↦ norm_nonneg _) hMlam_nn
      have hAr := le_dtEta_wait Ad Bd₀ dBd (d₀ := d₀) (by omega : r < 2 * h)
      have htri := (norm_add_le (matMulVec (Ad ^ (r + 1)) (x (3 * h * l))) _).trans
        (add_le_add (norm_matMulVec_le _ _) hsum_A)
      have h1 := mul_le_mul_of_nonneg_right hAr (norm_nonneg (x (3 * h * l)))
      linarith [show 0 ≤
        dtAlpha1 Ad Bd₀ Bd h d₀ * Mlam + dtAlpha2 Ad Bd₀ Bd h * wd₂Max by positivity]
    · have hk'_exc : k' ∈ Finset.Icc (3 * h * l + 2 * h) (3 * h * l + 3 * h - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hr_mem : r ∈ Finset.Icc (2 * h) (3 * h - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [dtSol_eq_excitation_general hh hd₀ hA hd_le hd_pow hx hk'_exc,
        show k' + 1 - 3 * h * l = r + 1 by omega, show k' - 3 * h * l = r from rfl]
      have hmat_le : ‖Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r + dtThetaBlock Ad Bd₀ dBd h d₀ r‖ ≤
          dtEta Ad Bd₀ dBd h d₀ := (norm_add_le _ _).trans (le_dtEta_act Ad Bd₀ dBd hr_mem)
      have hsub_icc : Finset.Icc (3 * h * l) k' ⊆ Finset.Icc (3 * h * l) (k' + 1) :=
        Finset.Icc_subset_Icc le_rfl (by omega)
      have hpi := norm_dtPiW_le Ad Bd₀ Bd fd wd₁ wd₂ x hd_le
        (fun j hj ↦ hwd₂ j (hsub_icc hj)) hwd₂Max hd_sum hk'_exc
      have h1 := (norm_matMulVec_le _ (x (3 * h * l))).trans
        (mul_le_mul_of_nonneg_right hmat_le (norm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (dtIntervalSup_mono lam (by omega) hsub_icc) hα1_nn
      have htri := (norm_add_le _ _).trans (add_le_add h1 (hpi.trans (add_le_add h2 le_rfl)))
      linarith [show 0 ≤ (∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖) * Mlam by positivity]

/-- Boundedness of partial power sums of `dtFd` whenever `dtFd ^ qd = 0`. -/
theorem dtFd_bddAbove_of_pow_eq_zero {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ} {h d₀ qd : ℕ}
    (hn : 1 ≤ n) (hqd : 1 ≤ qd) (hpow : dtFd Ad Bd₀ dBd h d₀ ^ qd = 0) :
    BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) := by
  rw [Set.image_univ]
  exact bddAbove_sum_pow_of_pow_le_lt_one (dtFd Ad Bd₀ dBd h d₀) hn hqd le_rfl zero_lt_one
    (by simp [hpow])

/-- Boundedness of partial power sums of `dtFd` whenever `dtRho ... qd ≤ ρd_bar < 1`. -/
theorem dtFd_bddAbove_of_dtRho_le {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ} {h d₀ qd : ℕ} {fd₀ ρd_bar : ℝ}
    (hn : 1 ≤ n) (hh : 1 ≤ h) (hqd : 1 ≤ qd) (hA : (Ad - 1) ^ qd = 0) (hfd₀ : 0 ≤ fd₀)
    (hρ_nn : 0 ≤ ρd_bar) (hρ_lt : ρd_bar < 1)
    (hρ : dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd ≤ ρd_bar) :
    BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) := by
  have h1 : 1 ≤ dtEta Ad Bd₀ dBd h d₀ := one_le_dtEta Bd₀ dBd hn hh hA
  have h2 : 0 ≤ dtRho1 Ad Bd₀ (Bd₀ + dBd) dBd h d₀ * fd₀ :=
    mul_nonneg (dtRho1_nonneg Ad Bd₀ (Bd₀ + dBd) dBd h d₀) hfd₀
  rw [dtRho_def, dtRho0_def] at hρ; rw [Set.image_univ]
  exact bddAbove_sum_pow_of_pow_le_lt_one (dtFd Ad Bd₀ dBd h d₀) hn hqd hρ_nn hρ_lt
    (by nlinarith [norm_nonneg (dtFd Ad Bd₀ dBd h d₀ ^ qd)])

/-- Unified `qd`-period discrete delay-contraction inequality on `[3 * h * (k / (3 * h) - qd), k]`
for all `k ≥ 3 * qd * h`, requiring sector and disturbance bounds only on that window. -/
theorem norm_dtSol_delay_contraction_window_general {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {d : ℕ → ℕ} {h d₀ : ℕ} {fd₀ wd₁Max wd₂Max : ℝ}
    (hqd : 1 ≤ qd) (hn : 1 ≤ n) (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hd_pow : ∀ (j m : ℕ), h ≤ m → Ad ^ (m - h - d j) = Ad ^ (m - d₀ - h))
    (hd_sum : ∀ (j m : ℕ), 2 * h ≤ m →
      ∑ s' ∈ Finset.range (m - h - d j), ‖Ad ^ (m - h - d j - 1 - s')‖ ≤
        ∑ s' ∈ Finset.range (m - d₀ - h), ‖Ad ^ (m - d₀ - h - 1 - s')‖)
    (hbdd : BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ))
    (hfd₀ : 0 ≤ fd₀) (hwd₁Max : 0 ≤ wd₁Max) (hwd₂Max : 0 ≤ wd₂Max)
    {k : ℕ} (hk : 3 * qd * h ≤ k)
    (hfd : ∀ j ∈ Finset.Icc (3 * h * (k / (3 * h) - qd)) k, ‖fd j (x j)‖ ≤ fd₀ * ‖x j‖)
    (hwd₁ : ∀ j ∈ Finset.Icc (3 * h * (k / (3 * h) - qd)) k, ‖wd₁ j‖ ≤ wd₁Max)
    (hwd₂ : ∀ j ∈ Finset.Icc (3 * h * (k / (3 * h) - qd)) k, ‖wd₂ j‖ ≤ wd₂Max)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x) :
    ‖x k‖ ≤
      dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd *
          dtIntervalSup x (3 * h * (k / (3 * h) - qd)) k +
        dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ * (wd₁Max + wd₂Max) := by
  have hh_pos : 0 < h := by omega
  let l : ℕ := k / (3 * h)
  have hl_ge_qd : qd ≤ l := (Nat.le_div_iff_mul_le (by omega : 0 < 3 * h)).mpr
    (by linarith [show qd * (3 * h) = 3 * qd * h by ring])
  let l₀ : ℕ := l - qd
  have hl₀_add : l₀ + qd = l := Nat.sub_add_cancel hl_ge_qd
  have hk_low : 3 * h * l ≤ k := Nat.mul_div_le k (3 * h)
  have hk_high : k ≤ 3 * h * l + 3 * h - 1 := by
    have hlt : k < 3 * h * (k / (3 * h)) + 3 * h := by
      linarith [Nat.lt_div_mul_add (by omega : 0 < 3 * h) (a := k), mul_comm (k / (3 * h)) (3 * h)]
    change k ≤ 3 * h * (k / (3 * h)) + 3 * h - 1; omega
  let Mx := dtIntervalSup x (3 * h * l₀) k
  have hMx_nn : 0 ≤ Mx := dtIntervalSup_nonneg x _ _
  have hMlam_le : dtIntervalSup (dtLambda1 fd wd₁ x) (3 * h * l₀) k ≤ fd₀ * Mx + wd₁Max := by
    refine dtIntervalSup_le _ (by nlinarith) fun j hj ↦ ?_
    linarith [norm_dtLambda1_le (hfd j hj) (hwd₁ j hj),
      mul_le_mul_of_nonneg_left (norm_le_dtIntervalSup x hj) hfd₀]
  have hsub_iter : Finset.Icc (3 * h * l₀) (3 * h * (l₀ + qd) - 1) ⊆
      Finset.Icc (3 * h * l₀) k := Finset.Icc_subset_Icc le_rfl (by rw [hl₀_add]; omega)
  have hiter := norm_dtSol_period_iter hnh hd₀ hh_pos hA hctrl hd_le hd_pow hd_sum l₀ qd
    (fun j hj ↦ hwd₂ j (hsub_iter hj)) hwd₂Max hx
  rw [hl₀_add] at hiter
  have hsub2 : Finset.Icc (3 * h * l) k ⊆ Finset.Icc (3 * h * l₀) k :=
    Finset.Icc_subset_Icc (by nlinarith) le_rfl
  have hper := norm_dtSol_in_period_le hn hh_pos hd₀ hA hd_le hd_pow hd_sum
    (fun j hj ↦ hwd₂ j (hsub2 hj)) hwd₂Max hx (Finset.mem_Icc.mpr ⟨hk_low, hk_high⟩)
  set F := dtFd Ad Bd₀ dBd h d₀; set η := dtEta Ad Bd₀ dBd h d₀
  set α₁ := dtAlpha1 Ad Bd₀ (Bd₀ + dBd) h d₀; set α₂ := dtAlpha2 Ad Bd₀ (Bd₀ + dBd) h
  set S_qd := ∑ i ∈ Finset.range qd, ‖F ^ i‖; set S_A := ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖
  set S_sup := sSup ((fun k ↦ ∑ i ∈ Finset.range k, ‖F ^ i‖) '' Set.univ)
  have hη_nn : 0 ≤ η := dtEta_nonneg _ _ _ _ _; have hα1_nn : 0 ≤ α₁ := dtAlpha1_nonneg _ _ _ _ _
  have hα2_nn : 0 ≤ α₂ := dtAlpha2_nonneg _ _ _ _
  have hSqd_nn : 0 ≤ S_qd := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_le : S_qd ≤ S_sup := sum_pow_dtFd_le_sSup Ad Bd₀ dBd h d₀ qd hbdd
  have hk_mem0 : 3 * h * l₀ ∈ Finset.Icc (3 * h * l₀) k :=
    Finset.mem_Icc.mpr ⟨le_rfl, by nlinarith⟩
  have hsub1 : Finset.Icc (3 * h * l₀) (3 * h * l - 1) ⊆ Finset.Icc (3 * h * l₀) k :=
    Finset.Icc_subset_Icc le_rfl (by omega)
  have hxl_bound : ‖x (3 * h * l)‖ ≤
    ‖F ^ qd‖ * Mx + S_qd * (α₁ * (fd₀ * Mx + wd₁Max) + α₂ * wd₂Max) := by
    have h3 : 3 * h * l₀ + 3 * h ≤ 3 * h * l := by nlinarith [show l₀ + 1 ≤ l by omega]
    have ha := mul_le_mul_of_nonneg_left (norm_le_dtIntervalSup x hk_mem0) (norm_nonneg (F ^ qd))
    have hb := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      ((dtIntervalSup_mono _ (by omega) hsub1).trans hMlam_le) hα1_nn) (α₂ * wd₂Max)) hSqd_nn
    linarith
  have h1 := mul_le_mul_of_nonneg_left hxl_bound hη_nn
  have h2 := mul_le_mul_of_nonneg_left ((dtIntervalSup_mono _ hk_low hsub2).trans hMlam_le)
    (add_nonneg hSA_nn hα1_nn)
  have hring : η * (‖F ^ qd‖ * Mx + S_qd * (α₁ * (fd₀ * Mx + wd₁Max) + α₂ * wd₂Max)) +
      (S_A + α₁) * (fd₀ * Mx + wd₁Max) + α₂ * wd₂Max =
    (η * ‖F ^ qd‖ + (η * α₁ * S_qd + S_A + α₁) * fd₀) * Mx +
      (η * S_qd + 1) * (α₁ * wd₁Max + α₂ * wd₂Max) + S_A * wd₁Max := by ring
  have hr1 : (η * α₁ * S_qd + S_A + α₁) * fd₀ * Mx ≤ (η * α₁ * S_sup + S_A + α₁) * fd₀ * Mx :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      have := mul_le_mul_of_nonneg_left hS_le (mul_nonneg hη_nn hα1_nn); linarith) hfd₀) hMx_nn
  have hnoise_le : α₁ * wd₁Max + α₂ * wd₂Max ≤ (α₁ + α₂) * (wd₁Max + wd₂Max) := by nlinarith
  have hgain1 := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hS_le hη_nn) le_rfl)
    hnoise_le (by positivity) (add_nonneg (mul_nonneg hη_nn (hSqd_nn.trans hS_le)) zero_le_one)
  have hw1_le : S_A * wd₁Max ≤ S_A * (wd₁Max + wd₂Max) :=
    mul_le_mul_of_nonneg_left (by linarith) hSA_nn
  rw [dtRho_def, dtRho0_def, dtRho1_def, dtDeltaGain_def, show k / (3 * h) - qd = l₀ from rfl]
  change ‖x k‖ ≤ (η * ‖F ^ qd‖ + (η * α₁ * S_sup + S_A + α₁) * fd₀) * Mx +
    ((η * S_sup + 1) * (α₁ + α₂) + S_A) * (wd₁Max + wd₂Max)
  linarith

/-- Constant-delay `qd`-period discrete delay-contraction inequality on
`[3 * h * (k / (3 * h) - qd), k]` for all `k ≥ 3 * qd * h`. -/
theorem norm_dtSol_delay_contraction_window {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {h d₀ : ℕ} {fd₀ wd₁Max wd₂Max : ℝ}
    (hqd : 1 ≤ qd) (hn : 1 ≤ n) (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hbdd : BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ))
    (hfd₀ : 0 ≤ fd₀) (hwd₁Max : 0 ≤ wd₁Max) (hwd₂Max : 0 ≤ wd₂Max)
    {k : ℕ} (hk : 3 * qd * h ≤ k)
    (hfd : ∀ j ∈ Finset.Icc (3 * h * (k / (3 * h) - qd)) k, ‖fd j (x j)‖ ≤ fd₀ * ‖x j‖)
    (hwd₁ : ∀ j ∈ Finset.Icc (3 * h * (k / (3 * h) - qd)) k, ‖wd₁ j‖ ≤ wd₁Max)
    (hwd₂ : ∀ j ∈ Finset.Icc (3 * h * (k / (3 * h) - qd)) k, ‖wd₂ j‖ ≤ wd₂Max)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x) :
    ‖x k‖ ≤ dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd *
        dtIntervalSup x (3 * h * (k / (3 * h) - qd)) k +
      dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ * (wd₁Max + wd₂Max) := by
  rw [dtMeasConst_eq_dtMeasVarying] at hx
  exact norm_dtSol_delay_contraction_window_general hqd hn hnh hd₀ hA hctrl (fun _ ↦ hd₀)
    (fun _ m _ ↦ by congr 1; omega)
    (fun _ m _ ↦ by simp only [show m - h - d₀ = m - d₀ - h by omega]; exact le_rfl)
    hbdd hfd₀ hwd₁Max hwd₂Max hk hfd hwd₁ hwd₂ hx

/-- Unified shifted-window contraction inequality (`paper.tex:2083-2092`) on
`[k - 3 * (qd + 1) * h, k]` for all `k ≥ 3 * qd * h` with local disturbance suprema. -/
theorem norm_dtSol_delay_contraction_window_shift_general {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {d : ℕ → ℕ} {h d₀ : ℕ} {fd₀ : ℝ}
    (hqd : 1 ≤ qd) (hn : 1 ≤ n) (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hd_le : ∀ j : ℕ, d j ≤ h)
    (hd_pow : ∀ (j m : ℕ), h ≤ m → Ad ^ (m - h - d j) = Ad ^ (m - d₀ - h))
    (hd_sum : ∀ (j m : ℕ), 2 * h ≤ m →
      ∑ s' ∈ Finset.range (m - h - d j), ‖Ad ^ (m - h - d j - 1 - s')‖ ≤
        ∑ s' ∈ Finset.range (m - d₀ - h), ‖Ad ^ (m - d₀ - h - 1 - s')‖)
    (hbdd : BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ))
    (hfd₀ : 0 ≤ fd₀)
    {k : ℕ} (hk : 3 * qd * h ≤ k)
    (hfd : ∀ j ∈ Finset.Icc (k - 3 * (qd + 1) * h) k, ‖fd j (x j)‖ ≤ fd₀ * ‖x j‖)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x) :
    ‖x k‖ ≤
      dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd *
          dtIntervalSup x (k - 3 * (qd + 1) * h) k +
        dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ *
          (dtIntervalSup wd₁ (k - 3 * (qd + 1) * h) k +
            dtIntervalSup wd₂ (k - 3 * (qd + 1) * h) k) := by
  have hh_pos : 0 < h := by omega
  have hl_ge : qd ≤ k / (3 * h) := (Nat.le_div_iff_mul_le (by omega : 0 < 3 * h)).mpr
    (by linarith [show qd * (3 * h) = 3 * qd * h by ring])
  have hlt : k < 3 * h * (k / (3 * h)) + 3 * h := by
    linarith [Nat.lt_div_mul_add (by omega : 0 < 3 * h) (a := k), mul_comm (k / (3 * h)) (3 * h)]
  have hk_low : 3 * h * (k / (3 * h) - qd) ≤ k :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le k (3 * h))
  have hshift_le : k - 3 * (qd + 1) * h ≤ 3 * h * (k / (3 * h) - qd) := by
    have hmul : 3 * h * (k / (3 * h)) = 3 * h * (k / (3 * h) - qd) + 3 * qd * h := by
      have := Nat.sub_add_cancel hl_ge; nlinarith
    have h3 : 3 * (qd + 1) * h = 3 * qd * h + 3 * h := by ring
    omega
  have hsub : Finset.Icc (3 * h * (k / (3 * h) - qd)) k ⊆
      Finset.Icc (k - 3 * (qd + 1) * h) k := Finset.Icc_subset_Icc hshift_le le_rfl
  have hwin := norm_dtSol_delay_contraction_window_general hqd hn hnh hd₀ hA hctrl hd_le hd_pow
    hd_sum hbdd hfd₀ (dtIntervalSup_nonneg wd₁ _ _) (dtIntervalSup_nonneg wd₂ _ _) hk
    (fun j hj ↦ hfd j (hsub hj)) (fun j hj ↦ norm_le_dtIntervalSup wd₁ (hsub hj))
    (fun j hj ↦ norm_le_dtIntervalSup wd₂ (hsub hj)) hx
  have hsup_x := dtIntervalSup_mono x hk_low hsub
  have hρ_nn := dtRho_nonneg Ad Bd₀ (Bd₀ + dBd) dBd hfd₀ h d₀ qd
  linarith [mul_le_mul_of_nonneg_left hsup_x hρ_nn]

/-- Constant-delay shifted-window contraction inequality (`paper.tex:2083-2092`) on
`[k - 3 * (qd + 1) * h, k]` for all `k ≥ 3 * qd * h` with local disturbance suprema. -/
theorem norm_dtSol_delay_contraction_window_shift {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {h d₀ : ℕ} {fd₀ : ℝ}
    (hqd : 1 ≤ qd) (hn : 1 ≤ n) (hnh : n ≤ h) (hd₀ : d₀ ≤ h) (hA : (Ad - 1) ^ qd = 0)
    (hctrl : Matrix.IsControllable Ad Bd₀)
    (hbdd : BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ))
    (hfd₀ : 0 ≤ fd₀)
    {k : ℕ} (hk : 3 * qd * h ≤ k)
    (hfd : ∀ j ∈ Finset.Icc (k - 3 * (qd + 1) * h) k, ‖fd j (x j)‖ ≤ fd₀ * ‖x j‖)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x) :
    ‖x k‖ ≤
      dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd *
          dtIntervalSup x (k - 3 * (qd + 1) * h) k +
        dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ *
          (dtIntervalSup wd₁ (k - 3 * (qd + 1) * h) k +
            dtIntervalSup wd₂ (k - 3 * (qd + 1) * h) k) := by
  rw [dtMeasConst_eq_dtMeasVarying] at hx
  exact norm_dtSol_delay_contraction_window_shift_general hqd hn hnh hd₀ hA hctrl (fun _ ↦ hd₀)
    (fun _ m _ ↦ by congr 1; omega)
    (fun _ m _ ↦ by simp only [show m - h - d₀ = m - d₀ - h by omega]; exact le_rfl)
    hbdd hfd₀ hk hfd hx

end AppendixA2StepBounds

end Papers.arxiv_2607_24595
