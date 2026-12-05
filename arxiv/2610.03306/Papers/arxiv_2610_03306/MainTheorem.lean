module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Roy and Souvik Chakraborty, "Training-Loss Guarantees for Muon with Finite-Step
Newton--Schulz Orthogonalization", arXiv:2610.03306 (v1), https://arxiv.org/abs/2610.03306.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_03306.Defs
public import Papers.arxiv_2610_03306.Initialization
public import Papers.arxiv_2610_03306.MomentumDescent
public import Papers.arxiv_2610_03306.NewtonSchulz
public import Papers.arxiv_2610_03306.StabilityBall

import Mathlib.MeasureTheory.Measure.Basic

/-!
# Finite-Time Training-Loss Guarantee for Full-Batch Muon

Main finite-time empirical squared loss guarantee for full-batch Muon training of an
overparameterized two-layer ReLU network with fixed random output weights and finite-step
Newton--Schulz orthogonalization, together with specializations to Muon's tuned five-step schedule
and zero-step Frobenius-normalized momentum gradient descent, the early-stopping algorithm
guarantee, and a non-degenerate concrete instance.

## Main declarations

* `Papers.arxiv_2610_03306.muon_training_guarantee_of_goodEvent`: deterministic finite-time
  training guarantee on the good initialization event.
* `Papers.arxiv_2610_03306.muon_training_guarantee_of_law`: high-probability finite-time
  training-loss guarantee on an arbitrary probability space carrying independent `Unif{±α}` output
  weights and `𝒩(0, I_d)` initial weight columns.
* `Papers.arxiv_2610_03306.muon_training_guarantee`: high-probability finite-time training-loss
  guarantee on the canonical product initialization space (`Measure.real` form).
* `Papers.arxiv_2610_03306.muon_training_guarantee_ennreal`: high-probability finite-time
  training-loss guarantee in extended non-negative measure form.
* `Papers.arxiv_2610_03306.muonAlg_training_guarantee`: early-stopping algorithm guarantee within
  `T` updates.
* `Papers.arxiv_2610_03306.muon_tuned_five_step_guarantee`: specialization to Muon's tuned
  five-step Newton--Schulz schedule (`κ = 2/3`, `M = 5/4`).
* `Papers.arxiv_2610_03306.muon_zero_step_guarantee`: specialization to zero-step
  Frobenius-normalized momentum gradient descent (`κ = M = 1`).
* `Papers.arxiv_2610_03306.exists_nondegenerate_muon_training_instance`: explicit joint witness on a
  two-dimensional orthonormal dataset with nonzero labels, momentum `μ = 1/2`, and five tuned
  Newton--Schulz steps.

## Source correspondence

* `\label{thm:main_muon}` (`\eqref{eq:muon_width}`--`\eqref{eq:muon_hitting_conclusion}`):
  `Papers.arxiv_2610_03306.muon_training_guarantee_of_law`,
  `Papers.arxiv_2610_03306.muon_training_guarantee`,
  `Papers.arxiv_2610_03306.muon_training_guarantee_ennreal`,
  `Papers.arxiv_2610_03306.muonAlg_training_guarantee`.
* `\label{sec:main_result}` (scope specializations for `K = 5` tuned schedule and `K = 0`):
  `Papers.arxiv_2610_03306.muon_tuned_five_step_guarantee` and
  `Papers.arxiv_2610_03306.muon_zero_step_guarantee`.
* `\label{sec:main_proof}` (`\eqref{eq:proof_step_movement}`--`\eqref{eq:proof_telescoping}`):
  `Papers.arxiv_2610_03306.muon_training_guarantee_of_goodEvent`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2610_03306

section MainProof

variable {d m n K : ℕ}

private lemma frobNorm_muonTrajW_sub_init_le {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {κ M η μ : ℝ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ}
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hη0 : 0 ≤ η) :
    ∀ t : ℕ,
      frobNorm (muonTrajW K p m n a x y η μ W₀ t - W₀) ≤ (t : ℝ) * (η * (M * √(n : ℝ)))
  | 0 => by
      rw [muonTrajW_zero, sub_self, frobNorm_zero]
      simp
  | t + 1 => by
      have hsplit :
          muonTrajW K p m n a x y η μ W₀ (t + 1) - W₀ =
            (muonTrajW K p m n a x y η μ W₀ t - W₀) +
              (-(η • nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (t + 1)))) := by
        rw [muonTrajW_succ]
        abel
      have hO :
          frobNorm (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (t + 1))) ≤
            M * √(n : ℝ) :=
        (nsMap_bounds_of_colVec_mem_span hκ.le hM.le hΦ x
          (muonTrajW.muonTrajB K p m n a x y η μ W₀ (t + 1))
          (colVec_muonTrajB_mem_span K p m n a x y η μ W₀ (t + 1))).2.2
      have hstep :
          frobNorm (-(η • nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (t + 1)))) ≤
            η * (M * √(n : ℝ)) := by
        rw [← neg_one_smul ℝ _, frobNorm_smul, abs_neg, abs_one, one_mul,
          frobNorm_smul, abs_of_nonneg hη0]
        exact mul_le_mul_of_nonneg_left hO hη0
      have ih := frobNorm_muonTrajW_sub_init_le (p := p) (a := a) (x := x) (y := y)
        (η := η) (μ := μ) (W₀ := W₀) hκ hM hΦ hη0 t
      rw [hsplit]
      have htri := frobNorm_add_le (muonTrajW K p m n a x y η μ W₀ t - W₀)
        (-(η • nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (t + 1))))
      push_cast
      linarith

private lemma stepSize_le_initResidualBound_div {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {R₀ α lam0 κ M ε μ : ℝ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀_gt : √(2 * ε) < R₀) :
    stepSize n α lam0 κ M ε μ ≤ R₀ / (κ * α * √lam0) := by
  have hlam0_half : lam0 ≤ 1 / 2 :=
    hlam0_le.trans (minEigenvalue_hInfMatrix_le_half hx hn)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1μ_nonneg : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1.le
  have h1μ_le : 1 - μ ≤ 1 := by linarith
  have hκM_sq : κ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hκ.le hκM 2
  have hprod : stepSize n α lam0 κ M ε μ * (κ * α * √lam0) ≤ √ε / 16 := by
    rw [stepSize_def]
    have hsqrt_prod : √(lam0 * ε) = √lam0 * √ε := Real.sqrt_mul hlam0.le ε
    have hsqrt_sq : √lam0 * √lam0 = lam0 := Real.mul_self_sqrt hlam0.le
    have heq :
        (1 - μ) * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α)) * (κ * α * √lam0) =
          ((1 - μ) * κ ^ 2 * lam0 * √ε) / (8 * M ^ 2 * (n : ℝ)) := by
      rw [hsqrt_prod]
      calc
        (1 - μ) * (κ * (√lam0 * √ε) / (8 * M ^ 2 * (n : ℝ) * α)) * (κ * α * √lam0)
          = (1 - μ) * κ ^ 2 * (√lam0 * √lam0) * √ε * α / (8 * M ^ 2 * (n : ℝ) * α) := by ring
        _ = ((1 - μ) * κ ^ 2 * lam0 * √ε) / (8 * M ^ 2 * (n : ℝ)) := by
            rw [hsqrt_sq]
            have hα_ne : α ≠ 0 := hα.ne'
            have hM_ne : M ≠ 0 := hM.ne'
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            field_simp
    have hnum : (1 - μ) * κ ^ 2 * lam0 * √ε ≤ 1 * M ^ 2 * (1 / 2) * √ε := by
      have hsqrt_nonneg : 0 ≤ √ε := Real.sqrt_nonneg ε
      gcongr
    have hden : 8 * M ^ 2 * (1 : ℝ) ≤ 8 * M ^ 2 * (n : ℝ) := by gcongr
    have hdiv :
        ((1 - μ) * κ ^ 2 * lam0 * √ε) / (8 * M ^ 2 * (n : ℝ)) ≤
          (1 * M ^ 2 * (1 / 2) * √ε) / (8 * M ^ 2 * (1 : ℝ)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hrhs : (1 * M ^ 2 * (1 / 2) * √ε) / (8 * M ^ 2 * (1 : ℝ)) = √ε / 16 := by
      have hM_ne : M ≠ 0 := hM.ne'
      field_simp
      ring
    linarith
  have hsqrt_le : √ε / 16 < R₀ := by
    have h1 : √ε ≤ √(2 * ε) := Real.sqrt_le_sqrt (by linarith)
    have h2 : 0 ≤ √ε := Real.sqrt_nonneg ε
    linarith
  exact (le_div_iff₀ (by positivity)).mpr (hprod.trans hsqrt_le.le)

private lemma iterBudget_mul_stepSize_le {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {R₀ α lam0 κ M ε μ : ℝ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M) (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀_gt : √(2 * ε) < R₀) :
    (iterBudget n R₀ lam0 κ M ε μ : ℝ) * stepSize n α lam0 κ M ε μ ≤
      17 * R₀ / (κ * α * √lam0) := by
  have hR₀_pos : 0 < R₀ := (Real.sqrt_pos.mpr (by positivity)).trans hR₀_gt
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hη_pos : 0 < stepSize n α lam0 κ M ε μ :=
    stepSize_pos hn hα hlam0 hκ hM hε hμ1
  let A : ℝ := (128 * M ^ 2 * (n : ℝ) * R₀) / ((1 - μ) * κ ^ 2 * lam0 * √ε)
  have hA_nonneg : 0 ≤ A := by positivity
  have hceil : (iterBudget n R₀ lam0 κ M ε μ : ℝ) ≤ A + 1 := by
    rw [iterBudget_def]
    exact (Nat.ceil_lt_add_one hA_nonneg).le
  have hA_eta : A * stepSize n α lam0 κ M ε μ = 16 * R₀ / (κ * α * √lam0) := by
    dsimp only [A]
    rw [stepSize_def]
    have hsqrt_prod : √(lam0 * ε) = √lam0 * √ε := Real.sqrt_mul hlam0.le ε
    have hsqrt_sq : √lam0 * √lam0 = lam0 := Real.mul_self_sqrt hlam0.le
    rw [hsqrt_prod, mul_div_assoc', div_mul_div_comm]
    refine (div_eq_div_iff (by positivity) (by positivity)).mpr ?_
    have hrew :
        (128 * M ^ 2 * (n : ℝ) * R₀ * ((1 - μ) * (κ * (√lam0 * √ε)))) * (κ * α * √lam0) =
          128 * M ^ 2 * (n : ℝ) * R₀ * (1 - μ) * κ ^ 2 * (√lam0 * √lam0) * √ε * α := by
      ring
    rw [hrew, hsqrt_sq]
    ring
  have hη_le : stepSize n α lam0 κ M ε μ ≤ R₀ / (κ * α * √lam0) :=
    stepSize_le_initResidualBound_div hn hx hα hlam0 hlam0_le hκ hM hκM hε hμ0 hμ1 hR₀_gt
  have hadd : 16 * R₀ / (κ * α * √lam0) + R₀ / (κ * α * √lam0) = 17 * R₀ / (κ * α * √lam0) := by
    ring
  calc
    (iterBudget n R₀ lam0 κ M ε μ : ℝ) * stepSize n α lam0 κ M ε μ
      ≤ (A + 1) * stepSize n α lam0 κ M ε μ :=
        mul_le_mul_of_nonneg_right hceil hη_pos.le
    _ = A * stepSize n α lam0 κ M ε μ + stepSize n α lam0 κ M ε μ := by ring
    _ ≤ 17 * R₀ / (κ * α * √lam0) := by linarith
    _ = 17 * R₀ / (κ * α * √lam0) := rfl

private lemma muonTrajW_mem_stabilityBall_of_le {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α lam0 κ M ε η μ : ℝ} {T : ℕ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hη : η = stepSize n α lam0 κ M ε μ)
    (hT : T = iterBudget n R₀ lam0 κ M ε μ)
    (hR₀_gt : √(2 * ε) < R₀)
    {t : ℕ} (ht : t ≤ T) :
    muonTrajW K p m n a x y η μ W₀ t ∈ stabilityBall n R₀ α lam0 κ M W₀ := by
  have hκM : κ ≤ M := kappa_le_M_of_nsBounds hΦ
  have hR₀_pos : 0 < R₀ := (Real.sqrt_pos.mpr (by positivity)).trans hR₀_gt
  have hη_pos : 0 < η := hη ▸ stepSize_pos hn hα hlam0 hκ hM hε hμ1
  rw [mem_stabilityBall_iff, ballRadius_def]
  have hstep := frobNorm_muonTrajW_sub_init_le (p := p) (a := a) (x := x) (y := y)
    (η := η) (μ := μ) (W₀ := W₀) hκ hM hΦ hη_pos.le t
  have hbudget : (T : ℝ) * η ≤ 17 * R₀ / (κ * α * √lam0) := by
    rw [hT, hη]
    exact iterBudget_mul_stepSize_le hn hx hα hlam0 hlam0_le hκ hM hκM hε hμ0 hμ1 hR₀_gt
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
  calc
    frobNorm (muonTrajW K p m n a x y η μ W₀ t - W₀)
      ≤ (t : ℝ) * (η * (M * √(n : ℝ))) := hstep
    _ = ((t : ℝ) * η) * (M * √(n : ℝ)) := by ring
    _ ≤ ((T : ℝ) * η) * (M * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htT hη_pos.le) (by positivity)
    _ ≤ (17 * R₀ / (κ * α * √lam0)) * (M * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = (17 * M * √(n : ℝ) * R₀) / (κ * α * √lam0) := by ring
    _ ≤ (18 * M * √(n : ℝ) * R₀) / (κ * α * √lam0) := by
        have hpos : 0 ≤ M * √(n : ℝ) * R₀ := by positivity
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma ae_abs_eq_of_hasLaw_unifSign {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} {α : ℝ} (hα : 0 < α) {a : Ω → Fin m → ℝ}
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P) :
    ∀ᵐ ω ∂P, ∀ r : Fin m, |a ω r| = α := by
  rw [ae_all_iff]
  intro r
  have ha_sq : ∀ᵐ ω ∂P, a ω r ^ 2 = α ^ 2 := by
    have hset : MeasurableSet {z : ℝ | z ^ 2 = α ^ 2} :=
      measurableSet_eq_fun (measurable_id.pow_const 2) measurable_const
    have hpre : {ω | ¬ a ω r ^ 2 = α ^ 2} = (fun ω ↦ a ω r) ⁻¹' {z : ℝ | z ^ 2 = α ^ 2}ᶜ := rfl
    rw [ae_iff, hpre, ← Measure.map_apply_of_aemeasurable (ha_law r).aemeasurable hset.compl,
      (ha_law r).map_eq]
    exact ae_iff.mp (ae_sq_eq_unifSign α)
  filter_upwards [ha_sq] with ω hω
  rw [← abs_of_pos hα]
  have habs : |a ω r| ^ 2 = |α| ^ 2 := by simpa [sq_abs] using hω
  exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp habs

/-- Deterministic finite-time empirical squared loss guarantee for full-batch Muon on the good
initialization event. -/
theorem muon_training_guarantee_of_goodEvent {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α δ lam0 κ M ε η μ : ℝ} {T : ℕ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hη : η = stepSize n α lam0 κ M ε μ)
    (hT : T = iterBudget n R₀ lam0 κ M ε μ)
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀) :
    ∃ t ≤ T, loss y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ t)) ≤ ε := by
  have hE1 : ‖residual y (netOutput m n a x W₀)‖ ≤ R₀ :=
    (goodEvent1_def m n a x y R₀ W₀).mp
      (goodEvent_def m n a x y R₀ α δ lam0 κ M W₀ |>.mp hE).1
  rcases le_or_gt R₀ √(2 * ε) with hR₀_le | hR₀_gt
  · refine ⟨0, Nat.zero_le T, ?_⟩
    rw [muonTrajW_zero, loss_le_iff_norm_residual_le hε.le]
    exact hE1.trans hR₀_le
  · by_contra hno
    push Not at hno
    have hη_pos : 0 < η := hη ▸ stepSize_pos hn hα hlam0 hκ hM hε hμ1
    have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
    have h1μ_le : 1 - μ ≤ 1 := by linarith
    have hball : ∀ t ≤ T,
        muonTrajW K p m n a x y η μ W₀ t ∈ stabilityBall n R₀ α lam0 κ M W₀ :=
      fun t ht ↦ muonTrajW_mem_stabilityBall_of_le hn hx hα hlam0 hlam0_le hκ hM hΦ hε hμ0 hμ1
        hη hT hR₀_gt ht
    have hres_gt : ∀ t ≤ T,
        √(2 * ε) < ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ t))‖ :=
      fun t ht ↦ (lt_loss_iff_sqrt_lt_norm_residual hε.le).mp (hno t ht)
    have hdec : ∀ t ≤ T,
        ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ t))‖ ≤
          R₀ - (t : ℝ) * (κ * α * η * √lam0 / 16) := by
      intro t ht
      induction t with
      | zero =>
          simpa [muonTrajW_zero] using hE1
      | succ s ih =>
          have hs_le : s ≤ T := Nat.le_of_succ_le ht
          have halign := muon_momentum_alignment hn ha hx hα hδ hlam0 hlam0_le hκ hM hΦ hε
            hμ0 hμ1 hη_pos.le hR₀ hm hE (fun k hk ↦ hball k (hk.trans hs_le))
            (hres_gt s hs_le) (by rw [hη, stepSize_def])
          have hη_local :
              η ≤ κ * √lam0 *
                ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ /
                (8 * M ^ 2 * (n : ℝ) * α) := by
            have hsqrt_le : √(lam0 * ε) ≤ √lam0 *
                ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ := by
              have h1 : √(lam0 * ε) = √lam0 * √ε := Real.sqrt_mul hlam0.le ε
              have h2 : √ε ≤ √(2 * ε) := Real.sqrt_le_sqrt (by linarith)
              rw [h1]
              exact mul_le_mul_of_nonneg_left (h2.trans (hres_gt s hs_le).le)
                (Real.sqrt_nonneg lam0)
            conv_lhs => rw [hη, stepSize_def]
            calc
              (1 - μ) * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α))
                ≤ 1 * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α)) :=
                  mul_le_mul_of_nonneg_right h1μ_le (by positivity)
              _ = κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α) := one_mul _
              _ ≤ κ * (√lam0 *
                    ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖) /
                    (8 * M ^ 2 * (n : ℝ) * α) := by gcongr
              _ = κ * √lam0 *
                    ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ /
                    (8 * M ^ 2 * (n : ℝ) * α) := by ring
          have hstep := muon_step_linear_descent hn ha hx hα hδ hlam0 hlam0_le hκ hM hΦ
            hη_pos.le hR₀ hm hE (hball s hs_le) (hball (s + 1) ht) halign hη_local
          have ihs := ih hs_le
          push_cast
          linarith
    have hT_bound := hdec T le_rfl
    have hT_ge : R₀ ≤ (T : ℝ) * (κ * α * η * √lam0 / 16) := by
      have hceil :
          (128 * M ^ 2 * (n : ℝ) * R₀) / ((1 - μ) * κ ^ 2 * lam0 * √ε) ≤ (T : ℝ) := by
        rw [hT, iterBudget_def]
        exact Nat.le_ceil _
      have hstep_eq :
          κ * α * η * √lam0 / 16 =
            ((1 - μ) * κ ^ 2 * lam0 * √ε) / (128 * M ^ 2 * (n : ℝ)) := by
        rw [hη, stepSize_def]
        have hsqrt_prod : √(lam0 * ε) = √lam0 * √ε := Real.sqrt_mul hlam0.le ε
        have hsqrt_sq : √lam0 * √lam0 = lam0 := Real.mul_self_sqrt hlam0.le
        rw [hsqrt_prod]
        have hM_ne : M ≠ 0 := hM.ne'
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hα_ne : α ≠ 0 := hα.ne'
        calc
          κ * α * ((1 - μ) * (κ * (√lam0 * √ε) / (8 * M ^ 2 * (n : ℝ) * α))) * √lam0 / 16
            = (1 - μ) * κ ^ 2 * (√lam0 * √lam0) * √ε * α / (128 * M ^ 2 * (n : ℝ) * α) := by ring
          _ = ((1 - μ) * κ ^ 2 * lam0 * √ε) / (128 * M ^ 2 * (n : ℝ)) := by
              rw [hsqrt_sq]
              field_simp
      rw [hstep_eq]
      calc
        R₀ = ((128 * M ^ 2 * (n : ℝ) * R₀) / ((1 - μ) * κ ^ 2 * lam0 * √ε)) *
              (((1 - μ) * κ ^ 2 * lam0 * √ε) / (128 * M ^ 2 * (n : ℝ))) := by
            have h1μ_ne : 1 - μ ≠ 0 := h1μ.ne'
            have hκ_ne : κ ≠ 0 := hκ.ne'
            have hM_ne : M ≠ 0 := hM.ne'
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            have hlam0_ne : lam0 ≠ 0 := hlam0.ne'
            have hε_ne : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
            field_simp
        _ ≤ (T : ℝ) * (((1 - μ) * κ ^ 2 * lam0 * √ε) / (128 * M ^ 2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hceil (by positivity)
    have hT_pos : 0 < ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ T))‖ :=
      (Real.sqrt_pos.mpr (by positivity)).trans (hres_gt T le_rfl)
    linarith

/-- High-probability finite-time empirical squared loss guarantee for full-batch Muon over an
arbitrary probability space carrying independent `Unif{±α}` output weights and `𝒩(0, I_d)`
initial hidden-layer weight columns. -/
theorem muon_training_guarantee_of_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p : Fin K → Polynomial ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M ε η μ : ℝ} {T : ℕ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hη : η = stepSize n α lam0 κ M ε μ)
    (hT : T = iterBudget n R₀ lam0 κ M ε μ)
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (ha_meas : Measurable a) (hW₀_meas : Measurable W₀)
    (ha_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ a ω r) P)
    (hW₀_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ colVec (W₀ ω) r) P)
    (haW₀_indep : ProbabilityTheory.IndepFun a W₀ P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    1 - δ ≤ P.real
      {ω : Ω |
        ∃ t ≤ T, loss y (netOutput m n (a ω) x
          (muonTrajW K p m n (a ω) x y η μ (W₀ ω) t)) ≤ ε} := by
  have hκM : κ ≤ M := kappa_le_M_of_nsBounds hΦ
  have hprob := prob_goodEvent_ge P hn hx hα hlam0_pos hlam0_eq hδ_pos hδ_lt hκ hM hκM
    hR₀ hm ha_meas hW₀_meas ha_indep hW₀_indep haW₀_indep ha_law hW₀_law
  have ha_abs := ae_abs_eq_of_hasLaw_unifSign P hα ha_law
  have hcongr :
      {ω : Ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω)} =ᵐ[P]
        {ω : Ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω) ∧
          ∀ r : Fin m, |a ω r| = α} := by
    filter_upwards [ha_abs] with ω hω
    exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
  have hsub :
      {ω : Ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω) ∧
        ∀ r : Fin m, |a ω r| = α} ⊆
      {ω : Ω |
        ∃ t ≤ T, loss y (netOutput m n (a ω) x
          (muonTrajW K p m n (a ω) x y η μ (W₀ ω) t)) ≤ ε} := by
    intro ω ⟨hE, ha⟩
    exact muon_training_guarantee_of_goodEvent hn ha hx hα hδ_pos hlam0_pos hlam0_eq.le
      hκ hM hΦ hε hμ0 hμ1 hR₀ hm hη hT hE
  calc
    1 - δ ≤ P.real {ω : Ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω)} := hprob
    _ = P.real {ω : Ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω) ∧
          ∀ r : Fin m, |a ω r| = α} := measureReal_congr hcongr
    _ ≤ P.real {ω : Ω |
          ∃ t ≤ T, loss y (netOutput m n (a ω) x
            (muonTrajW K p m n (a ω) x y η μ (W₀ ω) t)) ≤ ε} := measureReal_mono hsub

/-- High-probability finite-time empirical squared loss guarantee for full-batch Muon over the
canonical product initialization space `(CanonicalInitSpace d m, canonicalInitMeasure d m α)`. -/
theorem muon_training_guarantee {p : Fin K → Polynomial ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M ε η μ : ℝ} {T : ℕ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hη : η = stepSize n α lam0 κ M ε μ)
    (hT : T = iterBudget n R₀ lam0 κ M ε μ) :
    1 - δ ≤ (canonicalInitMeasure d m α).real
      {ω : CanonicalInitSpace d m |
        ∃ t ≤ T, loss y (netOutput m n (canonicalA d m ω) x
          (muonTrajW K p m n (canonicalA d m ω) x y η μ (canonicalW₀ d m ω) t)) ≤ ε} :=
  muon_training_guarantee_of_law (canonicalInitMeasure d m α) hn hx hα hlam0_pos hlam0_eq
    hδ_pos hδ_lt hκ hM hΦ hε hμ0 hμ1 hR₀ hm hη hT (measurable_canonicalA d m)
    (measurable_canonicalW₀ d m) (iIndepFun_canonicalA_coord d m α)
    (iIndepFun_colVec_canonicalW₀ d m α) (indepFun_canonicalA_canonicalW₀ d m α)
    (hasLaw_canonicalA_coord d m α) (hasLaw_colVec_canonicalW₀ d m α)

/-- Extended non-negative measure formulation of the high-probability finite-time empirical
squared loss guarantee for full-batch Muon. -/
theorem muon_training_guarantee_ennreal {p : Fin K → Polynomial ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M ε η μ : ℝ} {T : ℕ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hη : η = stepSize n α lam0 κ M ε μ)
    (hT : T = iterBudget n R₀ lam0 κ M ε μ) :
    ENNReal.ofReal (1 - δ) ≤ canonicalInitMeasure d m α
      {ω : CanonicalInitSpace d m |
        ∃ t ≤ T, loss y (netOutput m n (canonicalA d m ω) x
          (muonTrajW K p m n (canonicalA d m ω) x y η μ (canonicalW₀ d m ω) t)) ≤ ε} := by
  have hreal := muon_training_guarantee (d := d) (m := m) (p := p) (x := x) (y := y)
    hn hx hα hlam0_pos hlam0_eq hδ_pos hδ_lt hκ hM hΦ hε hμ0 hμ1 hR₀ hm hη hT
  exact ENNReal.ofReal_le_of_le_toReal hreal

/-- High-probability finite-time guarantee for the early-stopping full-batch Muon algorithm. -/
theorem muonAlg_training_guarantee {p : Fin K → Polynomial ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M ε η μ : ℝ} {T : ℕ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hη : η = stepSize n α lam0 κ M ε μ)
    (hT : T = iterBudget n R₀ lam0 κ M ε μ) :
    1 - δ ≤ (canonicalInitMeasure d m α).real
      {ω : CanonicalInitSpace d m |
        loss y (netOutput m n (canonicalA d m ω) x
          (muonAlg K p m n (canonicalA d m ω) x y η μ ε (canonicalW₀ d m ω) T)) ≤ ε} := by
  have htraj := muon_training_guarantee (d := d) (m := m) (p := p) (x := x) (y := y)
    hn hx hα hlam0_pos hlam0_eq hδ_pos hδ_lt hκ hM hΦ hε hμ0 hμ1 hR₀ hm hη hT
  have hsub :
      {ω : CanonicalInitSpace d m |
        ∃ t ≤ T, loss y (netOutput m n (canonicalA d m ω) x
          (muonTrajW K p m n (canonicalA d m ω) x y η μ (canonicalW₀ d m ω) t)) ≤ ε} ⊆
      {ω : CanonicalInitSpace d m |
        loss y (netOutput m n (canonicalA d m ω) x
          (muonAlg K p m n (canonicalA d m ω) x y η μ ε (canonicalW₀ d m ω) T)) ≤ ε} :=
    fun ω hω ↦ loss_muonAlg_le_of_exists_le K p m n (canonicalA d m ω) x y η μ ε
      (canonicalW₀ d m ω) T hω
  exact htraj.trans (measureReal_mono hsub)

/-- Specialization of the finite-time Muon training guarantee to Muon's tuned five-step
Newton--Schulz schedule (`K = 5`, `κ = 2/3`, `M = 5/4`). -/
theorem muon_tuned_five_step_guarantee
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 ε η μ : ℝ} {T : ℕ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 (2 / 3) (5 / 4) ≤ (m : ℝ))
    (hη : η = stepSize n α lam0 (2 / 3) (5 / 4) ε μ)
    (hT : T = iterBudget n R₀ lam0 (2 / 3) (5 / 4) ε μ) :
    1 - δ ≤ (canonicalInitMeasure d m α).real
      {ω : CanonicalInitSpace d m |
        ∃ t ≤ T, loss y (netOutput m n (canonicalA d m ω) x
          (muonTrajW 5 (fun _ ↦ tunedPoly) m n (canonicalA d m ω) x y η μ
            (canonicalW₀ d m ω) t)) ≤ ε} :=
  muon_training_guarantee (d := d) (m := m) (p := fun _ ↦ tunedPoly) (x := x) (y := y)
    hn hx hα hlam0_pos hlam0_eq hδ_pos hδ_lt (by norm_num) (by norm_num)
    tunedPoly_nsPolyPhi_le_and_ge hε hμ0 hμ1 hR₀ hm hη hT

/-- Specialization of the finite-time Muon training guarantee to zero-step Frobenius-normalized
momentum gradient descent (`K = 0`, `κ = M = 1`). -/
theorem muon_zero_step_guarantee {p : Fin 0 → Polynomial ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 ε η μ : ℝ} {T : ℕ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 1 1 ≤ (m : ℝ))
    (hη : η = stepSize n α lam0 1 1 ε μ)
    (hT : T = iterBudget n R₀ lam0 1 1 ε μ) :
    1 - δ ≤ (canonicalInitMeasure d m α).real
      {ω : CanonicalInitSpace d m |
        ∃ t ≤ T, loss y (netOutput m n (canonicalA d m ω) x
          (muonTrajW 0 p m n (canonicalA d m ω) x y η μ (canonicalW₀ d m ω) t)) ≤ ε} :=
  muon_training_guarantee (d := d) (m := m) (p := p) (x := x) (y := y)
    hn hx hα hlam0_pos hlam0_eq hδ_pos hδ_lt zero_lt_one zero_lt_one
    (fun z hz ↦ by simp only [nsPolyPhi_zero, one_mul]; exact ⟨le_rfl, hz.2⟩)
    hε hμ0 hμ1 hR₀ hm hη hT

/-- Non-vacuity witness on a concrete two-dimensional orthonormal dataset with nonzero target
labels, momentum `μ = 1/2`, and five tuned Newton--Schulz steps: all hypotheses of the main
finite-time Muon guarantee and early-stopping algorithm guarantee are jointly satisfied with
strictly positive width `m`, initial residual bound `R_0`, step size `η`, and iteration budget
`T`. -/
theorem exists_nondegenerate_muon_training_instance :
    ∃ (m : ℕ) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))
      (R₀ η : ℝ) (T : ℕ),
      0 < m ∧ (∀ i : Fin 2, ‖x i‖ = 1) ∧ y ≠ 0 ∧ 0 < R₀ ∧ 0 < η ∧ 0 < T ∧
      (1 / 2 : ℝ) ≤ (canonicalInitMeasure 2 m 1).real
        {ω : CanonicalInitSpace 2 m |
          ∃ t ≤ T, loss y (netOutput m 2 (canonicalA 2 m ω) x
            (muonTrajW 5 (fun _ ↦ tunedPoly) m 2 (canonicalA 2 m ω) x y η (1 / 2)
              (canonicalW₀ 2 m ω) t)) ≤ 1 / 4} ∧
      (1 / 2 : ℝ) ≤ (canonicalInitMeasure 2 m 1).real
        {ω : CanonicalInitSpace 2 m |
          loss y (netOutput m 2 (canonicalA 2 m ω) x
            (muonAlg 5 (fun _ ↦ tunedPoly) m 2 (canonicalA 2 m ω) x y η (1 / 2) (1 / 4)
              (canonicalW₀ 2 m ω) T)) ≤ 1 / 4} := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hx : ∀ i : Fin 2, ‖x i‖ = 1 := by
    intro i
    fin_cases i
    · have hsq : ‖x 0‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    · have hsq : ‖x 1‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hy_ne : y ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [y] at hcoord
  have hx01 : ⟪x 0, x 1⟫_ℝ = 0 := by
    simp [x, PiLp.inner_apply]
  have hx10 : ⟪x 1, x 0⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hx01
  have hH00 : hInfMatrix x 0 0 = 1 / 2 := hInfMatrix_diag hx 0
  have hH11 : hInfMatrix x 1 1 = 1 / 2 := hInfMatrix_diag hx 1
  have hH01 : hInfMatrix x 0 1 = 0 := by
    rw [hInfMatrix_apply, hx01]
    ring
  have hH10 : hInfMatrix x 1 0 = 0 := by
    rw [hInfMatrix_apply, hx10]
    ring
  have hlam0_ge : (1 / 2 : ℝ) ≤ minEigenvalue (hInfMatrix_isHermitian x) (by omega) := by
    refine le_minEigenvalue_of_forall_inner (hInfMatrix_isHermitian x) (by omega) fun q ↦ ?_
    have hquad :
        ⟪q, (hInfMatrix x).toEuclideanLin q⟫_ℝ = (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, hH00, hH01, hH10, hH11, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
        sq_abs]
      ring
    exact hquad.ge
  have hlam0_eq : (1 / 2 : ℝ) = minEigenvalue (hInfMatrix_isHermitian x) (by omega) :=
    le_antisymm hlam0_ge (minEigenvalue_hInfMatrix_le_half hx (by omega))
  let W : ℝ := widthThreshold 2 (‖y‖ ^ 2) 1 (1 / 2) (1 / 2) (2 / 3) (5 / 4)
  let m : ℕ := ⌈W⌉₊
  let R₀ : ℝ := initResidualBound 2 (‖y‖ ^ 2) 1 (1 / 2)
  let η : ℝ := stepSize 2 1 (1 / 2) (2 / 3) (5 / 4) (1 / 4) (1 / 2)
  let T : ℕ := iterBudget 2 R₀ (1 / 2) (2 / 3) (5 / 4) (1 / 4) (1 / 2)
  have hm : W ≤ (m : ℝ) := Nat.le_ceil W
  have hW_pos : 0 < W := by
    dsimp only [W]
    rw [widthThreshold_def]
    have h1 : (0 : ℝ) < (2 : ℝ) + ‖y‖ ^ 2 / (1 : ℝ) ^ 2 := by positivity
    positivity
  have hm_pos : 0 < m := Nat.cast_pos.mp (hW_pos.trans_le hm)
  have hη_pos : 0 < η := stepSize_pos (by omega) zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hR₀_pos : 0 < R₀ := initResidualBound_pos (by omega) (sq_nonneg _) zero_lt_one (by norm_num)
  have hT_pos : 0 < T := by
    rw [Nat.pos_iff_ne_zero]
    intro hT0
    have hceil : (128 * (5 / 4 : ℝ) ^ 2 * (2 : ℝ) * R₀) /
        ((1 - 1 / 2) * (2 / 3 : ℝ) ^ 2 * (1 / 2) * √(1 / 4)) ≤ (T : ℝ) :=
      Nat.le_ceil _
    rw [hT0, Nat.cast_zero] at hceil
    have hnum_pos : 0 < (128 * (5 / 4 : ℝ) ^ 2 * (2 : ℝ) * R₀) /
        ((1 - 1 / 2) * (2 / 3 : ℝ) ^ 2 * (1 / 2) * √(1 / 4)) := by positivity
    linarith
  have hprob_traj := muon_tuned_five_step_guarantee (d := 2) (m := m) (x := x) (y := y)
    (R₀ := R₀) (α := 1) (δ := 1 / 2) (lam0 := 1 / 2) (ε := 1 / 4) (η := η) (μ := 1 / 2) (T := T)
    (by omega) hx zero_lt_one (by norm_num) hlam0_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl hm rfl rfl
  have hprob_alg := muonAlg_training_guarantee (d := 2) (m := m)
    (p := fun _ ↦ tunedPoly) (x := x) (y := y)
    (R₀ := R₀) (α := 1) (δ := 1 / 2) (lam0 := 1 / 2) (κ := 2 / 3) (M := 5 / 4)
    (ε := 1 / 4) (η := η) (μ := 1 / 2) (T := T)
    (by omega) hx zero_lt_one (by norm_num) hlam0_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) tunedPoly_nsPolyPhi_le_and_ge
    (by norm_num) (by norm_num) (by norm_num) rfl hm rfl rfl
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hprob_traj hprob_alg
  exact ⟨m, x, y, R₀, η, T, hm_pos, hx, hy_ne, hR₀_pos, hη_pos, hT_pos, hprob_traj, hprob_alg⟩

end MainProof

end Papers.arxiv_2610_03306
