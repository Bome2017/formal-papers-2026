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

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.Controllability.Gramian
public import Papers.arxiv_2607_24595.Common

/-!
# Discrete-Time Periodic Delayed Feedback Definitions and Algebraic Identities

Discrete-time interval suprema, fixed-time ISS predicate (Definition 3), nominal controllability
and nilpotency assumption (Assumption 3), switching, controllability Gramian, periodic gain,
measurement models, closed-loop variation-of-constants formulas, block cancellation
identities, and contraction-constant APIs for `arXiv:2607.24595v3`.

## Main declarations

* `dtIntervalSup`, `dtIntervalSup_of_le`, `norm_le_dtIntervalSup`, `dtIntervalSup_le`,
  `dtIntervalSup_nonneg`, `dtIntervalSup_mono`: discrete interval supremum API on `ℕ`.
* `IsDtFixedTimeISS`, `isDtFixedTimeISS_def`, `isDtFixedTimeISS_iff`: Definition 3 discrete-time
  fixed-time ISS predicate.
* `DtNominalAssump`, `DtNominalAssump.pos_index`, `DtNominalAssump.pow_n_eq_zero`,
  `DtNominalAssump.isUnit_Ad`: Assumption 3 controllability and nilpotency
  index predicate.
* `dtSwitch`, `dtGramian`, `dtGainBlock`, `dtGain`, `dtMeasConst`, `dtMeasVarying`, `dtControl`:
  switching indicator, controllability Gramian, periodic feedback gain, delayed measurements, and
  periodic delayed controller.
* `IsDtSol`, `IsDtSol.eq_sum`, `IsDtSol.eq_sum_succ`: closed-loop solution predicate and
  variation-of-constants identities.
* `dtDeltaBlock`, `pow_mul_dtDeltaBlock_eq`, `dtDeltaBlock_three_mul_sub_one`, `dtThetaBlock`,
  `dtFd`: block-transition matrices and Gramian-cancellation identities.
* `dtEta`, `dtAlpha1`, `dtAlpha2`, `dtRho0`, `dtRho1`, `dtRho`, `dtDeltaGain`: ISS contraction and
  gain constants with bounds, comparisons, and zero-perturbation annihilation results.
-/

public section

namespace Papers.arxiv_2607_24595

open scoped Matrix Matrix.Norms.L2Operator

section IntervalSupAPI

/-- Discrete interval supremum `sup_{j ∈ [a, b]} ‖x j‖` on `ℕ`. -/
noncomputable def dtIntervalSup {E : Type*} [Norm E] (x : ℕ → E) (a b : ℕ) : ℝ :=
  if h : a ≤ b then
    Finset.sup' (Finset.Icc a b) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun j ↦ ‖x j‖)
  else 0

/-- Defining equation for `dtIntervalSup`. -/
theorem dtIntervalSup_def {E : Type*} [Norm E] (x : ℕ → E) (a b : ℕ) :
    dtIntervalSup x a b = if h : a ≤ b then
      Finset.sup' (Finset.Icc a b) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun j ↦ ‖x j‖)
    else 0 := by rfl

/-- Evaluation of `dtIntervalSup` when `a ≤ b`. -/
theorem dtIntervalSup_of_le {E : Type*} [Norm E] (x : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    dtIntervalSup x a b =
      Finset.sup' (Finset.Icc a b) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩ (fun j ↦ ‖x j‖) := by
  rw [dtIntervalSup_def]; exact dite_eq_left hab

/-- Pointwise norm bound by `dtIntervalSup` for `j ∈ [a, b]`. -/
theorem norm_le_dtIntervalSup {E : Type*} [Norm E] (x : ℕ → E) {a b j : ℕ}
    (hj : j ∈ Finset.Icc a b) : ‖x j‖ ≤ dtIntervalSup x a b := by
  have hab : a ≤ b := by rw [Finset.mem_Icc] at hj; omega
  rw [dtIntervalSup_of_le x hab]; exact Finset.le_sup' (fun i ↦ ‖x i‖) hj

/-- Upper bound criterion for `dtIntervalSup` when `a ≤ b`. -/
theorem dtIntervalSup_le {E : Type*} [Norm E] (x : ℕ → E) {a b : ℕ} {C : ℝ} (hab : a ≤ b)
    (h : ∀ j ∈ Finset.Icc a b, ‖x j‖ ≤ C) : dtIntervalSup x a b ≤ C := by
  rw [dtIntervalSup_of_le x hab]; exact Finset.sup'_le _ _ h

/-- Nonnegativity of `dtIntervalSup`. -/
theorem dtIntervalSup_nonneg {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (a b : ℕ) :
    0 ≤ dtIntervalSup x a b := by
  by_cases hab : a ≤ b
  · exact le_trans (norm_nonneg (x a))
      (norm_le_dtIntervalSup x (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
  · rw [dtIntervalSup_def, dite_eq_right hab]

/-- Monotonicity of `dtIntervalSup` under subinterval inclusion when `a₁ ≤ b₁`. -/
theorem dtIntervalSup_mono {E : Type*} [Norm E] (x : ℕ → E) {a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ ≤ b₁) (hsub : Finset.Icc a₁ b₁ ⊆ Finset.Icc a₂ b₂) :
    dtIntervalSup x a₁ b₁ ≤ dtIntervalSup x a₂ b₂ :=
  dtIntervalSup_le x hab₁ fun _ hj ↦ norm_le_dtIntervalSup x (hsub hj)

end IntervalSupAPI

section FixedTimeISS

/-- **Definition 3**: discrete-time fixed-time input-to-state
stability (fixed-time ISS) with respect to admissible initial states, admissible disturbance
sequences, and solution predicate `IsSol`. -/
def IsDtFixedTimeISS {D E : Type*} [Norm D] [Norm E] (AdmissibleInit : E → Prop)
    (AdmissibleDist : (ℕ → D) → Prop) (IsSol : E → (ℕ → D) → (ℕ → E) → Prop) : Prop :=
  ∃ (φ : ℝ → ℝ) (T₁ T₂ : ℕ), ODE.IsClassK φ ∧ T₂ ≤ T₁ ∧
    ∀ x₀ : E, AdmissibleInit x₀ → ∀ vd : ℕ → D, AdmissibleDist vd →
      (∃! x : ℕ → E, x 0 = x₀ ∧ IsSol x₀ vd x) ∧
      ∀ x : ℕ → E, x 0 = x₀ → IsSol x₀ vd x →
        ∀ k : ℕ, T₁ ≤ k → ‖x k‖ ≤ φ (dtIntervalSup vd (k - T₂) k)

/-- Defining proposition for `IsDtFixedTimeISS`. -/
theorem isDtFixedTimeISS_def {D E : Type*} [Norm D] [Norm E] (AdmissibleInit : E → Prop)
    (AdmissibleDist : (ℕ → D) → Prop) (IsSol : E → (ℕ → D) → (ℕ → E) → Prop) :
    IsDtFixedTimeISS AdmissibleInit AdmissibleDist IsSol =
      (∃ (φ : ℝ → ℝ) (T₁ T₂ : ℕ), ODE.IsClassK φ ∧ T₂ ≤ T₁ ∧
        ∀ x₀ : E, AdmissibleInit x₀ → ∀ vd : ℕ → D, AdmissibleDist vd →
          (∃! x : ℕ → E, x 0 = x₀ ∧ IsSol x₀ vd x) ∧
          ∀ x : ℕ → E, x 0 = x₀ → IsSol x₀ vd x →
            ∀ k : ℕ, T₁ ≤ k → ‖x k‖ ≤ φ (dtIntervalSup vd (k - T₂) k)) := by rfl

/-- Characterization of `IsDtFixedTimeISS`. -/
theorem isDtFixedTimeISS_iff {D E : Type*} [Norm D] [Norm E] (AdmissibleInit : E → Prop)
    (AdmissibleDist : (ℕ → D) → Prop) (IsSol : E → (ℕ → D) → (ℕ → E) → Prop) :
    IsDtFixedTimeISS AdmissibleInit AdmissibleDist IsSol ↔
      ∃ (φ : ℝ → ℝ) (T₁ T₂ : ℕ), ODE.IsClassK φ ∧ T₂ ≤ T₁ ∧
        ∀ x₀ : E, AdmissibleInit x₀ → ∀ vd : ℕ → D, AdmissibleDist vd →
          (∃! x : ℕ → E, x 0 = x₀ ∧ IsSol x₀ vd x) ∧
          ∀ x : ℕ → E, x 0 = x₀ → IsSol x₀ vd x →
            ∀ k : ℕ, T₁ ≤ k → ‖x k‖ ≤ φ (dtIntervalSup vd (k - T₂) k) :=
  Iff.rfl

end FixedTimeISS

section NominalAssumption

/-- **Assumption 3**: `(Ad, Bd₀)` is controllable and `Ad - 1` is nilpotent
with nilpotency index `qd ≤ n`, i.e., `(Ad - 1) ^ qd = 0` and `(Ad - 1) ^ (qd - 1) ≠ 0`. -/
def DtNominalAssump {n m : ℕ} (qd : ℕ) (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Matrix.IsControllable Ad Bd₀ ∧ qd ≤ n ∧ (Ad - 1) ^ qd = 0 ∧ (Ad - 1) ^ (qd - 1) ≠ 0

/-- Defining proposition for `DtNominalAssump`. -/
theorem dtNominalAssump_def {n m : ℕ} (qd : ℕ) (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) :
    DtNominalAssump qd Ad Bd₀ =
      (Matrix.IsControllable Ad Bd₀ ∧ qd ≤ n ∧ (Ad - 1) ^ qd = 0 ∧
        (Ad - 1) ^ (qd - 1) ≠ 0) := by
  rfl

/-- Characterization of `DtNominalAssump`. -/
@[simp]
theorem dtNominalAssump_iff {n m : ℕ} (qd : ℕ) (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) :
    DtNominalAssump qd Ad Bd₀ ↔
      Matrix.IsControllable Ad Bd₀ ∧ qd ≤ n ∧ (Ad - 1) ^ qd = 0 ∧
        (Ad - 1) ^ (qd - 1) ≠ 0 :=
  Iff.rfl

/-- Positivity of `qd` and `n` from `DtNominalAssump qd Ad Bd₀`. -/
theorem DtNominalAssump.pos_index {n m qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} (h : DtNominalAssump qd Ad Bd₀) : 1 ≤ qd ∧ 1 ≤ n := by
  have hqd : 1 ≤ qd := by
    by_contra h0
    have hqd0 : qd = 0 := by omega
    have h1 := h.2.2.1
    have h2 := h.2.2.2
    rw [hqd0] at h1 h2
    rw [Nat.zero_sub] at h2
    exact h2 h1
  exact ⟨hqd, hqd.trans h.2.1⟩

/-- Every matrix satisfying `DtNominalAssump qd Ad Bd₀` satisfies `(Ad - 1) ^ n = 0`. -/
theorem DtNominalAssump.pow_n_eq_zero {n m qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} (h : DtNominalAssump qd Ad Bd₀) : (Ad - 1) ^ n = 0 := by
  have hpow : (Ad - 1) ^ n = (Ad - 1) ^ (qd + (n - qd)) :=
    congrArg ((Ad - 1) ^ ·) (Nat.add_sub_of_le h.2.1).symm
  rw [hpow, pow_add, h.2.2.1, zero_mul]

/-- Invertibility of `Ad` from `DtNominalAssump qd Ad Bd₀`. -/
theorem DtNominalAssump.isUnit_Ad {n m qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} (h : DtNominalAssump qd Ad Bd₀) : IsUnit Ad :=
  isUnit_of_sub_one_pow_eq_zero_of h.2.2.1

end NominalAssumption

section SwitchingGramianControl
variable {n m : ℕ}

/-- Periodic discrete-time switching indicator `p(k)` on `3 * h`-step intervals. -/
def dtSwitch (h k : ℕ) : ℝ := if k % (3 * h) < 2 * h then 0 else 1

/-- Defining equation for `dtSwitch`. -/
theorem dtSwitch_def (h k : ℕ) : dtSwitch h k = if k % (3 * h) < 2 * h then 0 else 1 := by rfl

/-- Periodicity of `dtSwitch` under shifts by `3 * h`. -/
@[simp] theorem dtSwitch_add_three_mul (h k : ℕ) : dtSwitch h (k + 3 * h) = dtSwitch h k := by
  simp [dtSwitch_def]

/-- Reduction of `dtSwitch` modulo `3 * h` on `3 * h * l + r`. -/
theorem dtSwitch_three_mul_add (h l r : ℕ) : dtSwitch h (3 * h * l + r) = dtSwitch h r := by
  simp [dtSwitch_def, Nat.add_mod]

/-- Nonnegativity of `dtSwitch`. -/
theorem dtSwitch_nonneg (h k : ℕ) : 0 ≤ dtSwitch h k := by
  rw [dtSwitch_def]; split_ifs <;> norm_num

/-- Upper bound `dtSwitch h k ≤ 1`. -/
theorem dtSwitch_le_one (h k : ℕ) : dtSwitch h k ≤ 1 := by
  rw [dtSwitch_def]; split_ifs <;> norm_num

/-- `dtSwitch` vanishes whenever `k % (3 * h) < 2 * h`. -/
theorem dtSwitch_eq_zero_of_mod_lt {h k : ℕ} (hk : k % (3 * h) < 2 * h) : dtSwitch h k = 0 := by
  rw [dtSwitch_def, ite_eq_left_iff]; exact fun h ↦ absurd hk h

/-- `dtSwitch` equals `1` whenever `2 * h ≤ k % (3 * h)`. -/
theorem dtSwitch_eq_one_of_le_mod {h k : ℕ} (hk : 2 * h ≤ k % (3 * h)) : dtSwitch h k = 1 := by
  rw [dtSwitch_def, ite_eq_right_iff]; intro; omega

/-- On `[3 * h * l, 3 * h * l + 2 * h - 1]` with `0 < h`, `dtSwitch h k = 0`. -/
theorem dtSwitch_eq_zero_of_mem {h l k : ℕ} (hh : 0 < h)
    (hk : k ∈ Finset.Icc (3 * h * l) (3 * h * l + 2 * h - 1)) : dtSwitch h k = 0 := by
  rw [Finset.mem_Icc] at hk
  obtain ⟨r, rfl⟩ : ∃ r, k = 3 * h * l + r := ⟨k - 3 * h * l, by omega⟩
  rw [dtSwitch_three_mul_add]
  exact dtSwitch_eq_zero_of_mod_lt (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- On `[3 * h * l + 2 * h, 3 * h * l + 3 * h - 1]` with `0 < h`, `dtSwitch h k = 1`. -/
theorem dtSwitch_eq_one_of_mem {h l k : ℕ} (hh : 0 < h)
    (hk : k ∈ Finset.Icc (3 * h * l + 2 * h) (3 * h * l + 3 * h - 1)) : dtSwitch h k = 1 := by
  rw [Finset.mem_Icc] at hk
  obtain ⟨r, rfl⟩ : ∃ r, k = 3 * h * l + r := ⟨k - 3 * h * l, by omega⟩
  rw [dtSwitch_three_mul_add]
  exact dtSwitch_eq_one_of_le_mod (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- Discrete-time `h`-step controllability Gramian `∑ k < h, (Ad^k Bd₀)(Ad^k Bd₀)ᵀ`. -/
noncomputable def dtGramian (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.controllabilityGramian Ad Bd₀ h

/-- Defining equation for `dtGramian`. -/
theorem dtGramian_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h : ℕ) : dtGramian Ad Bd₀ h = Matrix.controllabilityGramian Ad Bd₀ h := by rfl

/-- Expanded transpose-power sum formula for `dtGramian`. -/
theorem dtGramian_eq_sum_mul_transpose_pow (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) :
    dtGramian Ad Bd₀ h = ∑ k ∈ Finset.range h, Ad ^ k * Bd₀ * Bd₀ᵀ * (Adᵀ ^ k) := by
  rw [dtGramian_def, Matrix.controllabilityGramian_eq_sum_mul_transpose_pow]

/-- Symmetry of `dtGramian`. -/
@[simp] theorem transpose_dtGramian (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) : (dtGramian Ad Bd₀ h)ᵀ = dtGramian Ad Bd₀ h := by
  rw [dtGramian_def, Matrix.transpose_controllabilityGramian]

/-- Positive definiteness of `dtGramian Ad Bd₀ h` when `(Ad, Bd₀)` is controllable and `n ≤ h`. -/
theorem posDef_dtGramian_of_isControllable {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {h : ℕ} (hn : n ≤ h)
    (hctrl : Matrix.IsControllable Ad Bd₀) : (dtGramian Ad Bd₀ h).PosDef := by
  rw [dtGramian_def]
  have hcard := Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
  rw [Fintype.card_fin] at hcard
  have hsub := Matrix.posSemidef_sub_controllabilityGramian_of_le Ad Bd₀ hn
  rw [show Matrix.controllabilityGramian Ad Bd₀ h = Matrix.controllabilityGramian Ad Bd₀ n +
      (Matrix.controllabilityGramian Ad Bd₀ h - Matrix.controllabilityGramian Ad Bd₀ n) by abel]
  exact hcard.add_posSemidef hsub

/-- Invertibility of `dtGramian Ad Bd₀ h` when `(Ad, Bd₀)` is controllable and `n ≤ h`. -/
theorem isUnit_dtGramian_of_isControllable {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {h : ℕ} (hn : n ≤ h)
    (hctrl : Matrix.IsControllable Ad Bd₀) : IsUnit (dtGramian Ad Bd₀ h) :=
  (posDef_dtGramian_of_isControllable hn hctrl).isUnit

/-- Right inverse identity `dtGramian * (dtGramian)⁻¹ = 1` for `n ≤ h` and controllable pair. -/
theorem dtGramian_mul_inv {Ad : Matrix (Fin n) (Fin n) ℝ} {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {h : ℕ} (hn : n ≤ h) (hctrl : Matrix.IsControllable Ad Bd₀) :
    dtGramian Ad Bd₀ h * (dtGramian Ad Bd₀ h)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dtGramian_of_isControllable hn hctrl))

/-- Left inverse identity `(dtGramian)⁻¹ * dtGramian = 1` for `n ≤ h` and controllable pair. -/
theorem inv_mul_dtGramian {Ad : Matrix (Fin n) (Fin n) ℝ} {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {h : ℕ} (hn : n ≤ h) (hctrl : Matrix.IsControllable Ad Bd₀) :
    (dtGramian Ad Bd₀ h)⁻¹ * dtGramian Ad Bd₀ h = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dtGramian_of_isControllable hn hctrl))

/-- Fundamental period block of the discrete-time periodic feedback gain on `0 ≤ r < 3 * h`. -/
noncomputable def dtGainBlock (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (5 * h - r)

/-- Defining equation for `dtGainBlock`. -/
theorem dtGainBlock_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h r : ℕ) : dtGainBlock Ad Bd₀ h r =
      Bd₀ᵀ * (Ad ^ (3 * h - r - 1))ᵀ * (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (5 * h - r) := by rfl

/-- `3 * h`-periodic discrete-time feedback gain `K_d(k)`. -/
noncomputable def dtGain (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  dtGainBlock Ad Bd₀ h (k % (3 * h))

/-- Defining equation for `dtGain`. -/
theorem dtGain_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h k : ℕ) : dtGain Ad Bd₀ h k = dtGainBlock Ad Bd₀ h (k % (3 * h)) := by rfl

/-- Periodicity of `dtGain` under shifts by `3 * h`. -/
@[simp] theorem dtGain_add_three_mul (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h k : ℕ) :
    dtGain Ad Bd₀ h (k + 3 * h) = dtGain Ad Bd₀ h k := by simp [dtGain_def]

/-- Evaluation of `dtGain` on `3 * h * l + r` with `r < 3 * h` in terms of `dtGainBlock`. -/
theorem dtGain_eq_block (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h l : ℕ) {r : ℕ} (hr : r < 3 * h) :
    dtGain Ad Bd₀ h (3 * h * l + r) = dtGainBlock Ad Bd₀ h r := by
  simp [dtGain_def, Nat.add_mod, Nat.mod_eq_of_lt hr]

/-- Delayed state measurement `y(k) = x(k - d₀) + wd₂(k)`, zero-padded for `k < d₀`. -/
noncomputable def dtMeasConst (d₀ : ℕ) (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  if k < d₀ then 0 else x (k - d₀) + wd₂ k

/-- Defining equation for `dtMeasConst`. -/
theorem dtMeasConst_def (d₀ : ℕ) (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dtMeasConst d₀ x wd₂ k = if k < d₀ then 0 else x (k - d₀) + wd₂ k := by rfl

/-- Evaluation of `dtMeasConst` before the delay horizon `k < d₀`. -/
@[simp] theorem dtMeasConst_of_lt {d₀ k : ℕ} (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n))
    (hk : k < d₀) : dtMeasConst d₀ x wd₂ k = 0 := by
  rw [dtMeasConst_def, ite_eq_left_iff]; exact fun h ↦ absurd hk h

/-- Evaluation of `dtMeasConst` for `d₀ ≤ k`. -/
@[simp] theorem dtMeasConst_of_le {d₀ k : ℕ} (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n))
    (hk : d₀ ≤ k) : dtMeasConst d₀ x wd₂ k = x (k - d₀) + wd₂ k := by
  rw [dtMeasConst_def, ite_eq_right_iff]; intro; omega

/-- Delayed state measurement `y(k) = x(k - d(k)) + wd₂(k)`, zero-padded when `k < d(k)`. -/
noncomputable def dtMeasVarying (d : ℕ → ℕ) (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  if k < d k then 0 else x (k - d k) + wd₂ k

/-- Defining equation for `dtMeasVarying`. -/
theorem dtMeasVarying_def (d : ℕ → ℕ) (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dtMeasVarying d x wd₂ k = if k < d k then 0 else x (k - d k) + wd₂ k := by rfl

/-- Evaluation of `dtMeasVarying` when `k < d k`. -/
@[simp] theorem dtMeasVarying_of_lt {d : ℕ → ℕ} {k : ℕ}
    (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (hk : k < d k) : dtMeasVarying d x wd₂ k = 0 := by
  rw [dtMeasVarying_def, ite_eq_left_iff]; exact fun h ↦ absurd hk h

/-- Evaluation of `dtMeasVarying` when `d k ≤ k`. -/
@[simp] theorem dtMeasVarying_of_le {d : ℕ → ℕ} {k : ℕ}
    (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) (hk : d k ≤ k) :
    dtMeasVarying d x wd₂ k = x (k - d k) + wd₂ k := by
  rw [dtMeasVarying_def, ite_eq_right_iff]; intro; omega

/-- Periodic delayed feedback control `u(k) = -p(k) * K_d(k) * y(k - h)`, zero-padded for
`k < h`. -/
noncomputable def dtControl (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  -(dtSwitch h k) • matMulVec (dtGain Ad Bd₀ h k) (if k < h then 0 else y (k - h))

/-- Defining equation for `dtControl`. -/
theorem dtControl_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : dtControl Ad Bd₀ h y k =
      -(dtSwitch h k) • matMulVec (dtGain Ad Bd₀ h k) (if k < h then 0 else y (k - h)) := by rfl

/-- Vanishing of `dtControl` for `k < h`. -/
@[simp] theorem dtControl_eq_zero_of_lt (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {h k : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin n))
    (hk : k < h) : dtControl Ad Bd₀ h y k = 0 := by
  rw [dtControl_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h, matMulVec_zero, smul_zero]

/-- Vanishing of `dtControl` on `[3 * h * l, 3 * h * l + 2 * h - 1]` when `0 < h`. -/
theorem dtControl_eq_zero_of_mem (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {h l k : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin n))
    (hh : 0 < h) (hk : k ∈ Finset.Icc (3 * h * l) (3 * h * l + 2 * h - 1)) :
    dtControl Ad Bd₀ h y k = 0 := by
  rw [dtControl_def, dtSwitch_eq_zero_of_mem hh hk, neg_zero, zero_smul]

/-- Evaluation of `dtControl` on `3 * h * l + r` with `2 * h ≤ r < 3 * h`. -/
theorem dtControl_eq_block (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    {h l r : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin n)) (hr₁ : 2 * h ≤ r) (hr₂ : r < 3 * h) :
    dtControl Ad Bd₀ h y (3 * h * l + r) =
      -matMulVec (dtGainBlock Ad Bd₀ h r) (y (3 * h * l + r - h)) := by
  have hmem : 3 * h * l + r ∈ Finset.Icc (3 * h * l + 2 * h) (3 * h * l + 3 * h - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [dtControl_def, dtSwitch_eq_one_of_mem (by omega) hmem, dtGain_eq_block Ad Bd₀ h l hr₂,
    ite_eq_right_iff.mpr fun _ ↦ by omega, neg_one_smul]

end SwitchingGramianControl

section DiscreteVariationOfConstants
variable {n m : ℕ}

/-- Discrete-time closed-loop trajectory predicate. -/
def IsDtSol (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, x (k + 1) = matMulVec Ad (x k) + matMulVec Bd (u k) + fd k (x k) + wd₁ k

/-- Defining proposition for `IsDtSol`. -/
theorem isDtSol_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)) : IsDtSol Ad Bd u fd wd₁ x =
      ∀ k : ℕ, x (k + 1) = matMulVec Ad (x k) + matMulVec Bd (u k) + fd k (x k) + wd₁ k := by
  rfl

/-- Characterization of `IsDtSol`. -/
theorem isDtSol_iff (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)) : IsDtSol Ad Bd u fd wd₁ x ↔
      ∀ k : ℕ, x (k + 1) = matMulVec Ad (x k) + matMulVec Bd (u k) + fd k (x k) + wd₁ k :=
  Iff.rfl

/-- Discrete-time variation-of-constants formula on `[k₀, k)`. -/
theorem IsDtSol.eq_sum {Ad : Matrix (Fin n) (Fin n) ℝ} {Bd : Matrix (Fin n) (Fin m) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsDtSol Ad Bd u fd wd₁ x)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    x k = matMulVec (Ad ^ (k - k₀)) (x k₀) +
      ∑ i ∈ Finset.Ico k₀ k,
        matMulVec (Ad ^ (k - 1 - i)) (matMulVec Bd (u i) + fd i (x i) + wd₁ i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, hx (k₀ + d)]
    nth_rw 1 [ih]
    have hmap : matMulVec Ad (∑ i ∈ Finset.Ico k₀ (k₀ + d),
          matMulVec (Ad ^ (k₀ + d - 1 - i)) (matMulVec Bd (u i) + fd i (x i) + wd₁ i)) =
        ∑ i ∈ Finset.Ico k₀ (k₀ + d),
          matMulVec (Ad ^ (k₀ + d + 1 - 1 - i)) (matMulVec Bd (u i) + fd i (x i) + wd₁ i) := by
      rw [← matMulVecCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [matMulVecCLM_apply, matMulVec_matMulVec, ← pow_succ',
        show k₀ + d - 1 - i + 1 = k₀ + d + 1 - 1 - i by omega]
    rw [show k₀ + d - k₀ = d by omega, show k₀ + d + 1 - k₀ = d + 1 by omega,
      matMulVec_add, matMulVec_matMulVec, ← pow_succ', hmap,
      Finset.sum_Ico_succ_top (by omega : k₀ ≤ k₀ + d),
      show k₀ + d + 1 - 1 - (k₀ + d) = 0 by omega, pow_zero, one_matMulVec]
    abel

/-- Discrete-time variation-of-constants formula on `[k₀, k]` for `x (k + 1)`. -/
theorem IsDtSol.eq_sum_succ {Ad : Matrix (Fin n) (Fin n) ℝ} {Bd : Matrix (Fin n) (Fin m) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsDtSol Ad Bd u fd wd₁ x)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    x (k + 1) = matMulVec (Ad ^ (k + 1 - k₀)) (x k₀) +
      ∑ i ∈ Finset.Icc k₀ k,
        matMulVec (Ad ^ (k - i)) (matMulVec Bd (u i) + fd i (x i) + wd₁ i) := by
  rw [hx.eq_sum (by omega : k₀ ≤ k + 1), ← Finset.Ico_succ_right_eq_Icc]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]

end DiscreteVariationOfConstants

section PerturbedBlocks
variable {n m : ℕ}

/-- Nominal block-transition error matrix `Δ_d(r)` over `0 ≤ r < 3 * h`. -/
noncomputable def dtDeltaBlock (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h d₀ r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (∑ i ∈ Finset.Icc (2 * h) r,
    Ad⁻¹ ^ (i + 1) * Bd₀ * Bd₀ᵀ * (Ad ^ (3 * h - i - 1))ᵀ) *
      (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - d₀)

/-- Defining equation for `dtDeltaBlock`. -/
theorem dtDeltaBlock_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ r : ℕ) : dtDeltaBlock Ad Bd₀ h d₀ r =
      1 - (∑ i ∈ Finset.Icc (2 * h) r,
        Ad⁻¹ ^ (i + 1) * Bd₀ * Bd₀ᵀ * (Ad ^ (3 * h - i - 1))ᵀ) *
          (dtGramian Ad Bd₀ h)⁻¹ * Ad ^ (4 * h - d₀) := by rfl

/-- On the waiting range `r < 2 * h`, `dtDeltaBlock` reduces to `1`. -/
@[simp] theorem dtDeltaBlock_of_lt (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {h d₀ r : ℕ} (hr : r < 2 * h) :
    dtDeltaBlock Ad Bd₀ h d₀ r = 1 := by
  rw [dtDeltaBlock_def, Finset.Icc_eq_empty_of_lt hr, Finset.sum_empty, zero_mul, zero_mul,
    sub_zero]

private lemma pow_mul_inv_pow_eq_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (k : ℕ) :
    A ^ k * A⁻¹ ^ k = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hcomm : Commute A A⁻¹ :=
    (Matrix.mul_nonsing_inv A hdet).trans (Matrix.nonsing_inv_mul A hdet).symm
  rw [← hcomm.mul_pow, Matrix.mul_nonsing_inv A hdet, one_pow]

private lemma inv_pow_mul_pow_eq_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (k : ℕ) :
    A⁻¹ ^ k * A ^ k = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hcomm : Commute A⁻¹ A :=
    (Matrix.nonsing_inv_mul A hdet).trans (Matrix.mul_nonsing_inv A hdet).symm
  rw [← hcomm.mul_pow, Matrix.nonsing_inv_mul A hdet, one_pow]

/-- Expansion of `Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r` on `r < 3 * h`. -/
theorem pow_mul_dtDeltaBlock_eq {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {h d₀ r : ℕ} (hA : (Ad - 1) ^ qd = 0) (hd₀ : d₀ ≤ h)
    (hr : r < 3 * h) :
    Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r =
      Ad ^ (r + 1) -
        ∑ i ∈ Finset.Icc (2 * h) r,
          Ad ^ (r - i) * Bd₀ * dtGainBlock Ad Bd₀ h i * Ad ^ (i - d₀ - h) := by
  have hunit : IsUnit Ad := isUnit_of_sub_one_pow_eq_zero_of hA
  rw [dtDeltaBlock_def, mul_sub, mul_one]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hleft : Ad ^ (r + 1) * Ad⁻¹ ^ (i + 1) = Ad ^ (r - i) := by
    rw [show r + 1 = (r - i) + (i + 1) by omega, pow_add, Matrix.mul_assoc,
      pow_mul_inv_pow_eq_one hunit (i + 1), Matrix.mul_one]
  have hright : Ad ^ (5 * h - i) * Ad ^ (i - d₀ - h) = Ad ^ (4 * h - d₀) := by
    rw [← pow_add]; congr 1; omega
  rw [dtGainBlock_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Ad ^ (r + 1)), hleft, hright]

/-- Exact end-of-period Gramian cancellation:
`dtDeltaBlock Ad Bd₀ h d₀ (3 * h - 1) = 1 - Ad ^ (h - d₀)`. -/
theorem dtDeltaBlock_three_mul_sub_one {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {h d₀ : ℕ} (hA : (Ad - 1) ^ qd = 0) (hn : n ≤ h)
    (hd₀ : d₀ ≤ h) (hh : 1 ≤ h) (hctrl : Matrix.IsControllable Ad Bd₀) :
    dtDeltaBlock Ad Bd₀ h d₀ (3 * h - 1) = 1 - Ad ^ (h - d₀) := by
  have hunit : IsUnit Ad := isUnit_of_sub_one_pow_eq_zero_of hA
  rw [dtDeltaBlock_def]
  have hterm : ∑ i ∈ Finset.Icc (2 * h) (3 * h - 1),
        Ad⁻¹ ^ (i + 1) * Bd₀ * Bd₀ᵀ * (Ad ^ (3 * h - i - 1))ᵀ =
      Ad⁻¹ ^ (3 * h) * dtGramian Ad Bd₀ h := by
    have hpull : ∀ i ∈ Finset.Icc (2 * h) (3 * h - 1),
        Ad⁻¹ ^ (i + 1) * Bd₀ * Bd₀ᵀ * (Ad ^ (3 * h - i - 1))ᵀ =
          Ad⁻¹ ^ (3 * h) * (Ad ^ (3 * h - 1 - i) * Bd₀ * Bd₀ᵀ * (Adᵀ ^ (3 * h - 1 - i))) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hsplit : Ad⁻¹ ^ (3 * h) = Ad⁻¹ ^ (i + 1) * Ad⁻¹ ^ (3 * h - 1 - i) := by
        rw [← pow_add, show i + 1 + (3 * h - 1 - i) = 3 * h by omega]
      have hpow : Ad⁻¹ ^ (3 * h) * Ad ^ (3 * h - 1 - i) = Ad⁻¹ ^ (i + 1) := by
        rw [hsplit, Matrix.mul_assoc, inv_pow_mul_pow_eq_one hunit (3 * h - 1 - i), Matrix.mul_one]
      rw [show 3 * h - i - 1 = 3 * h - 1 - i by omega, Matrix.transpose_pow]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Ad⁻¹ ^ (3 * h)), hpow]
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, dtGramian_eq_sum_mul_transpose_pow]
    congr 1
    refine Finset.sum_bij' (fun i _ ↦ 3 * h - 1 - i) (fun j _ ↦ 3 * h - 1 - j)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; exact ⟨by omega, by omega⟩))
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; omega) (fun _ _ ↦ rfl)
  rw [hterm, Matrix.mul_assoc (Ad⁻¹ ^ (3 * h)) (dtGramian Ad Bd₀ h),
    dtGramian_mul_inv hn hctrl, Matrix.mul_one,
    show 4 * h - d₀ = 3 * h + (h - d₀) by omega, pow_add, ← Matrix.mul_assoc,
    inv_pow_mul_pow_eq_one hunit (3 * h), Matrix.one_mul]

/-- Nilpotency of `dtDeltaBlock Ad Bd₀ h d₀ (3 * h - 1)` at order `qd`. -/
theorem dtDeltaBlock_three_mul_sub_one_pow_eq_zero {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {h d₀ : ℕ} (hA : (Ad - 1) ^ qd = 0) (hn : n ≤ h)
    (hd₀ : d₀ ≤ h) (hh : 1 ≤ h) (hctrl : Matrix.IsControllable Ad Bd₀) :
    (dtDeltaBlock Ad Bd₀ h d₀ (3 * h - 1)) ^ qd = 0 := by
  rw [dtDeltaBlock_three_mul_sub_one hA hn hd₀ hh hctrl]
  exact one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero_of hA (h - d₀)

/-- Input-matrix perturbation block `Θ_d(r)` with leading negative sign. -/
noncomputable def dtThetaBlock (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) (h d₀ r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  -(∑ i ∈ Finset.Icc (2 * h) r,
    Ad ^ (r - i) * dBd * dtGainBlock Ad Bd₀ h i * Ad ^ (i - d₀ - h))

/-- Defining equation for `dtThetaBlock`. -/
theorem dtThetaBlock_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ r : ℕ) : dtThetaBlock Ad Bd₀ dBd h d₀ r =
      -(∑ i ∈ Finset.Icc (2 * h) r,
        Ad ^ (r - i) * dBd * dtGainBlock Ad Bd₀ h i * Ad ^ (i - d₀ - h)) := by rfl

/-- Vanishing of `dtThetaBlock` on the waiting range `r < 2 * h`. -/
@[simp] theorem dtThetaBlock_of_lt (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) {h d₀ r : ℕ} (hr : r < 2 * h) :
    dtThetaBlock Ad Bd₀ dBd h d₀ r = 0 := by
  rw [dtThetaBlock_def, Finset.Icc_eq_empty_of_lt hr, Finset.sum_empty, neg_zero]

/-- Vanishing of `dtThetaBlock` when `dBd = 0`. -/
@[simp] theorem dtThetaBlock_zero_dBd (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) (h d₀ r : ℕ) : dtThetaBlock Ad Bd₀ 0 h d₀ r = 0 := by
  simp [dtThetaBlock_def]

/-- Explicit expansion of `dtThetaBlock` at `r = 3 * h - 1`. -/
theorem dtThetaBlock_three_mul_sub_one (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ) : dtThetaBlock Ad Bd₀ dBd h d₀ (3 * h - 1) =
      -(∑ i ∈ Finset.Icc (2 * h) (3 * h - 1),
        Ad ^ (3 * h - 1 - i) * dBd * dtGainBlock Ad Bd₀ h i * Ad ^ (i - d₀ - h)) := by rfl

/-- Discrete-time period-to-period transition matrix `F_d`. -/
noncomputable def dtFd (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Ad ^ (3 * h) * (1 - Ad ^ (h - d₀)) + dtThetaBlock Ad Bd₀ dBd h d₀ (3 * h - 1)

/-- Defining equation for `dtFd`. -/
theorem dtFd_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : dtFd Ad Bd₀ dBd h d₀ =
      Ad ^ (3 * h) * (1 - Ad ^ (h - d₀)) + dtThetaBlock Ad Bd₀ dBd h d₀ (3 * h - 1) := by rfl

/-- Reduction of `dtFd` when `dBd = 0`. -/
@[simp] theorem dtFd_zero_dBd (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : dtFd Ad Bd₀ 0 h d₀ = Ad ^ (3 * h) * (1 - Ad ^ (h - d₀)) := by
  rw [dtFd_def, dtThetaBlock_zero_dBd, add_zero]

/-- Nilpotency of `dtFd` when `dBd = 0` and `(Ad - 1) ^ qd = 0` for `qd ≤ l`. -/
theorem dtFd_zero_dBd_pow_eq_zero {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {h d₀ l : ℕ} (hA : (Ad - 1) ^ qd = 0) (hl : qd ≤ l) :
    dtFd Ad Bd₀ 0 h d₀ ^ l = 0 := by
  rw [dtFd_zero_dBd, ← Nat.add_sub_of_le hl, pow_add,
    pow_mul_one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero_of hA (3 * h) (h - d₀), zero_mul]

end PerturbedBlocks

section ContractionConstants
variable {n m : ℕ}

/-- Period-supremum constant `η_d` matching `v3` (`\max` over waiting and active phases). -/
noncomputable def dtEta (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ) : ℝ :=
  max (sSup ((fun r : ℕ ↦ ‖Ad ^ (r + 1)‖) '' ↑(Finset.range (2 * h))))
    (sSup ((fun r : ℕ ↦ ‖Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r‖ +
      ‖dtThetaBlock Ad Bd₀ dBd h d₀ r‖) '' ↑(Finset.Icc (2 * h) (3 * h - 1))))

/-- Defining equation for `dtEta`. -/
theorem dtEta_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : dtEta Ad Bd₀ dBd h d₀ =
      max (sSup ((fun r : ℕ ↦ ‖Ad ^ (r + 1)‖) '' ↑(Finset.range (2 * h))))
        (sSup ((fun r : ℕ ↦ ‖Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r‖ +
          ‖dtThetaBlock Ad Bd₀ dBd h d₀ r‖) '' ↑(Finset.Icc (2 * h) (3 * h - 1)))) := by rfl

/-- Nonnegativity of `dtEta`. -/
theorem dtEta_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : 0 ≤ dtEta Ad Bd₀ dBd h d₀ := by
  rw [dtEta_def]
  exact le_max_of_le_left (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _)

/-- Pointwise waiting-range bound by `dtEta` for `r < 2 * h`. -/
theorem le_dtEta_wait (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    {h d₀ r : ℕ} (hr : r < 2 * h) :
    ‖Ad ^ (r + 1)‖ ≤ dtEta Ad Bd₀ dBd h d₀ := by
  rw [dtEta_def]
  exact le_max_of_le_left (le_csSup ((Finset.finite_toSet _).image _).bddAbove
    ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr hr), rfl⟩)

/-- Pointwise active-range bound by `dtEta` for `r ∈ [2 * h, 3 * h - 1]`. -/
theorem le_dtEta_act (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    {h d₀ r : ℕ} (hr : r ∈ Finset.Icc (2 * h) (3 * h - 1)) :
    ‖Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r‖ + ‖dtThetaBlock Ad Bd₀ dBd h d₀ r‖ ≤
      dtEta Ad Bd₀ dBd h d₀ := by
  rw [dtEta_def]
  exact le_max_of_le_right (le_csSup ((Finset.finite_toSet _).image _).bddAbove
    ⟨r, Finset.mem_coe.mpr hr, rfl⟩)

/-- Upper bound criterion for `dtEta` when `1 ≤ h`. -/
theorem dtEta_le (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    {h d₀ : ℕ} {C : ℝ} (hh : 1 ≤ h) (hwait : ∀ r < 2 * h, ‖Ad ^ (r + 1)‖ ≤ C)
    (hact : ∀ r ∈ Finset.Icc (2 * h) (3 * h - 1),
      ‖Ad ^ (r + 1) * dtDeltaBlock Ad Bd₀ h d₀ r‖ + ‖dtThetaBlock Ad Bd₀ dBd h d₀ r‖ ≤ C) :
    dtEta Ad Bd₀ dBd h d₀ ≤ C := by
  rw [dtEta_def]
  refine max_le
    (csSup_le ⟨_, ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩⟩ ?_)
    (csSup_le ⟨_, ⟨2 * h, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩), rfl⟩⟩ ?_)
  · rintro _ ⟨r, hr, rfl⟩; exact hwait r (Finset.mem_range.mp (Finset.mem_coe.mp hr))
  · rintro _ ⟨r, hr, rfl⟩; exact hact r (Finset.mem_coe.mp hr)

/-- Lower bound `1 ≤ dtEta` under `1 ≤ n`, `1 ≤ h`, and `(Ad - 1) ^ qd = 0`. -/
theorem one_le_dtEta {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ} (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    {h d₀ : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) (hA : (Ad - 1) ^ qd = 0) :
    1 ≤ dtEta Ad Bd₀ dBd h d₀ := by
  have h1 : 1 ≤ ‖Ad ^ (0 + 1)‖ := one_le_l2_opNorm_pow_of_sub_one_pow_eq_zero_of hn hA 1
  exact h1.trans (le_dtEta_wait Ad Bd₀ dBd (by omega : 0 < 2 * h))

/-- Discrete-time perturbation gain constant `α_{d1}`. -/
noncomputable def dtAlpha1 (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ) : ℝ :=
  sSup ((fun r : ℕ ↦ (∑ i ∈ Finset.range (r + 1), ‖Ad ^ i‖) +
    ∑ i ∈ Finset.Icc (2 * h) r, ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖ *
      ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖) ''
    ↑(Finset.Icc (2 * h) (3 * h - 1)))

/-- Defining equation for `dtAlpha1`. -/
theorem dtAlpha1_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : dtAlpha1 Ad Bd₀ Bd h d₀ =
      sSup ((fun r : ℕ ↦ (∑ i ∈ Finset.range (r + 1), ‖Ad ^ i‖) +
        ∑ i ∈ Finset.Icc (2 * h) r, ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖ *
          ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖) ''
        ↑(Finset.Icc (2 * h) (3 * h - 1))) := by rfl

/-- Nonnegativity of `dtAlpha1`. -/
theorem dtAlpha1_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : 0 ≤ dtAlpha1 Ad Bd₀ Bd h d₀ := by
  rw [dtAlpha1_def]
  refine Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- Pointwise bound by `dtAlpha1` for `r ∈ [2 * h, 3 * h - 1]`. -/
theorem le_dtAlpha1_of_mem (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    {h d₀ r : ℕ} (hr : r ∈ Finset.Icc (2 * h) (3 * h - 1)) :
    (∑ i ∈ Finset.range (r + 1), ‖Ad ^ i‖) + ∑ i ∈ Finset.Icc (2 * h) r,
        ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖ *
          ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖ ≤
      dtAlpha1 Ad Bd₀ Bd h d₀ := by
  rw [dtAlpha1_def]
  exact le_csSup ((Finset.finite_toSet _).image _).bddAbove ⟨r, Finset.mem_coe.mpr hr, rfl⟩

/-- Upper bound criterion for `dtAlpha1` when `1 ≤ h`. -/
theorem dtAlpha1_le (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    {h d₀ : ℕ} {C : ℝ} (hh : 1 ≤ h) (hbound : ∀ r ∈ Finset.Icc (2 * h) (3 * h - 1),
      (∑ i ∈ Finset.range (r + 1), ‖Ad ^ i‖) + ∑ i ∈ Finset.Icc (2 * h) r,
        ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖ *
          ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖ ≤ C) :
    dtAlpha1 Ad Bd₀ Bd h d₀ ≤ C := by
  rw [dtAlpha1_def]
  refine csSup_le ⟨_, ⟨2 * h, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩), rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩; exact hbound r (Finset.mem_coe.mp hr)

/-- Lower bound `1 ≤ dtAlpha1` whenever `1 ≤ n` and `1 ≤ h`. -/
theorem one_le_dtAlpha1 (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    {h d₀ : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) : 1 ≤ dtAlpha1 Ad Bd₀ Bd h d₀ := by
  have hle := le_dtAlpha1_of_mem Ad Bd₀ Bd (d₀ := d₀)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 2 * h ∈ Finset.Icc (2 * h) (3 * h - 1))
  have h0 : ‖Ad ^ 0‖ ≤ ∑ i ∈ Finset.range (2 * h + 1), ‖Ad ^ i‖ :=
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (Ad ^ i)) (Finset.mem_range.mpr (Nat.succ_pos _))
  have h1 : 1 = ‖Ad ^ 0‖ := by rw [pow_zero, l2_opNorm_one_eq_one hn]
  have hnn : 0 ≤ ∑ i ∈ Finset.Icc (2 * h) (2 * h),
      ‖Ad ^ (2 * h - i) * Bd * dtGainBlock Ad Bd₀ h i‖ *
        ∑ s ∈ Finset.range (i - d₀ - h), ‖Ad ^ (i - d₀ - h - 1 - s)‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  linarith

/-- Discrete-time measurement-disturbance gain constant `α_{d2}`. -/
noncomputable def dtAlpha2 (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) (h : ℕ) : ℝ :=
  sSup ((fun r : ℕ ↦ ∑ i ∈ Finset.Icc (2 * h) r,
    ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖) '' ↑(Finset.Icc (2 * h) (3 * h - 1)))

/-- Defining equation for `dtAlpha2`. -/
theorem dtAlpha2_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    (h : ℕ) : dtAlpha2 Ad Bd₀ Bd h =
      sSup ((fun r : ℕ ↦ ∑ i ∈ Finset.Icc (2 * h) r,
        ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖) '' ↑(Finset.Icc (2 * h) (3 * h - 1))) := by
  rfl

/-- Nonnegativity of `dtAlpha2`. -/
theorem dtAlpha2_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    (h : ℕ) : 0 ≤ dtAlpha2 Ad Bd₀ Bd h := by
  rw [dtAlpha2_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Pointwise bound by `dtAlpha2` for `r ∈ [2 * h, 3 * h - 1]`. -/
theorem le_dtAlpha2_of_mem (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    {h r : ℕ} (hr : r ∈ Finset.Icc (2 * h) (3 * h - 1)) :
    ∑ i ∈ Finset.Icc (2 * h) r, ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖ ≤
      dtAlpha2 Ad Bd₀ Bd h := by
  rw [dtAlpha2_def]
  exact le_csSup ((Finset.finite_toSet _).image _).bddAbove ⟨r, Finset.mem_coe.mpr hr, rfl⟩

/-- Upper bound criterion for `dtAlpha2` when `1 ≤ h`. -/
theorem dtAlpha2_le (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ)
    {h : ℕ} {C : ℝ} (hh : 1 ≤ h) (hbound : ∀ r ∈ Finset.Icc (2 * h) (3 * h - 1),
      ∑ i ∈ Finset.Icc (2 * h) r, ‖Ad ^ (r - i) * Bd * dtGainBlock Ad Bd₀ h i‖ ≤ C) :
    dtAlpha2 Ad Bd₀ Bd h ≤ C := by
  rw [dtAlpha2_def]
  refine csSup_le ⟨_, ⟨2 * h, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩), rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩; exact hbound r (Finset.mem_coe.mp hr)

/-- Nominal contraction factor `ρ_{d0}(l) = η_d * ‖F_d ^ l‖`. -/
noncomputable def dtRho0 (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ l : ℕ) : ℝ :=
  dtEta Ad Bd₀ dBd h d₀ * ‖dtFd Ad Bd₀ dBd h d₀ ^ l‖

/-- Defining equation for `dtRho0`. -/
theorem dtRho0_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ l : ℕ) :
    dtRho0 Ad Bd₀ dBd h d₀ l = dtEta Ad Bd₀ dBd h d₀ * ‖dtFd Ad Bd₀ dBd h d₀ ^ l‖ := by rfl

/-- Nonnegativity of `dtRho0`. -/
theorem dtRho0_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ l : ℕ) : 0 ≤ dtRho0 Ad Bd₀ dBd h d₀ l := by
  rw [dtRho0_def]; exact mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀) (norm_nonneg _)

/-- Vanishing of `dtRho0` when `dBd = 0`, `(Ad - 1) ^ qd = 0`, and `qd ≤ l`. -/
theorem dtRho0_zero_dBd_eq_zero {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {h d₀ l : ℕ} (hA : (Ad - 1) ^ qd = 0) (hl : qd ≤ l) :
    dtRho0 Ad Bd₀ 0 h d₀ l = 0 := by
  rw [dtRho0_def, dtFd_zero_dBd_pow_eq_zero Bd₀ hA hl, norm_zero, mul_zero]

/-- Nonlinear-sector contraction coefficient `ρ_{d1}`. -/
noncomputable def dtRho1 (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : ℝ :=
  dtEta Ad Bd₀ dBd h d₀ * dtAlpha1 Ad Bd₀ Bd h d₀ *
    sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) +
    (∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖) + dtAlpha1 Ad Bd₀ Bd h d₀

/-- Defining equation for `dtRho1`. -/
theorem dtRho1_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : dtRho1 Ad Bd₀ Bd dBd h d₀ =
      dtEta Ad Bd₀ dBd h d₀ * dtAlpha1 Ad Bd₀ Bd h d₀ *
        sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) +
        (∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖) + dtAlpha1 Ad Bd₀ Bd h d₀ := by rfl

/-- Nonnegativity of `dtRho1`. -/
theorem dtRho1_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : 0 ≤ dtRho1 Ad Bd₀ Bd dBd h d₀ := by
  rw [dtRho1_def]
  have hsSup : 0 ≤ sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact add_nonneg (add_nonneg (mul_nonneg
    (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀) (dtAlpha1_nonneg Ad Bd₀ Bd h d₀)) hsSup)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (dtAlpha1_nonneg Ad Bd₀ Bd h d₀)

/-- Upper bound on partial power sums of `dtFd` by the `sSup` in `dtRho1` when bounded above. -/
theorem sum_pow_dtFd_le_sSup (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ l : ℕ) (hbdd : BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ)) :
    ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖ ≤
      sSup ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) :=
  le_csSup hbdd ⟨l, Set.mem_univ l, rfl⟩

/-- Combined discrete-time contraction factor `ρ_d(l) = ρ_{d0}(l) + ρ_{d1} * fd₀`. -/
noncomputable def dtRho (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ)
    (fd₀ : ℝ) (h d₀ l : ℕ) : ℝ :=
  dtRho0 Ad Bd₀ dBd h d₀ l + dtRho1 Ad Bd₀ Bd dBd h d₀ * fd₀

/-- Defining equation for `dtRho`. -/
theorem dtRho_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ)
    (fd₀ : ℝ) (h d₀ l : ℕ) :
    dtRho Ad Bd₀ Bd dBd fd₀ h d₀ l =
      dtRho0 Ad Bd₀ dBd h d₀ l + dtRho1 Ad Bd₀ Bd dBd h d₀ * fd₀ := by rfl

/-- Nonnegativity of `dtRho` when `0 ≤ fd₀`. -/
theorem dtRho_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ)
    {fd₀ : ℝ} (hfd₀ : 0 ≤ fd₀) (h d₀ l : ℕ) : 0 ≤ dtRho Ad Bd₀ Bd dBd fd₀ h d₀ l := by
  rw [dtRho_def]
  exact add_nonneg (dtRho0_nonneg Ad Bd₀ dBd h d₀ l)
    (mul_nonneg (dtRho1_nonneg Ad Bd₀ Bd dBd h d₀) hfd₀)

/-- Vanishing of `dtRho` when `dBd = 0`, `fd₀ = 0`, `(Ad - 1) ^ qd = 0`, and `qd ≤ l`. -/
theorem dtRho_eq_zero_of_zero_pert {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ Bd : Matrix (Fin n) (Fin m) ℝ) {dBd : Matrix (Fin n) (Fin m) ℝ} {fd₀ : ℝ}
    {h d₀ l : ℕ} (hdBd : dBd = 0) (hfd₀ : fd₀ = 0) (hA : (Ad - 1) ^ qd = 0) (hl : qd ≤ l) :
    dtRho Ad Bd₀ Bd dBd fd₀ h d₀ l = 0 := by
  subst hdBd; subst hfd₀
  rw [dtRho_def, dtRho0_zero_dBd_eq_zero Bd₀ hA hl, mul_zero, add_zero]

/-- Discrete-time disturbance ISS gain `δ_d` matching `v3`. -/
noncomputable def dtDeltaGain (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ) : ℝ :=
  (dtEta Ad Bd₀ dBd h d₀ *
      sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) + 1) *
    (dtAlpha1 Ad Bd₀ Bd h d₀ + dtAlpha2 Ad Bd₀ Bd h) + ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖

/-- Defining equation for `dtDeltaGain`. -/
theorem dtDeltaGain_def (Ad : Matrix (Fin n) (Fin n) ℝ) (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ)
    (h d₀ : ℕ) : dtDeltaGain Ad Bd₀ Bd dBd h d₀ =
      (dtEta Ad Bd₀ dBd h d₀ *
          sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) +
          1) *
        (dtAlpha1 Ad Bd₀ Bd h d₀ + dtAlpha2 Ad Bd₀ Bd h) +
        ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ := by rfl

/-- Nonnegativity of `dtDeltaGain`. -/
theorem dtDeltaGain_nonneg (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ) :
    0 ≤ dtDeltaGain Ad Bd₀ Bd dBd h d₀ := by
  rw [dtDeltaGain_def]
  have hsSup : 0 ≤ sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact add_nonneg
    (mul_nonneg (add_nonneg (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀) hsSup) zero_le_one)
      (add_nonneg (dtAlpha1_nonneg Ad Bd₀ Bd h d₀) (dtAlpha2_nonneg Ad Bd₀ Bd h)))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Strict positivity of `dtDeltaGain` whenever `1 ≤ n` and `1 ≤ h`. -/
theorem dtDeltaGain_pos (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ) {h d₀ : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    0 < dtDeltaGain Ad Bd₀ Bd dBd h d₀ := by
  rw [dtDeltaGain_def]
  have hsSup : 0 ≤ sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hfirst : 0 ≤ (dtEta Ad Bd₀ dBd h d₀ * sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) + 1) *
      (dtAlpha1 Ad Bd₀ Bd h d₀ + dtAlpha2 Ad Bd₀ Bd h) :=
    mul_nonneg (add_nonneg (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀) hsSup) zero_le_one)
      (add_nonneg (dtAlpha1_nonneg Ad Bd₀ Bd h d₀) (dtAlpha2_nonneg Ad Bd₀ Bd h))
  have h0 : 1 ≤ ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ := by
    calc (1 : ℝ) = ‖Ad ^ 0‖ := by rw [pow_zero, l2_opNorm_one_eq_one hn]
      _ ≤ ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))
  linarith

/-- Comparison `dtRho1 ≤ dtDeltaGain`. -/
theorem dtRho1_le_dtDeltaGain (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ) (h d₀ : ℕ) :
    dtRho1 Ad Bd₀ Bd dBd h d₀ ≤ dtDeltaGain Ad Bd₀ Bd dBd h d₀ := by
  rw [dtRho1_def, dtDeltaGain_def]
  have hsSup : 0 ≤ sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdiff : 0 ≤ (dtEta Ad Bd₀ dBd h d₀ * sSup ((fun l : ℕ ↦ ∑ i ∈ Finset.range l,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) + 1) * dtAlpha2 Ad Bd₀ Bd h :=
    mul_nonneg (add_nonneg (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀) hsSup) zero_le_one)
      (dtAlpha2_nonneg Ad Bd₀ Bd h)
  linarith

/-- Finite-horizon comparison of the `l`-step truncation of `dtRho1` against `dtDeltaGain` when
partial power sums of `dtFd` are bounded above. -/
theorem dtRho1_fin_le_dtDeltaGain_of_bdd (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ) {h d₀ l : ℕ}
    (hbdd : BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ)) :
    dtEta Ad Bd₀ dBd h d₀ * dtAlpha1 Ad Bd₀ Bd h d₀ *
        (∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) +
        (∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖) + dtAlpha1 Ad Bd₀ Bd h d₀ ≤
      dtDeltaGain Ad Bd₀ Bd dBd h d₀ := by
  have hsum := sum_pow_dtFd_le_sSup Ad Bd₀ dBd h d₀ l hbdd
  have hmul := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀) (dtAlpha1_nonneg Ad Bd₀ Bd h d₀))
  have hrho : dtRho1 Ad Bd₀ Bd dBd h d₀ ≤ dtDeltaGain Ad Bd₀ Bd dBd h d₀ :=
    dtRho1_le_dtDeltaGain Ad Bd₀ Bd dBd h d₀
  rw [dtRho1_def] at hrho
  linarith

/-- Exact finite-sum reduction of `dtDeltaGain` whenever `dtFd ^ l = 0`. -/
theorem dtDeltaGain_eq_of_pow_eq_zero (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ) {h d₀ l : ℕ}
    (hpow : dtFd Ad Bd₀ dBd h d₀ ^ l = 0) :
    dtDeltaGain Ad Bd₀ Bd dBd h d₀ =
      (dtEta Ad Bd₀ dBd h d₀ * ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖ + 1) *
        (dtAlpha1 Ad Bd₀ Bd h d₀ + dtAlpha2 Ad Bd₀ Bd h) +
        ∑ i ∈ Finset.range (3 * h), ‖Ad ^ i‖ := by
  have hub : ∀ y ∈ (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ,
      y ≤ ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖ := by
    rintro _ ⟨k, _, rfl⟩
    by_cases hkl : k ≤ l
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl) fun _ _ _ ↦ norm_nonneg _
    · dsimp only
      rw [← Nat.add_sub_of_le (Nat.le_of_not_le hkl), Finset.sum_range_add]
      have hzero : ∑ j ∈ Finset.range (k - l), ‖dtFd Ad Bd₀ dBd h d₀ ^ (l + j)‖ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [pow_add, hpow, zero_mul, norm_zero]
      rw [hzero, add_zero]
  have hsSup_eq : sSup ((fun k : ℕ ↦ ∑ i ∈ Finset.range k,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) =
      ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖ :=
    le_antisymm (csSup_le ⟨_, ⟨0, Set.mem_univ 0, rfl⟩⟩ hub)
      (sum_pow_dtFd_le_sSup Ad Bd₀ dBd h d₀ l ⟨_, hub⟩)
  rw [dtDeltaGain_def, hsSup_eq]

/-- Comparison `dtRho1 ≤ dtDeltaGain` whenever `dtFd ^ l = 0`. -/
theorem dtRho1_le_dtDeltaGain_of_pow_eq_zero (Ad : Matrix (Fin n) (Fin n) ℝ)
    (Bd₀ Bd dBd : Matrix (Fin n) (Fin m) ℝ) {h d₀ l : ℕ}
    (hpow : dtFd Ad Bd₀ dBd h d₀ ^ l = 0) :
    dtRho1 Ad Bd₀ Bd dBd h d₀ ≤ dtDeltaGain Ad Bd₀ Bd dBd h d₀ := by
  have hub : ∀ y ∈ (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ,
      y ≤ ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖ := by
    rintro _ ⟨k, _, rfl⟩
    by_cases hkl : k ≤ l
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl) fun _ _ _ ↦ norm_nonneg _
    · dsimp only
      rw [← Nat.add_sub_of_le (Nat.le_of_not_le hkl), Finset.sum_range_add]
      have hzero : ∑ j ∈ Finset.range (k - l), ‖dtFd Ad Bd₀ dBd h d₀ ^ (l + j)‖ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [pow_add, hpow, zero_mul, norm_zero]
      rw [hzero, add_zero]
  have hsSup_le : sSup ((fun k : ℕ ↦ ∑ i ∈ Finset.range k,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖) '' Set.univ) ≤
      ∑ i ∈ Finset.range l, ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖ :=
    csSup_le ⟨_, ⟨0, Set.mem_univ 0, rfl⟩⟩ hub
  rw [dtRho1_def, dtDeltaGain_eq_of_pow_eq_zero Ad Bd₀ Bd dBd hpow]
  have hmul := mul_le_mul_of_nonneg_left hsSup_le
    (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀) (dtAlpha1_nonneg Ad Bd₀ Bd h d₀))
  have hdiff : 0 ≤ (dtEta Ad Bd₀ dBd h d₀ * ∑ i ∈ Finset.range l,
      ‖dtFd Ad Bd₀ dBd h d₀ ^ i‖ + 1) * dtAlpha2 Ad Bd₀ Bd h :=
    mul_nonneg (add_nonneg (mul_nonneg (dtEta_nonneg Ad Bd₀ dBd h d₀)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) zero_le_one) (dtAlpha2_nonneg Ad Bd₀ Bd h)
  linarith

end ContractionConstants

end Papers.arxiv_2607_24595
