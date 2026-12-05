module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atushi Tanaka, Taksu Cheon, "Which
   Adiabatic Cycles Alter an Action Variable?", arXiv:2610.40671 (v1),
   https://arxiv.org/abs/2610.40671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40671.ActionHolonomy
public import Papers.arxiv_2610_40671.FloquetSpin
public import Papers.arxiv_2610_40671.HomotopyClassification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated Homotopy Classification of Floquet Adiabatic Cycles `C₁` and `C₂`

Connects the piecewise-ball action holonomy (`ActionHolonomy`), the punctured-rotation fundamental
group `π₁(SO(3) \ {I₃}) ≅ Multiplicative (ZMod 2)` (`HomotopyClassification`), and the physical
kicked-spin Floquet realizations (`FloquetSpin`) of Atushi Tanaka and Taksu Cheon, *"Which
Adiabatic Cycles Alter an Action Variable?"* (`arXiv:2610.40671v1`), under standard Lean axioms:

* **Section III–IV bridge (`PiecewiseBallCycle.toCycleWithCrossings`)**: canonical correspondence
  between `PiecewiseBallCycle` and `CycleWithCrossings`, proving directly on `PiecewiseBallCycle`
  and `continuedAxis` that action variable holonomy and non-equatorial torus pumping occur if and
  only if the cycle represents the nontrivial class `[γ] ∈ π₁(SO(3) \ {I₃})`, instantiated on the
  single-crossing cycle (`singleCrossingCycle_homotopyClass_eq_gamma`).
* **Appendix B exact identity characterization (`floquetMatrix_eq_one_iff`)**: complete
  characterization of when `floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam = 1`.
* **Appendix C global branch continuity and one-sided limits (`continuous_alphaBranch`,
  `tendsto_thetaPlus_zero_right`, `tendsto_alphaPlus_zero_right`, `strictMonoOn_alphaMinus`)**:
  continuity of `alphaBranch μ β` across `2πℤ` branch transitions, boundary limits at `0⁺` and
  `2π⁻`, and strict monotonicity of `alphaMinus`.
* **Homotopy classification of physical cycles `C₁` and `C₂` (`cycleC1Loop`, `cycleC2Loop`)**:
  construction of both loops in `SO3Punctured = SO(3) \ {I₃}` and their explicit continuous lifts
  into `SU2Punctured`, proving `[C₁] = [e]` (`1` in `π₁(SO(3) \ {I₃})`, covering both
  `|θ_vec| < π` and `|θ_vec| = π`) and `[C₂] = [γ]` (`Multiplicative.ofAdd 1`, reversing the
  rotation axis and action variable for every `θ₀ ∈ (0, 2π)`).
* **Joint physical non-vacuity witness (`kickedSpin_joint_witness`)**: explicit parameter values
  realizing both Cycle `C₁` and Cycle `C₂` together with the pulse-field strength threshold and
  torus pumping.
-/

public section

open scoped unitInterval Matrix ContinuousMap

namespace Papers.arxiv_2610_40671

/-! ### 1. Bridge between `PiecewiseBallCycle` and `CycleWithCrossings` -/

/-- Canonical view of an `ActionHolonomy.PiecewiseBallCycle` as a
`HomotopyClassification.CycleWithCrossings`. -/
def PiecewiseBallCycle.toCycleWithCrossings (C : PiecewiseBallCycle) :
    CycleWithCrossings C.k (C.seg 0 0) where
  seg := C.seg
  ne_zero := C.seg_ne_zero
  le_pi_sq := C.seg_dot_le
  start_eq := rfl
  end_eq := C.closed
  crossing_on_sphere := C.crossing_boundary
  crossing_antipodal := C.crossing_antipodal

/-- Canonical view of a `HomotopyClassification.CycleWithCrossings` as an
`ActionHolonomy.PiecewiseBallCycle`. -/
def CycleWithCrossings.toPiecewiseBallCycle {k : ℕ} {v₀ : Fin 3 → ℝ}
    (C : CycleWithCrossings k v₀) : PiecewiseBallCycle where
  k := k
  seg := C.seg
  seg_ne_zero := C.ne_zero
  seg_dot_le := C.le_pi_sq
  crossing_boundary := C.crossing_on_sphere
  crossing_antipodal := C.crossing_antipodal
  closed := C.end_eq.trans C.start_eq.symm

/-- Converting `PiecewiseBallCycle` to `CycleWithCrossings` and back recovers the original
cycle. -/
theorem PiecewiseBallCycle.toCycleWithCrossings_toPiecewiseBallCycle (C : PiecewiseBallCycle) :
    C.toCycleWithCrossings.toPiecewiseBallCycle = C := by
  cases C
  rfl

/-- Intrinsic homotopy criterion for `PiecewiseBallCycle`: nontrivial action variable holonomy
along `continuedAxis C s₀ hs₀` occurs if and only if `[C] ≠ 1` in `π₁(SO(3) \ {I₃})`,
equivalently `[C] = [γ]` (`Multiplicative.ofAdd 1`). -/
theorem piecewiseBallCycle_actionHolonomy_iff_nontrivial_homotopy
    (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    (actionVar (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) ≠
        actionVar (continuedAxis C s₀ hs₀ 0 0) ↔
      C.toCycleWithCrossings.homotopyClass ≠ 1) ∧
    (actionVar (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) ≠
        actionVar (continuedAxis C s₀ hs₀ 0 0) ↔
      pi1SO3PuncturedEquivZMod2 C.toCycleWithCrossings.basepoint
        C.toCycleWithCrossings.homotopyClass = Multiplicative.ofAdd 1) := by
  have hact := actionVar_holonomy_ne_iff_odd C s₀ hs₀
  have hhom1 : C.toCycleWithCrossings.homotopyClass ≠ 1 ↔ Odd C.k := by
    rw [ne_eq, homotopyClass_eq_one_iff_even_crossings, Nat.not_even_iff_odd]
  have hhom2 := homotopyClass_iff_odd_crossings C.toCycleWithCrossings
  exact ⟨hact.trans hhom1.symm, hact.trans hhom2.symm⟩

/-- Intrinsic homotopy criterion for adiabatic torus pumping: for any non-equatorial allowed action
value (`-r ≤ I₀ ≤ r`, `I₀ ≠ 0`), the final torus differs from (and is disjoint from) the initial
torus if and only if `[C] ≠ 1` in `π₁(SO(3) \ {I₃})`. -/
theorem piecewiseBallCycle_torusPumping_iff_nontrivial_homotopy
    (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    {r I₀ : ℝ} (hlo : -r ≤ I₀) (hhi : I₀ ≤ r) (hI₀ : I₀ ≠ 0) :
    (invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r I₀ ≠
        invariantTorus (continuedAxis C s₀ hs₀ 0 0) r I₀) ↔
      C.toCycleWithCrossings.homotopyClass ≠ 1 := by
  rw [ne_eq C.toCycleWithCrossings.homotopyClass 1, homotopyClass_eq_one_iff_even_crossings,
    Nat.not_even_iff_odd]
  constructor
  · intro hne
    rcases Nat.even_or_odd C.k with heven | hodd
    · exact False.elim (hne (invariantTorus_holonomy_of_even C s₀ hs₀ heven r I₀))
    · exact hodd
  · intro hodd
    exact (invariantTorus_pumping_disjoint_of_odd C s₀ hs₀ hodd hlo hhi hI₀).2.2

/-- The concrete single-crossing cycle `singleCrossingCycle` (Fig. 1) represents the nontrivial
class `[γ]` in `π₁(SO(3) \ {I₃})`. -/
theorem singleCrossingCycle_homotopyClass_eq_gamma :
    pi1SO3PuncturedEquivZMod2 singleCrossingCycle.toCycleWithCrossings.basepoint
      singleCrossingCycle.toCycleWithCrossings.homotopyClass = Multiplicative.ofAdd 1 :=
  (homotopyClass_iff_odd_crossings singleCrossingCycle.toCycleWithCrossings).mpr
    (by rw [singleCrossingCycle_reverses_axis.1]; exact ⟨0, rfl⟩)

/-! ### 2. Appendix B exact identity characterization for the Floquet matrix -/

private lemma e3_dot_self_fh : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma rodrigues_two_pi_int (n : Fin 3 → ℝ) (m : ℤ) :
    Matrix.rodrigues n (2 * Real.pi * m) = 1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, Matrix.rodrigues_add_two_pi, ih]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one, Matrix.rodrigues_sub_two_pi, ih]

private lemma cos_eq_one_iff_two_pi_mul (x : ℝ) :
    Real.cos x = 1 ↔ ∃ m : ℤ, x = 2 * Real.pi * m := by
  have hx : x = 2 * (x / 2) := by ring
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [hx, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  constructor
  · intro h
    have hsin : Real.sin (x / 2) = 0 := by nlinarith
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    rw [hcos, show (2 * Real.pi * (m : ℝ)) / 2 = (m : ℝ) * Real.pi by ring, Real.sin_int_mul_pi]
    norm_num

/-- Exact characterization of when `floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam = 1`
(Appendix B): either `μ, λ ∈ 2πℤ`, or `β ∈ πℤ` and `μ + λ cos β ∈ 2πℤ`. -/
theorem floquetMatrix_eq_one_iff (μ β φ lam : ℝ) :
    floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam = 1 ↔
      ((∃ m : ℤ, μ = 2 * Real.pi * m) ∧ (∃ n : ℤ, lam = 2 * Real.pi * n)) ∨
        ((∃ k : ℤ, β = k * Real.pi) ∧ ∃ m : ℤ, μ + lam * Real.cos β = 2 * Real.pi * m) := by
  constructor
  · intro h1
    rw [floquetMatrix_def] at h1
    have hconj : Matrix.rodrigues (pulseAxis β φ) lam = Matrix.rodrigues ![0, 0, 1] (-μ) := by
      have hT : (Matrix.rodrigues ![0, 0, 1] μ)ᵀ *
          (Matrix.rodrigues ![0, 0, 1] μ * Matrix.rodrigues (pulseAxis β φ) lam) =
          (Matrix.rodrigues ![0, 0, 1] μ)ᵀ * 1 := congrArg _ h1
      rw [← Matrix.mul_assoc, Matrix.rodrigues_transpose, ← Matrix.rodrigues_add e3_dot_self_fh,
        neg_add_cancel, Matrix.rodrigues_zero, Matrix.one_mul, Matrix.mul_one] at hT
      exact hT
    by_cases hcos : Real.cos μ = 1
    · left
      have hμ : ∃ m : ℤ, μ = 2 * Real.pi * m := (cos_eq_one_iff_two_pi_mul μ).mp hcos
      have hR1 : Matrix.rodrigues (pulseAxis β φ) lam = 1 := by
        rw [hconj, Matrix.rodrigues_eq_one_iff e3_dot_self_fh, Real.cos_neg]
        exact hcos
      have hcos_lam : Real.cos lam = 1 :=
        (Matrix.rodrigues_eq_one_iff (pulseAxis_dot_self β φ) lam).mp hR1
      exact ⟨hμ, (cos_eq_one_iff_two_pi_mul lam).mp hcos_lam⟩
    · right
      have hcos_neg : Real.cos (-μ) ≠ 1 := by rwa [Real.cos_neg]
      have heq := (Matrix.rodrigues_eq_rodrigues_iff e3_dot_self_fh (pulseAxis_dot_self β φ)
        hcos_neg).mp hconj.symm
      rcases heq with ⟨hax, hcos_eq, hsin_eq⟩ | ⟨hax, hcos_eq, hsin_eq⟩
      · have hax2 := congrFun hax 2
        rw [pulseAxis_eq] at hax2
        simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Matrix.cons_val_succ, Matrix.cons_val_zero] at hax2
        have hsinβ : Real.sin β = 0 := by
          have hsc := Real.sin_sq_add_cos_sq β
          rw [hax2] at hsc
          nlinarith
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsinβ
        have hcos_sum : Real.cos (μ + lam * Real.cos β) = 1 := by
          rw [hax2, mul_one, Real.cos_add]
          rw [Real.cos_neg] at hcos_eq
          rw [Real.sin_neg] at hsin_eq
          rw [hcos_eq, hsin_eq]
          have hsc := Real.sin_sq_add_cos_sq μ
          linarith
        exact ⟨⟨k, hk.symm⟩, (cos_eq_one_iff_two_pi_mul _).mp hcos_sum⟩
      · have hax2 := congrFun hax 2
        rw [pulseAxis_eq] at hax2
        simp only [Pi.neg_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero] at hax2
        have hsinβ : Real.sin β = 0 := by
          have hsc := Real.sin_sq_add_cos_sq β
          rw [hax2] at hsc
          nlinarith
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsinβ
        have hcos_sum : Real.cos (μ + lam * Real.cos β) = 1 := by
          rw [hax2, mul_neg, mul_one, ← sub_eq_add_neg, Real.cos_sub]
          rw [Real.cos_neg] at hcos_eq
          rw [Real.sin_neg, neg_neg] at hsin_eq
          rw [hcos_eq, hsin_eq]
          linarith [Real.cos_sq_add_sin_sq μ]
        exact ⟨⟨k, hk.symm⟩, (cos_eq_one_iff_two_pi_mul _).mp hcos_sum⟩
  · rintro (⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩ | ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩)
    · rw [floquetMatrix_def, rodrigues_two_pi_int, rodrigues_two_pi_int, Matrix.mul_one]
    · have hsin : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi k
      have hcos_sq : Real.cos (k * Real.pi) ^ 2 = 1 := by
        have hsc := Real.sin_sq_add_cos_sq (k * Real.pi); rw [hsin] at hsc; linarith
      have hbp : pulseAxis (k * Real.pi) φ = Real.cos (k * Real.pi) • ![0, 0, 1] := by
        rw [pulseAxis_eq]
        ext i
        fin_cases i <;> simp [hsin]
      have hR_bp : Matrix.rodrigues (pulseAxis (k * Real.pi) φ) lam =
          Matrix.rodrigues ![0, 0, 1] (lam * Real.cos (k * Real.pi)) := by
        rw [hbp]
        rcases sq_eq_one_iff.mp hcos_sq with hc | hc
        · rw [hc, one_smul, mul_one]
        · rw [hc, neg_one_smul, mul_neg_one, ← Matrix.rodrigues_neg_neg (-![0, 0, 1]) lam,
            neg_neg]
      rw [floquetMatrix_def, hR_bp, ← Matrix.rodrigues_add e3_dot_self_fh, hm,
        rodrigues_two_pi_int]

/-! ### 3. Appendix C continuity of `alphaBranch`, boundary limits, and `-` branch monotonicity -/

/-- Any `μ ∈ (0, 2π)` avoids integer multiples `2πℤ`. -/
theorem not_exists_two_pi_mul_Ioo {μ : ℝ} (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) :
    ¬ ∃ m : ℤ, μ = 2 * Real.pi * m := by
  rintro ⟨m, rfl⟩
  have hm0 : (0 : ℤ) < m := by
    by_contra hle
    have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast Int.not_lt.mp hle
    nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.pi) hm_le]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm0
  nlinarith [Real.pi_pos]

private lemma sin_half_thetaBranch_pos {μ β : ℝ} (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (lam : ℝ) :
    0 < Real.sin (thetaBranch μ β lam / 2) := by
  have hlt := cos_half_theta_sq_lt_one hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) lam
  have hhalf : thetaBranch μ β lam / 2 = Real.arccos (cosHalfTheta μ β lam) := by
    rw [thetaBranch_def]; ring
  rw [hhalf]
  exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (by nlinarith))
    (Real.arccos_lt_pi.mpr (by nlinarith))

private lemma thetaBranch_mem_Ioo_global {μ β : ℝ} (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (lam : ℝ) :
    thetaBranch μ β lam ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hlt := cos_half_theta_sq_lt_one hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) lam
  rw [thetaBranch_def]
  exact ⟨by linarith [Real.arccos_pos.mpr (by nlinarith : cosHalfTheta μ β lam < 1)],
    by linarith [Real.arccos_lt_pi.mpr (by nlinarith : -1 < cosHalfTheta μ β lam)]⟩

private lemma alphaBranch_shift_zmul (μ β lam : ℝ) (k : ℤ) :
    alphaBranch μ β (lam + 2 * Real.pi * k) = alphaBranch μ β lam + (k : ℝ) * Real.pi := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, ← add_assoc, alphaBranch_add_two_pi, ih]
    ring
  | pred m ih =>
    rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one, ← add_sub_assoc, alphaBranch_sub_two_pi, ih]
    ring

/-- Global continuity of `lam ↦ alphaBranch μ β lam` across all `lam : ℝ` (in particular across
the `2πℤ` branch transitions) for `μ ∈ (0, 2π)` and `β ∈ (0, π)`. -/
theorem continuous_alphaBranch {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi) :
    Continuous (alphaBranch μ β) := by
  let S : ℝ → ℝ := fun lam ↦ Real.sin (thetaBranch μ β lam / 2)
  let A : ℝ → ℝ := fun lam ↦
    Real.cos (lam / 2) * Real.sin (μ / 2) +
      Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2)
  let g : ℝ → ℝ := fun lam ↦ Real.arccos (A lam / S lam)
  have hS_pos : ∀ lam : ℝ, 0 < S lam := sin_half_thetaBranch_pos hμ0 hμ2π hβ0 hβπ
  have hS_cont : Continuous S :=
    Real.continuous_sin.comp ((continuous_thetaBranch μ β).div_const 2)
  have hA_cont : Continuous A :=
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).mul continuous_const).add
      (((continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2)))).mul
        continuous_const)
  have hg_cont : Continuous g :=
    Real.continuous_arccos.comp (hA_cont.div hS_cont fun lam ↦ (hS_pos lam).ne')
  have hg_zero : g 0 = 0 := by
    have hsinμ : 0 < Real.sin (μ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hθ0 := (thetaBranch_alphaBranch_endpoints hμ0 hμ2π (β := β)).1
    have hS0 : S 0 = Real.sin (μ / 2) := by dsimp [S]; rw [hθ0]
    have hA0 : A 0 = Real.sin (μ / 2) := by dsimp [A]; simp
    dsimp [g]; rw [hA0, hS0, div_self hsinμ.ne', Real.arccos_one]
  have halpha_Ico : ∀ {lam : ℝ}, 0 ≤ lam → lam < 2 * Real.pi → alphaBranch μ β lam = g lam := by
    intro lam h0 h2π
    have h2π_pos : 0 < 2 * Real.pi := by positivity
    have hk : ⌊lam / (2 * Real.pi)⌋ = 0 :=
      Int.floor_eq_iff.mpr
        ⟨by simp [div_nonneg h0 h2π_pos.le], by simp [(div_lt_one h2π_pos).mpr h2π]⟩
    have hhalf : thetaBranch μ β lam / 2 = Real.arccos (cosHalfTheta μ β lam) := by
      rw [thetaBranch_def]; ring
    rw [alphaBranch_def, hk]
    simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, zero_add]
    dsimp [g, A, S]
    rw [hhalf]
  have halpha_neg_Ioo : ∀ {lam : ℝ}, -2 * Real.pi < lam → lam < 0 →
      alphaBranch μ β lam = -g lam := by
    intro lam hneg h0
    have hshift : alphaBranch μ β (lam + 2 * Real.pi) = g (lam + 2 * Real.pi) :=
      halpha_Ico (by linarith) (by linarith)
    have hA_shift : A (lam + 2 * Real.pi) = -A lam := by
      have hhalf : (lam + 2 * Real.pi) / 2 = lam / 2 + Real.pi := by ring
      dsimp [A]; rw [hhalf, Real.cos_add_pi, Real.sin_add_pi]; ring
    have hS_shift : S (lam + 2 * Real.pi) = S lam := by
      dsimp [S]
      rw [thetaBranch_add_two_pi, show (2 * Real.pi - thetaBranch μ β lam) / 2 =
        Real.pi - thetaBranch μ β lam / 2 by ring, Real.sin_pi_sub]
    have hg_shift : g (lam + 2 * Real.pi) = Real.pi - g lam := by
      dsimp [g]; rw [hA_shift, hS_shift, neg_div, Real.arccos_neg]
    have hsub := alphaBranch_sub_two_pi μ β (lam + 2 * Real.pi)
    rw [add_sub_cancel_right] at hsub
    linarith [hsub, hshift, hg_shift]
  have hcont_nbhd : ∀ lam₀ ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi),
      ContinuousAt (alphaBranch μ β) lam₀ := by
    intro lam₀ hlam₀
    rcases lt_trichotomy lam₀ 0 with hlt | rfl | hgt
    · have hev : ∀ᶠ lam in nhds lam₀, alphaBranch μ β lam = -g lam := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨hlam₀.1, hlt⟩)] with lam hlam
        exact halpha_neg_Ioo hlam.1 hlam.2
      exact hg_cont.neg.continuousAt.congr_of_eventuallyEq hev
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hgc := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hgc
      refine ⟨min δ (2 * Real.pi), lt_min hδ_pos (by positivity), fun lam hdist ↦ ?_⟩
      have hdist_lt_δ : dist lam 0 < δ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hdist_lt_2π : dist lam 0 < 2 * Real.pi := lt_of_lt_of_le hdist (min_le_right _ _)
      rw [Real.dist_eq, sub_zero] at hdist_lt_2π
      have hlam_abs := abs_lt.mp hdist_lt_2π
      have halpha0 : alphaBranch μ β 0 = 0 :=
        (thetaBranch_alphaBranch_endpoints hμ0 hμ2π (β := β)).2.1
      have hglam := hδ hdist_lt_δ
      rw [Real.dist_eq, hg_zero, sub_zero] at hglam
      rw [Real.dist_eq, halpha0, sub_zero]
      rcases le_or_gt 0 lam with hle | hlt
      · rwa [halpha_Ico hle hlam_abs.2]
      · rwa [halpha_neg_Ioo (by linarith [hlam_abs.1]) hlt, abs_neg]
    · have hev : ∀ᶠ lam in nhds lam₀, alphaBranch μ β lam = g lam := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨hgt, hlam₀.2⟩)] with lam hlam
        exact halpha_Ico hlam.1.le hlam.2
      exact hg_cont.continuousAt.congr_of_eventuallyEq hev
  rw [continuous_iff_continuousAt]
  intro lam
  set k : ℤ := ⌊lam / (2 * Real.pi)⌋
  have h2π_pos : 0 < 2 * Real.pi := by positivity
  have hrem0 : 0 ≤ lam - 2 * Real.pi * k := by
    have hmul := mul_le_mul_of_nonneg_left (Int.floor_le (lam / (2 * Real.pi))) h2π_pos.le
    rw [mul_div_cancel₀ _ h2π_pos.ne'] at hmul; linarith
  have hrem_lt : lam - 2 * Real.pi * k < 2 * Real.pi := by
    have hmul := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (lam / (2 * Real.pi))) h2π_pos
    rw [mul_div_cancel₀ _ h2π_pos.ne'] at hmul; linarith
  have hmem : lam - 2 * Real.pi * k ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi) :=
    ⟨by linarith, hrem_lt⟩
  have hshift_fn : (fun x ↦ alphaBranch μ β (x - 2 * Real.pi * k) + (k : ℝ) * Real.pi) =
      alphaBranch μ β := by
    funext x
    have h := alphaBranch_shift_zmul μ β (x - 2 * Real.pi * k) k
    rw [sub_add_cancel] at h
    exact h.symm
  rw [← hshift_fn]
  have hcont_sub : ContinuousAt (fun x : ℝ ↦ x - 2 * Real.pi * k) lam :=
    continuousAt_id.sub continuousAt_const
  have hcomp : ContinuousAt (fun x : ℝ ↦ alphaBranch μ β (x - 2 * Real.pi * k)) lam :=
    (hcont_nbhd _ hmem).comp (f := fun x : ℝ ↦ x - 2 * Real.pi * k) hcont_sub
  exact hcomp.add continuousAt_const

/-- One-sided limit of `thetaPlus` as `λ → 0⁺` (`θ₊ → μ`) and `λ → 2π⁻` (`θ₊ → 2π - μ`). -/
theorem tendsto_thetaPlus_endpoints {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi) :
    Filter.Tendsto (thetaPlus μ β) (nhdsWithin 0 (Set.Ioo 0 (2 * Real.pi))) (nhds μ) ∧
      Filter.Tendsto (thetaPlus μ β)
        (nhdsWithin (2 * Real.pi) (Set.Ioo 0 (2 * Real.pi))) (nhds (2 * Real.pi - μ)) := by
  have hep := thetaBranch_alphaBranch_endpoints hμ0 hμ2π (β := β)
  have hcont := continuous_thetaBranch μ β
  have hcongr : Set.EqOn (thetaBranch μ β) (thetaPlus μ β) (Set.Ioo 0 (2 * Real.pi)) :=
    fun _ hl ↦ thetaBranch_eq_thetaPlus hμ0 hμ2π hβ0 hβπ hl.1 hl.2
  refine ⟨?_, ?_⟩
  · exact ((hep.1 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn hcongr)
  · exact ((hep.2.2.1 ▸ hcont.tendsto (2 * Real.pi)).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn hcongr)

/-- One-sided limit of `alphaPlus` as `λ → 0⁺` (`α₊ → 0`) and `λ → 2π⁻` (`α₊ → π`). -/
theorem tendsto_alphaPlus_endpoints {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi) :
    Filter.Tendsto (alphaPlus μ β) (nhdsWithin 0 (Set.Ioo 0 (2 * Real.pi))) (nhds 0) ∧
      Filter.Tendsto (alphaPlus μ β)
        (nhdsWithin (2 * Real.pi) (Set.Ioo 0 (2 * Real.pi))) (nhds Real.pi) := by
  have hep := thetaBranch_alphaBranch_endpoints hμ0 hμ2π (β := β)
  have hcont := continuous_alphaBranch hμ0 hμ2π hβ0 hβπ
  have hcongr : Set.EqOn (alphaBranch μ β) (alphaPlus μ β) (Set.Ioo 0 (2 * Real.pi)) :=
    fun _ hl ↦ alphaBranch_eq_alphaPlus hμ0 hμ2π hβ0 hβπ hl.1 hl.2
  refine ⟨?_, ?_⟩
  · exact ((hep.2.1 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn hcongr)
  · exact ((hep.2.2.2 ▸ hcont.tendsto (2 * Real.pi)).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn hcongr)

/-- Strict monotonicity of the `-` branch polar angle `λ ↦ alphaMinus μ β λ` on `(0, 2π)`. -/
theorem strictMonoOn_alphaMinus {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi) :
    StrictMonoOn (fun lam ↦ alphaMinus μ β lam) (Set.Ioo 0 (2 * Real.pi)) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  dsimp only
  rw [alphaMinus_def, alphaMinus_def]
  exact add_lt_add_left (strictMonoOn_alphaPlus hμ0 hμ2π hβ0 hβπ hl₁ hl₂ hlt) Real.pi

/-! ### 4. Homotopy classification of physical cycles `C₁` and `C₂` in `SO(3) \ {I₃}` -/

private lemma floquetMatrix_ne_one_of_Ioo {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi) (φ lam : ℝ) :
    (⟨floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam,
      floquetMatrix_mem_specialOrthogonalGroup e3_dot_self_fh (pulseAxis_dot_self β φ) μ lam⟩ :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) ≠ 1 := by
  intro h
  exact floquetMatrix_ne_one hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) φ lam
    (congrArg Subtype.val h)

private lemma continuous_pulseAxis (β : ℝ) : Continuous (pulseAxis β) := by
  have hfun : pulseAxis β =
      fun φ ↦ ![Real.sin β * Real.cos φ, Real.sin β * Real.sin φ, Real.cos β] :=
    funext (pulseAxis_eq β)
  rw [hfun]
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_const.mul Real.continuous_cos
  · exact continuous_const.mul Real.continuous_sin
  · exact continuous_const

private lemma continuous_rodrigues_axis_angle :
    Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ Matrix.rodrigues p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have hc (k : Fin 3) : Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 k) :=
    (continuous_apply k).comp continuous_fst
  have hhat : ∀ a b : Fin 3,
      Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ TauCeti.crossProductMatrix ℝ p.1 a b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp <;>
      simp only [TauCeti.crossProductMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply]
    all_goals
      first
      | exact continuous_const
      | exact (hc _).neg
      | exact hc _
  have hhat2 : Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦
      (TauCeti.crossProductMatrix ℝ p.1 * TauCeti.crossProductMatrix ℝ p.1) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact (((hhat i 0).mul (hhat 0 j)).add ((hhat i 1).mul (hhat 1 j))).add
      ((hhat i 2).mul (hhat 2 j))
  have hfun : (fun p : (Fin 3 → ℝ) × ℝ ↦ Matrix.rodrigues p.1 p.2 i j) =
      fun p ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        Real.sin p.2 * TauCeti.crossProductMatrix ℝ p.1 i j +
        (1 - Real.cos p.2) *
          (TauCeti.crossProductMatrix ℝ p.1 * TauCeti.crossProductMatrix ℝ p.1) i j := by
    funext p
    simp [Matrix.rodrigues_def]
  rw [hfun]
  exact (continuous_const.add ((Real.continuous_sin.comp continuous_snd).mul (hhat i j))).add
    ((continuous_const.sub (Real.continuous_cos.comp continuous_snd)).mul hhat2)

private lemma continuous_floquetMatrix_phi (μ β φ₀ lam : ℝ) :
    Continuous (fun t : I ↦
      floquetMatrix ![0, 0, 1] (pulseAxis β (φ₀ + 2 * Real.pi * t)) μ lam) := by
  have hpair : Continuous (fun t : I ↦ (pulseAxis β (φ₀ + 2 * Real.pi * t), lam)) :=
    ((continuous_pulseAxis β).comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))).prodMk continuous_const
  have hrot : Continuous (fun t : I ↦
      Matrix.rodrigues (pulseAxis β (φ₀ + 2 * Real.pi * t)) lam) :=
    continuous_rodrigues_axis_angle.comp hpair
  have hfun : (fun t : I ↦
      floquetMatrix ![0, 0, 1] (pulseAxis β (φ₀ + 2 * Real.pi * t)) μ lam) =
      fun t : I ↦ Matrix.rodrigues ![0, 0, 1] μ *
        Matrix.rodrigues (pulseAxis β (φ₀ + 2 * Real.pi * t)) lam :=
    funext fun t ↦ floquetMatrix_def ..
  rw [hfun]
  exact continuous_const.mul hrot

private lemma continuous_floquetMatrix_lam (μ β φ lam₀ : ℝ) :
    Continuous (fun t : I ↦
      floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ (lam₀ + 2 * Real.pi * t)) := by
  have hpair : Continuous (fun t : I ↦ (pulseAxis β φ, lam₀ + 2 * Real.pi * t)) :=
    continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_subtype_val))
  have hrot : Continuous (fun t : I ↦
      Matrix.rodrigues (pulseAxis β φ) (lam₀ + 2 * Real.pi * t)) :=
    continuous_rodrigues_axis_angle.comp hpair
  have hfun : (fun t : I ↦
      floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ (lam₀ + 2 * Real.pi * t)) =
      fun t : I ↦ Matrix.rodrigues ![0, 0, 1] μ *
        Matrix.rodrigues (pulseAxis β φ) (lam₀ + 2 * Real.pi * t) :=
    funext fun t ↦ floquetMatrix_def ..
  rw [hfun]
  exact continuous_const.mul hrot

/-- Basepoint in `SO3Punctured` for Cycle `C₁` and Cycle `C₂`. -/
noncomputable def floquetPuncturedPt {μ β : ℝ}
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hμ : ¬ ∃ m : ℤ, μ = 2 * Real.pi * m)
    (φ lam : ℝ) : SO3Punctured :=
  ⟨⟨floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam,
      floquetMatrix_mem_specialOrthogonalGroup e3_dot_self_fh (pulseAxis_dot_self β φ) μ lam⟩,
    fun h ↦ floquetMatrix_ne_one hβ0 hβπ hμ φ lam (congrArg Subtype.val h)⟩

/-- Closed loop in `SO3Punctured = SO(3) \ {I₃}` traced by Cycle `C₁` (`φ ↦ φ₀ + 2π t`). -/
noncomputable def cycleC1Loop {μ β : ℝ}
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hμ : ¬ ∃ m : ℤ, μ = 2 * Real.pi * m)
    (φ₀ lam : ℝ) :
    Path (floquetPuncturedPt hβ0 hβπ hμ φ₀ lam)
      (floquetPuncturedPt hβ0 hβπ hμ φ₀ lam) where
  toFun t := floquetPuncturedPt hβ0 hβπ hμ (φ₀ + 2 * Real.pi * t) lam
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_floquetMatrix_phi μ β φ₀ lam) _) _
  source' := by apply Subtype.ext; apply Subtype.ext; simp
  target' := by
    apply Subtype.ext; apply Subtype.ext
    change floquetMatrix ![0, 0, 1] (pulseAxis β (φ₀ + 2 * Real.pi * 1)) μ lam =
      floquetMatrix ![0, 0, 1] (pulseAxis β φ₀) μ lam
    rw [mul_one, floquetMatrix_periodic_phi]

/-- **Cycle `C₁` is contractible in `SO(3) \ {I₃}`** (covering both `|θ_vec| < π` and
`|θ_vec| = π`, Sec. 5.1-4): its homotopy class in `π₁(SO(3) \ {I₃})` is `1` (`[e]`). -/
theorem cycleC1Loop_homotopyClass_eq_one {μ β : ℝ}
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hμ : ¬ ∃ m : ℤ, μ = 2 * Real.pi * m)
    (φ₀ lam : ℝ) :
    let R₀ := floquetPuncturedPt hβ0 hβπ hμ φ₀ lam
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (cycleC1Loop hβ0 hβπ hμ φ₀ lam)) =
        (1 : FundamentalGroup SO3Punctured R₀) ∧
      pi1SO3PuncturedEquivZMod2 R₀ (.of (.mk (cycleC1Loop hβ0 hβπ hμ φ₀ lam))) = 1 := by
  intro R₀
  obtain ⟨g, hg_cont, hg_end, hg_proj⟩ := cycleC1_su2_lift μ β φ₀ lam
  have hg_mem : ∀ t : ℝ, TauCeti.SU2.toSO3 (g t) ≠ 1 := by
    intro t h1
    apply floquetMatrix_ne_one hβ0 hβπ hμ (φ₀ + 2 * Real.pi * t) lam
    rw [← hg_proj t, h1]
    rfl
  let Γ : C(I, SU2Punctured) :=
    ⟨fun t ↦ ⟨g t, hg_mem t⟩, Continuous.subtype_mk (hg_cont.comp continuous_subtype_val) _⟩
  have hproj : toSO3Punctured ∘ Γ = cycleC1Loop hβ0 hβπ hμ φ₀ lam := by
    funext t
    apply Subtype.ext
    apply Subtype.ext
    rw [Function.comp_apply, ContinuousMap.coe_mk, toSO3Punctured_val]
    exact hg_proj t
  have hΓ10 : Γ 1 = Γ 0 := by
    apply Subtype.ext
    simpa [Γ] using hg_end.symm
  have hclass := (pi1SO3PuncturedEquivZMod2_eq_of_lift
    (cycleC1Loop hβ0 hβπ hμ φ₀ lam) Γ hproj).1 hΓ10
  exact ⟨(pi1SO3PuncturedEquivZMod2 R₀).injective (by rw [map_one]; exact hclass), hclass⟩

/-- Closed loop in `SO3Punctured = SO(3) \ {I₃}` traced by Cycle `C₂` (`λ ↦ λ₀ + 2π t`). -/
noncomputable def cycleC2Loop {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (φ lam₀ : ℝ) :
    Path (floquetPuncturedPt hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) φ lam₀)
      (floquetPuncturedPt hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) φ lam₀) where
  toFun t := floquetPuncturedPt hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) φ
    (lam₀ + 2 * Real.pi * t)
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_floquetMatrix_lam μ β φ lam₀) _) _
  source' := by apply Subtype.ext; apply Subtype.ext; simp
  target' := by
    apply Subtype.ext; apply Subtype.ext
    change floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ (lam₀ + 2 * Real.pi * 1) =
      floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam₀
    rw [mul_one, (floquetMatrix_shift_lam μ β φ lam₀).1]

private noncomputable def su2OfAxisAngle (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    TauCeti.SU2 :=
  ⟨Matrix.of fun
      | 0, 0 => ⟨Real.cos (θ / 2), -Real.sin (θ / 2) * n 2⟩
      | 0, 1 => ⟨-Real.sin (θ / 2) * n 1, -Real.sin (θ / 2) * n 0⟩
      | 1, 0 => ⟨Real.sin (θ / 2) * n 1, -Real.sin (θ / 2) * n 0⟩
      | 1, 1 => ⟨Real.cos (θ / 2), Real.sin (θ / 2) * n 2⟩, by
    have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    have hnorm : Real.cos (θ / 2) ^ 2 + (Real.sin (θ / 2) * n 2) ^ 2 +
        (Real.sin (θ / 2) * n 1) ^ 2 + (Real.sin (θ / 2) * n 0) ^ 2 = 1 := by
      linear_combination Real.sin_sq_add_cos_sq (θ / 2) + Real.sin (θ / 2) ^ 2 * hn'
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, reduceIte,
          RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re,
          Complex.zero_im] <;>
        nlinarith [hnorm]
    · apply Complex.ext <;>
        simp only [Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] <;>
        nlinarith [hnorm]⟩

private lemma toSO3_su2OfAxisAngle (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (TauCeti.SU2.toSO3 (su2OfAxisAngle n hn θ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.rodrigues n θ := by
  set w := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hnorm : w ^ 2 + (s * n 0) ^ 2 + (s * n 1) ^ 2 + (s * n 2) ^ 2 = 1 := by
    linear_combination Real.sin_sq_add_cos_sq (θ / 2) + s ^ 2 * hn'
  have hsin : Real.sin θ = 2 * w * s := by
    have : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [this, Real.sin_two_mul]
    ring
  have h1cos : 1 - Real.cos θ = 2 * s ^ 2 := by
    have : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [this, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [TauCeti.SU2.coe_toSO3, Matrix.rodrigues_def, hsin, h1cos]
  refine Matrix.ext_iff_mulVec.mpr fun y ↦ ?_
  apply TauCeti.pauli_injective
  rw [TauCeti.pauli_pauliRotation_mulVec]
  set g := su2OfAxisAngle n hn θ
  have hg_coe : ((Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g :
      Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hg_coe]
  have h00_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = w := rfl
  have h00_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = -s * n 2 := rfl
  have h01_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = -s * n 1 := rfl
  have h01_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im = -s * n 0 := rfl
  have h10_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re = s * n 1 := rfl
  have h10_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im = -s * n 0 := rfl
  have h11_re : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re = w := rfl
  have h11_im : ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im = s * n 2 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [TauCeti.pauli_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.star_apply,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      h00_re, h00_im, h01_re, h01_im, h10_re, h10_im, h11_re, h11_im, reduceIte] <;>
    first
    | linear_combination (y 2) * hnorm
    | linear_combination (-y 2) * hnorm
    | linear_combination (y 0) * hnorm
    | linear_combination (y 1) * hnorm
    | linear_combination (-y 1) * hnorm
    | ring

private lemma su2OfAxisAngle_congr {n₁ n₂ : Fin 3 → ℝ} (hn₁ : n₁ ⬝ᵥ n₁ = 1)
    (hn₂ : n₂ ⬝ᵥ n₂ = 1) {θ₁ θ₂ : ℝ} (hn : n₁ = n₂) (hθ : θ₁ = θ₂) :
    su2OfAxisAngle n₁ hn₁ θ₁ = su2OfAxisAngle n₂ hn₂ θ₂ := by
  subst hn; subst hθ; rfl

private lemma su2OfAxisAngle_two_pi_sub_neg {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hn_neg : (-n) ⬝ᵥ (-n) = 1) (θ : ℝ) :
    su2OfAxisAngle (-n) hn_neg (2 * Real.pi - θ) = su2Neg (su2OfAxisAngle n hn θ) := by
  have hhalf : (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 := by ring
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2OfAxisAngle, coe_su2Neg, hhalf, Real.cos_pi_sub, Real.sin_pi_sub]

private lemma continuous_complex_mk_fh {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x ↦ (⟨f x, g x⟩ : ℂ)) = fun x ↦ (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

/-- **Cycle `C₂` is homotopic to `γ` in `SO(3) \ {I₃}`** (covering both `θ₀ ≠ π` in Sec. 5.2-7
and `θ₀ = π` in Sec. 5.2-8): its continuous lift into `SU(2) \ {±1}` goes from `g₀` to `-g₀`,
so `[C₂] = [γ] ≠ 1` in `π₁(SO(3) \ {I₃})`. -/
theorem cycleC2Loop_homotopyClass_eq_gamma {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (φ lam₀ : ℝ) :
    let R₀ := floquetPuncturedPt hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) φ lam₀
    pi1SO3PuncturedEquivZMod2 R₀
        (.of (.mk (cycleC2Loop hμ0 hμ2π hβ0 hβπ φ lam₀))) = Multiplicative.ofAdd 1 ∧
      FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (cycleC2Loop hμ0 hμ2π hβ0 hβπ φ lam₀)) ≠
        (1 : FundamentalGroup SO3Punctured R₀) := by
  intro R₀
  let lamFn : I → ℝ := fun t ↦ lam₀ + 2 * Real.pi * t
  let θFn : I → ℝ := fun t ↦ thetaBranch μ β (lamFn t)
  let αFn : I → ℝ := fun t ↦ alphaBranch μ β (lamFn t)
  let nFn : I → Fin 3 → ℝ := fun t ↦ floquetAxis φ μ (αFn t)
  have hlam_cont : Continuous lamFn :=
    continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hθ_cont : Continuous θFn := (continuous_thetaBranch μ β).comp hlam_cont
  have hα_cont : Continuous αFn := (continuous_alphaBranch hμ0 hμ2π hβ0 hβπ).comp hlam_cont
  have hn_cont : Continuous nFn := by
    have hfun : nFn = fun t ↦ ![Real.cos (φ + μ / 2) * Real.sin (αFn t),
        Real.sin (φ + μ / 2) * Real.sin (αFn t), Real.cos (αFn t)] := by
      funext t; exact floquetAxis_eq φ μ (αFn t)
    rw [hfun]
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const.mul (Real.continuous_sin.comp hα_cont)
    · exact continuous_const.mul (Real.continuous_sin.comp hα_cont)
    · exact Real.continuous_cos.comp hα_cont
  have hproj_su2 : ∀ t : I,
      (TauCeti.SU2.toSO3 (su2OfAxisAngle (nFn t) (floquetAxis_dot_self φ μ (αFn t)) (θFn t)) :
        Matrix (Fin 3) (Fin 3) ℝ) =
      floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ (lamFn t) := by
    intro t
    have heq := thetaBranch_alphaBranch_equations hμ0 hμ2π hβ0 hβπ (lamFn t)
    rw [toSO3_su2OfAxisAngle, ← floquetMatrix_eq_rodrigues μ β φ (lamFn t) (θFn t) (αFn t)
      heq.1 heq.2.1 heq.2.2]
  have hmem : ∀ t : I,
      TauCeti.SU2.toSO3
        (su2OfAxisAngle (nFn t) (floquetAxis_dot_self φ μ (αFn t)) (θFn t)) ≠ 1 := by
    intro t h1
    apply floquetMatrix_ne_one hβ0 hβπ (not_exists_two_pi_mul_Ioo hμ0 hμ2π) φ (lamFn t)
    rw [← hproj_su2 t, h1]
    rfl
  have hg_cont : Continuous (fun t : I ↦
      su2OfAxisAngle (nFn t) (floquetAxis_dot_self φ μ (αFn t)) (θFn t)) := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    have hc : Continuous (fun t : I ↦ Real.cos (θFn t / 2)) :=
      Real.continuous_cos.comp (hθ_cont.div_const 2)
    have hs : Continuous (fun t : I ↦ Real.sin (θFn t / 2)) :=
      Real.continuous_sin.comp (hθ_cont.div_const 2)
    have hn_coord (k : Fin 3) : Continuous (fun t : I ↦ nFn t k) :=
      (continuous_apply k).comp hn_cont
    fin_cases i <;> fin_cases j
    · exact continuous_complex_mk_fh hc (hs.neg.mul (hn_coord 2))
    · exact continuous_complex_mk_fh (hs.neg.mul (hn_coord 1)) (hs.neg.mul (hn_coord 0))
    · exact continuous_complex_mk_fh (hs.mul (hn_coord 1)) (hs.neg.mul (hn_coord 0))
    · exact continuous_complex_mk_fh hc (hs.mul (hn_coord 2))
  let Γ : C(I, SU2Punctured) :=
    ⟨fun t ↦ ⟨su2OfAxisAngle (nFn t) (floquetAxis_dot_self φ μ (αFn t)) (θFn t), hmem t⟩,
      Continuous.subtype_mk hg_cont _⟩
  have hproj : toSO3Punctured ∘ Γ = cycleC2Loop hμ0 hμ2π hβ0 hβπ φ lam₀ := by
    funext t
    apply Subtype.ext
    apply Subtype.ext
    rw [Function.comp_apply, ContinuousMap.coe_mk, toSO3Punctured_val]
    exact hproj_su2 t
  have hΓ_flip : Γ 1 = su2PuncturedNeg (Γ 0) := by
    apply Subtype.ext
    rw [coe_su2PuncturedNeg]
    have hlam1 : lamFn 1 = lam₀ + 2 * Real.pi := by dsimp [lamFn]; ring
    have hlam0 : lamFn 0 = lam₀ := by dsimp [lamFn]; ring
    have hθ1 : θFn 1 = 2 * Real.pi - θFn 0 := by
      dsimp [θFn]; rw [hlam1, hlam0, thetaBranch_add_two_pi]
    have hn1 : nFn 1 = -nFn 0 := by
      dsimp [nFn, αFn]; rw [hlam1, hlam0, (floquetAxis_alphaBranch_shift φ μ β lam₀).1]
    have hn0_neg : (-nFn 0) ⬝ᵥ (-nFn 0) = 1 := by
      simpa [neg_dotProduct, dotProduct_neg] using floquetAxis_dot_self φ μ (αFn 0)
    calc (Γ 1).1
        = su2OfAxisAngle (nFn 1) (floquetAxis_dot_self φ μ (αFn 1)) (θFn 1) := rfl
      _ = su2OfAxisAngle (-nFn 0) hn0_neg (2 * Real.pi - θFn 0) :=
            su2OfAxisAngle_congr _ hn0_neg hn1 hθ1
      _ = su2Neg (su2OfAxisAngle (nFn 0) (floquetAxis_dot_self φ μ (αFn 0)) (θFn 0)) :=
            su2OfAxisAngle_two_pi_sub_neg (floquetAxis_dot_self φ μ (αFn 0)) hn0_neg (θFn 0)
  have hclass := (pi1SO3PuncturedEquivZMod2_eq_of_lift
    (cycleC2Loop hμ0 hμ2π hβ0 hβπ φ lam₀) Γ hproj).2 hΓ_flip
  refine ⟨hclass, fun h1 ↦ ?_⟩
  have hmap := congrArg (pi1SO3PuncturedEquivZMod2 R₀) h1
  rw [map_one] at hmap
  change pi1SO3PuncturedEquivZMod2 R₀ (.of (.mk (cycleC2Loop hμ0 hμ2π hβ0 hβπ φ lam₀))) =
    Multiplicative.ofAdd 0 at hmap
  rw [hclass, Multiplicative.ofAdd.injective.eq_iff] at hmap
  exact one_ne_zero hmap

/-! ### 5. Joint Physical Realization Witness -/

/-- Non-vacuity witness for the physical kicked-spin realization (Section V): taking `γ_S = -1`,
`T = 1`, `|B_s| = π/2`, `|B_p| = 5π/2`, `β = π/2`, `φ = 0` yields `μ = π/2 ∈ (0, 2π)`,
`λ₀ = 5π/2`, `|B_p| ≥ 2π/(|γ_S| T)`, `[C₁] = [e]` with zero action holonomy, `[C₂] = [γ]` with
sign-reversing action holonomy, and disjoint pumped tori for `I₀ = 1/2` on the unit spin sphere. -/
theorem kickedSpin_joint_witness :
    let γ_S : ℝ := -1
    let T : ℝ := 1
    let B_s_mag : ℝ := Real.pi / 2
    let B_p_init : ℝ := 5 * Real.pi / 2
    let β : ℝ := Real.pi / 2
    let φ : ℝ := 0
    let μ := staticAngle γ_S B_s_mag T
    let lam₀ := pulseAngle γ_S B_p_init T
    let S₀ : Fin 3 → ℝ := ![0, 0, 1]
    0 < μ ∧ μ < 2 * Real.pi ∧ 0 < β ∧ β < Real.pi ∧
      (∃ B_p_final ≥ 0, pulseAngle γ_S B_p_final T = lam₀ - 2 * Real.pi) ∧
      pi1SO3PuncturedEquivZMod2 _ (.of (.mk (cycleC1Loop (μ := μ) (β := β)
        (by dsimp [β]; linarith [Real.pi_pos] : 0 < β)
        (by dsimp [β]; linarith [Real.pi_pos] : β < Real.pi)
        (not_exists_two_pi_mul_Ioo (μ := μ)
          (by dsimp [μ, γ_S, B_s_mag, T]; rw [staticAngle_def]; linarith [Real.pi_pos])
          (by dsimp [μ, γ_S, B_s_mag, T]; rw [staticAngle_def]; linarith [Real.pi_pos]))
        φ lam₀))) = 1 ∧
      pi1SO3PuncturedEquivZMod2 _ (.of (.mk (cycleC2Loop (μ := μ) (β := β)
        (by dsimp [μ, γ_S, B_s_mag, T]; rw [staticAngle_def]; linarith [Real.pi_pos])
        (by dsimp [μ, γ_S, B_s_mag, T]; rw [staticAngle_def]; linarith [Real.pi_pos])
        (by dsimp [β]; linarith [Real.pi_pos])
        (by dsimp [β]; linarith [Real.pi_pos]) φ lam₀))) =
        Multiplicative.ofAdd 1 ∧
      actionVar (floquetAxis φ μ (alphaBranch μ β (lam₀ + 2 * Real.pi))) S₀ =
        -actionVar (floquetAxis φ μ (alphaBranch μ β lam₀)) S₀ ∧
      Disjoint (invariantTorus (floquetAxis φ μ (alphaBranch μ β (lam₀ + 2 * Real.pi))) 1 (1 / 2))
        (invariantTorus (floquetAxis φ μ (alphaBranch μ β lam₀)) 1 (1 / 2)) := by
  have hμ0 : 0 < staticAngle (-1) (Real.pi / 2) 1 := by
    rw [staticAngle_def]; linarith [Real.pi_pos]
  have hμ2π : staticAngle (-1) (Real.pi / 2) 1 < 2 * Real.pi := by
    rw [staticAngle_def]; linarith [Real.pi_pos]
  have hβ0 : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hβπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hthresh :
      ∃ B_p_final ≥ 0,
        pulseAngle (-1) B_p_final 1 = pulseAngle (-1) (5 * Real.pi / 2) 1 - 2 * Real.pi :=
    (pulseField_threshold_neg (γ_S := -1) (B_p_init := 5 * Real.pi / 2) (T := 1)
      (by norm_num) one_pos).mpr (by rw [abs_of_neg (by norm_num : (-1 : ℝ) < 0)]; linarith)
  have hc1 := (cycleC1Loop_homotopyClass_eq_one hβ0 hβπ
    (not_exists_two_pi_mul_Ioo hμ0 hμ2π) 0 (pulseAngle (-1) (5 * Real.pi / 2) 1)).2
  have hc2 := (cycleC2Loop_homotopyClass_eq_gamma hμ0 hμ2π hβ0 hβπ
    0 (pulseAngle (-1) (5 * Real.pi / 2) 1)).1
  have hhol := cycleC2_holonomy (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2) 0
    (pulseAngle (-1) (5 * Real.pi / 2) 1) ![0, 0, 1]
  have hact0 : actionVar (floquetAxis 0 (staticAngle (-1) (Real.pi / 2) 1)
      (alphaBranch (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2)
        (pulseAngle (-1) (5 * Real.pi / 2) 1 + 2 * Real.pi))) ![0, 0, 1] =
      -actionVar (floquetAxis 0 (staticAngle (-1) (Real.pi / 2) 1)
        (alphaBranch (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2)
          (pulseAngle (-1) (5 * Real.pi / 2) 1))) ![0, 0, 1] := by
    simpa only [actionVar_apply] using hhol.2.2.1
  have hdisj : Disjoint
      (invariantTorus (floquetAxis 0 (staticAngle (-1) (Real.pi / 2) 1)
        (alphaBranch (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2)
          (pulseAngle (-1) (5 * Real.pi / 2) 1 + 2 * Real.pi))) 1 (1 / 2))
      (invariantTorus (floquetAxis 0 (staticAngle (-1) (Real.pi / 2) 1)
        (alphaBranch (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2)
          (pulseAngle (-1) (5 * Real.pi / 2) 1))) 1 (1 / 2)) := by
    rw [Set.disjoint_left]
    intro S hS1 hS2
    rw [mem_invariantTorus_iff] at hS1 hS2
    have hact : actionVar (floquetAxis 0 (staticAngle (-1) (Real.pi / 2) 1)
        (alphaBranch (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2)
          (pulseAngle (-1) (5 * Real.pi / 2) 1 + 2 * Real.pi))) S =
        -actionVar (floquetAxis 0 (staticAngle (-1) (Real.pi / 2) 1)
          (alphaBranch (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2)
            (pulseAngle (-1) (5 * Real.pi / 2) 1))) S := by
      rw [(floquetAxis_alphaBranch_shift 0 (staticAngle (-1) (Real.pi / 2) 1) (Real.pi / 2)
        (pulseAngle (-1) (5 * Real.pi / 2) 1)).1, actionVar_neg_axis]
    linarith [hS1.2, hS2.2]
  exact ⟨hμ0, hμ2π, hβ0, hβπ, hthresh, hc1, hc2, hact0, hdisj⟩

end Papers.arxiv_2610_40671
