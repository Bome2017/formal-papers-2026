module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navot Israeli, Vitaly Shaferman, Oded
   Golan, "Flyby Distance Pursuit for Guarding a Target with an Inferior Guard",
   arXiv:2606.13012, https://arxiv.org/abs/2606.13012v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Navot Israeli, Vitaly Shaferman, and Oded Golan,
"Flyby Distance Pursuit for Guarding a Target with an Inferior Guard", arXiv:2606.13012 (v1),
https://arxiv.org/abs/2606.13012v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_13012/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Bang-Zero-Bang Flyby Distance Pursuit Geometry

Planar two-argument arctangent `Dynamics.atan2Real` and exact analytical geometry of the
Bang-Zero-Bang (BZB) Attacker maneuvers for Flyby Distance Pursuit (`arXiv:2606.13012v1`).

In scaled coordinates where the Attacker's minimal turn radius is `1`, the Target lies at the
origin `0 : EuclideanSpace ℝ (Fin 2)`, and the Attacker launches head-on from `(L, 0)`, a BZB
trajectory consists of a maximal right turn of arc-length `L₁`, a straight segment of length `L₂`,
and a maximal left turn around the pivot point `Dynamics.bzbPivot L L₁ L₂`. Reaching the Target
requires `‖bzbPivot L L₁ L₂‖ ^ 2 = 1`, a quadratic equation in `L₂` yielding short and long BZB
branches `Dynamics.bzbShortL2` and `Dynamics.bzbLongL2` with sharp phase transition at the critical
launch range `L = √8`.

## Main declarations

- **Two-argument arctangent**:
  `Dynamics.atan2Real`, `Dynamics.atan2Real_mem_Ioc`, `Dynamics.cos_atan2Real`,
  `Dynamics.sin_atan2Real`, `Dynamics.norm_mul_cos_atan2Real`, `Dynamics.norm_mul_sin_atan2Real`,
  `Dynamics.tan_atan2Real`, `Dynamics.atan2Real_zero_left_of_pos`,
  `Dynamics.atan2Real_mem_Ioo_zero_pi_of_pos`, `Dynamics.abs_atan2Real_le_iff_of_pos_cos`,
  `Dynamics.lt_atan2Real_iff_of_mem_Ioo`, `Dynamics.atan2Real_lt_neg_iff_of_mem_Ioo`.
- **BZB waypoints and pivot geometry**:
  `Dynamics.bzbFirstTurnEnd`, `Dynamics.bzbSecondTurnStart`, `Dynamics.bzbPivot`,
  `Dynamics.norm_bzbSecondTurnStart_sub_bzbPivot`, `Dynamics.bzbPivot_norm_sq_sub_one`.
- **Quadratic equation, discriminant, and short/long BZB branches**:
  `Dynamics.bzbOffset`, `Dynamics.bzbDiscriminant`, `Dynamics.bzbMidpoint`,
  `Dynamics.bzbLongL2`, `Dynamics.bzbShortL2`, `Dynamics.exists_bzbPivot_norm_sq_eq_one_iff`,
  `Dynamics.bzbPivot_norm_sq_eq_one_iff`, `Dynamics.bzbShortL2_le_bzbLongL2`,
  `Dynamics.bzbShortL2_eq_bzbLongL2_iff`, `Dynamics.bzbDiscriminant_eq_zero_iff`.
- **Boundary angles and feasible `L₁` interval**:
  `Dynamics.bzbMaxL1`, `Dynamics.bzbMaxL1_eq_two_mul_arctan`, `Dynamics.bzbMaxL1_mem_Ioo`,
  `Dynamics.sin_bzbMaxL1`, `Dynamics.cos_bzbMaxL1`, `Dynamics.bzbOffset_eq_neg_one_iff_mem_Ico`,
  `Dynamics.bzbOffset_eq_neg_one_iff_mem_Icc`, `Dynamics.bzbOffset_add_one_pos_of_mem_Ioo`,
  `Dynamics.bzbDiscriminant_neg_of_mem_Ioo`.
- **Critical launch range `L = √8` and subcritical, critical, and supercritical regimes**:
  `Dynamics.bzbCriticalFunc`, `Dynamics.bzbCriticalL1`, `Dynamics.bzbLeftCoincidenceL1`,
  `Dynamics.bzbRightCoincidenceL1`, `Dynamics.bzbOffset_eq_one_iff_eq_bzbCriticalFunc`,
  `Dynamics.sqrt_eight_le_bzbCriticalFunc`, `Dynamics.bzbCriticalFunc_eq_sqrt_eight_iff`,
  `Dynamics.bzbDiscriminant_pos_of_lt_sqrt_eight`,
  `Dynamics.bzbShortL2_lt_bzbLongL2_of_lt_sqrt_eight`,
  `Dynamics.bzbDiscriminant_sqrt_eight_nonneg`, `Dynamics.bzbShortL2_sqrt_eight_eq_bzbLongL2_iff`,
  `Dynamics.bzbLongL2_sqrt_eight_bzbCriticalL1`, `Dynamics.bzbShortL2_sqrt_eight_bzbCriticalL1`,
  `Dynamics.exists_bzbOffset_eq_one_of_sqrt_eight_lt`,
  `Dynamics.bzbLongL2_ne_zero_of_bzbOffset_eq_one`,
  `Dynamics.bzbShortL2_ne_zero_of_bzbOffset_eq_one`,
  `Dynamics.bzbDiscriminant_bzbCriticalL1_neg_of_sqrt_eight_lt`.

## Source correspondence

Anchored to `flyby_distance_pursuit.tex` (`arXiv:2606.13012v1`):

- `\label{sec:OptimalControls}`, `\label{eq:optimal_controls3}`:
  `Dynamics.atan2Real`, `Dynamics.abs_atan2Real_le_iff_of_pos_cos`,
  `Dynamics.lt_atan2Real_iff_of_mem_Ioo`, `Dynamics.atan2Real_lt_neg_iff_of_mem_Ioo`.
- `\label{sec:TypeCSolutions}`, `\label{sec:AppendixBZB}`:
  `Dynamics.bzbFirstTurnEnd`, `Dynamics.bzbSecondTurnStart`, `Dynamics.bzbPivot`.
- `\label{eq:L2qe}`, `\label{eq:zerodet}`:
  `Dynamics.bzbOffset`, `Dynamics.bzbDiscriminant`, `Dynamics.bzbMidpoint`,
  `Dynamics.bzbLongL2`, `Dynamics.bzbShortL2`, `Dynamics.bzbMaxL1`,
  `Dynamics.exists_bzbPivot_norm_sq_eq_one_iff`, `Dynamics.bzbPivot_norm_sq_eq_one_iff`,
  `Dynamics.bzbOffset_eq_neg_one_iff_mem_Ico`.
- `\label{eq:criticalL_1}`:
  `Dynamics.bzbCriticalFunc`, `Dynamics.bzbCriticalL1`, `Dynamics.bzbLeftCoincidenceL1`,
  `Dynamics.bzbRightCoincidenceL1`, `Dynamics.sqrt_eight_le_bzbCriticalFunc`,
  `Dynamics.bzbDiscriminant_pos_of_lt_sqrt_eight`,
  `Dynamics.bzbShortL2_sqrt_eight_eq_bzbLongL2_iff`,
  `Dynamics.exists_bzbOffset_eq_one_of_sqrt_eight_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_13012.Dynamics

noncomputable section

/-! ### Private planar norm and half-angle helpers -/

private theorem euclidean_fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem complex_mk_ne_zero {x y : ℝ} (h : y ≠ 0 ∨ x ≠ 0) : (⟨x, y⟩ : ℂ) ≠ 0 := by
  intro hz
  rw [Complex.ext_iff] at hz
  rcases h with hy | hx
  · exact hy hz.2
  · exact hx hz.1

private theorem complex_mk_norm (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  simpa using Complex.norm_eq_sqrt_sq_add_sq ⟨x, y⟩

private theorem sin_two_mul_arctan (t : ℝ) :
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc
    2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
        = 2 * t / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
    _ = 2 * t / (1 + t ^ 2) := by rw [Real.mul_self_sqrt hpos.le]

private theorem cos_two_mul_arctan (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan, div_pow, div_pow,
    Real.sq_sqrt hpos.le]
  ring

private theorem two_mul_arctan_mem_Ioc (t : ℝ) :
    2 * Real.arctan t ∈ Set.Ioc (-Real.pi) Real.pi := by
  refine ⟨?_, ?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan t]
  · linarith [Real.arctan_lt_pi_div_two t]

private theorem two_mul_arctan_half_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    2 * Real.arctan (Real.tan (θ / 2)) = θ := by
  rw [Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])]
  ring

/-! ### Two-argument arctangent `atan2Real` -/

/-- Real two-argument arctangent returning the principal argument in `(-π, π]` of `(x, y)`, i.e.,
`Complex.arg ⟨x, y⟩`. -/
def atan2Real (y x : ℝ) : ℝ :=
  Complex.arg (⟨x, y⟩ : ℂ)

/-- Definitional unfolding of `atan2Real` in terms of `Complex.arg`. -/
theorem atan2Real_def (y x : ℝ) : atan2Real y x = Complex.arg (⟨x, y⟩ : ℂ) := rfl

@[simp, grind =]
theorem atan2Real_zero_zero : atan2Real 0 0 = 0 := by
  change Complex.arg 0 = 0
  exact Complex.arg_zero

/-- The principal value `atan2Real y x` lies in `(-π, π]` for all `y, x : ℝ`. -/
theorem atan2Real_mem_Ioc (y x : ℝ) : atan2Real y x ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc ⟨x, y⟩

/-- Strict lower bound `-π < atan2Real y x`. -/
theorem neg_pi_lt_atan2Real (y x : ℝ) : -Real.pi < atan2Real y x :=
  (atan2Real_mem_Ioc y x).1

/-- Upper bound `atan2Real y x ≤ π`. -/
theorem atan2Real_le_pi (y x : ℝ) : atan2Real y x ≤ Real.pi :=
  (atan2Real_mem_Ioc y x).2

/-- Absolute bound `|atan2Real y x| ≤ π`. -/
theorem abs_atan2Real_le_pi (y x : ℝ) : |atan2Real y x| ≤ Real.pi :=
  Complex.abs_arg_le_pi ⟨x, y⟩

@[simp, grind =]
theorem atan2Real_nonneg_iff (y x : ℝ) : 0 ≤ atan2Real y x ↔ 0 ≤ y :=
  Complex.arg_nonneg_iff

@[simp, grind =]
theorem atan2Real_neg_iff (y x : ℝ) : atan2Real y x < 0 ↔ y < 0 :=
  Complex.arg_neg_iff

/-- Positive homogeneous scaling invariance of `atan2Real`. -/
theorem atan2Real_mul_of_pos {c : ℝ} (hc : 0 < c) (y x : ℝ) :
    atan2Real (c * y) (c * x) = atan2Real y x := by
  have hmul : (⟨c * x, c * y⟩ : ℂ) = (c : ℂ) * ⟨x, y⟩ := by
    apply Complex.ext <;> simp
  rw [atan2Real_def, atan2Real_def, hmul, Complex.arg_real_mul _ hc]

/-- Cosine of `atan2Real y x` for any nonzero planar vector `(x, y)`. -/
theorem cos_atan2Real {y x : ℝ} (h : y ≠ 0 ∨ x ≠ 0) :
    Real.cos (atan2Real y x) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [atan2Real_def, Complex.cos_arg (complex_mk_ne_zero h), complex_mk_norm]

/-- Sine of `atan2Real y x` for any nonzero planar vector `(x, y)`. -/
theorem sin_atan2Real {y x : ℝ} (h : y ≠ 0 ∨ x ≠ 0) :
    Real.sin (atan2Real y x) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
  have hnorm : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := by
    rw [← complex_mk_norm]
    exact norm_ne_zero_iff.mpr (complex_mk_ne_zero h)
  rw [eq_div_iff hnorm, mul_comm]
  simpa [atan2Real_def, complex_mk_norm] using Complex.norm_mul_sin_arg ⟨x, y⟩

@[simp, grind =]
theorem norm_mul_sin_atan2Real (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (atan2Real y x) = y := by
  simpa [atan2Real_def, complex_mk_norm] using Complex.norm_mul_sin_arg ⟨x, y⟩

@[simp, grind =]
theorem norm_mul_cos_atan2Real (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (atan2Real y x) = x := by
  simpa [atan2Real_def, complex_mk_norm] using Complex.norm_mul_cos_arg ⟨x, y⟩

@[simp, grind =]
theorem tan_atan2Real (y x : ℝ) : Real.tan (atan2Real y x) = y / x :=
  Complex.tan_arg ⟨x, y⟩

/-- Along the nonnegative `x`-axis, `atan2Real 0 x = 0`. -/
theorem atan2Real_zero_left_of_nonneg {x : ℝ} (hx : 0 ≤ x) : atan2Real 0 x = 0 :=
  Complex.arg_eq_zero_iff.mpr ⟨hx, rfl⟩

/-- Along the positive `x`-axis, `atan2Real 0 x = 0`. -/
theorem atan2Real_zero_left_of_pos {x : ℝ} (hx : 0 < x) : atan2Real 0 x = 0 :=
  atan2Real_zero_left_of_nonneg hx.le

/-- Along the negative `x`-axis, `atan2Real 0 x = π`. -/
theorem atan2Real_zero_left_of_neg {x : ℝ} (hx : x < 0) : atan2Real 0 x = Real.pi :=
  Complex.arg_eq_pi_iff.mpr ⟨hx, rfl⟩

/-- Whenever `0 < y`, `atan2Real y x` lies strictly in the upper half-plane interval `(0, π)`. -/
theorem atan2Real_mem_Ioo_zero_pi_of_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    atan2Real y x ∈ Set.Ioo 0 Real.pi := by
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ atan2Real y x := (atan2Real_nonneg_iff y x).mpr hy.le
    have hne : atan2Real y x ≠ 0 := by
      rw [atan2Real_def, Ne, Complex.arg_eq_zero_iff]
      rintro ⟨-, h0⟩
      exact hy.ne' h0
    exact lt_of_le_of_ne hnonneg hne.symm
  · rw [atan2Real_def, Complex.arg_lt_pi_iff]
    exact Or.inr hy.ne'

/-- Whenever `y < 0`, `atan2Real y x` lies strictly in the lower half-plane interval `(-π, 0)`. -/
theorem atan2Real_mem_Ioo_neg_pi_zero_of_neg {y : ℝ} (hy : y < 0) (x : ℝ) :
    atan2Real y x ∈ Set.Ioo (-Real.pi) 0 :=
  ⟨neg_pi_lt_atan2Real y x, (atan2Real_neg_iff y x).mpr hy⟩

/-- Acute-sector characterization of `|atan2Real y x| ≤ θ` for nonzero `(x, y)` and
`θ ∈ (0, π / 2)`. -/
theorem abs_atan2Real_le_iff_of_pos_cos {y x θ : ℝ} (h : y ≠ 0 ∨ x ≠ 0)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    |atan2Real y x| ≤ θ ↔ 0 < x ∧ |y| ≤ x * Real.tan θ := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := complex_mk_ne_zero h
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hnegθ_mem : -θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
  constructor
  · intro habs
    have hlt : |Complex.arg (⟨x, y⟩ : ℂ)| < Real.pi / 2 := lt_of_le_of_lt habs hθ.2
    have hx : 0 < x := by
      rcases Complex.abs_arg_lt_pi_div_two_iff.mp hlt with hx | h0
      · exact hx
      · exact absurd h0 hz
    refine ⟨hx, ?_⟩
    have hφ_mem : atan2Real y x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp hlt
    rw [abs_le] at habs
    have htan_lo : -Real.tan θ ≤ y / x := by
      calc
        -Real.tan θ = Real.tan (-θ) := (Real.tan_neg θ).symm
        _ ≤ Real.tan (atan2Real y x) :=
          Real.strictMonoOn_tan.monotoneOn hnegθ_mem hφ_mem habs.1
        _ = y / x := tan_atan2Real y x
    have htan_hi : y / x ≤ Real.tan θ := by
      calc
        y / x = Real.tan (atan2Real y x) := (tan_atan2Real y x).symm
        _ ≤ Real.tan θ := Real.strictMonoOn_tan.monotoneOn hφ_mem hθ_mem habs.2
    have habs_div : |y| / x ≤ Real.tan θ := by
      rw [← abs_of_pos hx, ← abs_div]
      exact abs_le.mpr ⟨htan_lo, htan_hi⟩
    rwa [div_le_iff₀ hx, mul_comm] at habs_div
  · rintro ⟨hx, hy_le⟩
    have hlt : |atan2Real y x| < Real.pi / 2 := by
      rw [atan2Real_def, Complex.abs_arg_lt_pi_div_two_iff]
      exact Or.inl hx
    have hφ_mem : atan2Real y x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp hlt
    have habs_tan : |Real.tan (atan2Real y x)| ≤ Real.tan θ := by
      rw [tan_atan2Real, abs_div, abs_of_pos hx, div_le_iff₀ hx, mul_comm]
      exact hy_le
    rw [abs_le] at habs_tan ⊢
    refine ⟨?_, ?_⟩
    · by_contra! hlt_neg
      have := Real.strictMonoOn_tan hφ_mem hnegθ_mem hlt_neg
      rw [Real.tan_neg] at this
      linarith [habs_tan.1]
    · by_contra! hgt_pos
      have := Real.strictMonoOn_tan hθ_mem hφ_mem hgt_pos
      linarith [habs_tan.2]

/-- Characterization of `θ < atan2Real y x` for `θ ∈ (0, π / 2)`. -/
theorem lt_atan2Real_iff_of_mem_Ioo {y x θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    θ < atan2Real y x ↔ 0 ≤ y ∧ x * Real.tan θ < y := by
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  constructor
  · intro hlt
    have hpos : 0 < atan2Real y x := lt_trans hθ.1 hlt
    have hy_nonneg : 0 ≤ y := (atan2Real_nonneg_iff y x).mp hpos.le
    refine ⟨hy_nonneg, ?_⟩
    rcases le_or_gt x 0 with hx | hx
    · rcases eq_or_lt_of_le hy_nonneg with rfl | hy_pos
      · rcases eq_or_lt_of_le hx with rfl | hx_neg
        · simp at hpos
        · exact mul_neg_of_neg_of_pos hx_neg htan_pos
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hx htan_pos.le) hy_pos
    · have hφ_lt : |atan2Real y x| < Real.pi / 2 := by
        rw [atan2Real_def, Complex.abs_arg_lt_pi_div_two_iff]
        exact Or.inl hx
      have htan_lt := Real.strictMonoOn_tan hθ_mem (abs_lt.mp hφ_lt) hlt
      rw [tan_atan2Real, lt_div_iff₀ hx, mul_comm] at htan_lt
      exact htan_lt
  · rintro ⟨hy_nonneg, hxy⟩
    rcases eq_or_lt_of_le hy_nonneg with rfl | hy_pos
    · have hx_neg : x < 0 := by
        by_contra! hx_nonneg
        linarith [mul_nonneg hx_nonneg htan_pos.le]
      rw [atan2Real_zero_left_of_neg hx_neg]
      linarith [hθ.1, hθ.2]
    · rcases le_or_gt x 0 with hx | hx
      · have hge : Real.pi / 2 ≤ atan2Real y x := by
          by_contra! hlt_half
          rw [atan2Real_def, Complex.arg_lt_pi_div_two_iff] at hlt_half
          rcases hlt_half with hx_pos | hy_neg | hz0
          · linarith
          · linarith
          · rw [Complex.ext_iff] at hz0
            exact hy_pos.ne' hz0.2
        exact lt_of_lt_of_le hθ.2 hge
      · have hφ_lt : |atan2Real y x| < Real.pi / 2 := by
          rw [atan2Real_def, Complex.abs_arg_lt_pi_div_two_iff]
          exact Or.inl hx
        by_contra! hle
        have htan_le := Real.strictMonoOn_tan.monotoneOn (abs_lt.mp hφ_lt) hθ_mem hle
        rw [tan_atan2Real, div_le_iff₀ hx, mul_comm] at htan_le
        linarith

/-- Characterization of `atan2Real y x < -θ` for `θ ∈ (0, π / 2)`. -/
theorem atan2Real_lt_neg_iff_of_mem_Ioo {y x θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    atan2Real y x < -θ ↔ y < 0 ∧ y < -(x * Real.tan θ) := by
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hnegθ_mem : -θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
  constructor
  · intro hlt
    have hneg : atan2Real y x < 0 := lt_trans hlt (neg_lt_zero.mpr hθ.1)
    have hy_neg : y < 0 := (atan2Real_neg_iff y x).mp hneg
    refine ⟨hy_neg, ?_⟩
    rcases le_or_gt x 0 with hx | hx
    · have hnonneg : 0 ≤ -(x * Real.tan θ) :=
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hx htan_pos.le)
      exact lt_of_lt_of_le hy_neg hnonneg
    · have hφ_lt : |atan2Real y x| < Real.pi / 2 := by
        rw [atan2Real_def, Complex.abs_arg_lt_pi_div_two_iff]
        exact Or.inl hx
      have htan_lt := Real.strictMonoOn_tan (abs_lt.mp hφ_lt) hnegθ_mem hlt
      rw [tan_atan2Real, Real.tan_neg, div_lt_iff₀ hx] at htan_lt
      linarith
  · rintro ⟨hy_neg, hxy⟩
    rcases le_or_gt x 0 with hx | hx
    · have hle : atan2Real y x ≤ -(Real.pi / 2) := by
        by_contra! hgt_half
        rw [atan2Real_def, Complex.neg_pi_div_two_lt_arg_iff] at hgt_half
        rcases hgt_half with hx_pos | hy_nonneg
        · linarith
        · linarith
      linarith [hθ.1, hθ.2]
    · have hφ_lt : |atan2Real y x| < Real.pi / 2 := by
        rw [atan2Real_def, Complex.abs_arg_lt_pi_div_two_iff]
        exact Or.inl hx
      by_contra! hge
      have htan_le := Real.strictMonoOn_tan.monotoneOn hnegθ_mem (abs_lt.mp hφ_lt) hge
      rw [tan_atan2Real, Real.tan_neg, le_div_iff₀ hx] at htan_le
      linarith

/-! ### BZB waypoints and pivot point -/

/-- Position `r₁ = (L - sin L₁, 1 - cos L₁)` of the Attacker at the end of its initial maximal
right turn of arc-length `L₁` starting from `(L, 0)` with heading `(-1, 0)`. -/
def bzbFirstTurnEnd (L L₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![L - Real.sin L₁, 1 - Real.cos L₁]

/-- Definitional unfolding of `bzbFirstTurnEnd`. -/
theorem bzbFirstTurnEnd_def (L L₁ : ℝ) :
    bzbFirstTurnEnd L L₁ = WithLp.toLp 2 ![L - Real.sin L₁, 1 - Real.cos L₁] := rfl

@[simp, grind =]
theorem bzbFirstTurnEnd_ofLp_zero (L L₁ : ℝ) :
    (bzbFirstTurnEnd L L₁).ofLp 0 = L - Real.sin L₁ := rfl

@[simp, grind =]
theorem bzbFirstTurnEnd_ofLp_one (L L₁ : ℝ) :
    (bzbFirstTurnEnd L L₁).ofLp 1 = 1 - Real.cos L₁ := rfl

@[simp, grind =]
theorem bzbFirstTurnEnd_zero_right (L : ℝ) :
    bzbFirstTurnEnd L 0 = WithLp.toLp 2 ![L, 0] := by
  ext i
  fin_cases i <;> simp

/-- Position `r₂ = r₁ - L₂ • (cos L₁, -sin L₁)` of the Attacker at the beginning of its final
maximal left turn after flying straight for distance `L₂`. -/
def bzbSecondTurnStart (L L₁ L₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  bzbFirstTurnEnd L L₁ - L₂ • WithLp.toLp 2 ![Real.cos L₁, -Real.sin L₁]

/-- Definitional unfolding of `bzbSecondTurnStart`. -/
theorem bzbSecondTurnStart_def (L L₁ L₂ : ℝ) :
    bzbSecondTurnStart L L₁ L₂ =
      bzbFirstTurnEnd L L₁ - L₂ • WithLp.toLp 2 ![Real.cos L₁, -Real.sin L₁] := rfl

@[simp, grind =]
theorem bzbSecondTurnStart_ofLp_zero (L L₁ L₂ : ℝ) :
    (bzbSecondTurnStart L L₁ L₂).ofLp 0 = L - Real.sin L₁ - L₂ * Real.cos L₁ := by
  simp [bzbSecondTurnStart]

@[simp, grind =]
theorem bzbSecondTurnStart_ofLp_one (L L₁ L₂ : ℝ) :
    (bzbSecondTurnStart L L₁ L₂).ofLp 1 = 1 - Real.cos L₁ + L₂ * Real.sin L₁ := by
  simp [bzbSecondTurnStart]

@[simp, grind =]
theorem bzbSecondTurnStart_zero (L L₁ : ℝ) :
    bzbSecondTurnStart L L₁ 0 = bzbFirstTurnEnd L L₁ := by
  simp [bzbSecondTurnStart]

/-- Euclidean distance between `bzbFirstTurnEnd` and `bzbSecondTurnStart` equals `|L₂|`. -/
@[simp, grind =]
theorem norm_bzbFirstTurnEnd_sub_bzbSecondTurnStart (L L₁ L₂ : ℝ) :
    ‖bzbFirstTurnEnd L L₁ - bzbSecondTurnStart L L₁ L₂‖ = |L₂| := by
  have hsq : ‖bzbFirstTurnEnd L L₁ - bzbSecondTurnStart L L₁ L₂‖ ^ 2 = L₂ ^ 2 := by
    rw [euclidean_fin2_norm_sq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, bzbFirstTurnEnd_ofLp_zero,
      bzbSecondTurnStart_ofLp_zero, bzbFirstTurnEnd_ofLp_one, bzbSecondTurnStart_ofLp_one]
    linear_combination L₂ ^ 2 * Real.sin_sq_add_cos_sq L₁
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- Pivot center `p = r₂ - (sin L₁, cos L₁)` around which the Attacker executes its final
unit-radius left turn toward the Target at `0`. -/
def bzbPivot (L L₁ L₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  bzbSecondTurnStart L L₁ L₂ - WithLp.toLp 2 ![Real.sin L₁, Real.cos L₁]

/-- Definitional unfolding of `bzbPivot`. -/
theorem bzbPivot_def (L L₁ L₂ : ℝ) :
    bzbPivot L L₁ L₂ = bzbSecondTurnStart L L₁ L₂ - WithLp.toLp 2 ![Real.sin L₁, Real.cos L₁] :=
  rfl

@[simp, grind =]
theorem bzbPivot_ofLp_zero (L L₁ L₂ : ℝ) :
    (bzbPivot L L₁ L₂).ofLp 0 = L - 2 * Real.sin L₁ - L₂ * Real.cos L₁ := by
  simp only [bzbPivot, WithLp.ofLp_sub, Pi.sub_apply, bzbSecondTurnStart_ofLp_zero,
    Matrix.cons_val_zero]
  ring

@[simp, grind =]
theorem bzbPivot_ofLp_one (L L₁ L₂ : ℝ) :
    (bzbPivot L L₁ L₂).ofLp 1 = 1 - 2 * Real.cos L₁ + L₂ * Real.sin L₁ := by
  simp only [bzbPivot, WithLp.ofLp_sub, Pi.sub_apply, bzbSecondTurnStart_ofLp_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The final left turn around `bzbPivot` begins at `bzbSecondTurnStart` with unit turn radius. -/
@[simp, grind =]
theorem norm_bzbSecondTurnStart_sub_bzbPivot (L L₁ L₂ : ℝ) :
    ‖bzbSecondTurnStart L L₁ L₂ - bzbPivot L L₁ L₂‖ = 1 := by
  have hsq : ‖bzbSecondTurnStart L L₁ L₂ - bzbPivot L L₁ L₂‖ ^ 2 = 1 := by
    rw [euclidean_fin2_norm_sq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, bzbSecondTurnStart_ofLp_zero, bzbPivot_ofLp_zero,
      bzbSecondTurnStart_ofLp_one, bzbPivot_ofLp_one]
    linear_combination Real.sin_sq_add_cos_sq L₁
  nlinarith [norm_nonneg (bzbSecondTurnStart L L₁ L₂ - bzbPivot L L₁ L₂)]

/-- The Target `0` lies on the unit turn circle around `bzbPivot` passing through
`bzbSecondTurnStart` if and only if `‖bzbPivot L L₁ L₂‖ ^ 2 = 1`. -/
theorem dist_zero_bzbPivot_eq_dist_bzbSecondTurnStart_iff (L L₁ L₂ : ℝ) :
    dist (0 : EuclideanSpace ℝ (Fin 2)) (bzbPivot L L₁ L₂) =
        dist (bzbSecondTurnStart L L₁ L₂) (bzbPivot L L₁ L₂) ↔
      ‖bzbPivot L L₁ L₂‖ ^ 2 = 1 := by
  rw [dist_zero_left, dist_eq_norm, norm_bzbSecondTurnStart_sub_bzbPivot]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg (bzbPivot L L₁ L₂)]

/-! ### Quadratic equation for `L₂` and short/long BZB branches -/

/-- Transverse geometric offset `L sin L₁ + cos L₁ - 2` controlling the discriminant of the BZB
target-intercept quadratic equation. -/
def bzbOffset (L L₁ : ℝ) : ℝ :=
  L * Real.sin L₁ + Real.cos L₁ - 2

/-- Definitional unfolding of `bzbOffset`. -/
theorem bzbOffset_def (L L₁ : ℝ) :
    bzbOffset L L₁ = L * Real.sin L₁ + Real.cos L₁ - 2 := rfl

/-- Reduced discriminant `1 - (bzbOffset L L₁) ^ 2` of the BZB target-intercept quadratic
in `L₂`. -/
def bzbDiscriminant (L L₁ : ℝ) : ℝ :=
  1 - bzbOffset L L₁ ^ 2

/-- Definitional unfolding of `bzbDiscriminant`. -/
theorem bzbDiscriminant_def (L L₁ : ℝ) :
    bzbDiscriminant L L₁ = 1 - bzbOffset L L₁ ^ 2 := rfl

/-- Midpoint `L cos L₁ - sin L₁` between the short and long BZB straight-segment lengths. -/
def bzbMidpoint (L L₁ : ℝ) : ℝ :=
  L * Real.cos L₁ - Real.sin L₁

/-- Definitional unfolding of `bzbMidpoint`. -/
theorem bzbMidpoint_def (L L₁ : ℝ) :
    bzbMidpoint L L₁ = L * Real.cos L₁ - Real.sin L₁ := rfl

/-- Long BZB straight-segment branch `L₂^(l) = bzbMidpoint L L₁ + √(bzbDiscriminant L L₁)`. -/
def bzbLongL2 (L L₁ : ℝ) : ℝ :=
  bzbMidpoint L L₁ + Real.sqrt (bzbDiscriminant L L₁)

/-- Definitional unfolding of `bzbLongL2`. -/
theorem bzbLongL2_def (L L₁ : ℝ) :
    bzbLongL2 L L₁ = bzbMidpoint L L₁ + Real.sqrt (bzbDiscriminant L L₁) := rfl

/-- Short BZB straight-segment branch `L₂^(s) = bzbMidpoint L L₁ - √(bzbDiscriminant L L₁)`. -/
def bzbShortL2 (L L₁ : ℝ) : ℝ :=
  bzbMidpoint L L₁ - Real.sqrt (bzbDiscriminant L L₁)

/-- Definitional unfolding of `bzbShortL2`. -/
theorem bzbShortL2_def (L L₁ : ℝ) :
    bzbShortL2 L L₁ = bzbMidpoint L L₁ - Real.sqrt (bzbDiscriminant L L₁) := rfl

/-- Completed-square decomposition of `‖bzbPivot L L₁ L₂‖ ^ 2 - 1` as a quadratic in `L₂`. -/
theorem bzbPivot_norm_sq_sub_one (L L₁ L₂ : ℝ) :
    ‖bzbPivot L L₁ L₂‖ ^ 2 - 1 = (L₂ - bzbMidpoint L L₁) ^ 2 - bzbDiscriminant L L₁ := by
  rw [euclidean_fin2_norm_sq, bzbPivot_ofLp_zero, bzbPivot_ofLp_one, bzbMidpoint_def,
    bzbDiscriminant_def, bzbOffset_def]
  linear_combination (L₂ ^ 2 - L ^ 2 + 3) * Real.sin_sq_add_cos_sq L₁

/-- Nonnegativity of `bzbDiscriminant` is equivalent to `|bzbOffset L L₁| ≤ 1`. -/
theorem bzbDiscriminant_nonneg_iff (L L₁ : ℝ) :
    0 ≤ bzbDiscriminant L L₁ ↔ |bzbOffset L L₁| ≤ 1 := by
  rw [bzbDiscriminant_def, sub_nonneg, sq_le_one_iff_abs_le_one]

/-- Strict positivity of `bzbDiscriminant` is equivalent to `|bzbOffset L L₁| < 1`. -/
theorem bzbDiscriminant_pos_iff (L L₁ : ℝ) :
    0 < bzbDiscriminant L L₁ ↔ |bzbOffset L L₁| < 1 := by
  rw [bzbDiscriminant_def, sub_pos, sq_lt_one_iff_abs_lt_one]

/-- A real straight-segment parameter `L₂` satisfies `‖bzbPivot L L₁ L₂‖ ^ 2 = 1` if and only if
`0 ≤ bzbDiscriminant L L₁`. -/
theorem exists_bzbPivot_norm_sq_eq_one_iff (L L₁ : ℝ) :
    (∃ L₂ : ℝ, ‖bzbPivot L L₁ L₂‖ ^ 2 = 1) ↔ 0 ≤ bzbDiscriminant L L₁ := by
  constructor
  · rintro ⟨L₂, h⟩
    have hsub := bzbPivot_norm_sq_sub_one L L₁ L₂
    rw [h, sub_self] at hsub
    nlinarith [sq_nonneg (L₂ - bzbMidpoint L L₁)]
  · intro hΔ
    refine ⟨bzbLongL2 L L₁, ?_⟩
    have hsub := bzbPivot_norm_sq_sub_one L L₁ (bzbLongL2 L L₁)
    have hdiff : bzbLongL2 L L₁ - bzbMidpoint L L₁ = Real.sqrt (bzbDiscriminant L L₁) := by
      rw [bzbLongL2_def, add_sub_cancel_left]
    rw [hdiff, Real.sq_sqrt hΔ, sub_self] at hsub
    linarith

/-- Whenever `0 ≤ bzbDiscriminant L L₁`, the quadratic target-intercept equation
`‖bzbPivot L L₁ L₂‖ ^ 2 = 1` holds if and only if `L₂` equals `bzbShortL2 L L₁` or
`bzbLongL2 L L₁`. -/
theorem bzbPivot_norm_sq_eq_one_iff {L L₁ L₂ : ℝ} (hΔ : 0 ≤ bzbDiscriminant L L₁) :
    ‖bzbPivot L L₁ L₂‖ ^ 2 = 1 ↔ L₂ = bzbShortL2 L L₁ ∨ L₂ = bzbLongL2 L L₁ := by
  have hsub := bzbPivot_norm_sq_sub_one L L₁ L₂
  have hiff : ‖bzbPivot L L₁ L₂‖ ^ 2 = 1 ↔
      (L₂ - bzbMidpoint L L₁) ^ 2 = Real.sqrt (bzbDiscriminant L L₁) ^ 2 := by
    rw [Real.sq_sqrt hΔ]
    constructor <;> intro h <;> linarith
  rw [hiff, sq_eq_sq_iff_eq_or_eq_neg, bzbShortL2_def, bzbLongL2_def]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- Whenever `0 ≤ bzbDiscriminant L L₁`, `bzbLongL2 L L₁` solves `‖bzbPivot L L₁ L₂‖ ^ 2 = 1`. -/
theorem bzbPivot_norm_sq_bzbLongL2 {L L₁ : ℝ} (hΔ : 0 ≤ bzbDiscriminant L L₁) :
    ‖bzbPivot L L₁ (bzbLongL2 L L₁)‖ ^ 2 = 1 :=
  (bzbPivot_norm_sq_eq_one_iff hΔ).mpr (Or.inr rfl)

/-- Whenever `0 ≤ bzbDiscriminant L L₁`, `bzbShortL2 L L₁` solves `‖bzbPivot L L₁ L₂‖ ^ 2 = 1`. -/
theorem bzbPivot_norm_sq_bzbShortL2 {L L₁ : ℝ} (hΔ : 0 ≤ bzbDiscriminant L L₁) :
    ‖bzbPivot L L₁ (bzbShortL2 L L₁)‖ ^ 2 = 1 :=
  (bzbPivot_norm_sq_eq_one_iff hΔ).mpr (Or.inl rfl)

/-- The short BZB branch never exceeds the long BZB branch. -/
theorem bzbShortL2_le_bzbLongL2 (L L₁ : ℝ) : bzbShortL2 L L₁ ≤ bzbLongL2 L L₁ := by
  rw [bzbShortL2_def, bzbLongL2_def]
  linarith [Real.sqrt_nonneg (bzbDiscriminant L L₁)]

/-- Strict separation `bzbShortL2 L L₁ < bzbLongL2 L L₁` holds if and only if
`0 < bzbDiscriminant L L₁`. -/
theorem bzbShortL2_lt_bzbLongL2_iff (L L₁ : ℝ) :
    bzbShortL2 L L₁ < bzbLongL2 L L₁ ↔ 0 < bzbDiscriminant L L₁ := by
  rw [bzbShortL2_def, bzbLongL2_def]
  constructor
  · intro h
    have hsqrt : 0 < Real.sqrt (bzbDiscriminant L L₁) := by linarith
    exact Real.sqrt_pos.mp hsqrt
  · intro h
    have hsqrt : 0 < Real.sqrt (bzbDiscriminant L L₁) := Real.sqrt_pos.mpr h
    linarith

/-- The BZB discriminant vanishes if and only if `bzbOffset L L₁ = 1` or `bzbOffset L L₁ = -1`. -/
theorem bzbDiscriminant_eq_zero_iff (L L₁ : ℝ) :
    bzbDiscriminant L L₁ = 0 ↔ bzbOffset L L₁ = 1 ∨ bzbOffset L L₁ = -1 := by
  rw [bzbDiscriminant_def, sub_eq_zero, eq_comm, sq_eq_one_iff]

/-- Under `0 ≤ bzbDiscriminant L L₁`, the short and long BZB branches coincide if and only if
`bzbDiscriminant L L₁ = 0`. -/
theorem bzbShortL2_eq_bzbLongL2_iff {L L₁ : ℝ} (hΔ : 0 ≤ bzbDiscriminant L L₁) :
    bzbShortL2 L L₁ = bzbLongL2 L L₁ ↔ bzbDiscriminant L L₁ = 0 := by
  rw [bzbShortL2_def, bzbLongL2_def]
  have hiff : bzbMidpoint L L₁ - Real.sqrt (bzbDiscriminant L L₁) =
      bzbMidpoint L L₁ + Real.sqrt (bzbDiscriminant L L₁) ↔
      Real.sqrt (bzbDiscriminant L L₁) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff, Real.sqrt_eq_zero hΔ]

/-- Under `0 ≤ bzbDiscriminant L L₁`, the short and long BZB branches coincide if and only if
`bzbOffset L L₁ = 1` or `bzbOffset L L₁ = -1`. -/
theorem bzbShortL2_eq_bzbLongL2_iff_bzbOffset {L L₁ : ℝ} (hΔ : 0 ≤ bzbDiscriminant L L₁) :
    bzbShortL2 L L₁ = bzbLongL2 L L₁ ↔ bzbOffset L L₁ = 1 ∨ bzbOffset L L₁ = -1 :=
  (bzbShortL2_eq_bzbLongL2_iff hΔ).trans (bzbDiscriminant_eq_zero_iff L L₁)

/-! ### Boundary angles `0` and `bzbMaxL1 L = atan2Real (2 * L) (1 - L ^ 2)` -/

/-- Upper boundary turn angle `L_{1,max} = atan2Real (2 * L) (1 - L ^ 2)` of the real-discriminant
BZB interval. -/
def bzbMaxL1 (L : ℝ) : ℝ :=
  atan2Real (2 * L) (1 - L ^ 2)

/-- Definitional unfolding of `bzbMaxL1`. -/
theorem bzbMaxL1_def (L : ℝ) : bzbMaxL1 L = atan2Real (2 * L) (1 - L ^ 2) := rfl

/-- Exact half-angle representation `bzbMaxL1 L = 2 * Real.arctan L`. -/
theorem bzbMaxL1_eq_two_mul_arctan (L : ℝ) : bzbMaxL1 L = 2 * Real.arctan L := by
  have hpos : (0 : ℝ) < 1 + L ^ 2 := by positivity
  let θ : ℝ := 2 * Real.arctan L
  have hz : (⟨1 - L ^ 2, 2 * L⟩ : ℂ) =
      (1 + L ^ 2 : ℝ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [θ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
        cos_two_mul_arctan]
      exact (mul_div_cancel₀ _ hpos.ne').symm
    · simp only [θ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add,
        sin_two_mul_arctan]
      exact (mul_div_cancel₀ _ hpos.ne').symm
  rw [bzbMaxL1_def, atan2Real_def, hz]
  exact Complex.arg_mul_cos_add_sin_mul_I hpos (two_mul_arctan_mem_Ioc L)

/-- Strict monotonicity of `bzbMaxL1`. -/
theorem strictMono_bzbMaxL1 : StrictMono bzbMaxL1 := by
  intro x y hxy
  rw [bzbMaxL1_eq_two_mul_arctan, bzbMaxL1_eq_two_mul_arctan]
  linarith [Real.arctan_strictMono hxy]

/-- For every positive launch range `0 < L`, `bzbMaxL1 L` lies strictly in `(0, π)`. -/
theorem bzbMaxL1_mem_Ioo {L : ℝ} (hL : 0 < L) : bzbMaxL1 L ∈ Set.Ioo 0 Real.pi :=
  atan2Real_mem_Ioo_zero_pi_of_pos (by positivity) (1 - L ^ 2)

@[simp, grind =]
theorem sin_bzbMaxL1 (L : ℝ) : Real.sin (bzbMaxL1 L) = 2 * L / (1 + L ^ 2) := by
  rw [bzbMaxL1_eq_two_mul_arctan, sin_two_mul_arctan]

@[simp, grind =]
theorem cos_bzbMaxL1 (L : ℝ) : Real.cos (bzbMaxL1 L) = (1 - L ^ 2) / (1 + L ^ 2) := by
  rw [bzbMaxL1_eq_two_mul_arctan, cos_two_mul_arctan]

@[simp, grind =]
theorem bzbOffset_zero (L : ℝ) : bzbOffset L 0 = -1 := by
  simp [bzbOffset_def]
  norm_num

@[simp, grind =]
theorem bzbOffset_bzbMaxL1 (L : ℝ) : bzbOffset L (bzbMaxL1 L) = -1 := by
  have hpos : (0 : ℝ) < 1 + L ^ 2 := by positivity
  rw [bzbOffset_def, sin_bzbMaxL1, cos_bzbMaxL1]
  field_simp [hpos.ne']
  ring

@[simp, grind =]
theorem bzbDiscriminant_zero (L : ℝ) : bzbDiscriminant L 0 = 0 := by
  simp [bzbDiscriminant_def]

@[simp, grind =]
theorem bzbDiscriminant_bzbMaxL1 (L : ℝ) : bzbDiscriminant L (bzbMaxL1 L) = 0 := by
  simp [bzbDiscriminant_def]

@[simp, grind =]
theorem bzbMidpoint_zero (L : ℝ) : bzbMidpoint L 0 = L := by
  simp [bzbMidpoint_def]

@[simp, grind =]
theorem bzbLongL2_zero (L : ℝ) : bzbLongL2 L 0 = L := by
  simp [bzbLongL2_def]

@[simp, grind =]
theorem bzbShortL2_zero (L : ℝ) : bzbShortL2 L 0 = L := by
  simp [bzbShortL2_def]

@[simp, grind =]
theorem bzbMidpoint_bzbMaxL1 (L : ℝ) : bzbMidpoint L (bzbMaxL1 L) = -L := by
  have hpos : (0 : ℝ) < 1 + L ^ 2 := by positivity
  rw [bzbMidpoint_def, cos_bzbMaxL1, sin_bzbMaxL1]
  field_simp [hpos.ne']
  ring

@[simp, grind =]
theorem bzbLongL2_bzbMaxL1 (L : ℝ) : bzbLongL2 L (bzbMaxL1 L) = -L := by
  simp [bzbLongL2_def]

@[simp, grind =]
theorem bzbShortL2_bzbMaxL1 (L : ℝ) : bzbShortL2 L (bzbMaxL1 L) = -L := by
  simp [bzbShortL2_def]

/-- At `L₁ = bzbMaxL1 L` for `0 < L`, the long branch value `bzbLongL2 L (bzbMaxL1 L) = -L` is
strictly negative (non-physical reversed straight flight). -/
theorem bzbLongL2_bzbMaxL1_neg {L : ℝ} (hL : 0 < L) : bzbLongL2 L (bzbMaxL1 L) < 0 := by
  simp [hL]

/-- At `L₁ = bzbMaxL1 L` for `0 < L`, the short branch value `bzbShortL2 L (bzbMaxL1 L) = -L` is
strictly negative (non-physical reversed straight flight). -/
theorem bzbShortL2_bzbMaxL1_neg {L : ℝ} (hL : 0 < L) : bzbShortL2 L (bzbMaxL1 L) < 0 := by
  simp [hL]

private theorem bzbOffset_add_one_eq_half_angle (L L₁ : ℝ) :
    bzbOffset L L₁ + 1 =
      2 * Real.sin (L₁ / 2) * (L * Real.cos (L₁ / 2) - Real.sin (L₁ / 2)) := by
  have h2 : L₁ = 2 * (L₁ / 2) := by ring
  conv_lhs => rw [bzbOffset_def, h2, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination Real.sin_sq_add_cos_sq (L₁ / 2)

/-- Strict positivity of `bzbOffset L L₁ + 1` (i.e. `-1 < bzbOffset L L₁`) whenever
`L₁ ∈ (0, bzbMaxL1 L)`. -/
theorem bzbOffset_add_one_pos_of_mem_Ioo {L L₁ : ℝ} (hL₁ : L₁ ∈ Set.Ioo 0 (bzbMaxL1 L)) :
    0 < bzbOffset L L₁ + 1 := by
  have hmax : bzbMaxL1 L = 2 * Real.arctan L := bzbMaxL1_eq_two_mul_arctan L
  have hu_pos : 0 < L₁ / 2 := by linarith [hL₁.1]
  have hu_lt_atan : L₁ / 2 < Real.arctan L := by linarith [hL₁.2, hmax]
  have hu_lt_half : L₁ / 2 < Real.pi / 2 :=
    lt_trans hu_lt_atan (Real.arctan_lt_pi_div_two L)
  have hsin_pos : 0 < Real.sin (L₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (L₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt_half⟩
  have htan_lt : Real.tan (L₁ / 2) < L := by
    have hmem1 : L₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hu_lt_half⟩
    have hmem2 : Real.arctan L ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan L, Real.arctan_lt_pi_div_two L⟩
    simpa [Real.tan_arctan] using Real.strictMonoOn_tan hmem1 hmem2 hu_lt_atan
  rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos] at htan_lt
  rw [bzbOffset_add_one_eq_half_angle]
  exact mul_pos (by positivity) (sub_pos.mpr htan_lt)

/-- Strict negativity of `bzbOffset L L₁ + 1` (i.e. `bzbOffset L L₁ < -1`) for `0 < L` and
`L₁ ∈ (bzbMaxL1 L, 2 * π)`. -/
theorem bzbOffset_lt_neg_one_of_mem_Ioo {L L₁ : ℝ} (hL : 0 < L)
    (hL₁ : L₁ ∈ Set.Ioo (bzbMaxL1 L) (2 * Real.pi)) :
    bzbOffset L L₁ < -1 := by
  have hmax_pos : 0 < bzbMaxL1 L := (bzbMaxL1_mem_Ioo hL).1
  have hu_pos : 0 < L₁ / 2 := by linarith [hL₁.1, hmax_pos]
  have hu_lt_pi : L₁ / 2 < Real.pi := by linarith [hL₁.2]
  have hsin_pos : 0 < Real.sin (L₁ / 2) := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi
  have hfactor_neg : L * Real.cos (L₁ / 2) - Real.sin (L₁ / 2) < 0 := by
    rcases lt_or_ge (L₁ / 2) (Real.pi / 2) with hu_lt_half | hu_ge_half
    · have hcos_pos : 0 < Real.cos (L₁ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt_half⟩
      have hatan_lt : Real.arctan L < L₁ / 2 := by
        linarith [hL₁.1, bzbMaxL1_eq_two_mul_arctan L]
      have hmem1 : Real.arctan L ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨Real.neg_pi_div_two_lt_arctan L, Real.arctan_lt_pi_div_two L⟩
      have hmem2 : L₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], hu_lt_half⟩
      have htan_gt : L < Real.tan (L₁ / 2) := by
        simpa [Real.tan_arctan] using Real.strictMonoOn_tan hmem1 hmem2 hatan_lt
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan_gt
      linarith
    · have hcos_nonpos : Real.cos (L₁ / 2) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hu_ge_half (by linarith [Real.pi_pos])
      have hmul_nonpos : L * Real.cos (L₁ / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hL.le hcos_nonpos
      linarith
  have hprod_neg :
      2 * Real.sin (L₁ / 2) * (L * Real.cos (L₁ / 2) - Real.sin (L₁ / 2)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hfactor_neg
  linarith [bzbOffset_add_one_eq_half_angle L L₁]

/-- Outside `(0, bzbMaxL1 L)`, specifically for `L₁ ∈ (bzbMaxL1 L, 2 * π)` with `0 < L`, the BZB
discriminant is strictly negative so no real BZB straight segment reaches the Target. -/
theorem bzbDiscriminant_neg_of_mem_Ioo {L L₁ : ℝ} (hL : 0 < L)
    (hL₁ : L₁ ∈ Set.Ioo (bzbMaxL1 L) (2 * Real.pi)) :
    bzbDiscriminant L L₁ < 0 := by
  have hoff := bzbOffset_lt_neg_one_of_mem_Ioo hL hL₁
  rw [bzbDiscriminant_def]
  nlinarith

/-- On `[0, 2 * π)` for `0 < L`, `bzbOffset L L₁ = -1` holds if and only if `L₁ = 0` or
`L₁ = bzbMaxL1 L`. -/
theorem bzbOffset_eq_neg_one_iff_mem_Ico {L L₁ : ℝ} (hL : 0 < L)
    (hL₁ : L₁ ∈ Set.Ico 0 (2 * Real.pi)) :
    bzbOffset L L₁ = -1 ↔ L₁ = 0 ∨ L₁ = bzbMaxL1 L := by
  constructor
  · intro hoff
    rcases eq_or_lt_of_le hL₁.1 with rfl | hpos
    · exact Or.inl rfl
    · rcases lt_trichotomy L₁ (bzbMaxL1 L) with hlt | rfl | hgt
      · exfalso
        have := bzbOffset_add_one_pos_of_mem_Ioo ⟨hpos, hlt⟩
        linarith
      · exact Or.inr rfl
      · exfalso
        have := bzbOffset_lt_neg_one_of_mem_Ioo hL ⟨hgt, hL₁.2⟩
        linarith
  · rintro (rfl | rfl)
    · exact bzbOffset_zero L
    · exact bzbOffset_bzbMaxL1 L

/-- On `[0, π]` for `0 < L`, `bzbOffset L L₁ = -1` holds if and only if `L₁ = 0` or
`L₁ = bzbMaxL1 L`. -/
theorem bzbOffset_eq_neg_one_iff_mem_Icc {L L₁ : ℝ} (hL : 0 < L)
    (hL₁ : L₁ ∈ Set.Icc 0 Real.pi) :
    bzbOffset L L₁ = -1 ↔ L₁ = 0 ∨ L₁ = bzbMaxL1 L :=
  bzbOffset_eq_neg_one_iff_mem_Ico hL ⟨hL₁.1, by linarith [hL₁.2, Real.pi_pos]⟩

/-! ### Critical launch range `L = √8` and subcritical, critical, and supercritical regimes -/

/-- Critical upper-branch locus `(3 - cos L₁) / sin L₁` solving `bzbOffset L L₁ = 1` on `(0, π)`. -/
def bzbCriticalFunc (L₁ : ℝ) : ℝ :=
  (3 - Real.cos L₁) / Real.sin L₁

/-- Definitional unfolding of `bzbCriticalFunc`. -/
theorem bzbCriticalFunc_def (L₁ : ℝ) :
    bzbCriticalFunc L₁ = (3 - Real.cos L₁) / Real.sin L₁ := rfl

/-- Critical turn angle `arccos (1 / 3)` at which `bzbCriticalFunc` attains its unique minimum
`√8` on `(0, π)`. -/
def bzbCriticalL1 : ℝ :=
  Real.arccos (1 / 3)

/-- Definitional unfolding of `bzbCriticalL1`. -/
theorem bzbCriticalL1_def : bzbCriticalL1 = Real.arccos (1 / 3) := rfl

@[simp, grind =]
theorem cos_bzbCriticalL1 : Real.cos bzbCriticalL1 = 1 / 3 :=
  Real.cos_arccos (by norm_num) (by norm_num)

@[simp, grind =]
theorem sin_bzbCriticalL1 : Real.sin bzbCriticalL1 = Real.sqrt 8 / 3 := by
  rw [bzbCriticalL1_def, Real.sin_arccos]
  have h : (1 : ℝ) - (1 / 3) ^ 2 = 8 / 3 ^ 2 := by norm_num
  rw [h, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The critical turn angle `bzbCriticalL1` lies strictly in `(0, π / 2)`. -/
theorem bzbCriticalL1_mem_Ioo_pi_div_two : bzbCriticalL1 ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [bzbCriticalL1_def]
  exact ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi_div_two.mpr (by norm_num)⟩

/-- The critical turn angle `bzbCriticalL1` lies strictly in `(0, π)`. -/
theorem bzbCriticalL1_mem_Ioo_pi : bzbCriticalL1 ∈ Set.Ioo 0 Real.pi :=
  ⟨bzbCriticalL1_mem_Ioo_pi_div_two.1,
    by linarith [bzbCriticalL1_mem_Ioo_pi_div_two.2, Real.pi_pos]⟩

/-- Whenever `1 < L`, `bzbCriticalL1` lies strictly inside `(0, bzbMaxL1 L)`. -/
theorem bzbCriticalL1_mem_Ioo_bzbMaxL1 {L : ℝ} (hL : 1 < L) :
    bzbCriticalL1 ∈ Set.Ioo 0 (bzbMaxL1 L) := by
  refine ⟨bzbCriticalL1_mem_Ioo_pi_div_two.1, ?_⟩
  have hatan : Real.pi / 4 < Real.arctan L := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hL
  rw [bzbMaxL1_eq_two_mul_arctan]
  linarith [bzbCriticalL1_mem_Ioo_pi_div_two.2]

/-- At `L = √8`, `bzbCriticalL1` lies strictly inside `(0, bzbMaxL1 √8)`. -/
theorem bzbCriticalL1_mem_Ioo_bzbMaxL1_sqrt_eight :
    bzbCriticalL1 ∈ Set.Ioo 0 (bzbMaxL1 (Real.sqrt 8)) := by
  apply bzbCriticalL1_mem_Ioo_bzbMaxL1
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem bzbOffset_sub_one_eq_sin_mul {L L₁ : ℝ} (hsin : Real.sin L₁ ≠ 0) :
    bzbOffset L L₁ - 1 = Real.sin L₁ * (L - bzbCriticalFunc L₁) := by
  rw [bzbOffset_def, bzbCriticalFunc_def, mul_sub, mul_div_cancel₀ _ hsin]
  ring

/-- For `L₁ ∈ (0, π)`, `bzbOffset L L₁ = 1` holds if and only if `L = bzbCriticalFunc L₁`. -/
theorem bzbOffset_eq_one_iff_eq_bzbCriticalFunc {L L₁ : ℝ} (hL₁ : L₁ ∈ Set.Ioo 0 Real.pi) :
    bzbOffset L L₁ = 1 ↔ L = bzbCriticalFunc L₁ := by
  have hsin : 0 < Real.sin L₁ := Real.sin_pos_of_mem_Ioo hL₁
  rw [← sub_eq_zero, bzbOffset_sub_one_eq_sin_mul hsin.ne', mul_eq_zero,
    or_iff_right hsin.ne', sub_eq_zero]

/-- For `L₁ ∈ (0, π)`, `bzbOffset L L₁ < 1` holds if and only if `L < bzbCriticalFunc L₁`. -/
theorem bzbOffset_lt_one_iff_lt_bzbCriticalFunc {L L₁ : ℝ} (hL₁ : L₁ ∈ Set.Ioo 0 Real.pi) :
    bzbOffset L L₁ < 1 ↔ L < bzbCriticalFunc L₁ := by
  have hsin : 0 < Real.sin L₁ := Real.sin_pos_of_mem_Ioo hL₁
  rw [← sub_neg, bzbOffset_sub_one_eq_sin_mul hsin.ne', mul_neg_iff,
    or_iff_left (by rintro ⟨h1, _⟩; linarith), and_iff_right hsin, sub_neg]

/-- For `L₁ ∈ (0, π)`, `bzbOffset L L₁ ≤ 1` holds if and only if `L ≤ bzbCriticalFunc L₁`. -/
theorem bzbOffset_le_one_iff_le_bzbCriticalFunc {L L₁ : ℝ} (hL₁ : L₁ ∈ Set.Ioo 0 Real.pi) :
    bzbOffset L L₁ ≤ 1 ↔ L ≤ bzbCriticalFunc L₁ := by
  have hsin : 0 < Real.sin L₁ := Real.sin_pos_of_mem_Ioo hL₁
  rw [← sub_nonpos, bzbOffset_sub_one_eq_sin_mul hsin.ne',
    mul_nonpos_iff, or_iff_left (by rintro ⟨h1, _⟩; linarith), and_iff_right hsin.le, sub_nonpos]

@[simp, grind =]
theorem bzbCriticalFunc_bzbCriticalL1 : bzbCriticalFunc bzbCriticalL1 = Real.sqrt 8 := by
  have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 8 ≠ 0 := by positivity
  rw [bzbCriticalFunc_def, cos_bzbCriticalL1, sin_bzbCriticalL1]
  field_simp [hne]
  linarith

private theorem three_sub_cos_sq_sub_eight_sin_sq (L₁ : ℝ) :
    (3 - Real.cos L₁) ^ 2 - (Real.sqrt 8 * Real.sin L₁) ^ 2 = (3 * Real.cos L₁ - 1) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linear_combination -8 * Real.sin_sq_add_cos_sq L₁

/-- On `(0, π)`, `bzbCriticalFunc` is bounded below by `√8`. -/
theorem sqrt_eight_le_bzbCriticalFunc {L₁ : ℝ} (hL₁ : L₁ ∈ Set.Ioo 0 Real.pi) :
    Real.sqrt 8 ≤ bzbCriticalFunc L₁ := by
  have hsin : 0 < Real.sin L₁ := Real.sin_pos_of_mem_Ioo hL₁
  have hnum_nonneg : 0 ≤ 3 - Real.cos L₁ := by linarith [Real.cos_le_one L₁]
  have hprod_nonneg : 0 ≤ Real.sqrt 8 * Real.sin L₁ := by positivity
  have hsq_le : (Real.sqrt 8 * Real.sin L₁) ^ 2 ≤ (3 - Real.cos L₁) ^ 2 := by
    have hid := three_sub_cos_sq_sub_eight_sin_sq L₁
    nlinarith [sq_nonneg (3 * Real.cos L₁ - 1)]
  have hle : Real.sqrt 8 * Real.sin L₁ ≤ 3 - Real.cos L₁ :=
    (sq_le_sq₀ hprod_nonneg hnum_nonneg).mp hsq_le
  rwa [bzbCriticalFunc_def, le_div_iff₀ hsin]

/-- On `(0, π)`, `bzbCriticalFunc L₁ = √8` holds if and only if `L₁ = bzbCriticalL1`. -/
theorem bzbCriticalFunc_eq_sqrt_eight_iff {L₁ : ℝ} (hL₁ : L₁ ∈ Set.Ioo 0 Real.pi) :
    bzbCriticalFunc L₁ = Real.sqrt 8 ↔ L₁ = bzbCriticalL1 := by
  constructor
  · intro heq
    have hsin : 0 < Real.sin L₁ := Real.sin_pos_of_mem_Ioo hL₁
    rw [bzbCriticalFunc_def, div_eq_iff hsin.ne'] at heq
    have hsq : (3 * Real.cos L₁ - 1) ^ 2 = 0 := by
      have hid := three_sub_cos_sq_sub_eight_sin_sq L₁
      rw [heq, sub_self] at hid
      exact hid.symm
    have hcos : Real.cos L₁ = 1 / 3 := by nlinarith [sq_eq_zero_iff.mp hsq]
    rw [bzbCriticalL1_def, ← hcos, Real.arccos_cos hL₁.1.le hL₁.2.le]
  · rintro rfl
    exact bzbCriticalFunc_bzbCriticalL1

/-- Subcritical regime (`0 < L < √8`): for all `L₁ ∈ (0, bzbMaxL1 L)`, the BZB discriminant is
strictly positive. -/
theorem bzbDiscriminant_pos_of_lt_sqrt_eight {L L₁ : ℝ} (hL₀ : 0 < L) (hL : L < Real.sqrt 8)
    (hL₁ : L₁ ∈ Set.Ioo 0 (bzbMaxL1 L)) :
    0 < bzbDiscriminant L L₁ := by
  have hmax_lt_pi : bzbMaxL1 L < Real.pi := (bzbMaxL1_mem_Ioo hL₀).2
  have hL₁_pi : L₁ ∈ Set.Ioo 0 Real.pi := ⟨hL₁.1, lt_trans hL₁.2 hmax_lt_pi⟩
  have hoff_gt : -1 < bzbOffset L L₁ := by
    linarith [bzbOffset_add_one_pos_of_mem_Ioo hL₁]
  have hoff_lt : bzbOffset L L₁ < 1 :=
    (bzbOffset_lt_one_iff_lt_bzbCriticalFunc hL₁_pi).mpr
      (lt_of_lt_of_le hL (sqrt_eight_le_bzbCriticalFunc hL₁_pi))
  rw [bzbDiscriminant_pos_iff]
  exact abs_lt.mpr ⟨hoff_gt, hoff_lt⟩

/-- Subcritical regime (`0 < L < √8`): the short and long BZB branches are strictly separated
throughout `(0, bzbMaxL1 L)`. -/
theorem bzbShortL2_lt_bzbLongL2_of_lt_sqrt_eight {L L₁ : ℝ} (hL₀ : 0 < L) (hL : L < Real.sqrt 8)
    (hL₁ : L₁ ∈ Set.Ioo 0 (bzbMaxL1 L)) :
    bzbShortL2 L L₁ < bzbLongL2 L L₁ :=
  (bzbShortL2_lt_bzbLongL2_iff L L₁).mpr (bzbDiscriminant_pos_of_lt_sqrt_eight hL₀ hL hL₁)

/-- Critical regime (`L = √8`): for all `L₁ ∈ (0, bzbMaxL1 √8)`, the BZB discriminant is
nonnegative. -/
theorem bzbDiscriminant_sqrt_eight_nonneg {L₁ : ℝ}
    (hL₁ : L₁ ∈ Set.Ioo 0 (bzbMaxL1 (Real.sqrt 8))) :
    0 ≤ bzbDiscriminant (Real.sqrt 8) L₁ := by
  have h8 : (0 : ℝ) < Real.sqrt 8 := by positivity
  have hmax_lt_pi : bzbMaxL1 (Real.sqrt 8) < Real.pi := (bzbMaxL1_mem_Ioo h8).2
  have hL₁_pi : L₁ ∈ Set.Ioo 0 Real.pi := ⟨hL₁.1, lt_trans hL₁.2 hmax_lt_pi⟩
  have hoff_gt : -1 < bzbOffset (Real.sqrt 8) L₁ := by
    linarith [bzbOffset_add_one_pos_of_mem_Ioo hL₁]
  have hoff_le : bzbOffset (Real.sqrt 8) L₁ ≤ 1 :=
    (bzbOffset_le_one_iff_le_bzbCriticalFunc hL₁_pi).mpr (sqrt_eight_le_bzbCriticalFunc hL₁_pi)
  rw [bzbDiscriminant_nonneg_iff]
  exact abs_le.mpr ⟨hoff_gt.le, hoff_le⟩

/-- Critical regime (`L = √8`): on `(0, bzbMaxL1 √8)`, the short and long BZB branches coincide
if and only if `L₁ = bzbCriticalL1`. -/
theorem bzbShortL2_sqrt_eight_eq_bzbLongL2_iff {L₁ : ℝ}
    (hL₁ : L₁ ∈ Set.Ioo 0 (bzbMaxL1 (Real.sqrt 8))) :
    bzbShortL2 (Real.sqrt 8) L₁ = bzbLongL2 (Real.sqrt 8) L₁ ↔ L₁ = bzbCriticalL1 := by
  have h8 : (0 : ℝ) < Real.sqrt 8 := by positivity
  have hL₁_pi : L₁ ∈ Set.Ioo 0 Real.pi :=
    ⟨hL₁.1, lt_trans hL₁.2 (bzbMaxL1_mem_Ioo h8).2⟩
  have hΔ := bzbDiscriminant_sqrt_eight_nonneg hL₁
  have hoff_gt : -1 < bzbOffset (Real.sqrt 8) L₁ := by
    linarith [bzbOffset_add_one_pos_of_mem_Ioo hL₁]
  rw [bzbShortL2_eq_bzbLongL2_iff_bzbOffset hΔ,
    or_iff_left (by linarith : bzbOffset (Real.sqrt 8) L₁ ≠ -1),
    bzbOffset_eq_one_iff_eq_bzbCriticalFunc hL₁_pi, eq_comm,
    bzbCriticalFunc_eq_sqrt_eight_iff hL₁_pi]

@[simp, grind =]
theorem bzbOffset_sqrt_eight_bzbCriticalL1 : bzbOffset (Real.sqrt 8) bzbCriticalL1 = 1 := by
  rw [bzbOffset_def, sin_bzbCriticalL1, cos_bzbCriticalL1]
  have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  linarith

@[simp, grind =]
theorem bzbDiscriminant_sqrt_eight_bzbCriticalL1 :
    bzbDiscriminant (Real.sqrt 8) bzbCriticalL1 = 0 := by
  simp [bzbDiscriminant_def]

@[simp, grind =]
theorem bzbMidpoint_sqrt_eight_bzbCriticalL1 :
    bzbMidpoint (Real.sqrt 8) bzbCriticalL1 = 0 := by
  rw [bzbMidpoint_def, cos_bzbCriticalL1, sin_bzbCriticalL1]
  ring

/-- At the critical launch range `L = √8` and critical turn angle `bzbCriticalL1`, the long BZB
branch vanishes (`L₂^(l) = 0`). -/
@[simp, grind =]
theorem bzbLongL2_sqrt_eight_bzbCriticalL1 :
    bzbLongL2 (Real.sqrt 8) bzbCriticalL1 = 0 := by
  simp [bzbLongL2_def]

/-- At the critical launch range `L = √8` and critical turn angle `bzbCriticalL1`, the short BZB
branch vanishes (`L₂^(s) = 0`). -/
@[simp, grind =]
theorem bzbShortL2_sqrt_eight_bzbCriticalL1 :
    bzbShortL2 (Real.sqrt 8) bzbCriticalL1 = 0 := by
  simp [bzbShortL2_def]

/-- Smaller supercritical branch-coincidence turn angle
`2 * arctan ((L - √(L ^ 2 - 8)) / 4)` solving `bzbOffset L L₁ = 1` for `√8 ≤ L`. -/
def bzbLeftCoincidenceL1 (L : ℝ) : ℝ :=
  2 * Real.arctan ((L - Real.sqrt (L ^ 2 - 8)) / 4)

/-- Definitional unfolding of `bzbLeftCoincidenceL1`. -/
theorem bzbLeftCoincidenceL1_def (L : ℝ) :
    bzbLeftCoincidenceL1 L = 2 * Real.arctan ((L - Real.sqrt (L ^ 2 - 8)) / 4) := rfl

/-- Larger supercritical branch-coincidence turn angle
`2 * arctan ((L + √(L ^ 2 - 8)) / 4)` solving `bzbOffset L L₁ = 1` for `√8 ≤ L`. -/
def bzbRightCoincidenceL1 (L : ℝ) : ℝ :=
  2 * Real.arctan ((L + Real.sqrt (L ^ 2 - 8)) / 4)

/-- Definitional unfolding of `bzbRightCoincidenceL1`. -/
theorem bzbRightCoincidenceL1_def (L : ℝ) :
    bzbRightCoincidenceL1 L = 2 * Real.arctan ((L + Real.sqrt (L ^ 2 - 8)) / 4) := rfl

private theorem bzbOffset_two_mul_arctan_sub_one (L t : ℝ) :
    bzbOffset L (2 * Real.arctan t) - 1 = -2 * (2 * t ^ 2 - L * t + 1) / (1 + t ^ 2) := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [bzbOffset_def, sin_two_mul_arctan, cos_two_mul_arctan]
  field_simp [hpos.ne']
  ring

private theorem eight_lt_sq_of_sqrt_eight_lt {L : ℝ} (hL : Real.sqrt 8 < L) : 8 < L ^ 2 := by
  have h0 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hsq : Real.sqrt 8 ^ 2 < L ^ 2 := (sq_lt_sq₀ h0 (h0.trans hL.le)).mpr hL
  rwa [Real.sq_sqrt (by norm_num)] at hsq

private theorem bzbMidpoint_two_mul_arctan_of_quad {L t : ℝ} (hq : 2 * t ^ 2 - L * t + 1 = 0) :
    bzbMidpoint L (2 * Real.arctan t) = L - 4 * t := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [bzbMidpoint_def, cos_two_mul_arctan, sin_two_mul_arctan]
  have hdiv : L * ((1 - t ^ 2) / (1 + t ^ 2)) - 2 * t / (1 + t ^ 2) =
      (L * (1 - t ^ 2) - 2 * t) / (1 + t ^ 2) := by ring
  rw [hdiv, div_eq_iff hpos.ne']
  linear_combination 2 * t * hq

private theorem bzbCriticalL1_eq_two_mul_arctan :
    bzbCriticalL1 = 2 * Real.arctan (Real.sqrt 8 / 4) := by
  have hmem : 2 * Real.arctan (Real.sqrt 8 / 4) ∈ Set.Icc 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · have : 0 < Real.arctan (Real.sqrt 8 / 4) :=
        Real.arctan_pos.mpr (by positivity)
      linarith
    · linarith [Real.arctan_lt_pi_div_two (Real.sqrt 8 / 4)]
  have hcos : Real.cos (2 * Real.arctan (Real.sqrt 8 / 4)) = 1 / 3 := by
    rw [cos_two_mul_arctan]
    have hsq : (Real.sqrt 8 / 4) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    norm_num
  rw [bzbCriticalL1_def, ← hcos, Real.arccos_cos hmem.1 hmem.2]

/-- Supercritical regime (`√8 < L`): `bzbLeftCoincidenceL1 L` solves `bzbOffset L L₁ = 1`. -/
theorem bzbOffset_bzbLeftCoincidenceL1 {L : ℝ} (hL : Real.sqrt 8 < L) :
    bzbOffset L (bzbLeftCoincidenceL1 L) = 1 := by
  have hL2 : 8 < L ^ 2 := eight_lt_sq_of_sqrt_eight_lt hL
  set s := Real.sqrt (L ^ 2 - 8)
  have hs2 : s ^ 2 = L ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hq : 2 * ((L - s) / 4) ^ 2 - L * ((L - s) / 4) + 1 = 0 := by
    linear_combination (1 / 8) * hs2
  have hsub := bzbOffset_two_mul_arctan_sub_one L ((L - s) / 4)
  rw [← bzbLeftCoincidenceL1_def, hq, mul_zero, zero_div] at hsub
  linarith

/-- Supercritical regime (`√8 < L`): `bzbRightCoincidenceL1 L` solves `bzbOffset L L₁ = 1`. -/
theorem bzbOffset_bzbRightCoincidenceL1 {L : ℝ} (hL : Real.sqrt 8 < L) :
    bzbOffset L (bzbRightCoincidenceL1 L) = 1 := by
  have hL2 : 8 < L ^ 2 := eight_lt_sq_of_sqrt_eight_lt hL
  set s := Real.sqrt (L ^ 2 - 8)
  have hs2 : s ^ 2 = L ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hq : 2 * ((L + s) / 4) ^ 2 - L * ((L + s) / 4) + 1 = 0 := by
    linear_combination (1 / 8) * hs2
  have hsub := bzbOffset_two_mul_arctan_sub_one L ((L + s) / 4)
  rw [← bzbRightCoincidenceL1_def, hq, mul_zero, zero_div] at hsub
  linarith

/-- Supercritical regime (`√8 < L`): strict ordering
`0 < bzbLeftCoincidenceL1 L < bzbCriticalL1 < bzbRightCoincidenceL1 L < bzbMaxL1 L`. -/
theorem bzbLeftCoincidenceL1_lt_bzbCriticalL1_lt_bzbRightCoincidenceL1 {L : ℝ}
    (hL : Real.sqrt 8 < L) :
    0 < bzbLeftCoincidenceL1 L ∧
      bzbLeftCoincidenceL1 L < bzbCriticalL1 ∧
      bzbCriticalL1 < bzbRightCoincidenceL1 L ∧
      bzbRightCoincidenceL1 L < bzbMaxL1 L := by
  have h8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hL_pos : 0 < L := lt_trans h8_pos hL
  have hL2 : 8 < L ^ 2 := eight_lt_sq_of_sqrt_eight_lt hL
  set s := Real.sqrt (L ^ 2 - 8)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = L ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hs_lt_L : s < L := by
    have : s ^ 2 < L ^ 2 := by linarith
    exact (sq_lt_sq₀ hs_pos.le hL_pos.le).mp this
  have hta_pos : 0 < (L - s) / 4 := by linarith
  have hta_lt_tc : (L - s) / 4 < Real.sqrt 8 / 4 := by
    have hprod : L - Real.sqrt 8 < s := by
      have hdiff_pos : 0 < L - Real.sqrt 8 := sub_pos.mpr hL
      have hsq_lt : (L - Real.sqrt 8) ^ 2 < s ^ 2 := by
        have h8sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
        have hmul : 8 < L * Real.sqrt 8 := by
          calc
            (8 : ℝ) = Real.sqrt 8 * Real.sqrt 8 := (Real.mul_self_sqrt (by norm_num)).symm
            _ < L * Real.sqrt 8 := mul_lt_mul_of_pos_right hL h8_pos
        nlinarith
      exact (sq_lt_sq₀ hdiff_pos.le hs_pos.le).mp hsq_lt
    linarith
  have htc_lt_tb : Real.sqrt 8 / 4 < (L + s) / 4 := by linarith
  have htb_lt_L : (L + s) / 4 < L := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bzbLeftCoincidenceL1_def]
    linarith [Real.arctan_pos.mpr hta_pos]
  · rw [bzbLeftCoincidenceL1_def, bzbCriticalL1_eq_two_mul_arctan]
    linarith [Real.arctan_strictMono hta_lt_tc]
  · rw [bzbCriticalL1_eq_two_mul_arctan, bzbRightCoincidenceL1_def]
    linarith [Real.arctan_strictMono htc_lt_tb]
  · rw [bzbRightCoincidenceL1_def, bzbMaxL1_eq_two_mul_arctan]
    linarith [Real.arctan_strictMono htb_lt_L]

/-- Supercritical regime (`√8 < L`): at `bzbLeftCoincidenceL1 L`, both BZB branches equal
`+√(L ^ 2 - 8) > 0`. -/
theorem bzbBranches_bzbLeftCoincidenceL1 {L : ℝ} (hL : Real.sqrt 8 < L) :
    bzbLongL2 L (bzbLeftCoincidenceL1 L) = Real.sqrt (L ^ 2 - 8) ∧
      bzbShortL2 L (bzbLeftCoincidenceL1 L) = Real.sqrt (L ^ 2 - 8) ∧
      0 < Real.sqrt (L ^ 2 - 8) := by
  have hL2 : 8 < L ^ 2 := eight_lt_sq_of_sqrt_eight_lt hL
  set s := Real.sqrt (L ^ 2 - 8)
  have hs2 : s ^ 2 = L ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hq : 2 * ((L - s) / 4) ^ 2 - L * ((L - s) / 4) + 1 = 0 := by
    linear_combination (1 / 8) * hs2
  have hmid : bzbMidpoint L (bzbLeftCoincidenceL1 L) = s := by
    rw [bzbLeftCoincidenceL1_def, bzbMidpoint_two_mul_arctan_of_quad hq]
    ring
  have hΔ : bzbDiscriminant L (bzbLeftCoincidenceL1 L) = 0 := by
    rw [bzbDiscriminant_def, bzbOffset_bzbLeftCoincidenceL1 hL]
    norm_num
  refine ⟨?_, ?_, Real.sqrt_pos.mpr (by linarith)⟩
  · simp [bzbLongL2_def, hmid, hΔ]
  · simp [bzbShortL2_def, hmid, hΔ]

/-- Supercritical regime (`√8 < L`): at `bzbRightCoincidenceL1 L`, both BZB branches equal
`-√(L ^ 2 - 8) < 0`. -/
theorem bzbBranches_bzbRightCoincidenceL1 {L : ℝ} (hL : Real.sqrt 8 < L) :
    bzbLongL2 L (bzbRightCoincidenceL1 L) = -Real.sqrt (L ^ 2 - 8) ∧
      bzbShortL2 L (bzbRightCoincidenceL1 L) = -Real.sqrt (L ^ 2 - 8) ∧
      -Real.sqrt (L ^ 2 - 8) < 0 := by
  have hL2 : 8 < L ^ 2 := eight_lt_sq_of_sqrt_eight_lt hL
  set s := Real.sqrt (L ^ 2 - 8)
  have hs2 : s ^ 2 = L ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hq : 2 * ((L + s) / 4) ^ 2 - L * ((L + s) / 4) + 1 = 0 := by
    linear_combination (1 / 8) * hs2
  have hmid : bzbMidpoint L (bzbRightCoincidenceL1 L) = -s := by
    rw [bzbRightCoincidenceL1_def, bzbMidpoint_two_mul_arctan_of_quad hq]
    ring
  have hΔ : bzbDiscriminant L (bzbRightCoincidenceL1 L) = 0 := by
    rw [bzbDiscriminant_def, bzbOffset_bzbRightCoincidenceL1 hL]
    norm_num
  refine ⟨?_, ?_, neg_neg_of_pos (Real.sqrt_pos.mpr (by linarith))⟩
  · simp [bzbLongL2_def, hmid, hΔ]
  · simp [bzbShortL2_def, hmid, hΔ]

/-- Supercritical regime (`√8 < L`): at the critical angle `bzbCriticalL1`, the BZB discriminant
is strictly negative (creating a forbidden gap between the two branch-coincidence angles). -/
theorem bzbDiscriminant_bzbCriticalL1_neg_of_sqrt_eight_lt {L : ℝ} (hL : Real.sqrt 8 < L) :
    bzbDiscriminant L bzbCriticalL1 < 0 := by
  have hoff : 1 < bzbOffset L bzbCriticalL1 := by
    rw [bzbOffset_def, sin_bzbCriticalL1, cos_bzbCriticalL1]
    have h8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : 8 < L * Real.sqrt 8 := by
      calc
        (8 : ℝ) = Real.sqrt 8 * Real.sqrt 8 := (Real.mul_self_sqrt (by norm_num)).symm
        _ < L * Real.sqrt 8 := mul_lt_mul_of_pos_right hL h8_pos
    linarith
  rw [bzbDiscriminant_def]
  nlinarith

/-- Whenever `bzbOffset L L₁ = 1` (at any angle `L₁ : ℝ`), the squared common branch value
satisfies `bzbMidpoint L L₁ ^ 2 = L ^ 2 - 8`. -/
theorem bzbMidpoint_sq_of_bzbOffset_eq_one {L L₁ : ℝ} (hoff : bzbOffset L L₁ = 1) :
    bzbMidpoint L L₁ ^ 2 = L ^ 2 - 8 := by
  have hsum : L * Real.sin L₁ + Real.cos L₁ = 3 := by
    rw [bzbOffset_def] at hoff
    linarith
  rw [bzbMidpoint_def]
  calc
    (L * Real.cos L₁ - Real.sin L₁) ^ 2
        = (L ^ 2 + 1) * (Real.sin L₁ ^ 2 + Real.cos L₁ ^ 2) -
            (L * Real.sin L₁ + Real.cos L₁) ^ 2 := by ring
    _ = (L ^ 2 + 1) * 1 - 3 ^ 2 := by rw [Real.sin_sq_add_cos_sq, hsum]
    _ = L ^ 2 - 8 := by ring

/-- Supercritical regime (`√8 < L`): at every angle `L₁` where `bzbOffset L L₁ = 1`, the long and
short BZB branches coincide at a nonzero value (`bzbLongL2 L L₁ ≠ 0`). -/
theorem bzbLongL2_ne_zero_of_bzbOffset_eq_one {L L₁ : ℝ} (hL : Real.sqrt 8 < L)
    (hoff : bzbOffset L L₁ = 1) :
    bzbLongL2 L L₁ ≠ 0 := by
  have hL2 : 8 < L ^ 2 := eight_lt_sq_of_sqrt_eight_lt hL
  have hΔ : bzbDiscriminant L L₁ = 0 := by
    rw [bzbDiscriminant_def, hoff]
    norm_num
  rw [bzbLongL2_def, hΔ, Real.sqrt_zero, add_zero]
  intro hmid
  have hsq := bzbMidpoint_sq_of_bzbOffset_eq_one hoff
  rw [hmid, sq, zero_mul] at hsq
  linarith

/-- Supercritical regime (`√8 < L`): at every angle `L₁` where `bzbOffset L L₁ = 1`, the short BZB
branch coincides with the long branch at a nonzero value (`bzbShortL2 L L₁ ≠ 0`). -/
theorem bzbShortL2_ne_zero_of_bzbOffset_eq_one {L L₁ : ℝ} (hL : Real.sqrt 8 < L)
    (hoff : bzbOffset L L₁ = 1) :
    bzbShortL2 L L₁ ≠ 0 := by
  have hΔ : bzbDiscriminant L L₁ = 0 := by
    rw [bzbDiscriminant_def, hoff]
    norm_num
  have heq : bzbShortL2 L L₁ = bzbLongL2 L L₁ := by
    simp [bzbShortL2_def, bzbLongL2_def, hΔ]
  rw [heq]
  exact bzbLongL2_ne_zero_of_bzbOffset_eq_one hL hoff

/-- On `(0, π)` in the supercritical regime `√8 < L`, `bzbOffset L L₁ = 1` holds if and only if
`L₁ = bzbLeftCoincidenceL1 L` or `L₁ = bzbRightCoincidenceL1 L`. -/
theorem bzbOffset_eq_one_iff_of_sqrt_eight_lt {L L₁ : ℝ} (hL : Real.sqrt 8 < L)
    (hL₁ : L₁ ∈ Set.Ioo 0 Real.pi) :
    bzbOffset L L₁ = 1 ↔ L₁ = bzbLeftCoincidenceL1 L ∨ L₁ = bzbRightCoincidenceL1 L := by
  constructor
  · intro hoff
    have hL2 : 8 < L ^ 2 := eight_lt_sq_of_sqrt_eight_lt hL
    set t := Real.tan (L₁ / 2)
    have h2atan : 2 * Real.arctan t = L₁ := two_mul_arctan_half_of_mem_Ioo hL₁
    have hsub := bzbOffset_two_mul_arctan_sub_one L t
    rw [h2atan, hoff, sub_self] at hsub
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hq : 2 * t ^ 2 - L * t + 1 = 0 := by
      rw [eq_comm, div_eq_zero_iff] at hsub
      rcases hsub with hnum | hden
      · linarith
      · exact absurd hden hpos.ne'
    set s := Real.sqrt (L ^ 2 - 8)
    have hs2 : s ^ 2 = L ^ 2 - 8 := Real.sq_sqrt (by linarith)
    have hsq : (4 * t - L) ^ 2 = s ^ 2 := by
      linear_combination 8 * hq - hs2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ht | ht
    · right
      have ht_eq : t = (L + s) / 4 := by linarith
      rw [← h2atan, ht_eq, ← bzbRightCoincidenceL1_def]
    · left
      have ht_eq : t = (L - s) / 4 := by linarith
      rw [← h2atan, ht_eq, ← bzbLeftCoincidenceL1_def]
  · rintro (rfl | rfl)
    · exact bzbOffset_bzbLeftCoincidenceL1 hL
    · exact bzbOffset_bzbRightCoincidenceL1 hL

/-- Complete supercritical summary (`√8 < L`): there exist two distinct turn angles
`L₁_a, L₁_b ∈ (0, bzbMaxL1 L)` satisfying `L₁_a < bzbCriticalL1 < L₁_b` where `bzbOffset L L₁ = 1`
(so `bzbShortL2 = bzbLongL2`), with strictly positive common branch length at `L₁_a` and strictly
negative common branch length at `L₁_b`. -/
theorem exists_bzbOffset_eq_one_of_sqrt_eight_lt {L : ℝ} (hL : Real.sqrt 8 < L) :
    ∃ L₁_a ∈ Set.Ioo 0 (bzbMaxL1 L), ∃ L₁_b ∈ Set.Ioo 0 (bzbMaxL1 L),
      L₁_a < bzbCriticalL1 ∧ bzbCriticalL1 < L₁_b ∧
      bzbOffset L L₁_a = 1 ∧ bzbOffset L L₁_b = 1 ∧
      bzbShortL2 L L₁_a = bzbLongL2 L L₁_a ∧ 0 < bzbLongL2 L L₁_a ∧
      bzbShortL2 L L₁_b = bzbLongL2 L L₁_b ∧ bzbLongL2 L L₁_b < 0 := by
  obtain ⟨ha_pos, ha_lt_c, hc_lt_b, hb_lt_max⟩ :=
    bzbLeftCoincidenceL1_lt_bzbCriticalL1_lt_bzbRightCoincidenceL1 hL
  obtain ⟨hal, has, hs_pos⟩ := bzbBranches_bzbLeftCoincidenceL1 hL
  obtain ⟨hbl, hbs, hs_neg⟩ := bzbBranches_bzbRightCoincidenceL1 hL
  refine ⟨bzbLeftCoincidenceL1 L, ⟨ha_pos, lt_trans (lt_trans ha_lt_c hc_lt_b) hb_lt_max⟩,
    bzbRightCoincidenceL1 L, ⟨lt_trans ha_pos (lt_trans ha_lt_c hc_lt_b), hb_lt_max⟩,
    ha_lt_c, hc_lt_b, bzbOffset_bzbLeftCoincidenceL1 hL, bzbOffset_bzbRightCoincidenceL1 hL,
    has.trans hal.symm, ?_, hbs.trans hbl.symm, ?_⟩
  · rwa [hal]
  · rwa [hbl]

end

end Papers.arxiv_2606_13012.Dynamics
