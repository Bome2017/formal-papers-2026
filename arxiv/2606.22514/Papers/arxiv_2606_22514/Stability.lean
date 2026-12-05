module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jizu Huang, Yue Qian, and Tao Zhou,
"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations", arXiv:2606.22514 (arXiv:2606.22514v1), https://arxiv.org/abs/2606.22514.
Original paper copyright (c) 2026 Jizu Huang, Yue Qian, and Tao Zhou, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Linear Stability Analysis of PI-DOSnet

Formalizes the von Neumann / Dahlquist-type linear stability analysis of Physics-Informed Deep
Operator-Splitting Networks (PI-DOSnet) from Section 3.3 of Jizu Huang, Yue Qian, and Tao Zhou,
*PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations* (`arXiv:2606.22514v1`).

Within a single operator-splitting block on the linear test equation `u_t = -q u + λ u`, PI-DOSnet
replaces the linear propagator `exp(-q dt)` by its second-order Taylor polynomial
`1 - q dt + (q dt)^2 / 2` and composes it with the exact exponential step `exp(λ dt)`. We formalize
the real-eigenvalue amplification factor, stability boundaries, dimensionless stability regions,
their monotonicity on `[0, 1]` and intersection over `(0, 1)`, unconditional instability for
`q dt ≥ 2` on the open right half-plane, the dissipative regime `Re(λ) ≤ 0` (both counterexamples
to unconditional stability when `q dt > 2` and the sharp `q dt ≤ 2` characterization), and the
logarithmic Courant–Friedrichs–Lewy (CFL) condition for `Re(λ) > 0`. Complex operator eigenvalues
`q ∈ ℂ` (Remark 3.1) are formalized in `Papers.arxiv_2606_22514.ComplexStability`.

## Main declarations

- **Quadratic Taylor polynomial factor and block amplification**:
  `quadraticTaylorFactor`, `quadraticTaylorFactor_eq_sq_add_one_div_two`,
  `one_half_le_quadraticTaylorFactor`, `quadraticTaylorFactor_pos`,
  `quadraticTaylorFactor_le_one_iff`, `quadraticTaylorFactor_lt_one_iff`,
  `one_lt_quadraticTaylorFactor_iff`, `linearTestStep`, `growthFactor`,
  `linearTestStep_iterate_apply`, `norm_growthFactor`, `IsLinearlyStable`,
  `isLinearlyStable_iff_forall_iterate_norm_le`.
- **Stability boundary and dimensionless stability regions**:
  `norm_growthFactor_eq_one_iff`, `norm_growthFactor_eq_one_iff_re_eq_log`,
  `growthFactor_eq_exp_I_mul_iff`, `scaledGrowthFactor`, `stableRegion`,
  `strictStableRegion`, `mem_stableRegion_iff`, `mem_strictStableRegion_iff`,
  `stableRegion_strictMonoOn_Icc`, `strictStableRegion_strictMonoOn_Icc`,
  `stableRegion_one_third_ssubset_one_half`, `stableRegion_one_half_ssubset_one`,
  `iInter_stableRegion_Ioo_zero_one`, `iInter_strictStableRegion_Ioo_zero_one`,
  `disjoint_stableRegion_openRightHalfPlane`,
  `disjoint_stableRegion_closedRightHalfPlane_of_two_lt`,
  `one_lt_norm_growthFactor_of_two_le_mul`, `not_isLinearlyStable_of_two_le_mul`.
- **Dissipative regime and logarithmic CFL condition**:
  `not_isLinearlyStable_zero_lam_of_two_lt`,
  `not_isLinearlyStable_strictly_dissipative_witness`,
  `isLinearlyStable_of_re_nonpos_of_mul_le_two`,
  `forall_re_nonpos_isLinearlyStable_iff`, `forall_re_neg_isLinearlyStable_iff`,
  `cflLogBound`, `isLinearlyStable_iff_le_cflLogBound`,
  `mul_lt_two_of_isLinearlyStable`, `dt_lt_two_div_of_isLinearlyStable`.

## Source correspondence

- `pidosnet.tex`, Section 3.3 (*Linear stability analysis*,
  lines 341–389):
  - Second-order Taylor approximation and linear test block scheme
    (`\label{taylor-expansion-1}`, lines 344–365): `quadraticTaylorFactor`, `linearTestStep`,
    `growthFactor`,
    `norm_growthFactor`, `IsLinearlyStable`, `isLinearlyStable_iff_forall_iterate_norm_le`.
  - Stability boundary and dimensionless stability regions (`\label{stable_domain}`,
    lines 366–383): `norm_growthFactor_eq_one_iff`, `norm_growthFactor_eq_one_iff_re_eq_log`,
    `growthFactor_eq_exp_I_mul_iff`, `scaledGrowthFactor`, `stableRegion`, `strictStableRegion`,
    `stableRegion_strictMonoOn_Icc`, `strictStableRegion_strictMonoOn_Icc`,
    `stableRegion_one_third_ssubset_one_half`, `stableRegion_one_half_ssubset_one`,
    `iInter_stableRegion_Ioo_zero_one`, `iInter_strictStableRegion_Ioo_zero_one`,
    `disjoint_stableRegion_openRightHalfPlane`, `one_lt_norm_growthFactor_of_two_le_mul`.
  - Dissipative stability and CFL condition (`\label{CFL-condition}`, lines 385–389):
    `not_isLinearlyStable_zero_lam_of_two_lt`,
    `not_isLinearlyStable_strictly_dissipative_witness`,
    `isLinearlyStable_of_re_nonpos_of_mul_le_two`, `forall_re_nonpos_isLinearlyStable_iff`,
    `cflLogBound`, `isLinearlyStable_iff_le_cflLogBound`, `mul_lt_two_of_isLinearlyStable`.

## Formalization Notes

- **Section 3.3, line 385 (`arXiv:2606.22514v1`) — dissipative stability requires `q_θ dt ≤ 2`**:
  Line 385 states that when `Re(λ) ≤ 0`, PI-DOSnet is unconditionally stable. Because the linear
  substep uses the explicit second-order Taylor polynomial `1 - q_θ dt + (q_θ dt)^2 / 2`, which
  exceeds `1` whenever `q_θ dt > 2`, stability can fail under the standing assumptions `q_θ > 0`,
  `dt > 0`, and `Re(λ) ≤ 0`:
  1. For `λ = 0` (`Re(λ) = 0 ≤ 0`) and any `q > 0`, `dt > 2 / q`, we have `|ξ| > 1`
     (`not_isLinearlyStable_zero_lam_of_two_lt`).
  2. Even for strictly dissipative `λ = -1` (`Re(λ) = -1 < 0`), `q = 3 > 0`, and `dt = 2 > 0`, we
     have `|ξ| = 13 exp(-2) > 1` (`not_isLinearlyStable_strictly_dissipative_witness`).
  For `q > 0` and `dt > 0`, linear stability holds across all `λ` with `Re(λ) ≤ 0` (or all `λ`
  with `Re(λ) < 0`) if and only if `q dt ≤ 2` (`forall_re_nonpos_isLinearlyStable_iff`,
  `forall_re_neg_isLinearlyStable_iff`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_22514

/-! ## 1. Quadratic Taylor Factor, Linear Test Step, and Growth Factor -/

/-- Second-order Taylor polynomial factor `1 - s + s ^ 2 / 2` approximating `exp (-s)` at
dimensionless scaled step `s = q * dt`. -/
def quadraticTaylorFactor (s : ℝ) : ℝ := 1 - s + s ^ 2 / 2

lemma quadraticTaylorFactor_def (s : ℝ) : quadraticTaylorFactor s = 1 - s + s ^ 2 / 2 := rfl

@[simp, grind =]
lemma quadraticTaylorFactor_zero : quadraticTaylorFactor 0 = 1 := by
  rw [quadraticTaylorFactor_def]; norm_num

@[simp, grind =]
lemma quadraticTaylorFactor_one : quadraticTaylorFactor 1 = 1 / 2 := by
  rw [quadraticTaylorFactor_def]; norm_num

@[simp, grind =]
lemma quadraticTaylorFactor_two : quadraticTaylorFactor 2 = 1 := by
  rw [quadraticTaylorFactor_def]; norm_num

/-- Symmetry of the quadratic Taylor factor across `s = 1`. -/
lemma quadraticTaylorFactor_two_sub (s : ℝ) :
    quadraticTaylorFactor (2 - s) = quadraticTaylorFactor s := by
  rw [quadraticTaylorFactor_def, quadraticTaylorFactor_def]; ring

/-- Square-completion identity `1 - s + s ^ 2 / 2 = ((s - 1) ^ 2 + 1) / 2`, showing the quadratic
Taylor factor attains its global minimum `1 / 2` at `s = 1`. -/
theorem quadraticTaylorFactor_eq_sq_add_one_div_two (s : ℝ) :
    quadraticTaylorFactor s = ((s - 1) ^ 2 + 1) / 2 := by
  rw [quadraticTaylorFactor_def]; ring

/-- The quadratic Taylor factor is bounded below by `1 / 2` for every real argument. -/
theorem one_half_le_quadraticTaylorFactor (s : ℝ) : 1 / 2 ≤ quadraticTaylorFactor s := by
  rw [quadraticTaylorFactor_eq_sq_add_one_div_two]
  nlinarith [sq_nonneg (s - 1)]

/-- The quadratic Taylor factor is strictly positive on all of `ℝ`. -/
theorem quadraticTaylorFactor_pos (s : ℝ) : 0 < quadraticTaylorFactor s :=
  lt_of_lt_of_le (by norm_num) (one_half_le_quadraticTaylorFactor s)

lemma quadraticTaylorFactor_nonneg (s : ℝ) : 0 ≤ quadraticTaylorFactor s :=
  (quadraticTaylorFactor_pos s).le

lemma quadraticTaylorFactor_ne_zero (s : ℝ) : quadraticTaylorFactor s ≠ 0 :=
  (quadraticTaylorFactor_pos s).ne'

/-- The quadratic Taylor factor is at most `1` if and only if `s ∈ [0, 2]`. -/
theorem quadraticTaylorFactor_le_one_iff {s : ℝ} :
    quadraticTaylorFactor s ≤ 1 ↔ s ∈ Set.Icc 0 2 := by
  rw [quadraticTaylorFactor_def, Set.mem_Icc]
  constructor
  · intro h
    have hmul : s * (s - 2) ≤ 0 := by nlinarith
    rcases mul_nonpos_iff.mp hmul with ⟨_, _⟩ | ⟨hs, hs2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨hs0, hs2⟩
    have hmul : s * (s - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr hs2)
    nlinarith

/-- The quadratic Taylor factor is strictly less than `1` if and only if `s ∈ (0, 2)`. -/
theorem quadraticTaylorFactor_lt_one_iff {s : ℝ} :
    quadraticTaylorFactor s < 1 ↔ s ∈ Set.Ioo 0 2 := by
  rw [quadraticTaylorFactor_def, Set.mem_Ioo]
  constructor
  · intro h
    have hmul : s * (s - 2) < 0 := by nlinarith
    rcases mul_neg_iff.mp hmul with ⟨_, _⟩ | ⟨hs, hs2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨hs0, hs2⟩
    have hmul : s * (s - 2) < 0 := mul_neg_of_pos_of_neg hs0 (sub_neg.mpr hs2)
    nlinarith

/-- The quadratic Taylor factor strictly exceeds `1` if and only if `s < 0` or `2 < s`. -/
theorem one_lt_quadraticTaylorFactor_iff {s : ℝ} :
    1 < quadraticTaylorFactor s ↔ s < 0 ∨ 2 < s := by
  rw [← not_le, quadraticTaylorFactor_le_one_iff, Set.mem_Icc, not_and_or, not_le, not_le]

/-- The quadratic Taylor factor equals `1` if and only if `s = 0` or `s = 2`. -/
theorem quadraticTaylorFactor_eq_one_iff {s : ℝ} :
    quadraticTaylorFactor s = 1 ↔ s = 0 ∨ s = 2 := by
  rw [quadraticTaylorFactor_def]
  constructor
  · intro h
    have hmul : s * (s - 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with rfl | hs2
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hs2)
  · rintro (rfl | rfl) <;> norm_num

/-- Strict decrease of `quadraticTaylorFactor` on `(-∞, 1]`. -/
theorem strictAntiOn_quadraticTaylorFactor_Iic :
    StrictAntiOn quadraticTaylorFactor (Set.Iic 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [Set.mem_Iic] at hs₁ hs₂
  rw [quadraticTaylorFactor_eq_sq_add_one_div_two, quadraticTaylorFactor_eq_sq_add_one_div_two]
  nlinarith

/-- Single-block PI-DOSnet update on the linear test equation `u_t = -q u + lam u`, mapping block
input `u` to `exp(lam * dt) * (1 - q * dt + (q * dt)^2 / 2) * u`. -/
def linearTestStep (q dt : ℝ) (lam u : ℂ) : ℂ :=
  Complex.exp (lam * dt) * (quadraticTaylorFactor (q * dt) : ℂ) * u

lemma linearTestStep_def (q dt : ℝ) (lam u : ℂ) :
    linearTestStep q dt lam u =
      Complex.exp (lam * dt) * (quadraticTaylorFactor (q * dt) : ℂ) * u := rfl

/-- Complex amplification (growth) factor `(1 - q * dt + (q * dt)^2 / 2) * exp(lam * dt)` of a
single PI-DOSnet block on the linear test equation `u_t = -q u + lam u`. -/
def growthFactor (q dt : ℝ) (lam : ℂ) : ℂ :=
  (quadraticTaylorFactor (q * dt) : ℂ) * Complex.exp (lam * dt)

lemma growthFactor_def (q dt : ℝ) (lam : ℂ) :
    growthFactor q dt lam = (quadraticTaylorFactor (q * dt) : ℂ) * Complex.exp (lam * dt) := rfl

@[simp, grind =]
lemma growthFactor_zero_dt (q : ℝ) (lam : ℂ) : growthFactor q 0 lam = 1 := by
  rw [growthFactor_def, mul_zero, quadraticTaylorFactor_zero]; simp

@[simp, grind =]
theorem linearTestStep_eq_growthFactor_mul (q dt : ℝ) (lam u : ℂ) :
    linearTestStep q dt lam u = growthFactor q dt lam * u := by
  rw [linearTestStep_def, growthFactor_def]; ring

lemma linearTestStep_zero_dt (q : ℝ) (lam u : ℂ) : linearTestStep q 0 lam u = u := by simp

/-- Iterating the single-block linear test map `n` times multiplies the initial state `u₀` by the
`n`-th power of `growthFactor q dt lam`. -/
@[simp, grind =]
theorem linearTestStep_iterate_apply (q dt : ℝ) (lam : ℂ) (n : ℕ) (u₀ : ℂ) :
    (linearTestStep q dt lam)^[n] u₀ = growthFactor q dt lam ^ n * u₀ := by
  induction n generalizing u₀ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, linearTestStep_eq_growthFactor_mul, ih, pow_succ']
    ring

/-- Modulus of the block amplification factor in terms of `Re(lam * dt)`. -/
@[simp, grind =]
theorem norm_growthFactor (q dt : ℝ) (lam : ℂ) :
    ‖growthFactor q dt lam‖ = quadraticTaylorFactor (q * dt) * Real.exp (lam * dt).re := by
  rw [growthFactor_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (quadraticTaylorFactor_pos (q * dt)), Complex.norm_exp]

/-- Modulus of the block amplification factor written with `lam.re * dt`. -/
theorem norm_growthFactor_eq_mul_exp_re_mul (q dt : ℝ) (lam : ℂ) :
    ‖growthFactor q dt lam‖ = quadraticTaylorFactor (q * dt) * Real.exp (lam.re * dt) := by
  rw [norm_growthFactor]
  congr 2
  simp [Complex.mul_re]

/-- The amplification factor has strictly positive modulus for all `q dt : ℝ` and `lam : ℂ`. -/
theorem norm_growthFactor_pos (q dt : ℝ) (lam : ℂ) :
    0 < ‖growthFactor q dt lam‖ := by
  rw [norm_growthFactor]
  exact mul_pos (quadraticTaylorFactor_pos (q * dt)) (Real.exp_pos _)

lemma growthFactor_ne_zero (q dt : ℝ) (lam : ℂ) :
    growthFactor q dt lam ≠ 0 :=
  norm_ne_zero_iff.mp (norm_growthFactor_pos q dt lam).ne'

/-- Von Neumann linear stability of a PI-DOSnet block on `u_t = -q u + lam u`, requiring the
amplification factor modulus to be at most `1`. -/
def IsLinearlyStable (q dt : ℝ) (lam : ℂ) : Prop := ‖growthFactor q dt lam‖ ≤ 1

lemma isLinearlyStable_def (q dt : ℝ) (lam : ℂ) :
    IsLinearlyStable q dt lam ↔ ‖growthFactor q dt lam‖ ≤ 1 := Iff.rfl

@[simp, grind =]
lemma isLinearlyStable_iff (q dt : ℝ) (lam : ℂ) :
    IsLinearlyStable q dt lam ↔ quadraticTaylorFactor (q * dt) * Real.exp (lam * dt).re ≤ 1 := by
  rw [isLinearlyStable_def, norm_growthFactor]

/-- Linear stability holds if and only if every `n`-block iteration is non-expansive on `ℂ`. -/
theorem isLinearlyStable_iff_forall_iterate_norm_le (q dt : ℝ) (lam : ℂ) :
    IsLinearlyStable q dt lam ↔
      ∀ n : ℕ, ∀ u₀ : ℂ, ‖(linearTestStep q dt lam)^[n] u₀‖ ≤ ‖u₀‖ := by
  rw [isLinearlyStable_def]
  constructor
  · intro h n u₀
    rw [linearTestStep_iterate_apply, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg u₀) (pow_le_one₀ (norm_nonneg _) h)
  · intro h
    simpa using h 1 1

/-! ## 2. Stability Boundary and Dimensionless Stability Regions -/

private lemma mul_exp_eq_one_iff_eq_log {a x : ℝ} (ha : 0 < a) :
    a * Real.exp x = 1 ↔ x = Real.log (1 / a) := by
  have ha_inv : 0 < 1 / a := one_div_pos.mpr ha
  constructor
  · intro h
    have hexp : Real.exp x = 1 / a := by
      rw [eq_div_iff ha.ne', mul_comm]
      exact h
    rw [← hexp, Real.log_exp]
  · intro h
    rw [h, Real.exp_log ha_inv, mul_one_div_cancel ha.ne']

private lemma mul_exp_le_one_iff_le_log {a x : ℝ} (ha : 0 < a) :
    a * Real.exp x ≤ 1 ↔ x ≤ Real.log (1 / a) := by
  have ha_inv : 0 < 1 / a := one_div_pos.mpr ha
  rw [mul_comm, ← le_div_iff₀ ha]
  conv_lhs => rw [← Real.exp_log ha_inv]
  exact Real.exp_le_exp

private lemma mul_exp_lt_one_iff_lt_log {a x : ℝ} (ha : 0 < a) :
    a * Real.exp x < 1 ↔ x < Real.log (1 / a) := by
  have ha_inv : 0 < 1 / a := one_div_pos.mpr ha
  rw [mul_comm, ← lt_div_iff₀ ha]
  conv_lhs => rw [← Real.exp_log ha_inv]
  exact Real.exp_lt_exp

/-- Stability boundary equation `‖growthFactor q dt lam‖ = 1` in multiplicative real-exponential
form. -/
theorem norm_growthFactor_eq_one_iff (q dt : ℝ) (lam : ℂ) :
    ‖growthFactor q dt lam‖ = 1 ↔
      quadraticTaylorFactor (q * dt) * Real.exp (lam * dt).re = 1 := by
  rw [norm_growthFactor]

/-- Logarithmic characterization of the stability boundary `‖growthFactor q dt lam‖ = 1`, valid
for all `q dt : ℝ` and `lam : ℂ` because `quadraticTaylorFactor (q * dt) > 0`. -/
theorem norm_growthFactor_eq_one_iff_re_eq_log (q dt : ℝ) (lam : ℂ) :
    ‖growthFactor q dt lam‖ = 1 ↔
      (lam * dt).re = Real.log (1 / quadraticTaylorFactor (q * dt)) := by
  rw [norm_growthFactor, mul_exp_eq_one_iff_eq_log (quadraticTaylorFactor_pos (q * dt))]

private lemma complex_exp_decomp (z : ℂ) :
    Complex.exp z = (Real.exp z.re : ℂ) * Complex.exp (Complex.I * z.im) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.exp_add, Complex.ofReal_exp, mul_comm Complex.I]

private lemma exp_I_mul_eq_iff {x y : ℝ} :
    Complex.exp (Complex.I * x) = Complex.exp (Complex.I * y) ↔
      ∃ k : ℤ, x = y + 2 * k * Real.pi := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congr_arg Complex.im hk
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- Polar/phase characterization of points on the unit circle where `growthFactor q dt lam` takes
phase `exp(I * α)`, decomposing into the modulus condition and `Im(lam * dt) = α + 2 * k * π`. -/
theorem growthFactor_eq_exp_I_mul_iff (q dt α : ℝ) (lam : ℂ) :
    growthFactor q dt lam = Complex.exp (Complex.I * α) ↔
      quadraticTaylorFactor (q * dt) * Real.exp (lam * dt).re = 1 ∧
        ∃ k : ℤ, (lam * dt).im = α + 2 * k * Real.pi := by
  constructor
  · intro h
    have hnorm : ‖growthFactor q dt lam‖ = 1 := by
      rw [h, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hmod : quadraticTaylorFactor (q * dt) * Real.exp (lam * dt).re = 1 := by
      rwa [norm_growthFactor] at hnorm
    refine ⟨hmod, ?_⟩
    have hexp : Complex.exp (Complex.I * (lam * dt).im) = Complex.exp (Complex.I * α) := by
      have hdecomp : growthFactor q dt lam =
          ((quadraticTaylorFactor (q * dt) * Real.exp (lam * dt).re : ℝ) : ℂ) *
            Complex.exp (Complex.I * (lam * dt).im) := by
        rw [growthFactor_def, complex_exp_decomp, Complex.ofReal_mul, mul_assoc]
      rw [hdecomp, hmod, Complex.ofReal_one, one_mul] at h
      exact h
    exact exp_I_mul_eq_iff.mp hexp
  · rintro ⟨hmod, k, hk⟩
    have hexp : Complex.exp (Complex.I * (lam * dt).im) = Complex.exp (Complex.I * α) :=
      exp_I_mul_eq_iff.mpr ⟨k, hk⟩
    calc
      growthFactor q dt lam =
          ((quadraticTaylorFactor (q * dt) * Real.exp (lam * dt).re : ℝ) : ℂ) *
            Complex.exp (Complex.I * (lam * dt).im) := by
        rw [growthFactor_def, complex_exp_decomp, Complex.ofReal_mul, mul_assoc]
      _ = Complex.exp (Complex.I * α) := by
        rw [hmod, Complex.ofReal_one, one_mul, hexp]

/-- Dimensionless amplification factor `(1 - s + s^2 / 2) * exp z` in the scaled `z = lam * dt`
complex plane for scaled eigenvalue parameter `s = q * dt`. -/
def scaledGrowthFactor (s : ℝ) (z : ℂ) : ℂ := (quadraticTaylorFactor s : ℂ) * Complex.exp z

lemma scaledGrowthFactor_def (s : ℝ) (z : ℂ) :
    scaledGrowthFactor s z = (quadraticTaylorFactor s : ℂ) * Complex.exp z := rfl

lemma growthFactor_eq_scaledGrowthFactor (q dt : ℝ) (lam : ℂ) :
    growthFactor q dt lam = scaledGrowthFactor (q * dt) (lam * dt) := rfl

@[simp, grind =]
theorem norm_scaledGrowthFactor (s : ℝ) (z : ℂ) :
    ‖scaledGrowthFactor s z‖ = quadraticTaylorFactor s * Real.exp z.re := by
  rw [scaledGrowthFactor_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (quadraticTaylorFactor_pos s), Complex.norm_exp]

/-- Closed dimensionless linear stability region `{z : ℂ | ‖scaledGrowthFactor s z‖ ≤ 1}` in the
`z = lam * dt` plane. -/
def stableRegion (s : ℝ) : Set ℂ := {z : ℂ | ‖scaledGrowthFactor s z‖ ≤ 1}

lemma stableRegion_def (s : ℝ) : stableRegion s = {z : ℂ | ‖scaledGrowthFactor s z‖ ≤ 1} := rfl

/-- Open dimensionless strict linear stability region `{z : ℂ | ‖scaledGrowthFactor s z‖ < 1}` in
the `z = lam * dt` plane. -/
def strictStableRegion (s : ℝ) : Set ℂ := {z : ℂ | ‖scaledGrowthFactor s z‖ < 1}

lemma strictStableRegion_def (s : ℝ) :
    strictStableRegion s = {z : ℂ | ‖scaledGrowthFactor s z‖ < 1} := rfl

lemma isLinearlyStable_iff_mem_stableRegion (q dt : ℝ) (lam : ℂ) :
    IsLinearlyStable q dt lam ↔ lam * dt ∈ stableRegion (q * dt) := by
  rw [isLinearlyStable_def, stableRegion_def, Set.mem_ofPred_eq, growthFactor_eq_scaledGrowthFactor]

/-- Exact closed half-plane characterization of `stableRegion s`. -/
@[simp, grind =]
theorem mem_stableRegion_iff {s : ℝ} {z : ℂ} :
    z ∈ stableRegion s ↔ z.re ≤ Real.log (1 / quadraticTaylorFactor s) := by
  rw [stableRegion_def, Set.mem_ofPred_eq, norm_scaledGrowthFactor,
    mul_exp_le_one_iff_le_log (quadraticTaylorFactor_pos s)]

/-- Exact open half-plane characterization of `strictStableRegion s`. -/
@[simp, grind =]
theorem mem_strictStableRegion_iff {s : ℝ} {z : ℂ} :
    z ∈ strictStableRegion s ↔ z.re < Real.log (1 / quadraticTaylorFactor s) := by
  rw [strictStableRegion_def, Set.mem_ofPred_eq, norm_scaledGrowthFactor,
    mul_exp_lt_one_iff_lt_log (quadraticTaylorFactor_pos s)]

/-- Closed half-plane identity for `stableRegion s`. -/
theorem stableRegion_eq_halfPlane (s : ℝ) :
    stableRegion s = {z : ℂ | z.re ≤ Real.log (1 / quadraticTaylorFactor s)} :=
  Set.ext fun _ ↦ mem_stableRegion_iff

/-- Open half-plane identity for `strictStableRegion s`. -/
theorem strictStableRegion_eq_halfPlane (s : ℝ) :
    strictStableRegion s = {z : ℂ | z.re < Real.log (1 / quadraticTaylorFactor s)} :=
  Set.ext fun _ ↦ mem_strictStableRegion_iff

lemma strictStableRegion_subset_stableRegion (s : ℝ) : strictStableRegion s ⊆ stableRegion s :=
  fun _ hz ↦ mem_stableRegion_iff.mpr (mem_strictStableRegion_iff.mp hz).le

private lemma log_inv_quadraticTaylorFactor_strictMonoOn_Icc {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 1) (hs₂ : s₂ ∈ Set.Icc 0 1) (hlt : s₁ < s₂) :
    Real.log (1 / quadraticTaylorFactor s₁) < Real.log (1 / quadraticTaylorFactor s₂) := by
  have hq : quadraticTaylorFactor s₂ < quadraticTaylorFactor s₁ :=
    strictAntiOn_quadraticTaylorFactor_Iic hs₁.2 hs₂.2 hlt
  have hdiv : 1 / quadraticTaylorFactor s₁ < 1 / quadraticTaylorFactor s₂ :=
    one_div_lt_one_div_of_lt (quadraticTaylorFactor_pos s₂) hq
  exact Real.log_lt_log (one_div_pos.mpr (quadraticTaylorFactor_pos s₁)) hdiv

/-- On `[0, 1]`, the closed stability region `stableRegion s` strictly expands as `s` increases. -/
theorem stableRegion_strictMonoOn_Icc {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 1) (hs₂ : s₂ ∈ Set.Icc 0 1) (hlt : s₁ < s₂) :
    stableRegion s₁ ⊂ stableRegion s₂ := by
  have hlog := log_inv_quadraticTaylorFactor_strictMonoOn_Icc hs₁ hs₂ hlt
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩
  · exact mem_stableRegion_iff.mpr ((mem_stableRegion_iff.mp hz).trans hlog.le)
  · intro heq
    let w : ℂ := ((Real.log (1 / quadraticTaylorFactor s₁) +
      Real.log (1 / quadraticTaylorFactor s₂)) / 2 : ℝ)
    have hw₂ : w ∈ stableRegion s₂ := by
      rw [mem_stableRegion_iff]
      simp only [w, Complex.ofReal_re]
      linarith
    have hw₁ : w ∈ stableRegion s₁ := heq ▸ hw₂
    rw [mem_stableRegion_iff] at hw₁
    simp only [w, Complex.ofReal_re] at hw₁
    linarith

/-- On `[0, 1]`, the open strict stability region `strictStableRegion s` strictly expands as `s`
increases. -/
theorem strictStableRegion_strictMonoOn_Icc {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 1) (hs₂ : s₂ ∈ Set.Icc 0 1) (hlt : s₁ < s₂) :
    strictStableRegion s₁ ⊂ strictStableRegion s₂ := by
  have hlog := log_inv_quadraticTaylorFactor_strictMonoOn_Icc hs₁ hs₂ hlt
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩
  · exact mem_strictStableRegion_iff.mpr ((mem_strictStableRegion_iff.mp hz).trans hlog)
  · intro heq
    let w : ℂ := ((Real.log (1 / quadraticTaylorFactor s₁) +
      Real.log (1 / quadraticTaylorFactor s₂)) / 2 : ℝ)
    have hw₂ : w ∈ strictStableRegion s₂ := by
      rw [mem_strictStableRegion_iff]
      simp only [w, Complex.ofReal_re]
      linarith
    have hw₁ : w ∈ strictStableRegion s₁ := heq ▸ hw₂
    rw [mem_strictStableRegion_iff] at hw₁
    simp only [w, Complex.ofReal_re] at hw₁
    linarith

/-- Strict inclusion `stableRegion (1 / 3) ⊂ stableRegion (1 / 2)` among the benchmark parameters
`q dt = 1 / 3, 1 / 2, 1`. -/
theorem stableRegion_one_third_ssubset_one_half :
    stableRegion (1 / 3) ⊂ stableRegion (1 / 2) :=
  stableRegion_strictMonoOn_Icc (by norm_num) (by norm_num) (by norm_num)

/-- Strict inclusion `stableRegion (1 / 2) ⊂ stableRegion 1` among the benchmark parameters
`q dt = 1 / 3, 1 / 2, 1`. -/
theorem stableRegion_one_half_ssubset_one :
    stableRegion (1 / 2) ⊂ stableRegion 1 :=
  stableRegion_strictMonoOn_Icc (by norm_num) (by norm_num) (by norm_num)

private lemma closedLeftHalfPlane_subset_strictStableRegion {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    {z : ℂ | z.re ≤ 0} ⊆ strictStableRegion s := by
  intro z hz
  rw [Set.mem_ofPred_eq] at hz
  rw [mem_strictStableRegion_iff]
  have hq_lt : quadraticTaylorFactor s < 1 :=
    quadraticTaylorFactor_lt_one_iff.mpr ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hdiv : 1 < 1 / quadraticTaylorFactor s :=
    one_lt_one_div (quadraticTaylorFactor_pos s) hq_lt
  have hlog : 0 < Real.log (1 / quadraticTaylorFactor s) := Real.log_pos hdiv
  exact hz.trans_lt hlog

private lemma re_nonpos_of_mem_iInter_stableRegion {z : ℂ}
    (hz : z ∈ ⋂ s ∈ Set.Ioo (0 : ℝ) 1, stableRegion s) :
    z.re ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hexp_pos : 0 < Real.exp (-z.re) := Real.exp_pos (-z.re)
  have hexp_lt : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  let s : ℝ := (1 - Real.exp (-z.re)) / 2
  have hs_def : s = (1 - Real.exp (-z.re)) / 2 := rfl
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hzs : z ∈ stableRegion s := Set.mem_iInter₂.mp hz s hs
  rw [stableRegion_def, Set.mem_ofPred_eq, norm_scaledGrowthFactor] at hzs
  have hq_gt : Real.exp (-z.re) < quadraticTaylorFactor s := by
    rw [quadraticTaylorFactor_def]
    have hsq : 0 ≤ s ^ 2 / 2 := by positivity
    linarith
  have hmul : 1 < quadraticTaylorFactor s * Real.exp z.re := by
    have hprod : Real.exp (-z.re) * Real.exp z.re = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos z.re]
  linarith

/-- The intersection of `stableRegion s` over `s ∈ (0, 1)` equals the closed left half-plane
`{z : ℂ | z.re ≤ 0}`. -/
theorem iInter_stableRegion_Ioo_zero_one :
    (⋂ s ∈ Set.Ioo (0 : ℝ) 1, stableRegion s) = {z : ℂ | z.re ≤ 0} := by
  apply Set.Subset.antisymm
  · exact fun z hz ↦ re_nonpos_of_mem_iInter_stableRegion hz
  · refine Set.subset_iInter₂ fun s hs ↦ ?_
    exact (closedLeftHalfPlane_subset_strictStableRegion hs).trans
      (strictStableRegion_subset_stableRegion s)

/-- The intersection of `strictStableRegion s` over `s ∈ (0, 1)` also equals the closed left
half-plane `{z : ℂ | z.re ≤ 0}`. -/
theorem iInter_strictStableRegion_Ioo_zero_one :
    (⋂ s ∈ Set.Ioo (0 : ℝ) 1, strictStableRegion s) = {z : ℂ | z.re ≤ 0} := by
  apply Set.Subset.antisymm
  · intro z hz
    refine re_nonpos_of_mem_iInter_stableRegion ?_
    exact Set.mem_iInter₂.mpr fun s hs ↦
      strictStableRegion_subset_stableRegion s (Set.mem_iInter₂.mp hz s hs)
  · exact Set.subset_iInter₂ fun s hs ↦ closedLeftHalfPlane_subset_strictStableRegion hs

/-- For `2 ≤ s`, `stableRegion s` is disjoint from `{z : ℂ | 0 < z.re}`. -/
theorem disjoint_stableRegion_openRightHalfPlane {s : ℝ} (hs : 2 ≤ s) :
    Disjoint (stableRegion s) {z : ℂ | 0 < z.re} := by
  rw [Set.disjoint_left]
  intro z hz hpos
  rw [mem_stableRegion_iff] at hz
  rw [Set.mem_ofPred_eq] at hpos
  have hq : 1 ≤ quadraticTaylorFactor s := by
    rw [quadraticTaylorFactor_def]
    have hmul : 0 ≤ s * (s - 2) := mul_nonneg (by linarith) (sub_nonneg.mpr hs)
    nlinarith
  have hdiv : 1 / quadraticTaylorFactor s ≤ 1 :=
    div_le_one_of_le₀ hq (quadraticTaylorFactor_nonneg s)
  have hlog : Real.log (1 / quadraticTaylorFactor s) ≤ 0 :=
    Real.log_nonpos (one_div_nonneg.mpr (quadraticTaylorFactor_nonneg s)) hdiv
  linarith

/-- For `2 < s`, `stableRegion s` is disjoint from the closed right half-plane
`{z : ℂ | 0 ≤ z.re}`. -/
theorem disjoint_stableRegion_closedRightHalfPlane_of_two_lt {s : ℝ} (hs : 2 < s) :
    Disjoint (stableRegion s) {z : ℂ | 0 ≤ z.re} := by
  rw [Set.disjoint_left]
  intro z hz hnonneg
  rw [mem_stableRegion_iff] at hz
  rw [Set.mem_ofPred_eq] at hnonneg
  have hq : 1 < quadraticTaylorFactor s :=
    one_lt_quadraticTaylorFactor_iff.mpr (Or.inr hs)
  have hdiv : 1 / quadraticTaylorFactor s < 1 :=
    (div_lt_one (quadraticTaylorFactor_pos s)).mpr hq
  have hlog : Real.log (1 / quadraticTaylorFactor s) < 0 :=
    Real.log_neg (one_div_pos.mpr (quadraticTaylorFactor_pos s)) hdiv
  linarith

/-- When `0 < dt`, `2 ≤ q * dt`, and `0 < lam.re`, the block amplification factor strictly exceeds
`1` in modulus. -/
theorem one_lt_norm_growthFactor_of_two_le_mul {q dt : ℝ} {lam : ℂ}
    (hdt : 0 < dt) (hqdt : 2 ≤ q * dt) (hlam : 0 < lam.re) :
    1 < ‖growthFactor q dt lam‖ := by
  rw [norm_growthFactor_eq_mul_exp_re_mul]
  have hq : 1 ≤ quadraticTaylorFactor (q * dt) := by
    rw [quadraticTaylorFactor_def]
    have hmul : 0 ≤ q * dt * (q * dt - 2) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hqdt)
    nlinarith
  have hexp : 1 < Real.exp (lam.re * dt) :=
    Real.one_lt_exp_iff.mpr (mul_pos hlam hdt)
  nlinarith

/-- Unconditional linear instability of the second-order Taylor scheme whenever `0 < dt`,
`2 ≤ q * dt`, and `0 < lam.re`. -/
theorem not_isLinearlyStable_of_two_le_mul {q dt : ℝ} {lam : ℂ}
    (hdt : 0 < dt) (hqdt : 2 ≤ q * dt) (hlam : 0 < lam.re) :
    ¬ IsLinearlyStable q dt lam := by
  rw [isLinearlyStable_def, not_le]
  exact one_lt_norm_growthFactor_of_two_le_mul hdt hqdt hlam

/-- Specialization of unconditional instability for `2 ≤ q * dt` to positive real `lam > 0`. -/
theorem not_isLinearlyStable_of_two_le_mul_of_pos {q dt lam : ℝ}
    (hdt : 0 < dt) (hqdt : 2 ≤ q * dt) (hlam : 0 < lam) :
    ¬ IsLinearlyStable q dt (lam : ℂ) :=
  not_isLinearlyStable_of_two_le_mul hdt hqdt (by simpa using hlam)

/-! ## 3. Dissipative Regime (`Re(lam) ≤ 0`) and Logarithmic CFL Condition (`Re(lam) > 0`) -/

/-- For `0 < q` and `2 / q < dt` at `lam = 0` (`lam.re = 0 ≤ 0`), the amplification modulus
strictly exceeds `1`. -/
theorem one_lt_norm_growthFactor_zero_lam_of_two_lt {q dt : ℝ}
    (hq : 0 < q) (hdt : 2 / q < dt) :
    1 < ‖growthFactor q dt 0‖ := by
  have hqdt : 2 < q * dt := by
    have h := (div_lt_iff₀ hq).mp hdt
    linarith
  rw [norm_growthFactor_eq_mul_exp_re_mul, Complex.zero_re, zero_mul, Real.exp_zero, mul_one]
  exact one_lt_quadraticTaylorFactor_iff.mpr (Or.inr hqdt)

/-- Counterexample in the nonpositive-real-part regime `lam.re ≤ 0`: for every `q > 0` and
`dt > 2 / q` (hence `dt > 0`), PI-DOSnet is linearly unstable at `lam = 0`. -/
theorem not_isLinearlyStable_zero_lam_of_two_lt {q dt : ℝ}
    (hq : 0 < q) (hdt : 2 / q < dt) :
    ¬ IsLinearlyStable q dt 0 := by
  rw [isLinearlyStable_def, not_le]
  exact one_lt_norm_growthFactor_zero_lam_of_two_lt hq hdt

/-- Explicit evaluation of `‖growthFactor 3 2 (-1)‖ = 13 * Real.exp (-2)` on the strictly
dissipative test parameters `q = 3 > 0`, `dt = 2 > 0`, `lam = -1` (`lam.re = -1 < 0`). -/
theorem norm_growthFactor_strictly_dissipative_witness :
    ‖growthFactor 3 2 (-1)‖ = 13 * Real.exp (-2) := by
  rw [norm_growthFactor_eq_mul_exp_re_mul, quadraticTaylorFactor_def]
  norm_num

/-- Strictly dissipative instability bound `1 < ‖growthFactor 3 2 (-1)‖` under `q = 3 > 0`,
`dt = 2 > 0`, and `lam = -1` (`lam.re = -1 < 0`). -/
theorem one_lt_norm_growthFactor_strictly_dissipative_witness :
    1 < ‖growthFactor 3 2 (-1)‖ := by
  rw [norm_growthFactor_strictly_dissipative_witness]
  have hstep : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hpow : (2 / 3 : ℝ) ^ 6 ≤ Real.exp (-2) := by
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / 3) hstep 6
    rw [← Real.exp_nat_mul] at hp
    exact hp.trans_eq (by congr 1; norm_num)
  linarith [show (1 : ℝ) < 13 * (2 / 3 : ℝ) ^ 6 by norm_num]

/-- Strictly dissipative counterexample: for `q = 3 > 0`, `dt = 2 > 0`, and `lam = -1`
(`lam.re = -1 < 0`), PI-DOSnet is linearly unstable. -/
theorem not_isLinearlyStable_strictly_dissipative_witness :
    ¬ IsLinearlyStable 3 2 (-1) := by
  rw [isLinearlyStable_def, not_le]
  exact one_lt_norm_growthFactor_strictly_dissipative_witness

/-- Repaired dissipative stability theorem: whenever `0 ≤ dt`, `0 ≤ q * dt ≤ 2`, and `lam.re ≤ 0`,
the PI-DOSnet block is linearly stable. -/
theorem isLinearlyStable_of_re_nonpos_of_mul_le_two {q dt : ℝ} {lam : ℂ}
    (hdt : 0 ≤ dt) (hqdt₀ : 0 ≤ q * dt) (hqdt₂ : q * dt ≤ 2) (hlam : lam.re ≤ 0) :
    IsLinearlyStable q dt lam := by
  rw [isLinearlyStable_def, norm_growthFactor_eq_mul_exp_re_mul]
  have hq_le : quadraticTaylorFactor (q * dt) ≤ 1 :=
    quadraticTaylorFactor_le_one_iff.mpr ⟨hqdt₀, hqdt₂⟩
  have hexp_le : Real.exp (lam.re * dt) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam hdt)
  nlinarith [quadraticTaylorFactor_nonneg (q * dt), Real.exp_nonneg (lam.re * dt)]

/-- Sharp characterization of dissipative stability: for `0 < q` and `0 < dt`, PI-DOSnet is
linearly stable for all `lam : ℂ` with `lam.re ≤ 0` if and only if `q * dt ≤ 2`. -/
theorem forall_re_nonpos_isLinearlyStable_iff {q dt : ℝ} (hq : 0 < q) (hdt : 0 < dt) :
    (∀ lam : ℂ, lam.re ≤ 0 → IsLinearlyStable q dt lam) ↔ q * dt ≤ 2 := by
  constructor
  · intro h
    have h0 : IsLinearlyStable q dt 0 := h 0 (by simp)
    rw [isLinearlyStable_def, norm_growthFactor_eq_mul_exp_re_mul, Complex.zero_re, zero_mul,
      Real.exp_zero, mul_one, quadraticTaylorFactor_le_one_iff] at h0
    exact h0.2
  · intro hle lam hlam
    exact isLinearlyStable_of_re_nonpos_of_mul_le_two hdt.le (mul_nonneg hq.le hdt.le) hle hlam

/-- Sharp characterization over strictly dissipative modes: for `0 < q` and `0 < dt`, PI-DOSnet is
linearly stable for all `lam : ℂ` with `lam.re < 0` if and only if `q * dt ≤ 2`. -/
theorem forall_re_neg_isLinearlyStable_iff {q dt : ℝ} (hq : 0 < q) (hdt : 0 < dt) :
    (∀ lam : ℂ, lam.re < 0 → IsLinearlyStable q dt lam) ↔ q * dt ≤ 2 := by
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hq_gt : 1 < quadraticTaylorFactor (q * dt) :=
      one_lt_quadraticTaylorFactor_iff.mpr (Or.inr hgt)
    have hlog_pos : 0 < Real.log (quadraticTaylorFactor (q * dt)) := Real.log_pos hq_gt
    let μ : ℝ := -Real.log (quadraticTaylorFactor (q * dt)) / (2 * dt)
    have hμ_neg : μ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hlog_pos) (by positivity)
    have hstab : IsLinearlyStable q dt (μ : ℂ) := h (μ : ℂ) (by simpa using hμ_neg)
    rw [isLinearlyStable_iff_mem_stableRegion, mem_stableRegion_iff] at hstab
    have hre : ((μ : ℂ) * (dt : ℂ)).re = -Real.log (quadraticTaylorFactor (q * dt)) / 2 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, μ]
      field_simp [hdt.ne']
    rw [hre, one_div, Real.log_inv] at hstab
    linarith
  · intro hle lam hlam
    exact isLinearlyStable_of_re_nonpos_of_mul_le_two hdt.le (mul_nonneg hq.le hdt.le) hle hlam.le

/-- Logarithmic Courant–Friedrichs–Lewy (CFL) quantity
`(1 / lam.re) * Real.log (1 / quadraticTaylorFactor (q * dt))` governing conditional linear
stability when `0 < lam.re`. -/
def cflLogBound (q dt : ℝ) (lam : ℂ) : ℝ :=
  1 / lam.re * Real.log (1 / quadraticTaylorFactor (q * dt))

lemma cflLogBound_def (q dt : ℝ) (lam : ℂ) :
    cflLogBound q dt lam = 1 / lam.re * Real.log (1 / quadraticTaylorFactor (q * dt)) := rfl

/-- Logarithmic CFL characterization of linear stability when `0 < lam.re`: stability holds if and
only if `dt ≤ cflLogBound q dt lam`. -/
theorem isLinearlyStable_iff_le_cflLogBound {q dt : ℝ} {lam : ℂ} (hlam : 0 < lam.re) :
    IsLinearlyStable q dt lam ↔ dt ≤ cflLogBound q dt lam := by
  rw [isLinearlyStable_iff_mem_stableRegion, mem_stableRegion_iff, cflLogBound_def]
  have hre : (lam * (dt : ℂ)).re = lam.re * dt := by simp [Complex.mul_re]
  rw [hre, mul_comm lam.re dt, ← le_div_iff₀ hlam, ← one_div_mul_eq_div]

/-- Any linearly stable step with `0 < dt` and `0 < lam.re` must satisfy `q * dt ∈ (0, 2)` (so in
particular `0 < q` and `q * dt < 2`). -/
theorem mem_Ioo_zero_two_of_isLinearlyStable {q dt : ℝ} {lam : ℂ}
    (hdt : 0 < dt) (hlam : 0 < lam.re) (h : IsLinearlyStable q dt lam) :
    q * dt ∈ Set.Ioo 0 2 := by
  rw [isLinearlyStable_iff_mem_stableRegion, mem_stableRegion_iff] at h
  have hre : 0 < (lam * (dt : ℂ)).re := by
    simpa [Complex.mul_re] using mul_pos hlam hdt
  have hlog : 0 < Real.log (1 / quadraticTaylorFactor (q * dt)) := hre.trans_le h
  have hdiv : 1 < 1 / quadraticTaylorFactor (q * dt) := by
    by_contra hle
    push Not at hle
    have hnonpos : Real.log (1 / quadraticTaylorFactor (q * dt)) ≤ 0 :=
      Real.log_nonpos (one_div_nonneg.mpr (quadraticTaylorFactor_nonneg (q * dt))) hle
    linarith
  have hq_lt : quadraticTaylorFactor (q * dt) < 1 := by
    rw [one_lt_div (quadraticTaylorFactor_pos (q * dt))] at hdiv
    exact hdiv
  exact quadraticTaylorFactor_lt_one_iff.mp hq_lt

/-- When `0 < dt` and `0 < lam.re`, linear stability forces `q * dt < 2`. -/
theorem mul_lt_two_of_isLinearlyStable {q dt : ℝ} {lam : ℂ}
    (hdt : 0 < dt) (hlam : 0 < lam.re) (h : IsLinearlyStable q dt lam) :
    q * dt < 2 :=
  (mem_Ioo_zero_two_of_isLinearlyStable hdt hlam h).2

/-- Necessary step-size bound `dt < 2 / q` for linear stability when `0 < q`, `0 < dt`, and
`0 < lam.re`. -/
theorem dt_lt_two_div_of_isLinearlyStable {q dt : ℝ} {lam : ℂ}
    (hq : 0 < q) (hdt : 0 < dt) (hlam : 0 < lam.re) (h : IsLinearlyStable q dt lam) :
    dt < 2 / q := by
  rw [lt_div_iff₀ hq, mul_comm]
  exact mul_lt_two_of_isLinearlyStable hdt hlam h

end Papers.arxiv_2606_22514
end
