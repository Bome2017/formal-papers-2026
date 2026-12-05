module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Andres Granada Diaz, Simeon Casanova
   Trujillo, Fredy E. Hoyos, "Derivative for Functions $f : G \to H$, Where $G$ Is a Metric
   Divisible Group", arXiv:2601.06130 (v1), https://arxiv.org/abs/2601.06130, DOI:
   https://doi.org/10.3390/math10193559. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2601_06130.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Genuine Counterexamples and Full-Hypothesis Disproofs of Refuted Source Claims

This module constructs genuine metric group carriers and full-hypothesis disproofs for every
refuted claim in Granada Díaz, Casanova Trujillo, and Hoyos (`arXiv:2601.06130v1`,
`template.tex`), formalized under standard Lean axioms:

1. **Distortion functions & calculus (`expOddDistortion`, `logOddDistortion`,
   `logOddDistortionHomeomorphReal`, `hasDerivAt_logOddDistortion`,
   `logOddDistortion_right_add_lipschitz`)**: odd exponential and logarithmic homeomorphisms
   `ℝ ≃ₜ ℝ` and Cauchy mean-value bounds proving right-translation Lipschitz continuity of the
   logarithmically distorted metric `d_log(u, v) = |logOddDistortion u - logOddDistortion v|`.
2. **Genuine counterexample carriers (`LogDistortedReal`, `LogStdComplex`)**: `ℝ` equipped with
   `d_log` and `ℂ` equipped with `d_log × d_ℝ`, each instantiated with full topological vector
   space, locally compact, divisible metric group (`IsAddDivisibleMetricGroup`), and group metric
   (`IsAddGroupMetric`, both axioms (1) and (2)) structures.
3. **Full-hypothesis disproofs (`not_thm1_add`, `not_thm1_add_fixed_t`, `not_thm1_mul`,
   `not_thm1_mul_fixed_t`, `not_unique_root_circle`, `isEmpty_isDivisibleMetricGroup_circle`,
   `not_thm7`, `not_thm8`, `not_thm9`)**: refutations of Theorem 2.7 (`\label{thm1}`), the
   Definition 3.2 side remark on `(S^1, ·)`, Theorem 4.2 (`\label{thm7}`) without right-invariance,
   Theorem 4.3 (`\label{thm8}`) without uniform continuity / boundedness of scalar
   multiplication, and Theorem 4.4 (`\label{thm9}`) without right-invariance.
-/

public section

noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2601_06130

open scoped GroupDerivMetric

/-! ### 1. Distortion Functions and Calculus Lemmas -/

section Distortions

private lemma one_le_boundedRatio_add {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hge : 1 / ε ≤ r) :
    1 ≤ boundedRatio r + ε := by
  rw [boundedRatio]
  have h1r : 0 < 1 + r := by linarith
  rw [div_add' _ _ _ h1r.ne', le_div_iff₀ h1r]
  have hεr : 1 ≤ ε * r := by
    have := mul_le_mul_of_nonneg_left hge hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  linarith

/-- Odd exponential distortion `τ(u) = sgn(u)(exp(|u|) - 1)`, a homeomorphism `ℝ ≃ₜ ℝ` inducing
a metric `d_τ(u, v) = |τ u - τ v|` compatible with the standard Euclidean topological vector
space structure on `ℝ`, yet failing uniform continuity of scalar multiplication. -/
@[expose] def expOddDistortion (u : ℝ) : ℝ :=
  if 0 ≤ u then Real.exp u - 1 else -(Real.exp (-u) - 1)

lemma expOddDistortion_strictMono : StrictMono expOddDistortion := by
  intro a b hab
  simp only [expOddDistortion]
  split_ifs with ha hb hb
  · linarith [Real.exp_lt_exp.mpr hab]
  · linarith
  · have h1 : 0 < Real.exp (-a) - 1 := by
      have : 1 < Real.exp (-a) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    have h2 : 0 ≤ Real.exp b - 1 := by
      have : 1 ≤ Real.exp b := Real.one_le_exp hb
      linarith
    linarith
  · have hlt : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    linarith

/-- Sharpness witness showing scalar multiplication by `2` fails uniform continuity under
`d_τ(u, v) = |expOddDistortion u - expOddDistortion v|`: `d_τ(n + exp(-2n), n) → 0` as
`n → ∞`, whereas `d_τ(2 * (n + exp(-2n)), 2 * n) ≥ 2` for every `n : ℕ`. -/
theorem counterexample_thm8_unbounded_smul :
    Tendsto (fun n : ℕ ↦
      |expOddDistortion ((n : ℝ) + Real.exp (-2 * (n : ℝ))) - expOddDistortion (n : ℝ)|)
      atTop (𝓝 0) ∧
    ∀ n : ℕ, 2 ≤
      |expOddDistortion (2 * ((n : ℝ) + Real.exp (-2 * (n : ℝ)))) -
        expOddDistortion (2 * (n : ℝ))| := by
  constructor
  · have heq : ∀ n : ℕ,
        |expOddDistortion ((n : ℝ) + Real.exp (-2 * (n : ℝ))) - expOddDistortion (n : ℝ)| =
          Real.exp (n : ℝ) * (Real.exp (Real.exp (-2 * (n : ℝ))) - 1) := by
      intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have he : 0 < Real.exp (-2 * (n : ℝ)) := Real.exp_pos _
      have hp1 : (0 : ℝ) ≤ (n : ℝ) + Real.exp (-2 * (n : ℝ)) := by linarith
      simp only [expOddDistortion, hp1, hn, ↓reduceIte]
      have hsub : (Real.exp ((n : ℝ) + Real.exp (-2 * (n : ℝ))) - 1) - (Real.exp (n : ℝ) - 1) =
          Real.exp (n : ℝ) * (Real.exp (Real.exp (-2 * (n : ℝ))) - 1) := by
        rw [Real.exp_add]; ring
      rw [hsub, abs_of_nonneg]
      refine mul_nonneg (Real.exp_nonneg _) ?_
      linarith [Real.one_le_exp he.le]
    simp_rw [heq]
    have hupper : ∀ n : ℕ,
        Real.exp (n : ℝ) * (Real.exp (Real.exp (-2 * (n : ℝ))) - 1) ≤
          2 * Real.exp (-(n : ℝ)) := by
      intro n
      have he_pos : 0 < Real.exp (-2 * (n : ℝ)) := Real.exp_pos _
      have he_le1 : Real.exp (-2 * (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      have hexp_bound : Real.exp (Real.exp (-2 * (n : ℝ))) ≤ 1 + 2 * Real.exp (-2 * (n : ℝ)) := by
        have h1 := Real.exp_bound (x := Real.exp (-2 * (n : ℝ)))
          (by rw [abs_of_pos he_pos]; exact he_le1) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, pow_zero, pow_one, Nat.factorial_one, Nat.factorial_two] at h1
        rw [abs_of_pos he_pos, abs_le] at h1
        have hsq : Real.exp (-2 * (n : ℝ)) ^ 2 ≤ Real.exp (-2 * (n : ℝ)) := by nlinarith
        linarith
      calc Real.exp (n : ℝ) * (Real.exp (Real.exp (-2 * (n : ℝ))) - 1)
          ≤ Real.exp (n : ℝ) * (2 * Real.exp (-2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        _ = 2 * (Real.exp (n : ℝ) * Real.exp (-2 * (n : ℝ))) := by ring
        _ = 2 * Real.exp (-(n : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    have htend0 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
      (fun n ↦ mul_nonneg (Real.exp_nonneg _)
        (by linarith [Real.one_le_exp (Real.exp_pos (-2 * (n : ℝ))).le]))
      hupper
  · intro n
    have hn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    have he : 0 < Real.exp (-2 * (n : ℝ)) := Real.exp_pos _
    have hpos : (0 : ℝ) ≤ 2 * ((n : ℝ) + Real.exp (-2 * (n : ℝ))) := by linarith
    simp only [expOddDistortion, hpos, hn, ↓reduceIte]
    have hsub : (Real.exp (2 * ((n : ℝ) + Real.exp (-2 * (n : ℝ)))) - 1) -
        (Real.exp (2 * (n : ℝ)) - 1) =
        Real.exp (2 * (n : ℝ)) * (Real.exp (2 * Real.exp (-2 * (n : ℝ))) - 1) := by
      have harg : 2 * ((n : ℝ) + Real.exp (-2 * (n : ℝ))) =
          2 * (n : ℝ) + 2 * Real.exp (-2 * (n : ℝ)) := by ring
      rw [harg, Real.exp_add]; ring
    rw [hsub, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * Real.exp (-2 * (n : ℝ)))]))]
    have h1 : 1 + 2 * Real.exp (-2 * (n : ℝ)) ≤ Real.exp (2 * Real.exp (-2 * (n : ℝ))) := by
      linarith [Real.add_one_le_exp (2 * Real.exp (-2 * (n : ℝ)))]
    calc (2 : ℝ) = Real.exp (2 * (n : ℝ)) * (2 * Real.exp (-2 * (n : ℝ))) := by
          rw [mul_left_comm, ← Real.exp_add]
          have : 2 * (n : ℝ) + -2 * (n : ℝ) = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
      _ ≤ Real.exp (2 * (n : ℝ)) * (Real.exp (2 * Real.exp (-2 * (n : ℝ))) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)

/-- Odd logarithmic distortion `τ(u) = sgn(u) log(1 + |u|)`, which induces a homeomorphic
non-invariant metric `d_log(u, v) = |τ(u) - τ(v)|` on `ℝ` satisfying `IsAddGroupMetric`. -/
@[expose] def logOddDistortion (u : ℝ) : ℝ :=
  if 0 ≤ u then Real.log (1 + u) else -Real.log (1 - u)

@[simp] lemma logOddDistortion_zero : logOddDistortion 0 = 0 := by
  simp [logOddDistortion]

lemma abs_logOddDistortion (u : ℝ) : |logOddDistortion u| = Real.log (1 + |u|) := by
  simp only [logOddDistortion]
  split_ifs with hu
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu]
  · push Not at hu
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_neg hu, sub_eq_add_neg]

lemma logOddDistortion_strictMono : StrictMono logOddDistortion := by
  intro a b hab
  simp only [logOddDistortion]
  split_ifs with ha hb hb
  · exact Real.log_lt_log (by linarith) (by linarith)
  · linarith
  · have h1 : 0 < Real.log (1 - a) := Real.log_pos (by linarith)
    have h2 : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
    linarith
  · have hlt : Real.log (1 - b) < Real.log (1 - a) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith

lemma expOddDistortion_logOddDistortion (u : ℝ) :
    expOddDistortion (logOddDistortion u) = u := by
  simp only [logOddDistortion, expOddDistortion]
  split_ifs with hu h1 h2
  · rw [Real.exp_log (by linarith)]; ring
  · exfalso; exact h1 (Real.log_nonneg (by linarith))
  · exfalso
    have : 0 < Real.log (1 - u) := Real.log_pos (by linarith)
    linarith
  · rw [neg_neg, Real.exp_log (by linarith)]; ring

lemma logOddDistortion_expOddDistortion (y : ℝ) :
    logOddDistortion (expOddDistortion y) = y := by
  simp only [expOddDistortion, logOddDistortion]
  split_ifs with hy h1 h2
  · have harg : 1 + (Real.exp y - 1) = Real.exp y := by ring
    rw [harg, Real.log_exp]
  · exfalso
    have : 1 ≤ Real.exp y := Real.one_le_exp hy
    linarith
  · exfalso
    have : 1 < Real.exp (-y) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  · have harg : 1 - -(Real.exp (-y) - 1) = Real.exp (-y) := by ring
    rw [harg, Real.log_exp, neg_neg]

/-- `logOddDistortion` is a homeomorphism `ℝ ≃ₜ ℝ` with inverse `expOddDistortion`. -/
def logOddDistortionHomeomorphReal : ℝ ≃ₜ ℝ where
  toFun := logOddDistortion
  invFun := expOddDistortion
  left_inv := expOddDistortion_logOddDistortion
  right_inv := logOddDistortion_expOddDistortion
  continuous_toFun := by
    have heq : logOddDistortion = fun u : ℝ ↦
        if 0 ≤ u then Real.log (1 + max u 0) else -Real.log (1 - min u 0) := by
      ext u
      simp only [logOddDistortion]
      split_ifs with hu
      · rw [max_eq_left hu]
      · rw [min_eq_left (le_of_not_ge hu)]
    rw [heq]
    refine Continuous.if_le
      ((continuous_const.add (continuous_id.max continuous_const)).log fun x ↦ by
        change (1 : ℝ) + max x 0 ≠ 0
        have : 0 ≤ max x 0 := le_max_right x 0
        linarith)
      ((continuous_const.sub (continuous_id.min continuous_const)).log fun x ↦ by
        change (1 : ℝ) - min x 0 ≠ 0
        have : min x 0 ≤ 0 := min_le_right x 0
        linarith).neg
      continuous_const continuous_id ?_
    intro x hx; rw [← hx]; simp
  continuous_invFun := by
    change Continuous (fun y : ℝ ↦ if 0 ≤ y then Real.exp y - 1 else -(Real.exp (-y) - 1))
    refine Continuous.if_le
      (Real.continuous_exp.sub continuous_const)
      ((Real.continuous_exp.comp continuous_neg).sub continuous_const).neg
      continuous_const continuous_id ?_
    intro x hx; rw [← hx]; simp

/-- `d_log(u, v) = |logOddDistortion u - logOddDistortion v|` satisfies the origin product
bound `dist (u + v) 0 ≤ dist u 0 * dist v 0 + dist u 0 + dist v 0`. -/
lemma logOddDistortion_dist_add_zero_le (u v : ℝ) :
    |logOddDistortion (u + v) - logOddDistortion 0| ≤
      |logOddDistortion u - logOddDistortion 0| * |logOddDistortion v - logOddDistortion 0| +
      |logOddDistortion u - logOddDistortion 0| + |logOddDistortion v - logOddDistortion 0| := by
  simp only [logOddDistortion_zero, sub_zero, abs_logOddDistortion]
  have h1 : 0 < 1 + |u + v| := by positivity
  have h2 : 1 + |u + v| ≤ (1 + |u|) * (1 + |v|) := by
    have htri : |u + v| ≤ |u| + |v| := abs_add_le u v
    have hprod : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
    linarith [show (1 + |u|) * (1 + |v|) = 1 + |u| + |v| + |u| * |v| by ring]
  have hlog : Real.log (1 + |u + v|) ≤ Real.log (1 + |u|) + Real.log (1 + |v|) := by
    calc Real.log (1 + |u + v|)
        ≤ Real.log ((1 + |u|) * (1 + |v|)) := Real.log_le_log h1 h2
      _ = Real.log (1 + |u|) + Real.log (1 + |v|) :=
          Real.log_mul (by positivity) (by positivity)
  have hnonneg : 0 ≤ Real.log (1 + |u|) * Real.log (1 + |v|) :=
    mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg u]))
      (Real.log_nonneg (by linarith [abs_nonneg v]))
  linarith

lemma logOddDistortion_uniform_scale {x t : ℝ} (hx : |x| ≤ 1 / 2) :
    |logOddDistortion ((1 + x) * t) - logOddDistortion t| ≤ Real.log (1 + 2 * |x|) := by
  have hx_bounds : -(1 / 2) ≤ x ∧ x ≤ 1 / 2 := abs_le.mp hx
  have h1x_pos : 0 < 1 + x := by linarith
  have hkey : ∀ s : ℝ, 0 ≤ s →
      |Real.log (1 + (1 + x) * s) - Real.log (1 + s)| ≤ Real.log (1 + 2 * |x|) := by
    intro s hs
    have hup : 1 + (1 + x) * s ≤ (1 + 2 * |x|) * (1 + s) := by
      have hx_le : x ≤ |x| := le_abs_self x
      have hmul_le : x * s ≤ |x| * s := mul_le_mul_of_nonneg_right hx_le hs
      have hxs_nonneg : 0 ≤ |x| * s := mul_nonneg (abs_nonneg x) hs
      have hx_nonneg : 0 ≤ |x| := abs_nonneg x
      nlinarith
    have hdown : 1 + s ≤ (1 + 2 * |x|) * (1 + (1 + x) * s) := by
      have hneg_x : -|x| ≤ x := neg_abs_le x
      have hquad : 0 ≤ 2 * |x| + x + 2 * x * |x| := by
        have h1 : -2 * |x| ^ 2 ≤ 2 * x * |x| := by
          have := mul_le_mul_of_nonneg_right hneg_x (abs_nonneg x)
          nlinarith
        nlinarith [sq_nonneg |x|]
      have hx_nonneg : 0 ≤ |x| := abs_nonneg x
      nlinarith
    rw [abs_le]
    constructor
    · have hlog : Real.log (1 + s) ≤ Real.log ((1 + 2 * |x|) * (1 + (1 + x) * s)) :=
        Real.log_le_log (by linarith) hdown
      rw [Real.log_mul (by positivity) (by positivity)] at hlog
      linarith
    · have hlog : Real.log (1 + (1 + x) * s) ≤ Real.log ((1 + 2 * |x|) * (1 + s)) :=
        Real.log_le_log (by positivity) hup
      rw [Real.log_mul (by positivity) (by positivity)] at hlog
      linarith
  by_cases ht : 0 ≤ t
  · have h1xt : 0 ≤ (1 + x) * t := mul_nonneg h1x_pos.le ht
    simp only [logOddDistortion, h1xt, ht, ↓reduceIte]
    exact hkey t ht
  · push Not at ht
    have h1xt : ¬ 0 ≤ (1 + x) * t := not_le.mpr (mul_neg_of_pos_of_neg h1x_pos ht)
    have ht_not : ¬ 0 ≤ t := not_le.mpr ht
    simp only [logOddDistortion, h1xt, ht_not, ↓reduceIte]
    have hrew : -Real.log (1 - (1 + x) * t) - -Real.log (1 - t) =
        -(Real.log (1 + (1 + x) * (-t)) - Real.log (1 + (-t))) := by
      have h1 : 1 - (1 + x) * t = 1 + (1 + x) * (-t) := by ring
      have h2 : 1 - t = 1 + (-t) := by ring
      rw [h1, h2]; ring
    rw [hrew, abs_neg]
    exact hkey (-t) (by linarith)

/-- `logOddDistortion` is everywhere differentiable with derivative `1 / (1 + |u|)`. -/
theorem hasDerivAt_logOddDistortion (u : ℝ) :
    HasDerivAt logOddDistortion (1 / (1 + |u|)) u := by
  have hpos_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    simpa using h1.log (by linarith)
  have hneg_deriv : ∀ x : ℝ, x ≤ 0 → HasDerivAt (fun t ↦ -Real.log (1 - t)) (1 / (1 - x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 := (h1.log (by linarith)).neg
    convert h2 using 1
    field_simp [show (1 - x : ℝ) ≠ 0 by linarith]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h_eq : logOddDistortion =ᶠ[𝓝 u] fun t ↦ -Real.log (1 - t) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      simp [logOddDistortion, not_le.mpr ht]
    rw [abs_of_neg hu, ← sub_eq_add_neg]
    exact (hneg_deriv u hu.le).congr_of_eventuallyEq h_eq
  · have h_ic_pos : HasDerivWithinAt logOddDistortion (1 / (1 + |(0 : ℝ)|)) (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun t ↦ Real.log (1 + t)) (1 / (1 + |(0 : ℝ)|)) (Ici 0) 0 := by
        simpa using (hpos_deriv 0 le_rfl).hasDerivWithinAt
      exact hd.congr (fun t ht ↦ by simp [logOddDistortion, show 0 ≤ t from ht]) (by simp)
    have h_ic_neg : HasDerivWithinAt logOddDistortion (1 / (1 + |(0 : ℝ)|)) (Iic 0) 0 := by
      have hd : HasDerivWithinAt (fun t ↦ -Real.log (1 - t)) (1 / (1 + |(0 : ℝ)|)) (Iic 0) 0 := by
        simpa using (hneg_deriv 0 le_rfl).hasDerivWithinAt
      refine hd.congr (fun t ht ↦ ?_) (by simp)
      rcases eq_or_lt_of_le (show t ≤ 0 from ht) with rfl | hlt
      · simp
      · simp [logOddDistortion, not_le.mpr hlt]
    have hunion := h_ic_pos.union h_ic_neg
    rwa [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
  · have h_eq : logOddDistortion =ᶠ[𝓝 u] fun t ↦ Real.log (1 + t) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      simp [logOddDistortion, le_of_lt ht]
    rw [abs_of_pos hu]
    exact (hpos_deriv u hu.le).congr_of_eventuallyEq h_eq

/-- Right translation by `k` is `(1 + |k|)`-Lipschitz in `d_log(u, v) = |τ(u) - τ(v)|`,
proved via Cauchy's mean value theorem. -/
theorem logOddDistortion_right_add_lipschitz (k x y : ℝ) :
    |logOddDistortion (x + k) - logOddDistortion (y + k)| ≤
      (1 + |k|) * |logOddDistortion x - logOddDistortion y| := by
  have hordered : ∀ a b : ℝ, a < b →
      |logOddDistortion (b + k) - logOddDistortion (a + k)| ≤
        (1 + |k|) * |logOddDistortion b - logOddDistortion a| := by
    intro a b hab
    let f : ℝ → ℝ := fun t ↦ logOddDistortion (t + k)
    let g : ℝ → ℝ := logOddDistortion
    have hf_cont : ContinuousOn f (Icc a b) :=
      (logOddDistortionHomeomorphReal.continuous.comp
        (continuous_id.add continuous_const)).continuousOn
    have hg_cont : ContinuousOn g (Icc a b) :=
      logOddDistortionHomeomorphReal.continuous.continuousOn
    have hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (1 / (1 + |t + k|)) t := by
      intro t _
      have hd := (hasDerivAt_logOddDistortion (t + k)).comp t ((hasDerivAt_id t).add_const k)
      rwa [mul_one] at hd
    have hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g (1 / (1 + |t|)) t :=
      fun t _ ↦ hasDerivAt_logOddDistortion t
    rcases exists_ratio_hasDerivAt_eq_ratio_slope f (fun t ↦ 1 / (1 + |t + k|)) hab
        hf_cont hf_deriv g (fun t ↦ 1 / (1 + |t|)) hg_cont hg_deriv with ⟨c, _, hc⟩
    have hck_pos : 0 < 1 + |c + k| := by positivity
    have hc_pos : 0 < 1 + |c| := by positivity
    have hcross : (f b - f a) * (1 + |c + k|) = (g b - g a) * (1 + |c|) := by
      have hc' : (g b - g a) / (1 + |c + k|) = (f b - f a) / (1 + |c|) := by
        simpa only [mul_one_div] using hc
      rw [div_eq_div_iff hck_pos.ne' hc_pos.ne'] at hc'
      linarith
    have hbound_c : 1 + |c| ≤ (1 + |k|) * (1 + |c + k|) := by
      have htri : |c| ≤ |c + k| + |k| := by
        have := abs_sub (c + k) k
        simpa [add_sub_cancel_right] using this
      have hprod : 0 ≤ |k| * |c + k| := mul_nonneg (abs_nonneg k) (abs_nonneg (c + k))
      linarith [show (1 + |k|) * (1 + |c + k|) = 1 + |c + k| + |k| + |k| * |c + k| by ring]
    have habs_eq : |f b - f a| * (1 + |c + k|) = |g b - g a| * (1 + |c|) := by
      calc |f b - f a| * (1 + |c + k|)
          = |(f b - f a) * (1 + |c + k|)| := by
              rw [abs_mul, abs_of_pos hck_pos]
        _ = |(g b - g a) * (1 + |c|)| := congrArg abs hcross
        _ = |g b - g a| * (1 + |c|) := by rw [abs_mul, abs_of_pos hc_pos]
    have hmul_le : |f b - f a| * (1 + |c + k|) ≤
        ((1 + |k|) * |g b - g a|) * (1 + |c + k|) := by
      calc |f b - f a| * (1 + |c + k|)
          = |g b - g a| * (1 + |c|) := habs_eq
        _ ≤ |g b - g a| * ((1 + |k|) * (1 + |c + k|)) :=
            mul_le_mul_of_nonneg_left hbound_c (abs_nonneg _)
        _ = ((1 + |k|) * |g b - g a|) * (1 + |c + k|) := by ring
    exact le_of_mul_le_mul_right hmul_le hck_pos
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm (logOddDistortion (x + k)), abs_sub_comm (logOddDistortion x)]
    exact hordered x y hxy
  · simp
  · exact hordered y x hyx

end Distortions

/-! ### 2. Genuine Counterexample Carriers (`LogDistortedReal`, `LogStdComplex`) -/

section Carriers

/-- `ℝ` equipped with the non-invariant group metric
`d_log(u, v) = |logOddDistortion u - logOddDistortion v|`. -/
@[ext]
structure LogDistortedReal where
  /-- Underlying real coordinate. -/
  val : ℝ

instance : AddCommGroup LogDistortedReal where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

instance : Module ℝ LogDistortedReal where
  smul r x := ⟨r * x.val⟩
  one_smul x := by ext; exact one_mul _
  mul_smul r s x := by ext; exact mul_assoc _ _ _
  smul_zero r := by ext; exact mul_zero _
  smul_add r x y := by ext; exact mul_add _ _ _
  add_smul r s x := by ext; exact add_mul _ _ _
  zero_smul x := by ext; exact zero_mul _

@[simp] lemma LogDistortedReal.val_zero : (0 : LogDistortedReal).val = 0 := rfl
@[simp] lemma LogDistortedReal.val_add (x y : LogDistortedReal) :
    (x + y).val = x.val + y.val := rfl
@[simp] lemma LogDistortedReal.val_neg (x : LogDistortedReal) : (-x).val = -x.val := rfl
@[simp] lemma LogDistortedReal.val_sub (x y : LogDistortedReal) :
    (x - y).val = x.val - y.val := rfl
@[simp] lemma LogDistortedReal.val_smul (r : ℝ) (x : LogDistortedReal) :
    (r • x).val = r * x.val := rfl

instance : MetricSpace LogDistortedReal :=
  MetricSpace.induced (fun x : LogDistortedReal ↦ logOddDistortion x.val)
    (fun _ _ h ↦ LogDistortedReal.ext (logOddDistortion_strictMono.injective h)) inferInstance

lemma logDistortedReal_dist_eq (x y : LogDistortedReal) :
    dist x y = |logOddDistortion x.val - logOddDistortion y.val| := rfl

private lemma isInducing_logDistortedReal_distortion :
    Topology.IsInducing (fun x : LogDistortedReal ↦ logOddDistortion x.val) := ⟨rfl⟩

/-- Identity homeomorphism `LogDistortedReal ≃ₜ ℝ` showing `d_log` induces the Euclidean
topology. -/
def logDistortedRealHomeomorph : LogDistortedReal ≃ₜ ℝ where
  toFun x := x.val
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hcomp : (fun x : LogDistortedReal ↦ x.val) =
        logOddDistortionHomeomorphReal.symm ∘
          (fun x : LogDistortedReal ↦ logOddDistortion x.val) := by
      ext x; exact (expOddDistortion_logOddDistortion x.val).symm
    rw [hcomp]
    exact logOddDistortionHomeomorphReal.symm.continuous.comp
      isInducing_logDistortedReal_distortion.continuous
  continuous_invFun :=
    isInducing_logDistortedReal_distortion.continuous_iff.mpr
      logOddDistortionHomeomorphReal.continuous

instance : IsTopologicalAddGroup LogDistortedReal where
  continuous_add := logDistortedRealHomeomorph.isInducing.continuous_iff.mpr
    ((logDistortedRealHomeomorph.continuous.comp continuous_fst).add
      (logDistortedRealHomeomorph.continuous.comp continuous_snd))
  continuous_neg := logDistortedRealHomeomorph.isInducing.continuous_iff.mpr
    logDistortedRealHomeomorph.continuous.neg

instance : ContinuousSMul ℝ LogDistortedReal where
  continuous_smul := logDistortedRealHomeomorph.isInducing.continuous_iff.mpr
    (continuous_fst.mul (logDistortedRealHomeomorph.continuous.comp continuous_snd))

instance : LocallyCompactSpace LogDistortedReal :=
  logDistortedRealHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : IsAddDivisibleMetricGroup LogDistortedReal where
  div x n := ⟨DivisibleBy.div x.val n⟩
  div_zero x := by ext; exact DivisibleBy.div_zero x.val
  div_cancel {n} x hn := by ext; exact DivisibleBy.div_cancel x.val hn
  div_unique {n} g x hn hnx := by
    ext
    exact IsAddDivisibleMetricGroup.div_unique g.val x.val hn (congrArg LogDistortedReal.val hnx)
  tendsto_div_zero x :=
    logDistortedRealHomeomorph.isInducing.tendsto_nhds_iff.mpr
      (by simpa [Function.comp_def, logDistortedRealHomeomorph] using
        IsAddDivisibleMetricGroup.tendsto_div_zero x.val)

instance : IsAddGroupMetric LogDistortedReal where
  dist_add_zero_le x y := logOddDistortion_dist_add_zero_le x.val y.val
  exists_right_add_lipschitz k :=
    ⟨1 + |k.val|, by positivity, fun x y ↦ logOddDistortion_right_add_lipschitz k.val x.val y.val⟩

/-- `ℂ` equipped with the product metric `max (d_log(Re z₁, Re z₂)) |Im z₁ - Im z₂|`, which
satisfies both `IsAddGroupMetric` axioms and induces the Euclidean `ℂ`-vector space topology,
yet fails uniform continuity of scalar multiplication by `Complex.I`. -/
@[ext]
structure LogStdComplex where
  /-- Underlying complex coordinate. -/
  val : ℂ

instance : AddCommGroup LogStdComplex where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

instance : Module ℂ LogStdComplex where
  smul c x := ⟨c * x.val⟩
  one_smul x := by ext; exact one_mul _
  mul_smul c d x := by ext; exact mul_assoc _ _ _
  smul_zero c := by ext; exact mul_zero _
  smul_add c x y := by ext; exact mul_add _ _ _
  add_smul c d x := by ext; exact add_mul _ _ _
  zero_smul x := by ext; exact zero_mul _

@[simp] lemma LogStdComplex.val_zero : (0 : LogStdComplex).val = 0 := rfl
@[simp] lemma LogStdComplex.val_add (x y : LogStdComplex) : (x + y).val = x.val + y.val := rfl
@[simp] lemma LogStdComplex.val_neg (x : LogStdComplex) : (-x).val = -x.val := rfl
@[simp] lemma LogStdComplex.val_sub (x y : LogStdComplex) : (x - y).val = x.val - y.val := rfl
@[simp] lemma LogStdComplex.val_smul (c : ℂ) (x : LogStdComplex) : (c • x).val = c * x.val := rfl

instance : MetricSpace LogStdComplex :=
  MetricSpace.induced (fun z : LogStdComplex ↦ ((⟨z.val.re⟩ : LogDistortedReal), z.val.im))
    (fun z₁ z₂ h ↦ by
      have hre : z₁.val.re = z₂.val.re := congrArg LogDistortedReal.val (Prod.mk.inj h).1
      have him : z₁.val.im = z₂.val.im := (Prod.mk.inj h).2
      exact LogStdComplex.ext (Complex.ext hre him)) inferInstance

lemma logStdComplex_dist_eq (z₁ z₂ : LogStdComplex) :
    dist z₁ z₂ = max (dist (⟨z₁.val.re⟩ : LogDistortedReal) ⟨z₂.val.re⟩) (dist z₁.val.im z₂.val.im)
      :=
  rfl

private lemma isInducing_logStdComplex_prod :
    Topology.IsInducing (fun z : LogStdComplex ↦ ((⟨z.val.re⟩ : LogDistortedReal), z.val.im)) :=
  ⟨rfl⟩

/-- Identity homeomorphism `LogStdComplex ≃ₜ ℂ` showing the induced metric gives the Euclidean
topology on `ℂ`. -/
def logStdComplexHomeomorph : LogStdComplex ≃ₜ ℂ where
  toFun z := z.val
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hcomp : (fun z : LogStdComplex ↦ z.val) =
        Complex.equivRealProdCLM.symm ∘
          (logDistortedRealHomeomorph.prodCongr (Homeomorph.refl ℝ)) ∘
          (fun z : LogStdComplex ↦ ((⟨z.val.re⟩ : LogDistortedReal), z.val.im)) := by
      ext z; rfl
    rw [hcomp]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((logDistortedRealHomeomorph.prodCongr (Homeomorph.refl ℝ)).continuous.comp
        isInducing_logStdComplex_prod.continuous)
  continuous_invFun :=
    isInducing_logStdComplex_prod.continuous_iff.mpr
      ((logDistortedRealHomeomorph.symm.continuous.comp Complex.continuous_re).prodMk
        Complex.continuous_im)

instance : IsTopologicalAddGroup LogStdComplex where
  continuous_add := logStdComplexHomeomorph.isInducing.continuous_iff.mpr
    ((logStdComplexHomeomorph.continuous.comp continuous_fst).add
      (logStdComplexHomeomorph.continuous.comp continuous_snd))
  continuous_neg := logStdComplexHomeomorph.isInducing.continuous_iff.mpr
    logStdComplexHomeomorph.continuous.neg

instance : ContinuousSMul ℂ LogStdComplex where
  continuous_smul := logStdComplexHomeomorph.isInducing.continuous_iff.mpr
    (continuous_fst.mul (logStdComplexHomeomorph.continuous.comp continuous_snd))

instance : LocallyCompactSpace LogStdComplex :=
  logStdComplexHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : IsAddDivisibleMetricGroup LogStdComplex where
  div z n := ⟨DivisibleBy.div z.val n⟩
  div_zero z := by ext; exact DivisibleBy.div_zero z.val
  div_cancel {n} z hn := by ext; exact DivisibleBy.div_cancel z.val hn
  div_unique {n} g z hn hnz := by
    ext
    exact IsAddDivisibleMetricGroup.div_unique g.val z.val hn (congrArg LogStdComplex.val hnz)
  tendsto_div_zero z :=
    logStdComplexHomeomorph.isInducing.tendsto_nhds_iff.mpr
      (by simpa [Function.comp_def, logStdComplexHomeomorph] using
        IsAddDivisibleMetricGroup.tendsto_div_zero z.val)

instance : IsAddGroupMetric LogStdComplex where
  dist_add_zero_le z₁ z₂ := by
    rw [logStdComplex_dist_eq]
    refine max_le ?_ ?_
    · have hre : (⟨(z₁ + z₂).val.re⟩ : LogDistortedReal) =
          (⟨z₁.val.re⟩ : LogDistortedReal) + ⟨z₂.val.re⟩ := by ext; simp
      rw [hre]
      have h1 : dist (⟨z₁.val.re⟩ : LogDistortedReal) 0 ≤ dist z₁ 0 := le_max_left _ _
      have h2 : dist (⟨z₂.val.re⟩ : LogDistortedReal) 0 ≤ dist z₂ 0 := le_max_left _ _
      calc dist ((⟨z₁.val.re⟩ : LogDistortedReal) + ⟨z₂.val.re⟩) 0
          ≤ dist (⟨z₁.val.re⟩ : LogDistortedReal) 0 * dist (⟨z₂.val.re⟩ : LogDistortedReal) 0 +
              dist (⟨z₁.val.re⟩ : LogDistortedReal) 0 + dist (⟨z₂.val.re⟩ : LogDistortedReal) 0 :=
            IsAddGroupMetric.dist_add_zero_le _ _
        _ ≤ dist z₁ 0 * dist z₂ 0 + dist z₁ 0 + dist z₂ 0 := by
            nlinarith [dist_nonneg (x := (⟨z₁.val.re⟩ : LogDistortedReal)) (y := 0),
              dist_nonneg (x := (⟨z₂.val.re⟩ : LogDistortedReal)) (y := 0)]
    · have him : (z₁ + z₂).val.im = z₁.val.im + z₂.val.im := rfl
      rw [him]
      have h1 : dist z₁.val.im 0 ≤ dist z₁ 0 := le_max_right _ _
      have h2 : dist z₂.val.im 0 ≤ dist z₂ 0 := le_max_right _ _
      calc dist (z₁.val.im + z₂.val.im) 0
          ≤ dist z₁.val.im 0 * dist z₂.val.im 0 + dist z₁.val.im 0 + dist z₂.val.im 0 :=
            IsAddGroupMetric.dist_add_zero_le _ _
        _ ≤ dist z₁ 0 * dist z₂ 0 + dist z₁ 0 + dist z₂ 0 := by
            nlinarith [dist_nonneg (x := z₁.val.im) (y := 0),
              dist_nonneg (x := z₂.val.im) (y := 0)]
  exists_right_add_lipschitz k := by
    refine ⟨1 + |k.val.re|, by positivity, fun z₁ z₂ ↦ ?_⟩
    rw [logStdComplex_dist_eq]
    refine max_le ?_ ?_
    · calc dist (⟨(z₁ + k).val.re⟩ : LogDistortedReal) ⟨(z₂ + k).val.re⟩
          = |logOddDistortion (z₁.val.re + k.val.re) - logOddDistortion (z₂.val.re + k.val.re)| :=
            rfl
        _ ≤ (1 + |k.val.re|) * |logOddDistortion z₁.val.re - logOddDistortion z₂.val.re| :=
            logOddDistortion_right_add_lipschitz k.val.re z₁.val.re z₂.val.re
        _ ≤ (1 + |k.val.re|) * dist z₁ z₂ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have him : dist (z₁ + k).val.im (z₂ + k).val.im = dist z₁.val.im z₂.val.im := by
        simp [Real.dist_eq]
      rw [him]
      have h1 : 1 ≤ 1 + |k.val.re| := by linarith [abs_nonneg k.val.re]
      calc dist z₁.val.im z₂.val.im
          ≤ dist z₁ z₂ := le_max_right _ _
        _ ≤ (1 + |k.val.re|) * dist z₁ z₂ := le_mul_of_one_le_left dist_nonneg h1

instance : Nontrivial LogDistortedReal where
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h ↦ by
    have : (0 : ℝ) = 1 := congrArg LogDistortedReal.val h
    norm_num at this⟩

instance : Nontrivial LogStdComplex where
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h ↦ by
    have : (0 : ℂ) = 1 := congrArg LogStdComplex.val h
    norm_num at this⟩

/-- Non-vacuity witness confirming that `LogDistortedReal` (over `ℝ`) and `LogStdComplex`
(over `ℂ`) satisfy all standing topological vector space, locally compact, divisible metric
group, group metric, and nontriviality hypotheses. -/
theorem counterexampleCarriers_nonvacuous :
    Nonempty (AddCommGroup LogDistortedReal) ∧
    Nonempty (MetricSpace LogDistortedReal) ∧
    Nonempty (IsTopologicalAddGroup LogDistortedReal) ∧
    Nonempty (LocallyCompactSpace LogDistortedReal) ∧
    Nonempty (IsAddDivisibleMetricGroup LogDistortedReal) ∧
    Nonempty (IsAddGroupMetric LogDistortedReal) ∧
    Nonempty (Module ℝ LogDistortedReal) ∧
    Nonempty (ContinuousSMul ℝ LogDistortedReal) ∧
    Nonempty (Nontrivial LogDistortedReal) ∧
    Nonempty (AddCommGroup LogStdComplex) ∧
    Nonempty (MetricSpace LogStdComplex) ∧
    Nonempty (IsTopologicalAddGroup LogStdComplex) ∧
    Nonempty (LocallyCompactSpace LogStdComplex) ∧
    Nonempty (IsAddDivisibleMetricGroup LogStdComplex) ∧
    Nonempty (IsAddGroupMetric LogStdComplex) ∧
    Nonempty (Module ℂ LogStdComplex) ∧
    Nonempty (ContinuousSMul ℂ LogStdComplex) ∧
    Nonempty (Nontrivial LogStdComplex) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

end Carriers

/-! ### 3. Full-Hypothesis Disproofs of Refuted Source Claims (Theorem 2.7 / `\label{thm1}`,
Definition 3.2 Remark on `(S^1, ·)`, Theorem 4.2 / `\label{thm7}`, Theorem 4.3 / `\label{thm8}`,
Theorem 4.4 / `\label{thm9}`) -/

section Disproofs

/-- Real scalar multiplication `t ↦ x * t` as an element of `ℝ →ₜ+ ℝ`. -/
@[expose] def realMulAddHom (x : ℝ) : ℝ →ₜ+ ℝ where
  toFun t := x * t
  map_zero' := mul_zero x
  map_add' t₁ t₂ := mul_add x t₁ t₂
  continuous_toFun := continuous_const.mul continuous_id

@[simp] lemma realMulAddHom_apply (x t : ℝ) : realMulAddHom x t = x * t := rfl

/-- Additive counterexample showing pointwise convergence does not imply convergence in
`boundedSupAddDist` on locally compact metric additive groups: on `G = H = ℝ`,
`φ x := realMulAddHom x` converges pointwise to `φ 0` at every `t : ℝ`, yet
`boundedSupAddDist (φ x) (φ 0) = 1` for all `x ≠ 0`, so `φ` is discontinuous at `0`. -/
theorem counterexample_thm1 :
    (∀ t : ℝ, Tendsto (fun x : ℝ ↦ realMulAddHom x t) (𝓝 0) (𝓝 (realMulAddHom 0 t))) ∧
    (∀ x : ℝ, x ≠ 0 → boundedSupAddDist (realMulAddHom x) (realMulAddHom 0) = 1) ∧
    ¬ ContinuousAt realMulAddHom 0 := by
  refine ⟨fun t ↦ ?_, fun x hx ↦ ?_, fun hcont ↦ ?_⟩
  · simp only [realMulAddHom_apply, zero_mul]
    have h0 : Tendsto (fun x : ℝ ↦ x * t) (𝓝 0) (𝓝 (0 * t)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rwa [zero_mul] at h0
  · apply le_antisymm (boundedSupAddDist_le_one _ _)
    have habs_pos : 0 < |x| := abs_pos.mpr hx
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let r : ℝ := max (1 / ε) 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hr_ge : 1 / ε ≤ r := le_max_left _ _
    let t : ℝ := r / |x|
    have hdist_eq : dist (realMulAddHom x t) (realMulAddHom 0 t) = r := by
      simp only [realMulAddHom_apply, zero_mul, Real.dist_eq, sub_zero, abs_mul]
      rw [abs_of_pos (div_pos hr_pos habs_pos), mul_div_cancel₀ r habs_pos.ne']
    have hle_sup : boundedRatio r ≤ boundedSupAddDist (realMulAddHom x) (realMulAddHom 0) := by
      rw [← hdist_eq]
      exact boundedRatio_dist_le_boundedSupAddDist (realMulAddHom x) (realMulAddHom 0) t
    have h1_le := one_le_boundedRatio_add hr_pos hε hr_ge
    linarith
  · have hnhds := Metric.tendsto_nhds.mp hcont.tendsto (1 / 2) (by norm_num)
    rcases Metric.nhds_basis_ball.eventually_iff.mp hnhds with ⟨δ, hδ_pos, hδ⟩
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hlt := hδ hmem
    have hne : δ / 2 ≠ 0 := by positivity
    have heq : boundedSupAddDist (realMulAddHom (δ / 2)) (realMulAddHom 0) = 1 := by
      apply le_antisymm (boundedSupAddDist_le_one _ _)
      have habs_pos : 0 < |δ / 2| := abs_pos.mpr hne
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let r : ℝ := max (1 / ε) 1
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hr_ge : 1 / ε ≤ r := le_max_left _ _
      let t : ℝ := r / |δ / 2|
      have hdist_eq : dist (realMulAddHom (δ / 2) t) (realMulAddHom 0 t) = r := by
        simp only [realMulAddHom_apply, zero_mul, Real.dist_eq, sub_zero, abs_mul]
        rw [abs_of_pos (div_pos hr_pos habs_pos), mul_div_cancel₀ r habs_pos.ne']
      have hle_sup : boundedRatio r ≤
          boundedSupAddDist (realMulAddHom (δ / 2)) (realMulAddHom 0) := by
        rw [← hdist_eq]
        exact boundedRatio_dist_le_boundedSupAddDist (realMulAddHom (δ / 2)) (realMulAddHom 0) t
      have h1_le := one_le_boundedRatio_add hr_pos hε hr_ge
      linarith
    change boundedSupAddDist (realMulAddHom (δ / 2)) (realMulAddHom 0) < 1 / 2 at hlt
    linarith

/-- Full-hypothesis additive disproof showing pointwise convergence for all `t : G` does not
imply continuity into `(G →ₜ+ H, boundedSupAddDist)` on locally compact metric additive
groups. -/
theorem not_thm1_add :
    ¬ ∀ (G H : Type) [AddCommGroup G] [MetricSpace G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [IsAddGroupMetric G]
      [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H] [IsAddGroupMetric H]
      (φ : G → (G →ₜ+ H)) (a : G),
      (∀ t : G, Tendsto (fun x ↦ φ x t) (𝓝 a) (𝓝 (φ a t))) → ContinuousAt φ a := by
  intro h
  exact counterexample_thm1.2.2 (h ℝ ℝ realMulAddHom 0 counterexample_thm1.1)

/-- Full-hypothesis additive disproof showing pointwise convergence at a fixed `t : G` does not
imply continuity into `(G →ₜ+ H, boundedSupAddDist)` on locally compact metric additive
groups. -/
theorem not_thm1_add_fixed_t :
    ¬ ∀ (G H : Type) [AddCommGroup G] [MetricSpace G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [IsAddGroupMetric G]
      [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H] [IsAddGroupMetric H]
      (φ : G → (G →ₜ+ H)) (a t : G),
      Tendsto (fun x ↦ φ x t) (𝓝 a) (𝓝 (φ a t)) → ContinuousAt φ a := by
  intro h
  exact counterexample_thm1.2.2 (h ℝ ℝ realMulAddHom 0 0 (counterexample_thm1.1 0))

/-- Multiplicative power homomorphism `t ↦ ofAdd (toAdd x * toAdd t)` on `Multiplicative ℝ`. -/
@[expose] def mulRealPowHom (x : Multiplicative ℝ) : Multiplicative ℝ →ₜ* Multiplicative ℝ where
  toFun t := Multiplicative.ofAdd (Multiplicative.toAdd x * Multiplicative.toAdd t)
  map_one' := by simp
  map_mul' t₁ t₂ := by
    apply Multiplicative.toAdd.injective
    simp [mul_add]
  continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)

@[simp] lemma mulRealPowHom_apply (x t : Multiplicative ℝ) :
    mulRealPowHom x t = Multiplicative.ofAdd (Multiplicative.toAdd x * Multiplicative.toAdd t) :=
      rfl

private lemma boundedSupDist_mulRealPowHom_eq (x : Multiplicative ℝ) :
    boundedSupDist (mulRealPowHom x) (mulRealPowHom 1) =
      boundedSupAddDist (realMulAddHom (Multiplicative.toAdd x)) (realMulAddHom 0) := by
  simp only [boundedSupDist, boundedSupAddDist]
  have hcongr : ∀ t : Multiplicative ℝ,
      boundedRatio (dist (mulRealPowHom x t) (mulRealPowHom 1 t)) =
        boundedRatio (dist (realMulAddHom (Multiplicative.toAdd x) (Multiplicative.toAdd t))
          (realMulAddHom 0 (Multiplicative.toAdd t))) := fun _ ↦ rfl
  simp_rw [hcongr]
  exact Multiplicative.toAdd.surjective.iSup_congr _ fun _ ↦ rfl

/-- Multiplicative counterexample on `Multiplicative ℝ` showing pointwise convergence does not
imply continuity into `(G →ₜ* H, boundedSupDist)`. -/
theorem counterexample_thm1_mul :
    (∀ t : Multiplicative ℝ,
      Tendsto (fun x : Multiplicative ℝ ↦ mulRealPowHom x t)
        (𝓝 1) (𝓝 (mulRealPowHom 1 t))) ∧
    (∀ x : Multiplicative ℝ, x ≠ 1 →
      boundedSupDist (mulRealPowHom x) (mulRealPowHom 1) = 1) ∧
    ¬ ContinuousAt mulRealPowHom 1 := by
  refine ⟨fun t ↦ ?_, fun x hx ↦ ?_, fun hcont ↦ ?_⟩
  · have hadd := counterexample_thm1.1 (Multiplicative.toAdd t)
    have hcomp := (continuous_ofAdd.tendsto _).comp (hadd.comp (continuous_toAdd.tendsto 1))
    simpa [Function.comp_def] using hcomp
  · rw [boundedSupDist_mulRealPowHom_eq]
    have hx0 : Multiplicative.toAdd x ≠ 0 := fun h ↦ hx (Multiplicative.toAdd.injective h)
    exact counterexample_thm1.2.1 (Multiplicative.toAdd x) hx0
  · apply counterexample_thm1.2.2
    rw [Metric.continuousAt_iff] at hcont ⊢
    intro ε hε
    rcases hcont ε hε with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
    have hmul : dist (Multiplicative.ofAdd u) (1 : Multiplicative ℝ) < δ := hu
    have hdist := hδ hmul
    change boundedSupDist (mulRealPowHom (Multiplicative.ofAdd u)) (mulRealPowHom 1) < ε at hdist
    rwa [boundedSupDist_mulRealPowHom_eq, toAdd_ofAdd] at hdist

/-- Full-hypothesis multiplicative disproof showing pointwise convergence for all `t : G` does
not imply continuity into `(G →ₜ* H, boundedSupDist)` on locally compact metric groups. -/
theorem not_thm1_mul :
    ¬ ∀ (G H : Type) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [IsGroupMetric G]
      [CommGroup H] [MetricSpace H] [IsTopologicalGroup H] [IsGroupMetric H]
      (φ : G → (G →ₜ* H)) (a : G),
      (∀ t : G, Tendsto (fun x ↦ φ x t) (𝓝 a) (𝓝 (φ a t))) → ContinuousAt φ a := by
  intro h
  exact counterexample_thm1_mul.2.2
    (h (Multiplicative ℝ) (Multiplicative ℝ) mulRealPowHom 1 counterexample_thm1_mul.1)

/-- Full-hypothesis multiplicative disproof showing pointwise convergence at a fixed `t : G` does
not imply continuity into `(G →ₜ* H, boundedSupDist)` on locally compact metric groups. -/
theorem not_thm1_mul_fixed_t :
    ¬ ∀ (G H : Type) [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [IsGroupMetric G]
      [CommGroup H] [MetricSpace H] [IsTopologicalGroup H] [IsGroupMetric H]
      (φ : G → (G →ₜ* H)) (a t : G),
      Tendsto (fun x ↦ φ x t) (𝓝 a) (𝓝 (φ a t)) → ContinuousAt φ a := by
  intro h
  exact counterexample_thm1_mul.2.2
    (h (Multiplicative ℝ) (Multiplicative ℝ) mulRealPowHom 1 1 (counterexample_thm1_mul.1 1))

/-- Disproof showing `(S^1, ·)` (`Circle`) does NOT have unique `n`-th roots for all `n ≠ 0`,
since `(-1)^2 = 1 = 1^2` and `-1 ≠ 1`. -/
theorem not_unique_root_circle :
    ¬ (∀ (g : Circle) (n : ℕ), n ≠ 0 → ∃! x : Circle, x ^ n = g) := by
  intro h
  rcases h 1 2 (by norm_num) with ⟨x, _, hx_uniq⟩
  have h1 : (1 : Circle) = x := hx_uniq 1 (one_pow 2)
  have hm1 : (-1 : Circle) = x := hx_uniq (-1) neg_one_sq
  have heq : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val (hm1.trans h1.symm)
  norm_num at heq

/-- Consequently, `Circle` cannot carry any `IsDivisibleMetricGroup` instance. -/
theorem isEmpty_isDivisibleMetricGroup_circle : IsEmpty (IsDivisibleMetricGroup Circle) := by
  refine ⟨fun inst ↦ not_unique_root_circle fun g n hn ↦ ?_⟩
  let : RootableBy Circle ℕ := inst.toRootableBy
  exact ⟨RootableBy.root g n, RootableBy.root_cancel g hn, fun y hy ↦ inst.root_unique g y hn hy⟩

/-- Counterexample on `LogDistortedReal` without right-invariance: `φ_f(x)[t] = (1 + x) * t`
and `φ_g(x)[t] = -t` converge to `φ_f(0)` and `φ_g(0)` in `boundedSupAddDist`, while
`(φ_f(x) + φ_g(x))[t] = x * t` stays at distance `1` from `0` for all `x ≠ 0`. -/
theorem counterexample_thm7_non_invariant_group_metric :
    Tendsto
      (fun x : ℝ ↦ ⨆ t : ℝ, boundedRatio |logOddDistortion ((1 + x) * t) - logOddDistortion t|)
      (𝓝 0) (𝓝 0) ∧
    ∀ x : ℝ, x ≠ 0 →
      (⨆ t : ℝ, boundedRatio
        |logOddDistortion ((1 + x) * t + (-1 * t)) -
          logOddDistortion ((1 + 0) * t + (-1 * t))|) = 1 := by
  constructor
  · have hlog_cont : ContinuousAt (fun x : ℝ ↦ Real.log (1 + 2 * |x|)) 0 := by
      have hinner : Continuous (fun x : ℝ ↦ 1 + 2 * |x|) :=
        continuous_const.add (continuous_const.mul continuous_abs)
      exact (Real.continuousAt_log (by norm_num)).comp hinner.continuousAt
    rw [ContinuousAt, abs_zero, mul_zero, add_zero, Real.log_one] at hlog_cont
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_cont ?_ ?_
    · refine Eventually.of_forall fun x ↦ ?_
      exact le_ciSup_of_le ⟨1, by rintro _ ⟨t, rfl⟩; exact boundedRatio_le_one (abs_nonneg _)⟩
        (0 : ℝ) (boundedRatio_nonneg (abs_nonneg _))
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      refine ciSup_le fun t ↦ ?_
      calc boundedRatio |logOddDistortion ((1 + x) * t) - logOddDistortion t|
          ≤ boundedRatio (Real.log (1 + 2 * |x|)) :=
            boundedRatio_mono (abs_nonneg _) (logOddDistortion_uniform_scale hx.le)
        _ ≤ Real.log (1 + 2 * |x|) := by
            have hlog_nn : 0 ≤ Real.log (1 + 2 * |x|) :=
              Real.log_nonneg (by linarith [abs_nonneg x])
            exact div_le_self hlog_nn (by linarith)
  · intro x hx
    have hsimp : ∀ t : ℝ,
        |logOddDistortion ((1 + x) * t + (-1 * t)) - logOddDistortion ((1 + 0) * t + (-1 * t))| =
          Real.log (1 + |x * t|) := by
      intro t
      have h1 : (1 + x) * t + (-1 * t) = x * t := by ring
      have h2 : (1 + (0 : ℝ)) * t + (-1 * t) = 0 := by ring
      rw [h1, h2, logOddDistortion_zero, sub_zero, abs_logOddDistortion]
    simp_rw [hsimp]
    apply le_antisymm
    · exact ciSup_le fun t ↦
        boundedRatio_le_one (Real.log_nonneg (by linarith [abs_nonneg (x * t)]))
    · have habs_pos : 0 < |x| := abs_pos.mpr hx
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let r : ℝ := max (1 / ε) 1
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hr_ge : 1 / ε ≤ r := le_max_left _ _
      let t : ℝ := (Real.exp r - 1) / |x|
      have ht_nonneg : 0 ≤ t := div_nonneg (by linarith [Real.one_le_exp hr_pos.le]) habs_pos.le
      have hlog_eq : Real.log (1 + |x * t|) = r := by
        rw [abs_mul, abs_of_nonneg ht_nonneg, mul_div_cancel₀ _ habs_pos.ne', add_sub_cancel,
          Real.log_exp]
      have hle_sup : boundedRatio r ≤ ⨆ s : ℝ, boundedRatio (Real.log (1 + |x * s|)) := by
        rw [← hlog_eq]
        have hbdd : BddAbove (range fun s : ℝ ↦ boundedRatio (Real.log (1 + |x * s|))) :=
          ⟨1, by
            rintro _ ⟨s, rfl⟩
            exact boundedRatio_le_one (Real.log_nonneg (by linarith [abs_nonneg (x * s)]))⟩
        exact le_ciSup hbdd t
      have h1_le := one_le_boundedRatio_add hr_pos hε hr_ge
      linarith

private lemma continuousAddMonoidHom_real_apply (ψ : ℝ →ₜ+ ℝ) (u : ℝ) : ψ u = u * ψ 1 := by
  have hlin : (ψ.toAddMonoidHom.toRealLinearMap ψ.continuous) (u • (1 : ℝ)) =
      u • (ψ.toAddMonoidHom.toRealLinearMap ψ.continuous) 1 :=
    (ψ.toAddMonoidHom.toRealLinearMap ψ.continuous).map_smul u 1
  simpa [smul_eq_mul] using hlin

private lemma tendsto_zero_seq_in_nhds {V : Set ℝ} (hV : V ∈ 𝓝 (0 : ℝ)) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ ∀ n : ℕ, s n ≠ 0 ∧ s n ∈ V := by
  rcases Metric.nhds_basis_ball.mem_iff.mp hV with ⟨δ, hδ_pos, hδ⟩
  refine ⟨fun n : ℕ ↦ min (δ / 2) (1 / ((n : ℝ) + 1)), ?_, fun n ↦ ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmin : Tendsto (fun n : ℕ ↦ min (δ / 2) (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (min (δ / 2) 0)) := tendsto_const_nhds.min h1
    rwa [min_eq_right (by positivity)] at hmin
  · have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hs_pos : 0 < min (δ / 2) (1 / ((n : ℝ) + 1)) := lt_min (by positivity) hn_pos
    refine ⟨hs_pos.ne', hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

private lemma not_continuousAt_zero_of_seq_dist_one {H : Type*} [MetricSpace H]
    (φ : ℝ → H) (s : ℕ → ℝ) (hs_tend : Tendsto s atTop (𝓝 0))
    (hs_dist : ∀ n : ℕ, dist (φ (s n)) (φ 0) = 1) : ¬ ContinuousAt φ 0 := by
  intro hcont
  have hlim : Tendsto (fun n : ℕ ↦ dist (φ (s n)) (φ 0)) atTop (𝓝 (dist (φ 0) (φ 0))) :=
    (hcont.tendsto.comp hs_tend).dist tendsto_const_nhds
  rw [dist_self] at hlim
  simp_rw [hs_dist] at hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
  norm_num at h10

private def fLogReal (x : ℝ) : LogDistortedReal := ⟨x + x ^ 2⟩

private def fLogRealSlope (x : ℝ) : ℝ →ₜ+ LogDistortedReal where
  toFun t := ⟨(1 + x) * t⟩
  map_zero' := by ext; simp
  map_add' t₁ t₂ := by ext; simp; ring
  continuous_toFun :=
    logDistortedRealHomeomorph.symm.continuous.comp (continuous_const.mul continuous_id)

private lemma fLogReal_differentiableAt_zero : AddGroupDifferentiableAt fLogReal 0 := by
  refine ⟨fLogRealSlope 0, Set.univ, fLogRealSlope, univ_mem, ?_, rfl, fun x _ ↦ ?_⟩
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have htend := Metric.tendsto_nhds.mp counterexample_thm7_non_invariant_group_metric.1 ε hε
    rcases Metric.nhds_basis_ball.eventually_iff.mp htend with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hdist_eq : dist (fLogRealSlope x) (fLogRealSlope 0) =
        ⨆ t : ℝ, boundedRatio |logOddDistortion ((1 + x) * t) - logOddDistortion t| := by
      change boundedSupAddDist (fLogRealSlope x) (fLogRealSlope 0) = _
      simp only [boundedSupAddDist]
      congr 1; ext t; congr 1
      have h1 : (fLogRealSlope x t).val = (1 + x) * t := rfl
      have h0 : (fLogRealSlope 0 t).val = t := by
        change (1 + (0 : ℝ)) * t = t
        ring
      rw [logDistortedReal_dist_eq, h1, h0]
    have hball :
        |(⨆ t : ℝ, boundedRatio |logOddDistortion ((1 + x) * t) - logOddDistortion t|)| < ε := by
      simpa [Real.dist_eq] using hδ hx
    rw [hdist_eq]
    exact lt_of_le_of_lt (le_abs_self _) hball
  · ext
    change (x + x ^ 2) - (0 + 0 ^ 2) = (1 + x) * (x - 0)
    ring

/-- Full-hypothesis disproof of additive Carathéodory differentiability of sums without
right-invariance: on `G = ℝ`, `H = LogDistortedReal`, `a = 0`, `f(x) = ⟨x + x^2⟩` and
`g(x) = ⟨-x⟩` are both additively Carathéodory differentiable at `0`, yet `f + g` is not. -/
theorem not_thm7 :
    ¬ ∀ (G H : Type) [AddCommGroup G] [MetricSpace G] [IsTopologicalAddGroup G]
      [IsAddDivisibleMetricGroup G] [IsAddGroupMetric G]
      [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H] [IsAddGroupMetric H]
      (f g : G → H) (a : G),
      AddGroupDifferentiableAt f a → AddGroupDifferentiableAt g a →
      AddGroupDifferentiableAt (fun x ↦ f x + g x) a := by
  intro hthm7
  let g : ℝ → LogDistortedReal := fun x ↦ ⟨-x⟩
  let ψg : ℝ →ₜ+ LogDistortedReal :=
    { toFun := fun t ↦ ⟨-t⟩
      map_zero' := by ext; simp
      map_add' := fun t₁ t₂ ↦ by ext; simp; ring
      continuous_toFun := logDistortedRealHomeomorph.symm.continuous.comp continuous_neg }
  have hg_diff : AddGroupDifferentiableAt g 0 :=
    ⟨ψg, Set.univ, fun _ ↦ ψg, univ_mem, continuousAt_const, rfl, fun x _ ↦ by
      ext; change (-x) - (-0) = -(x - 0); ring⟩
  rcases hthm7 ℝ LogDistortedReal fLogReal g 0 fLogReal_differentiableAt_zero hg_diff with
    ⟨_, V, φ, hV, hφ_cont, _, hfac⟩
  have hval_lin : ∀ (x u : ℝ), (φ x u).val = u * (φ x 1).val := by
    intro x u
    let ψx : ℝ →ₜ+ ℝ :=
      { toFun := fun t ↦ (φ x t).val
        map_zero' := by simp
        map_add' := fun t₁ t₂ ↦ by simp
        continuous_toFun := logDistortedRealHomeomorph.continuous.comp (φ x).continuous }
    exact continuousAddMonoidHom_real_apply ψx u
  have h_one_eq : ∀ x ∈ V, x ≠ 0 → (φ x 1).val = x := by
    intro x hxV hx0
    have hfx := congrArg LogDistortedReal.val (hfac x hxV)
    simp only [fLogReal, g, LogDistortedReal.val_sub, LogDistortedReal.val_add, add_zero,
      zero_pow (by norm_num : 2 ≠ 0), neg_zero, sub_zero] at hfx
    rw [hval_lin x x] at hfx
    have hmul : x * (φ x 1).val = x * x := by linarith
    exact mul_left_cancel₀ hx0 hmul
  rcases tendsto_zero_seq_in_nhds hV with ⟨s, hs_tend, hs_prop⟩
  have hφ0_one : (φ 0 1).val = 0 := by
    have hev : Tendsto (fun x : ℝ ↦ (φ x 1).val) (𝓝 0) (𝓝 (φ 0 1).val) :=
      (logDistortedRealHomeomorph.continuous.comp
        (continuous_eval_boundedSupAddDist 1)).continuousAt.tendsto.comp hφ_cont.tendsto
    have hseq_lim : Tendsto (fun n : ℕ ↦ (φ (s n) 1).val) atTop (𝓝 (φ 0 1).val) :=
      hev.comp hs_tend
    have hseq_eq : (fun n : ℕ ↦ (φ (s n) 1).val) = s := by
      ext n
      exact h_one_eq (s n) (hs_prop n).2 (hs_prop n).1
    rw [hseq_eq] at hseq_lim
    exact tendsto_nhds_unique hseq_lim hs_tend
  have hdist1 : ∀ x ∈ V, x ≠ 0 → dist (φ x) (φ 0) = 1 := by
    intro x hxV hx0
    have hcongr : ∀ u : ℝ,
        boundedRatio (dist (φ x u) (φ 0 u)) =
          boundedRatio
            |logOddDistortion ((1 + x) * u + (-1 * u)) -
              logOddDistortion ((1 + 0) * u + (-1 * u))| := by
      intro u
      have h1 : (φ x u).val = (1 + x) * u + (-1 * u) := by
        rw [hval_lin x u, h_one_eq x hxV hx0]; ring
      have h0 : (φ 0 u).val = (1 + (0 : ℝ)) * u + (-1 * u) := by
        rw [hval_lin 0 u, hφ0_one]; ring
      rw [logDistortedReal_dist_eq, h1, h0]
    change boundedSupAddDist (φ x) (φ 0) = 1
    simp only [boundedSupAddDist, hcongr]
    exact counterexample_thm7_non_invariant_group_metric.2 x hx0
  exact not_continuousAt_zero_of_seq_dist_one φ s hs_tend
    (fun n ↦ hdist1 (s n) (hs_prop n).2 (hs_prop n).1) hφ_cont

/-- Full-hypothesis disproof of scalar homogeneity of additive Carathéodory derivatives without
uniform continuity / boundedness of scalar multiplication: on `K = ℂ`, `G = ℝ`,
`H = LogStdComplex`, `a = 0`, `α = Complex.I`, `f(x) = ⟨((x + x^2 : ℝ) : ℂ)⟩` is additively
Carathéodory differentiable at `0`, yet `Complex.I • f` is not. -/
theorem not_thm8 :
    ¬ ∀ (K G H : Type) [NontriviallyNormedField K]
      [AddCommGroup G] [MetricSpace G] [IsTopologicalAddGroup G]
      [IsAddDivisibleMetricGroup G] [IsAddGroupMetric G]
      [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H] [IsAddGroupMetric H]
      [Module K H] [ContinuousSMul K H]
      (f : G → H) (a : G) (α : K),
      AddGroupDifferentiableAt f a → AddGroupDifferentiableAt (fun x ↦ α • f x) a := by
  intro hthm8
  let f : ℝ → LogStdComplex := fun x ↦ ⟨((x + x ^ 2 : ℝ) : ℂ)⟩
  let φf : ℝ → ℝ →ₜ+ LogStdComplex := fun x ↦
    { toFun := fun t ↦ ⟨(((1 + x) * t : ℝ) : ℂ)⟩
      map_zero' := by ext; simp
      map_add' := fun t₁ t₂ ↦ by ext; simp; ring
      continuous_toFun := logStdComplexHomeomorph.symm.continuous.comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)) }
  have hf_diff : AddGroupDifferentiableAt f 0 := by
    refine ⟨φf 0, Set.univ, φf, univ_mem, ?_, rfl, fun x _ ↦ ?_⟩
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have htend := Metric.tendsto_nhds.mp counterexample_thm7_non_invariant_group_metric.1 ε hε
      rcases Metric.nhds_basis_ball.eventually_iff.mp htend with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
      have hdist_eq : dist (φf x) (φf 0) =
          ⨆ t : ℝ, boundedRatio |logOddDistortion ((1 + x) * t) - logOddDistortion t| := by
        change boundedSupAddDist (φf x) (φf 0) = _
        simp only [boundedSupAddDist]
        congr 1; ext t; congr 1
        rw [logStdComplex_dist_eq]
        have hxre : (φf x t).val.re = (1 + x) * t := Complex.ofReal_re _
        have h0re : (φf 0 t).val.re = t := by
          change (((1 + (0 : ℝ)) * t : ℝ) : ℂ).re = t
          rw [Complex.ofReal_re]
          ring
        have hre : dist (⟨(φf x t).val.re⟩ : LogDistortedReal) ⟨(φf 0 t).val.re⟩ =
            |logOddDistortion ((1 + x) * t) - logOddDistortion t| := by
          rw [logDistortedReal_dist_eq, hxre, h0re]
        have hxim : (φf x t).val.im = 0 := Complex.ofReal_im _
        have h0im : (φf 0 t).val.im = 0 := Complex.ofReal_im _
        have him : dist (φf x t).val.im (φf 0 t).val.im = 0 := by
          rw [hxim, h0im, dist_self]
        rw [hre, him, max_eq_left (abs_nonneg _)]
      have hball :
          |(⨆ t : ℝ, boundedRatio |logOddDistortion ((1 + x) * t) - logOddDistortion t|)| < ε := by
        simpa [Real.dist_eq] using hδ hx
      rw [hdist_eq]
      exact lt_of_le_of_lt (le_abs_self _) hball
    · apply LogStdComplex.ext
      rw [LogStdComplex.val_sub]
      change (((x + x ^ 2 : ℝ) : ℂ) - ((0 + 0 ^ 2 : ℝ) : ℂ)) =
        (((1 + x) * (x - 0) : ℝ) : ℂ)
      push_cast
      ring
  rcases hthm8 ℂ ℝ LogStdComplex f 0 Complex.I hf_diff with
    ⟨_, V, φ, hV, hφ_cont, _, hfac⟩
  have hre_lin : ∀ (x u : ℝ), (φ x u).val.re = u * (φ x 1).val.re := by
    intro x u
    let ψre : ℝ →ₜ+ ℝ :=
      { toFun := fun t ↦ (φ x t).val.re
        map_zero' := by simp
        map_add' := fun t₁ t₂ ↦ by simp
        continuous_toFun :=
          Complex.continuous_re.comp (logStdComplexHomeomorph.continuous.comp (φ x).continuous) }
    exact continuousAddMonoidHom_real_apply ψre u
  have him_lin : ∀ (x u : ℝ), (φ x u).val.im = u * (φ x 1).val.im := by
    intro x u
    let ψim : ℝ →ₜ+ ℝ :=
      { toFun := fun t ↦ (φ x t).val.im
        map_zero' := by simp
        map_add' := fun t₁ t₂ ↦ by simp
        continuous_toFun :=
          Complex.continuous_im.comp (logStdComplexHomeomorph.continuous.comp (φ x).continuous) }
    exact continuousAddMonoidHom_real_apply ψim u
  have h_one_eq : ∀ x ∈ V, x ≠ 0 → (φ x 1).val.re = 0 ∧ (φ x 1).val.im = 1 + x := by
    intro x hxV hx0
    have hfx := hfac x hxV
    have hre := congrArg (fun z : LogStdComplex ↦ z.val.re) hfx
    have him := congrArg (fun z : LogStdComplex ↦ z.val.im) hfx
    simp only [f, LogStdComplex.val_sub, LogStdComplex.val_smul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, add_zero,
      zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero, mul_zero, zero_mul, sub_self,
      sub_zero, one_mul] at hre him
    rw [hre_lin x x] at hre
    rw [him_lin x x] at him
    refine ⟨mul_left_cancel₀ hx0 (by linarith), mul_left_cancel₀ hx0 (by linarith)⟩
  rcases tendsto_zero_seq_in_nhds hV with ⟨s, hs_tend, hs_prop⟩
  have hφ0_re : (φ 0 1).val.re = 0 := by
    have hev : Tendsto (fun x : ℝ ↦ (φ x 1).val.re) (𝓝 0) (𝓝 (φ 0 1).val.re) :=
      (Complex.continuous_re.comp (logStdComplexHomeomorph.continuous.comp
        (continuous_eval_boundedSupAddDist 1))).continuousAt.tendsto.comp hφ_cont.tendsto
    have hseq_lim : Tendsto (fun n : ℕ ↦ (φ (s n) 1).val.re) atTop (𝓝 (φ 0 1).val.re) :=
      hev.comp hs_tend
    have hseq_eq : (fun n : ℕ ↦ (φ (s n) 1).val.re) = fun _ ↦ 0 := by
      ext n; exact (h_one_eq (s n) (hs_prop n).2 (hs_prop n).1).1
    rw [hseq_eq] at hseq_lim
    exact tendsto_nhds_unique hseq_lim tendsto_const_nhds
  have hφ0_im : (φ 0 1).val.im = 1 := by
    have hev : Tendsto (fun x : ℝ ↦ (φ x 1).val.im) (𝓝 0) (𝓝 (φ 0 1).val.im) :=
      (Complex.continuous_im.comp (logStdComplexHomeomorph.continuous.comp
        (continuous_eval_boundedSupAddDist 1))).continuousAt.tendsto.comp hφ_cont.tendsto
    have hseq_lim : Tendsto (fun n : ℕ ↦ (φ (s n) 1).val.im) atTop (𝓝 (φ 0 1).val.im) :=
      hev.comp hs_tend
    have hseq_eq : (fun n : ℕ ↦ (φ (s n) 1).val.im) = fun n ↦ 1 + s n := by
      ext n; exact (h_one_eq (s n) (hs_prop n).2 (hs_prop n).1).2
    rw [hseq_eq] at hseq_lim
    have hlim1 : Tendsto (fun n : ℕ ↦ 1 + s n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hs_tend
    exact tendsto_nhds_unique hseq_lim hlim1
  have hdist1 : ∀ x ∈ V, x ≠ 0 → dist (φ x) (φ 0) = 1 := by
    intro x hxV hx0
    have hcongr : ∀ u : ℝ,
        boundedRatio (dist (φ x u) (φ 0 u)) =
          boundedRatio (dist (realMulAddHom x u) (realMulAddHom 0 u)) := by
      intro u
      congr 1
      rw [logStdComplex_dist_eq]
      have hre_x : (φ x u).val.re = 0 := by
        rw [hre_lin x u, (h_one_eq x hxV hx0).1, mul_zero]
      have hre_0 : (φ 0 u).val.re = 0 := by
        rw [hre_lin 0 u, hφ0_re, mul_zero]
      have him_x : (φ x u).val.im = u * (1 + x) := by
        rw [him_lin x u, (h_one_eq x hxV hx0).2]
      have him_0 : (φ 0 u).val.im = u := by
        rw [him_lin 0 u, hφ0_im, mul_one]
      have hre_dist : dist (⟨(φ x u).val.re⟩ : LogDistortedReal) ⟨(φ 0 u).val.re⟩ = 0 := by
        rw [hre_x, hre_0, dist_self]
      have him_dist : dist (φ x u).val.im (φ 0 u).val.im =
          dist (realMulAddHom x u) (realMulAddHom 0 u) := by
        rw [him_x, him_0, realMulAddHom_apply, realMulAddHom_apply, Real.dist_eq, Real.dist_eq]
        congr 1; ring
      rw [hre_dist, him_dist, max_eq_right dist_nonneg]
    change boundedSupAddDist (φ x) (φ 0) = 1
    simp only [boundedSupAddDist, hcongr]
    exact counterexample_thm1.2.1 x hx0
  exact not_continuousAt_zero_of_seq_dist_one φ s hs_tend
    (fun n ↦ hdist1 (s n) (hs_prop n).2 (hs_prop n).1) hφ_cont

/-- Full-hypothesis disproof of the additive Carathéodory chain rule without right-invariance: on
`G = ℝ`, `H = LogDistortedReal`, `M = ℝ`, `a = 0`, `f(x) = ⟨x + x^2⟩` is additively Carathéodory
differentiable at `0` and `g(y) = y.val` is additively Carathéodory differentiable at `f 0`, yet
`g ∘ f` is not. -/
theorem not_thm9 :
    ¬ ∀ (G H M : Type) [AddCommGroup G] [MetricSpace G] [IsTopologicalAddGroup G]
      [IsAddDivisibleMetricGroup G] [IsAddGroupMetric G]
      [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H] [IsAddGroupMetric H]
      [AddCommGroup M] [MetricSpace M] [IsTopologicalAddGroup M] [IsAddGroupMetric M]
      (f : G → H) (g : H → M) (a : G),
      AddGroupDifferentiableAt f a → AddGroupDifferentiableAt g (f a) →
      AddGroupDifferentiableAt (g ∘ f) a := by
  intro hthm9
  let g : LogDistortedReal → ℝ := fun y ↦ y.val
  let ψg : LogDistortedReal →ₜ+ ℝ :=
    { toFun := fun v ↦ v.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := logDistortedRealHomeomorph.continuous }
  have hg_diff : AddGroupDifferentiableAt g (fLogReal 0) :=
    ⟨ψg, Set.univ, fun _ ↦ ψg, univ_mem, continuousAt_const, rfl, fun y _ ↦ by
      change y.val - (0 + 0 ^ 2) = (y - ⟨0 + 0 ^ 2⟩).val
      simp⟩
  rcases hthm9 ℝ LogDistortedReal ℝ fLogReal g 0 fLogReal_differentiableAt_zero hg_diff with
    ⟨_, V, φ, hV, hφ_cont, _, hfac⟩
  have h_one_eq : ∀ x ∈ V, x ≠ 0 → φ x 1 = 1 + x := by
    intro x hxV hx0
    have hfx := hfac x hxV
    simp only [Function.comp_apply, g, fLogReal, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      sub_zero] at hfx
    rw [continuousAddMonoidHom_real_apply (φ x) x] at hfx
    exact mul_left_cancel₀ hx0 (by linarith)
  rcases tendsto_zero_seq_in_nhds hV with ⟨s, hs_tend, hs_prop⟩
  have hφ0_one : φ 0 1 = 1 := by
    have hev : Tendsto (fun x : ℝ ↦ φ x 1) (𝓝 0) (𝓝 (φ 0 1)) :=
      (continuous_eval_boundedSupAddDist 1).continuousAt.tendsto.comp hφ_cont.tendsto
    have hseq_lim : Tendsto (fun n : ℕ ↦ φ (s n) 1) atTop (𝓝 (φ 0 1)) :=
      hev.comp hs_tend
    have hseq_eq : (fun n : ℕ ↦ φ (s n) 1) = fun n ↦ 1 + s n := by
      ext n; exact h_one_eq (s n) (hs_prop n).2 (hs_prop n).1
    rw [hseq_eq] at hseq_lim
    have hlim1 : Tendsto (fun n : ℕ ↦ 1 + s n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hs_tend
    exact tendsto_nhds_unique hseq_lim hlim1
  have hdist1 : ∀ x ∈ V, x ≠ 0 → dist (φ x) (φ 0) = 1 := by
    intro x hxV hx0
    have hcongr : ∀ u : ℝ,
        boundedRatio (dist (φ x u) (φ 0 u)) =
          boundedRatio (dist (realMulAddHom x u) (realMulAddHom 0 u)) := by
      intro u
      congr 1
      rw [continuousAddMonoidHom_real_apply (φ x) u, continuousAddMonoidHom_real_apply (φ 0) u,
        h_one_eq x hxV hx0, hφ0_one, realMulAddHom_apply, realMulAddHom_apply,
        Real.dist_eq, Real.dist_eq]
      congr 1; ring
    change boundedSupAddDist (φ x) (φ 0) = 1
    simp only [boundedSupAddDist, hcongr]
    exact counterexample_thm1.2.1 x hx0
  exact not_continuousAt_zero_of_seq_dist_one φ s hs_tend
    (fun n ↦ hdist1 (s n) (hs_prop n).2 (hs_prop n).1) hφ_cont

end Disproofs

end Papers.arxiv_2601_06130
