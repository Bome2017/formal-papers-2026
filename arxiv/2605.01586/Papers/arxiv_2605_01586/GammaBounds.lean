module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Devroye, Joe R. Hill, "The Pearson IV
   distribution: Random variate generation and applications", arXiv:2605.01586,
   https://arxiv.org/abs/2605.01586. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_01586.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Gamma Normalizing-Constant Bounds (§8) and Growth Rate (§6)

Formalizes Section 8 (Batir's bounds `batir1`, `batir2_lower`, `batir2_upper`, Boyd's complex
Gamma remainder formulas `boyd_norm_Gamma` and `boyd_norm_rem_le`, and Lemma 4
`pearsonIVGammaMinus_le_pearsonIVGamma` / `pearsonIVGamma_le_pearsonIVGammaPlus`) and Section 6
(`pearsonIVGamma_div_one_asymptotic`, `γ(a, s) / γ(1, s) ≍ s ^ (2a - 2)`) of Luc Devroye and
Joe R. Hill, *"The Pearson IV distribution: Random variate generation and applications"*
(`arXiv:2605.01586`), under standard Lean axioms.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set Filter

/-! ### 1. Batir and Boyd Gamma Bounds (§8, `main.tex:903-979`) -/

section Section8

private lemma two_mul_le_log_one_add_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    2 * r ≤ Real.log ((1 + r) / (1 - r)) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (1 / (1 + t) + 1 / (1 - t) - 2) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 := ((hasDerivAt_id' t).const_add 1).log h1
    have hd2 := ((hasDerivAt_id' t).const_sub 1).log h2
    have hd3 := (hasDerivAt_id' t).const_mul 2
    convert (hd1.sub hd2).sub hd3 using 1; field_simp [h1, h2]; ring
  have hmono : MonotoneOn φ (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht; have ht' := interior_subset ht; rw [(hderiv t ht').deriv]
    have h1 : 0 < 1 + t := by linarith [ht'.1]
    have h2 : 0 < 1 - t := by linarith [ht'.2]
    have hEq : 1 / (1 + t) + 1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hEq]; positivity
  have h0r := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hr0, hr1⟩ hr0
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [Real.log_div (by linarith) (by linarith)]; linarith

private lemma log_half_le_digamma_add_one {u : ℝ} (hu : 0 < u) :
    0 ≤ Real.digamma (1 + u) - Real.log (u + 1 / 2) := by
  let d : ℝ → ℝ := fun v ↦ Real.digamma (1 + v) - Real.log (v + 1 / 2)
  have hstep : ∀ v : ℝ, 0 < v → d (v + 1) ≤ d v := fun v hv ↦ by
    have hne : ∀ m : ℕ, 1 + v ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdig : Real.digamma (1 + (v + 1)) = Real.digamma (1 + v) + 1 / (1 + v) := by
      rw [show 1 + (v + 1) = (1 + v) + 1 by ring, Real.digamma_apply_add_one hne]
    have hineq := two_mul_le_log_one_add_div_one_sub (r := 1 / (2 * (v + 1))) (by positivity)
      (by rw [div_lt_one (by linarith)]; linarith)
    have hfrac :
        (1 + 1 / (2 * (v + 1))) / (1 - 1 / (2 * (v + 1))) = (v + 3 / 2) / (v + 1 / 2) := by
      have h1 : 0 < v + 1 := by linarith
      have h2 : 0 < v + 1 / 2 := by linarith
      have hden : 1 - 1 / (2 * (v + 1)) ≠ 0 := by
        have : 1 / (2 * (v + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      rw [div_eq_div_iff hden h2.ne']
      field_simp [h1.ne']; ring
    have htwo : 2 * (1 / (2 * (v + 1))) = 1 / (1 + v) := by
      have hv1 : v + 1 ≠ 0 := by linarith
      have hv1' : 1 + v ≠ 0 := by linarith
      field_simp [hv1, hv1']; ring
    rw [hfrac, htwo, Real.log_div (by linarith) (by linarith)] at hineq
    dsimp [d]; rw [hdig, show v + 1 + 1 / 2 = v + 3 / 2 by ring]; linarith
  have hnat : ∀ n : ℕ, d (u + n) ≤ d u := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (hstep (u + k) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans ih
  have htend : Tendsto (fun n : ℕ ↦ d (u + n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.digamma (1 + (u + n)) - Real.log (1 + (u + n)))
        atTop (𝓝 0) :=
      squeeze_zero_norm
        (fun n ↦ (Real.norm_eq_abs _).trans_le
          (Real.abs_digamma_sub_log_le (by linarith [Nat.cast_nonneg (α := ℝ) n])))
        (tendsto_const_nhds.div_atTop
          ((tendsto_atTop_add_const_left _ (1 + u) tendsto_natCast_atTop_atTop).congr
            fun n ↦ by ring))
    have h2 : Tendsto (fun n : ℕ ↦ Real.log ((1 + (u + n)) / (u + n + 1 / 2))) atTop (𝓝 0) := by
      rw [← Real.log_one]; refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
      have hrat : (fun n : ℕ ↦ (1 + (u + n)) / (u + n + 1 / 2)) =
          fun n : ℕ ↦ 1 + (1 / 2 : ℝ) / (u + n + 1 / 2) := funext fun n ↦ by
        field_simp [show u + (n : ℝ) + 1 / 2 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) n]]; ring
      rw [hrat]
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (1 / 2 : ℝ)
          (tendsto_atTop_add_const_left _ u tendsto_natCast_atTop_atTop)))
    refine (add_zero (0 : ℝ) ▸ h1.add h2).congr fun n ↦ ?_
    dsimp [d]
    rw [Real.log_div (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring
  exact le_of_tendsto htend (Eventually.of_forall hnat)

private lemma batir1_tendsto_top :
    Tendsto (fun n : ℕ ↦ Real.log (Real.Gamma (1 + (n : ℝ))) -
      ((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1 / 2) + ((n : ℝ) + 1 / 2))
      atTop (𝓝 (Real.log (Real.sqrt (2 * Real.pi)))) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.binetMu ((n : ℝ) + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (Real.binetMu_pos (by positivity)).le)
      (fun n ↦ (Real.binetMu_lt_inv_twelve_mul (by positivity)).le)
      (tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num)))
  have h2 : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1 / 2) * Real.log (((n : ℝ) + 1) / ((n : ℝ) + 1 / 2)) - 1 / 2) atTop (𝓝 0) := by
    have hlow : ∀ n : ℕ, -(1 / (2 * (2 * (n : ℝ) + 2))) ≤
        ((n : ℝ) + 1 / 2) * Real.log (((n : ℝ) + 1) / ((n : ℝ) + 1 / 2)) - 1 / 2 := fun n ↦ by
      have ha : 0 < (n : ℝ) + 1 / 2 := by positivity
      have hb : 0 < (n : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
      have hinv : Real.log (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) =
          -Real.log (((n : ℝ) + 1) / ((n : ℝ) + 1 / 2)) := by rw [← Real.log_inv, inv_div]
      have hbound : 1 - ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) ≤
          Real.log (((n : ℝ) + 1) / ((n : ℝ) + 1 / 2)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hbound ha.le
      have hsimp : ((n : ℝ) + 1 / 2) * (1 - ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) - 1 / 2 =
          -(1 / (2 * (2 * (n : ℝ) + 2))) := by
        field_simp [hb.ne', show (2 * (n : ℝ) + 2) ≠ 0 by positivity]; ring
      linarith
    have hup : ∀ n : ℕ,
        ((n : ℝ) + 1 / 2) * Real.log (((n : ℝ) + 1) / ((n : ℝ) + 1 / 2)) - 1 / 2 ≤ 0 := fun n ↦ by
      have ha : 0 < (n : ℝ) + 1 / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) ha)) ha.le
      have hsimp : ((n : ℝ) + 1 / 2) * (((n : ℝ) + 1) / ((n : ℝ) + 1 / 2) - 1) = 1 / 2 := by
        field_simp [ha.ne']; ring
      linarith
    have hlow_t : Tendsto (fun n : ℕ ↦ -(1 / (2 * (2 * (n : ℝ) + 2)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        ((tendsto_atTop_add_const_right _ (2 : ℝ)
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul_atTop two_pos)).neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t tendsto_const_nhds hlow hup
  have hsum := (h2.add h1).add (tendsto_const_nhds (x := Real.log (2 * Real.pi) / 2))
  rw [zero_add, zero_add, ← Real.log_sqrt (by positivity)] at hsum
  refine hsum.congr fun n ↦ ?_
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hn2 : 0 < (n : ℝ) + 1 / 2 := by positivity
  rw [show 1 + (n : ℝ) = (n : ℝ) + 1 by ring, Real.log_Gamma_eq_binetMu hn1,
    Real.log_div hn1.ne' hn2.ne', Real.log_sqrt (by positivity)]; ring

/-- Batir's (2008) first inequality (`main.tex:924`). -/
theorem batir1 {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 * Real.exp 1) * ((x + 1 / 2) / Real.exp 1) ^ (x + 1 / 2) ≤ Real.Gamma (1 + x) ∧
      Real.Gamma (1 + x) ≤
        Real.sqrt (2 * Real.pi) * ((x + 1 / 2) / Real.exp 1) ^ (x + 1 / 2) := by
  let g : ℝ → ℝ := fun t ↦
    Real.log (Real.Gamma (1 + t)) - (t + 1 / 2) * Real.log (t + 1 / 2) + (t + 1 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (Real.digamma (1 + t) - Real.log (t + 1 / 2)) t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    have hne : ∀ m : ℕ, 1 + t ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd1 : HasDerivAt (fun u ↦ Real.log (Real.Gamma (1 + u))) (Real.digamma (1 + t)) t := by
      have h0 := (Real.hasDerivAt_log_Gamma hne).comp t ((hasDerivAt_id' t).const_add 1)
      simpa only [Function.comp_def, id_eq, mul_one] using h0
    have hpos : t + 1 / 2 ≠ 0 := by linarith
    have hd2 := ((hasDerivAt_id' t).add_const (1 / 2 : ℝ)).mul
      (((hasDerivAt_id' t).add_const (1 / 2 : ℝ)).log hpos)
    convert (hd1.sub hd2).add ((hasDerivAt_id' t).add_const (1 / 2 : ℝ)) using 1
    field_simp [hpos]; ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht; rw [interior_Ici] at ht; rw [(hderiv t ht.le).deriv]
    exact log_half_le_digamma_add_one ht
  have hg0 : g 0 = Real.log (Real.sqrt (2 * Real.exp 1)) := by
    dsimp [g]
    rw [add_zero, Real.Gamma_one, Real.log_one, zero_add, one_div, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hlow_log : Real.log (Real.sqrt (2 * Real.exp 1)) ≤ g x :=
    hg0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le
  have hup_log : g x ≤ Real.log (Real.sqrt (2 * Real.pi)) := by
    refine ge_of_tendsto batir1_tendsto_top ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil x)] with n hn
    exact hmono hx.le (Nat.cast_nonneg n) ((Nat.le_ceil x).trans (Nat.cast_le.mpr hn))
  have hbase_pos : 0 < (x + 1 / 2) / Real.exp 1 := by positivity
  have hlog_pow : Real.log (((x + 1 / 2) / Real.exp 1) ^ (x + 1 / 2)) =
      (x + 1 / 2) * Real.log (x + 1 / 2) - (x + 1 / 2) := by
    rw [Real.log_rpow hbase_pos, Real.log_div (by linarith) (Real.exp_pos 1).ne',
      Real.log_exp]; ring
  have hGamma_pos : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hGamma_pos,
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hbase_pos _).ne', hlog_pow]
    dsimp [g] at hlow_log; linarith
  · rw [← Real.log_le_log_iff hGamma_pos (by positivity),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hbase_pos _).ne', hlog_pow]
    dsimp [g] at hup_log; linarith

/-- Batir's (2008) second lower bound (`main.tex:928`). -/
theorem batir2_lower {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (2 * Real.pi * (x + 1 / 6)) * (x / Real.exp 1) ^ x ≤ Real.Gamma (x + 1) :=
  Real.batir_sqrt_le_Gamma hx

/-- Batir's (2008) second upper bound (`main.tex:928`). -/
theorem batir2_upper {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma (x + 1) ≤
      Real.sqrt (2 * Real.pi * (x + Real.exp 1 ^ 2 / (2 * Real.pi) - 1)) * (x / Real.exp 1) ^ x :=
  Real.Gamma_le_batir_sqrt hx

/-- Boyd's (1994) complex Gamma modulus identity (`main.tex:937, 976`). -/
theorem boyd_norm_Gamma {x y : ℝ} (hx : 0 < x) :
    ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
      Real.sqrt (2 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2)) *
        (Real.sqrt (x ^ 2 + y ^ 2) / Real.exp 1) ^ x *
        Real.exp (-y * Real.arctan (y / x)) *
        ‖1 + Complex.boydGammaRem ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hre : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).re := by simp [hx]
  rw [Complex.norm_Gamma_eq_stirling_mul_one_add_boydRem hre, Complex.norm_stirlingMain hx]

/-- Boyd's (1994) remainder bound `‖R(z)‖ ≤ 3 / (2 π ^ 2 ‖z‖)` for `0 < z.re` (`main.tex:943`). -/
theorem boyd_norm_rem_le {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.boydGammaRem z‖ ≤ 3 / (2 * Real.pi ^ 2 * ‖z‖) :=
  Complex.norm_boydGammaRem_le hz

/-- Positivity of the asymptotic core `γ*(a, s)` for `1 ≤ a` (`main.tex:953`). -/
theorem pearsonIVGammaStar_pos {a : ℝ} (ha : 1 ≤ a) (s : ℝ) : 0 < pearsonIVGammaStar a s := by
  rw [pearsonIVGammaStar_def]
  have : 0 < a - 1 / 2 := by linarith
  have : 0 < a := by linarith
  positivity

private lemma boyd_rem_factor_pos {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    0 < 1 - 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2)) := by
  have hr : 1 ≤ Real.sqrt (a ^ 2 + (s / 2) ^ 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  rw [sub_pos, div_lt_one (by positivity)]; nlinarith [Real.pi_gt_three]

/-- Positivity of the lower bound `γ⁻(a, s)` for `1 ≤ a` (`main.tex:961`). -/
theorem pearsonIVGammaMinus_pos {a : ℝ} (ha : 1 ≤ a) (s : ℝ) : 0 < pearsonIVGammaMinus a s := by
  rw [pearsonIVGammaMinus_def]; have := pearsonIVGammaStar_pos ha s
  have := boyd_rem_factor_pos ha s; have : 0 < a := by linarith
  have : 0 < a + 1 / 2 := by linarith
  positivity

/-- Shifted Gamma product identity for `γ(a, s)` (`main.tex:970-971`). -/
theorem pearsonIVGamma_eq_gamma_prod {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    pearsonIVGamma a s =
      (a ^ 2 - 1 / 4) * a * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
        (Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi) := by
  have ha0 : 0 < a := by linarith
  change ProbabilityTheory.pearsonIVConst a s = _
  rw [ProbabilityTheory.pearsonIVConst_of_gt (by linarith) s]
  have hdup := Real.Gamma_mul_Gamma_add_half (a - 1 / 2)
  rw [show a - 1 / 2 + 1 / 2 = a by ring, show 2 * (a - 1 / 2) = 2 * a - 1 by ring,
    show 1 - (2 * a - 1) = -(2 * (a - 1)) by ring, Real.rpow_neg zero_le_two,
    show (2 : ℝ) ^ (2 * (a - 1)) = 4 ^ (a - 1) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]] at hdup
  have hGa1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha0.ne'
  have hGa32 : Real.Gamma (a + 3 / 2) = (a ^ 2 - 1 / 4) * Real.Gamma (a - 1 / 2) := by
    rw [show a + 3 / 2 = (a + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith),
      show a + 1 / 2 = (a - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  have h4 : (4 : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hprod : Real.Gamma (a - 1 / 2) * Real.Gamma a * 4 ^ (a - 1) =
      Real.Gamma (2 * a - 1) * Real.sqrt Real.pi := by
    rw [hdup]; field_simp [h4]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hratio : 4 ^ (a - 1) / (Real.pi * Real.Gamma (2 * a - 1)) =
      (a ^ 2 - 1 / 4) * a / (Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi) := by
    rw [hGa1, hGa32, div_eq_div_iff
      (mul_ne_zero Real.pi_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0.ne' (Real.Gamma_pos_of_pos ha0).ne')
        (mul_ne_zero (by nlinarith) (Real.Gamma_pos_of_pos (by linarith)).ne'))
        (Real.sqrt_pos.mpr Real.pi_pos).ne')]
    calc 4 ^ (a - 1) * (a * Real.Gamma a * ((a ^ 2 - 1 / 4) * Real.Gamma (a - 1 / 2)) * √Real.pi)
        = (a ^ 2 - 1 / 4) * a * (Real.Gamma (a - 1 / 2) * Real.Gamma a * 4 ^ (a - 1)) *
            √Real.pi := by ring
      _ = (a ^ 2 - 1 / 4) * a * (Real.Gamma (2 * a - 1) * (√Real.pi * √Real.pi)) := by
          rw [hprod]; ring
      _ = (a ^ 2 - 1 / 4) * a * (Real.pi * Real.Gamma (2 * a - 1)) := by rw [hsq]; ring
  calc 4 ^ (a - 1) * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
        (Real.pi * Real.Gamma (2 * a - 1))
      = 4 ^ (a - 1) / (Real.pi * Real.Gamma (2 * a - 1)) *
          ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 := by ring
    _ = _ := by rw [hratio]; ring

private lemma pearsonIVGamma_stirling_core {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    (a ^ 2 - 1 / 4) * a *
      (Real.sqrt (2 * Real.pi / Real.sqrt (a ^ 2 + (s / 2) ^ 2)) *
        (Real.sqrt (a ^ 2 + (s / 2) ^ 2) / Real.exp 1) ^ a *
        Real.exp (-(s / 2) * Real.arctan ((s / 2) / a))) ^ 2 /
      (Real.sqrt (2 * Real.pi * a) * (a / Real.exp 1) ^ a *
        (Real.sqrt (2 * Real.pi * (a + 1 / 2)) * ((a + 1 / 2) / Real.exp 1) ^ (a + 1 / 2)) *
        Real.sqrt Real.pi) = pearsonIVGammaStar a s := by
  have ha0 : 0 < a := by linarith
  have ha_sub : 0 < a - 1 / 2 := by linarith
  have ha_add : 0 < a + 1 / 2 := by linarith
  have ha24 : 0 < a ^ 2 - 1 / 4 := by nlinarith
  set r := Real.sqrt (a ^ 2 + (s / 2) ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hposL : 0 < (a ^ 2 - 1 / 4) * a *
      (Real.sqrt (2 * Real.pi / r) * (r / Real.exp 1) ^ a *
        Real.exp (-(s / 2) * Real.arctan ((s / 2) / a))) ^ 2 /
      (Real.sqrt (2 * Real.pi * a) * (a / Real.exp 1) ^ a *
        (Real.sqrt (2 * Real.pi * (a + 1 / 2)) * ((a + 1 / 2) / Real.exp 1) ^ (a + 1 / 2)) *
        Real.sqrt Real.pi) := by positivity
  refine Real.log_injOn_pos hposL (pearsonIVGammaStar_pos ha s) ?_
  have hlog_r : Real.log r = Real.log a + Real.log (1 + (s / (2 * a)) ^ 2) / 2 := by
    have hr2 : a ^ 2 + (s / 2) ^ 2 = a ^ 2 * (1 + (s / (2 * a)) ^ 2) := by
      field_simp [ha0.ne']
    dsimp [r]; rw [hr2, Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat]; ring
  have hlog_a12 : Real.log (a + 1 / 2) = Real.log a + Real.log (1 + 1 / (2 * a)) := by
    rw [show a + 1 / 2 = a * (1 + 1 / (2 * a)) by field_simp [ha0.ne'],
      Real.log_mul ha0.ne' (by positivity)]
  have hlog_24 : Real.log (a ^ 2 - 1 / 4) = Real.log (a - 1 / 2) + Real.log (a + 1 / 2) := by
    rw [show a ^ 2 - 1 / 4 = (a - 1 / 2) * (a + 1 / 2) by ring, Real.log_mul ha_sub.ne' ha_add.ne']
  have hlog_M : Real.log (Real.sqrt (2 * Real.pi / r) * (r / Real.exp 1) ^ a *
      Real.exp (-(s / 2) * Real.arctan ((s / 2) / a))) =
      (Real.log (2 * Real.pi) - Real.log r) / 2 + a * (Real.log r - 1) -
        (s / 2) * Real.arctan (s / (2 * a)) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_sqrt (by positivity), Real.log_div (by positivity) hr.ne',
      Real.log_rpow (by positivity), Real.log_div hr.ne' he.ne', Real.log_exp, Real.log_exp,
      show (s / 2) / a = s / (2 * a) by ring]; ring
  have hlog_D1 : Real.log (Real.sqrt (2 * Real.pi * a) * (a / Real.exp 1) ^ a) =
      (Real.log (2 * Real.pi) + Real.log a) / 2 + a * (Real.log a - 1) := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) ha0.ne',
      Real.log_rpow (by positivity), Real.log_div ha0.ne' he.ne', Real.log_exp]
  have hlog_D2 : Real.log (Real.sqrt (2 * Real.pi * (a + 1 / 2)) *
      ((a + 1 / 2) / Real.exp 1) ^ (a + 1 / 2)) =
      (Real.log (2 * Real.pi) + Real.log (a + 1 / 2)) / 2 +
        (a + 1 / 2) * (Real.log (a + 1 / 2) - 1) := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) ha_add.ne',
      Real.log_rpow (by positivity), Real.log_div ha_add.ne' he.ne', Real.log_exp]
  have hlog_L : Real.log ((a ^ 2 - 1 / 4) * a *
      (Real.sqrt (2 * Real.pi / r) * (r / Real.exp 1) ^ a *
        Real.exp (-(s / 2) * Real.arctan ((s / 2) / a))) ^ 2 /
      (Real.sqrt (2 * Real.pi * a) * (a / Real.exp 1) ^ a *
        (Real.sqrt (2 * Real.pi * (a + 1 / 2)) * ((a + 1 / 2) / Real.exp 1) ^ (a + 1 / 2)) *
        Real.sqrt Real.pi)) =
      Real.log (a - 1 / 2) + (a - 1 / 2) * Real.log (1 + (s / (2 * a)) ^ 2) -
        s * Real.arctan (s / (2 * a)) - (Real.log Real.pi - 1) / 2 -
        a * Real.log (1 + 1 / (2 * a)) - Real.log a / 2 := by
    have hlog_den : Real.log (Real.sqrt (2 * Real.pi * a) * (a / Real.exp 1) ^ a *
        (Real.sqrt (2 * Real.pi * (a + 1 / 2)) * ((a + 1 / 2) / Real.exp 1) ^ (a + 1 / 2)) *
        Real.sqrt Real.pi) = ((Real.log (2 * Real.pi) + Real.log a) / 2 +
          a * (Real.log a - 1)) + ((Real.log (2 * Real.pi) + Real.log (a + 1 / 2)) / 2 +
          (a + 1 / 2) * (Real.log (a + 1 / 2) - 1)) + Real.log Real.pi / 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_sqrt hpi.le, hlog_D1, hlog_D2]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul ha24.ne' ha0.ne', Real.log_pow, Nat.cast_ofNat, hlog_M, hlog_den, hlog_24,
      hlog_r, hlog_a12]; ring
  rw [hlog_L, pearsonIVGammaStar_def, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul ha_sub.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (Real.sqrt_pos.mpr ha0).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_sqrt (by positivity), Real.log_div hpi.ne' he.ne', Real.log_exp,
    Real.log_rpow (by positivity), Real.log_sqrt ha0.le]; ring

private lemma complex_norm_a_sub_s_half (a s : ℝ) :
    ‖((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ = Real.sqrt (a ^ 2 + (s / 2) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im, zero_sub]
  congr 1; ring

/-- Lower bound `γ⁻(a, s) ≤ γ(a, s)` for `1 ≤ a` (`main.tex:951, 961`). -/
theorem pearsonIVGammaMinus_le_pearsonIVGamma {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    pearsonIVGammaMinus a s ≤ pearsonIVGamma a s := by
  set z : ℂ := (a : ℂ) - (s / 2 : ℝ) * Complex.I
  have ha0 : 0 < a := by linarith
  have hre : 0 < z.re := by simp [z, ha0]
  have hrem_le : ‖Complex.boydGammaRem z‖ ≤
      3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2)) :=
    (complex_norm_a_sub_s_half a s) ▸ Complex.norm_boydGammaRem_le hre
  have hnum_ge : (1 - 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 ≤
      ‖1 + Complex.boydGammaRem z‖ ^ 2 := by
    refine pow_le_pow_left₀ (boyd_rem_factor_pos ha s).le ?_ 2
    have htri := norm_add_le (1 + Complex.boydGammaRem z) (-Complex.boydGammaRem z)
    simp only [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith
  have hG_upper : ∀ x : ℝ, 1 ≤ x → Real.Gamma (x + 1) ≤
      (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) * Real.sqrt (1 + 177 / 1000 / x) := by
    intro x hx; have hx0 : 0 < x := by linarith
    have hsq : Real.sqrt (2 * Real.pi * (x + Real.exp 1 ^ 2 / (2 * Real.pi) - 1)) ≤
        Real.sqrt (2 * Real.pi * x) * Real.sqrt (1 + 177 / 1000 / x) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have : 2 * Real.pi * x * (1 + 177 / 1000 / x) = 2 * Real.pi * (x + 177 / 1000) := by
        field_simp [hx0.ne']
      rw [this]; nlinarith [Real.pi_pos, Real.exp_sq_div_two_pi_sub_one_lt]
    exact (batir2_upper hx).trans ((mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq
      (by ring))
  set M := Real.sqrt (2 * Real.pi / Real.sqrt (a ^ 2 + (s / 2) ^ 2)) *
    (Real.sqrt (a ^ 2 + (s / 2) ^ 2) / Real.exp 1) ^ a *
    Real.exp (-(s / 2) * Real.arctan ((s / 2) / a))
  set A1 := Real.sqrt (2 * Real.pi * a) * (a / Real.exp 1) ^ a
  set A2 := Real.sqrt (2 * Real.pi * (a + 1 / 2)) * ((a + 1 / 2) / Real.exp 1) ^ (a + 1 / 2)
  set F1 := Real.sqrt (1 + 177 / 1000 / a)
  set F2 := Real.sqrt (1 + 177 / 1000 / (a + 1 / 2))
  have hcore : (a ^ 2 - 1 / 4) * a * M ^ 2 / (A1 * A2 * Real.sqrt Real.pi) =
      pearsonIVGammaStar a s := pearsonIVGamma_stirling_core ha s
  have hden_le : Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi ≤
      (A1 * A2 * Real.sqrt Real.pi) * (F1 * F2) := by
    have h1 := hG_upper a ha
    have h2 : Real.Gamma (a + 3 / 2) ≤ A2 * F2 := by
      simpa only [show a + 1 / 2 + 1 = a + 3 / 2 by ring] using hG_upper (a + 1 / 2) (by linarith)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (Real.Gamma_pos_of_pos (by linarith)).le (by positivity))
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hGprod_pos : 0 < Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi :=
    mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.sqrt_pos.mpr Real.pi_pos)
  have hAF_pos : 0 < (A1 * A2 * Real.sqrt Real.pi) * (F1 * F2) := by positivity
  have h24 : 0 ≤ (a ^ 2 - 1 / 4) * a := by nlinarith
  have hγ_rw : pearsonIVGamma a s = (a ^ 2 - 1 / 4) * a *
      (M ^ 2 * ‖1 + Complex.boydGammaRem z‖ ^ 2) /
      (Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi) := by
    rw [pearsonIVGamma_eq_gamma_prod ha s, Complex.norm_Gamma_eq_stirling_mul_one_add_boydRem hre,
      Complex.norm_stirlingMain_sub_mul_I ha0, mul_pow]
  rw [hγ_rw, pearsonIVGammaMinus_def, ← hcore]
  calc (a ^ 2 - 1 / 4) * a * M ^ 2 / (A1 * A2 * Real.sqrt Real.pi) *
        ((1 - 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 / (F1 * F2))
      = (a ^ 2 - 1 / 4) * a * (M ^ 2 *
          (1 - 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2) /
          ((A1 * A2 * Real.sqrt Real.pi) * (F1 * F2)) := by ring
    _ ≤ (a ^ 2 - 1 / 4) * a * (M ^ 2 * ‖1 + Complex.boydGammaRem z‖ ^ 2) /
          ((A1 * A2 * Real.sqrt Real.pi) * (F1 * F2)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum_ge (sq_nonneg M)) h24)
          hAF_pos.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hGprod_pos hden_le

/-- Upper bound `γ(a, s) ≤ γ⁺(a, s)` for `1 ≤ a` (`main.tex:951, 959`). -/
theorem pearsonIVGamma_le_pearsonIVGammaPlus {a : ℝ} (ha : 1 ≤ a) (s : ℝ) :
    pearsonIVGamma a s ≤ pearsonIVGammaPlus a s := by
  set z : ℂ := (a : ℂ) - (s / 2 : ℝ) * Complex.I
  have ha0 : 0 < a := by linarith
  have hre : 0 < z.re := by simp [z, ha0]
  have hrem_le : ‖Complex.boydGammaRem z‖ ≤
      3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2)) :=
    (complex_norm_a_sub_s_half a s) ▸ Complex.norm_boydGammaRem_le hre
  have hnum_le : ‖1 + Complex.boydGammaRem z‖ ^ 2 ≤
      (1 + 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    linarith [norm_add_le (1 : ℂ) (Complex.boydGammaRem z), norm_one (α := ℂ)]
  have hG_lower : ∀ x : ℝ, 1 ≤ x →
      (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) * Real.sqrt (1 + 1 / (6 * x)) ≤
        Real.Gamma (x + 1) := fun x hx ↦ by
    have hx0 : 0 < x := by linarith
    have hsq : Real.sqrt (2 * Real.pi * x) * Real.sqrt (1 + 1 / (6 * x)) =
        Real.sqrt (2 * Real.pi * (x + 1 / 6)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hx0.ne']
    exact (show (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) * Real.sqrt (1 + 1 / (6 * x)) =
      Real.sqrt (2 * Real.pi * (x + 1 / 6)) * (x / Real.exp 1) ^ x by rw [← hsq]; ring) ▸
      batir2_lower hx
  set M := Real.sqrt (2 * Real.pi / Real.sqrt (a ^ 2 + (s / 2) ^ 2)) *
    (Real.sqrt (a ^ 2 + (s / 2) ^ 2) / Real.exp 1) ^ a *
    Real.exp (-(s / 2) * Real.arctan ((s / 2) / a))
  set A1 := Real.sqrt (2 * Real.pi * a) * (a / Real.exp 1) ^ a
  set A2 := Real.sqrt (2 * Real.pi * (a + 1 / 2)) * ((a + 1 / 2) / Real.exp 1) ^ (a + 1 / 2)
  set F1 := Real.sqrt (1 + 1 / (6 * a))
  set F2 := Real.sqrt (1 + 1 / (6 * (a + 1 / 2)))
  have hcore : (a ^ 2 - 1 / 4) * a * M ^ 2 / (A1 * A2 * Real.sqrt Real.pi) =
      pearsonIVGammaStar a s := pearsonIVGamma_stirling_core ha s
  have hden_ge : (A1 * A2 * Real.sqrt Real.pi) * (F1 * F2) ≤
      Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi := by
    have h1 := hG_lower a ha
    have h2 : A2 * F2 ≤ Real.Gamma (a + 3 / 2) := by
      simpa only [show a + 1 / 2 + 1 = a + 3 / 2 by ring] using hG_lower (a + 1 / 2) (by linarith)
    exact (show (A1 * A2 * Real.sqrt Real.pi) * (F1 * F2) =
      (A1 * F1 * (A2 * F2)) * Real.sqrt Real.pi by ring) ▸
      mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le)
        (Real.sqrt_nonneg _)
  have hAF_pos : 0 < (A1 * A2 * Real.sqrt Real.pi) * (F1 * F2) := by positivity
  have h24 : 0 ≤ (a ^ 2 - 1 / 4) * a := by nlinarith
  have hγ_rw : pearsonIVGamma a s = (a ^ 2 - 1 / 4) * a *
      (M ^ 2 * ‖1 + Complex.boydGammaRem z‖ ^ 2) /
      (Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi) := by
    rw [pearsonIVGamma_eq_gamma_prod ha s, Complex.norm_Gamma_eq_stirling_mul_one_add_boydRem hre,
      Complex.norm_stirlingMain_sub_mul_I ha0, mul_pow]
  rw [hγ_rw, pearsonIVGammaPlus_def, ← hcore]
  calc (a ^ 2 - 1 / 4) * a * (M ^ 2 * ‖1 + Complex.boydGammaRem z‖ ^ 2) /
        (Real.Gamma (a + 1) * Real.Gamma (a + 3 / 2) * Real.sqrt Real.pi)
      ≤ (a ^ 2 - 1 / 4) * a * (M ^ 2 * ‖1 + Complex.boydGammaRem z‖ ^ 2) /
          ((A1 * A2 * Real.sqrt Real.pi) * (F1 * F2)) :=
        div_le_div_of_nonneg_left (by positivity) hAF_pos hden_ge
    _ ≤ (a ^ 2 - 1 / 4) * a * (M ^ 2 *
          (1 + 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2) /
          ((A1 * A2 * Real.sqrt Real.pi) * (F1 * F2)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum_le (sq_nonneg M)) h24)
          hAF_pos.le
    _ = _ := by ring

end Section8

/-! ### 2. Growth Rate of `γ(a, s) / γ(1, s)` (§6, `main.tex:688`) -/

section Section6Asymptotic

private lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  let φ : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt φ (1 - 1 / (1 + t ^ 2)) t := fun t ↦
    (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
  have hmono : Monotone φ := monotone_of_deriv_nonneg
    (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
      rw [(hderiv t).deriv, sub_nonneg, div_le_one (by positivity)]; nlinarith
  have h0 := hmono hu; simp only [φ, Real.arctan_zero, sub_zero] at h0; linarith

/-- Polynomial growth rate `γ(a, s) / γ(1, s) ≍ s ^ (2a - 2)` for `1 ≤ a` and `1 ≤ s`
(`main.tex:688`). -/
theorem pearsonIVGamma_div_one_asymptotic {a : ℝ} (ha : 1 ≤ a) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {s : ℝ}, 1 ≤ s →
      c₁ * s ^ (2 * a - 2) ≤ pearsonIVGamma a s / pearsonIVGamma 1 s ∧
        pearsonIVGamma a s / pearsonIVGamma 1 s ≤ c₂ * s ^ (2 * a - 2) := by
  have ha0 : 0 < a := by linarith
  set Ka := (a - 1 / 2) / (Real.sqrt (Real.pi / Real.exp 1) * (1 + 1 / (2 * a)) ^ a * Real.sqrt a)
  have hKa : 0 < Ka := by
    dsimp [Ka]
    have : 0 < a - 1 / 2 := by linarith
    positivity
  set k₁ := (1 - 3 / (2 * Real.pi ^ 2)) ^ 2 /
    (Real.sqrt (1 + 177 / 1000) * Real.sqrt (1 + 177 / 1000))
  have hk1_base : 0 < 1 - 3 / (2 * Real.pi ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hk₁ : 0 < k₁ := by dsimp [k₁]; positivity
  set k₂ := (1 + 3 / (2 * Real.pi ^ 2)) ^ 2
  have hk₂ : 0 < k₂ := by dsimp [k₂]; positivity
  have h1ep : 0 < 1 - Real.exp (-Real.pi) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  set c₁ := k₁ * Ka * (2 * a) ^ (-(2 * a - 1)) * (1 - Real.exp (-Real.pi))
  set c₂ := k₂ * Ka * ((4 * a ^ 2 + 1) / (4 * a ^ 2)) ^ (a - 1 / 2) * Real.exp (2 * a)
  have hbound : ∀ {s : ℝ}, 1 ≤ s →
      c₁ * s ^ (2 * a - 2) ≤ pearsonIVGamma a s / pearsonIVGamma 1 s ∧
        pearsonIVGamma a s / pearsonIVGamma 1 s ≤ c₂ * s ^ (2 * a - 2) := fun {s} hs ↦ by
    have hs0 : 0 < s := by linarith
    have hγ1_eq : pearsonIVGamma 1 s =
        s / (Real.exp (Real.pi * s / 2) * (1 - Real.exp (-(Real.pi * s)))) := by
      change ProbabilityTheory.pearsonIVConst 1 s = _
      rw [ProbabilityTheory.pearsonIVConst_one_left,
        ite_eq_right_iff.mpr fun h ↦ absurd h hs0.ne']
      congr 1; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hγ1_pos : 0 < pearsonIVGamma 1 s := ProbabilityTheory.pearsonIVConst_pos (by norm_num) s
    have h1es_ge : 1 - Real.exp (-Real.pi) ≤ 1 - Real.exp (-(Real.pi * s)) := by
      linarith [Real.exp_le_exp.mpr (show -(Real.pi * s) ≤ -Real.pi by nlinarith [Real.pi_pos])]
    have hγ1_ge : s * Real.exp (-(Real.pi * s / 2)) ≤ pearsonIVGamma 1 s := by
      rw [hγ1_eq, Real.exp_neg, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left hs0.le (mul_pos (Real.exp_pos _) (by linarith)) ?_
      nlinarith [Real.exp_pos (Real.pi * s / 2), Real.exp_pos (-(Real.pi * s))]
    have hγ1_le : pearsonIVGamma 1 s ≤
        s * Real.exp (-(Real.pi * s / 2)) / (1 - Real.exp (-Real.pi)) := by
      rw [hγ1_eq]
      calc s / (Real.exp (Real.pi * s / 2) * (1 - Real.exp (-(Real.pi * s))))
          ≤ s / (Real.exp (Real.pi * s / 2) * (1 - Real.exp (-Real.pi))) :=
            div_le_div_of_nonneg_left hs0.le (mul_pos (Real.exp_pos _) h1ep)
              (mul_le_mul_of_nonneg_left h1es_ge (Real.exp_pos _).le)
        _ = s * Real.exp (-(Real.pi * s / 2)) / (1 - Real.exp (-Real.pi)) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos (Real.pi * s / 2)).ne', h1ep.ne']
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hr_ge : 1 ≤ Real.sqrt (a ^ 2 + (s / 2) ^ 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
    have h3le : 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2)) ≤ 3 / (2 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (le_mul_of_one_le_right (by positivity) hr_ge)
    have hγ_ge_k1 : k₁ * pearsonIVGammaStar a s ≤ pearsonIVGamma a s := by
      refine (mul_le_mul_of_nonneg_right ?_ (pearsonIVGammaStar_pos ha s).le).trans
        (by rw [mul_comm,
          ← pearsonIVGammaMinus_def]; exact pearsonIVGammaMinus_le_pearsonIVGamma ha s)
      have hnum : (1 - 3 / (2 * Real.pi ^ 2)) ^ 2 ≤
          (1 - 3 / (2 * Real.pi ^ 2 * Real.sqrt (a ^ 2 + (s / 2) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ hk1_base.le (by linarith) 2
      have hden : Real.sqrt (1 + 177 / 1000 / a) * Real.sqrt (1 + 177 / 1000 / (a + 1 / 2)) ≤
          Real.sqrt (1 + 177 / 1000) * Real.sqrt (1 + 177 / 1000) := by
        have hd1 : Real.sqrt (1 + 177 / 1000 / a) ≤ Real.sqrt (1 + 177 / 1000) :=
          Real.sqrt_le_sqrt (by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 177 / 1000) ha])
        have hd2 : Real.sqrt (1 + 177 / 1000 / (a + 1 / 2)) ≤ Real.sqrt (1 + 177 / 1000) :=
          Real.sqrt_le_sqrt (by
            linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 177 / 1000)
              (by linarith : 1 ≤ a + 1 / 2)])
        exact mul_le_mul hd1 hd2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
    have hγ_le_k2 : pearsonIVGamma a s ≤ k₂ * pearsonIVGammaStar a s := by
      refine (pearsonIVGamma_le_pearsonIVGammaPlus ha s).trans ?_
      rw [pearsonIVGammaPlus_def, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pearsonIVGammaStar_pos ha s).le
      have hden1 : 1 ≤ Real.sqrt (1 + 1 / (6 * a)) * Real.sqrt (1 + 1 / (6 * (a + 1 / 2))) := by
        have h1 : 1 ≤ Real.sqrt (1 + 1 / (6 * a)) :=
          Real.one_le_sqrt.mpr (by linarith [show (0 : ℝ) < 1 / (6 * a) by positivity])
        have h2 : 1 ≤ Real.sqrt (1 + 1 / (6 * (a + 1 / 2))) :=
          Real.one_le_sqrt.mpr (by linarith [show (0 : ℝ) < 1 / (6 * (a + 1 / 2)) by positivity])
        nlinarith
      exact (div_le_self (sq_nonneg _) hden1).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have harctan : Real.pi / 2 - 2 * a / s ≤ Real.arctan (s / (2 * a)) ∧
        Real.arctan (s / (2 * a)) ≤ Real.pi / 2 := by
      have hinv := Real.arctan_inv_of_pos (show 0 < s / (2 * a) by positivity)
      rw [inv_div] at hinv
      exact ⟨by linarith [arctan_le_self_of_nonneg (show 0 ≤ 2 * a / s by positivity)],
        (Real.arctan_lt_pi_div_two _).le⟩
    have hexp_ge : Real.exp (-(Real.pi * s / 2)) ≤ Real.exp (-s * Real.arctan (s / (2 * a))) :=
      Real.exp_le_exp.mpr (by nlinarith [harctan.2])
    have hexp_le : Real.exp (-s * Real.arctan (s / (2 * a))) ≤
        Real.exp (2 * a) * Real.exp (-(Real.pi * s / 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left harctan.1 hs0.le
      have hsimp : s * (Real.pi / 2 - 2 * a / s) = Real.pi * s / 2 - 2 * a := by
        field_simp [hs0.ne']
      linarith
    have hpow_ge : (2 * a) ^ (-(2 * a - 1)) * s ^ (2 * a - 1) ≤
        (1 + (s / (2 * a)) ^ 2) ^ (a - 1 / 2) := by
      have h2 := Real.rpow_le_rpow (sq_nonneg (s / (2 * a))) (le_add_of_nonneg_left zero_le_one)
        (show 0 ≤ a - 1 / 2 by linarith)
      rw [← Real.rpow_natCast (s / (2 * a)) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (a - 1 / 2) = 2 * a - 1 by norm_num; ring,
        Real.div_rpow hs0.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), mul_comm] at h2
      simpa only [Nat.cast_ofNat, Real.rpow_two] using h2
    have hpow_le : (1 + (s / (2 * a)) ^ 2) ^ (a - 1 / 2) ≤
        ((4 * a ^ 2 + 1) / (4 * a ^ 2)) ^ (a - 1 / 2) * s ^ (2 * a - 1) := by
      have h1 : 1 + (s / (2 * a)) ^ 2 ≤ (4 * a ^ 2 + 1) / (4 * a ^ 2) * s ^ 2 := by
        have hEq : (4 * a ^ 2 + 1) / (4 * a ^ 2) * s ^ 2 - (1 + (s / (2 * a)) ^ 2) = s ^ 2 - 1 := by
          field_simp [ha0.ne']; ring
        nlinarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ a - 1 / 2 by linarith)
      rwa [Real.mul_rpow (by positivity) (sq_nonneg s), ← Real.rpow_natCast s 2,
        ← Real.rpow_mul hs0.le, show (2 : ℕ) * (a - 1 / 2) = 2 * a - 1 by norm_num; ring] at h2
    have hstar_eq : pearsonIVGammaStar a s =
        Ka * (1 + (s / (2 * a)) ^ 2) ^ (a - 1 / 2) * Real.exp (-s * Real.arctan (s / (2 * a))) := by
      rw [pearsonIVGammaStar_def]; dsimp [Ka]; ring
    have hs_div : s ^ (2 * a - 1) / s = s ^ (2 * a - 2) := by
      rw [← Real.rpow_sub_one hs0.ne']; congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hγ1_pos]
      have hstar_ge : Ka * ((2 * a) ^ (-(2 * a - 1)) * s ^ (2 * a - 1)) *
          Real.exp (-(Real.pi * s / 2)) ≤ pearsonIVGammaStar a s := by
        rw [hstar_eq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge hKa.le) hexp_ge
          (Real.exp_pos _).le (by positivity)
      calc c₁ * s ^ (2 * a - 2) * pearsonIVGamma 1 s
          ≤ c₁ * s ^ (2 * a - 2) *
              (s * Real.exp (-(Real.pi * s / 2)) / (1 - Real.exp (-Real.pi))) :=
            mul_le_mul_of_nonneg_left hγ1_le (by positivity)
        _ = k₁ * (Ka * ((2 * a) ^ (-(2 * a - 1)) * (s ^ (2 * a - 2) * s)) *
              Real.exp (-(Real.pi * s / 2))) := by dsimp [c₁]; field_simp [h1ep.ne']
        _ = k₁ * (Ka * ((2 * a) ^ (-(2 * a - 1)) * s ^ (2 * a - 1)) *
              Real.exp (-(Real.pi * s / 2))) := by rw [← hs_div, div_mul_cancel₀ _ hs0.ne']
        _ ≤ k₁ * pearsonIVGammaStar a s := mul_le_mul_of_nonneg_left hstar_ge hk₁.le
        _ ≤ pearsonIVGamma a s := hγ_ge_k1
    · rw [div_le_iff₀ hγ1_pos]
      have hstar_le : pearsonIVGammaStar a s ≤
          Ka * (((4 * a ^ 2 + 1) / (4 * a ^ 2)) ^ (a - 1 / 2) * s ^ (2 * a - 1)) *
            (Real.exp (2 * a) * Real.exp (-(Real.pi * s / 2))) := by
        rw [hstar_eq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hKa.le) hexp_le
          (Real.exp_pos _).le (by positivity)
      calc pearsonIVGamma a s ≤ k₂ * pearsonIVGammaStar a s := hγ_le_k2
        _ ≤ k₂ * (Ka * (((4 * a ^ 2 + 1) / (4 * a ^ 2)) ^ (a - 1 / 2) * s ^ (2 * a - 1)) *
              (Real.exp (2 * a) * Real.exp (-(Real.pi * s / 2)))) :=
            mul_le_mul_of_nonneg_left hstar_le hk₂.le
        _ = c₂ * (s ^ (2 * a - 1) / s) * (s * Real.exp (-(Real.pi * s / 2))) := by
            dsimp [c₂]; field_simp [hs0.ne']
        _ = c₂ * s ^ (2 * a - 2) * (s * Real.exp (-(Real.pi * s / 2))) := by rw [hs_div]
        _ ≤ c₂ * s ^ (2 * a - 2) * pearsonIVGamma 1 s :=
            mul_le_mul_of_nonneg_left hγ1_ge (by positivity)
  have hc12 : c₁ ≤ c₂ := by
    have h1 := hbound (s := 1) le_rfl
    simpa only [Real.one_rpow, mul_one] using h1.1.trans h1.2
  exact ⟨c₁, c₂, by dsimp [c₁]; positivity, hc12, hbound⟩

end Section6Asymptotic

end Papers.arxiv_2605_01586
