module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumadhu Rubaiyat, Jorge I. Poveda,
   "Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov
   Functions", arXiv:2610.00657, https://arxiv.org/abs/2610.00657. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00657.Extinction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Catalog of Fixed-Time Extinction Dissipation Functions

This module verifies the fixed-time extinction property `HasFxTExtinction` for every parametric
family of positive-definite dissipation functions in the catalog, together with two sharpness
counterexamples showing that neither the small-argument condition nor the large-argument linear
lower bound can be dropped. All proofs use only standard Lean axioms.

## Main declarations

- Power, exponential, hyperbolic, logarithmic, and rational families:
  `hasFxTExtinction_id`, `hasFxTExtinction_twoPower_rpow`, `hasFxTExtinction_mul_max_rpow`,
  `hasFxTExtinction_rpow_mul_one_add_rpow`, `hasFxTExtinction_rpow_mul_exp_rpow`,
  `hasFxTExtinction_min_inv_mul_exp`, `hasFxTExtinction_mul_exp_rpow_sub_one`,
  `hasFxTExtinction_mul_sinh_rpow`, `hasFxTExtinction_log_one_add_rpow_add_rpow`,
  `hasFxTExtinction_rational_rpow_add_sq`, `hasFxTExtinction_max_rpow_sub`, and
  `hasFxTExtinction_inv_mul_exp_rpow_mul_rpow_sub`.
- Linear-minus-bounded and dead-zone perturbation families:
  `hasFxTExtinction_add_rpow_sub_one_sub_exp`,
  `hasFxTExtinction_sub_deadZone_rational_mul_sin_sq`,
  `hasFxTExtinction_sub_deadZone_min_one`, `hasFxTExtinction_sub_deadZone_one_sub_exp`,
  `hasFxTExtinction_sub_deadZone_tanh`, `hasFxTExtinction_sub_deadZone_rpow_div`,
  `hasFxTExtinction_sub_deadZone_log_div`, `hasFxTExtinction_sub_deadZone_mul_exp`,
  `hasFxTExtinction_sub_deadZone_tent`, and `hasFxTExtinction_sub_min_deadZone`.
- Sharpness counterexamples: `not_hasFxTExtinction_half` and `not_hasFxTExtinction_sqrt`.

## Source correspondence

Formalizes `arXiv:2610.00657` (`ACC2026.tex`):
- Table I, left column:
  row 1 (`hasFxTExtinction_id`, from `memFxTExtinction_id` in `Extinction.lean`),
  row 2 (`hasFxTExtinction_twoPower_rpow`), row 3 (`hasFxTExtinction_mul_max_rpow`),
  row 4 (`hasFxTExtinction_rpow_mul_one_add_rpow`), row 5 (`hasFxTExtinction_rpow_mul_exp_rpow`),
  row 6 (`hasFxTExtinction_min_inv_mul_exp`), row 7 (`hasFxTExtinction_mul_exp_rpow_sub_one`),
  row 8 (`hasFxTExtinction_mul_sinh_rpow`), row 9 (`hasFxTExtinction_log_one_add_rpow_add_rpow`),
  row 10 (`hasFxTExtinction_rational_rpow_add_sq`), row 11 (`hasFxTExtinction_max_rpow_sub`).
- Section II.B discussion after Lemma 1: `hasFxTExtinction_inv_mul_exp_rpow_mul_rpow_sub`.
- Table I, right column:
  row 1 (`hasFxTExtinction_add_rpow_sub_one_sub_exp`),
  row 2 (`hasFxTExtinction_sub_deadZone_rational_mul_sin_sq`),
  row 3 (`hasFxTExtinction_sub_deadZone_min_one`),
  row 4 (`hasFxTExtinction_sub_deadZone_one_sub_exp`),
  row 5 (`hasFxTExtinction_sub_deadZone_tanh`),
  row 6 (`hasFxTExtinction_sub_deadZone_rpow_div`),
  row 7 (`hasFxTExtinction_sub_deadZone_log_div`),
  row 8 (`hasFxTExtinction_sub_deadZone_mul_exp`),
  row 9 (`hasFxTExtinction_sub_deadZone_tent`),
  row 10 (`hasFxTExtinction_sub_min_deadZone`).
- Sharpness witnesses for Lemma 1:
  `not_hasFxTExtinction_half` (condition (a)) and `not_hasFxTExtinction_sqrt` (condition (b)).

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2610_00657

/-! ## Private Domination and Dead-Zone Helpers -/

private lemma rpow_dominates_small {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s ≤ ε → s ≤ c * s ^ α := by
  let ε : ℝ := c ^ (1 / (1 - α))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨ε, Real.rpow_pos_of_pos hc _, fun s hs hsε ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Real.zero_rpow hα0.ne']
  · have hpow : s ^ (1 - α) ≤ c := by
      calc s ^ (1 - α) ≤ ε ^ (1 - α) := Real.rpow_le_rpow hs hsε h1α.le
        _ = c := by
            dsimp [ε]
            rw [← Real.rpow_mul hc.le, one_div_mul_cancel h1α.ne', Real.rpow_one]
    calc s = s ^ (1 - α) * s ^ α := by
          rw [← Real.rpow_add hs_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ c * s ^ α := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hs α)

private lemma rpow_dominates_large {c β : ℝ} (hc : 0 < c) (hβ1 : 1 < β) :
    ∃ H : ℝ, 0 < H ∧ ∀ s : ℝ, 0 ≤ s → s - H ≤ c * s ^ β := by
  let H : ℝ := c ^ (-(1 / (β - 1)))
  have hH : 0 < H := Real.rpow_pos_of_pos hc _
  have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ1
  refine ⟨H, hH, fun s hs ↦ ?_⟩
  by_cases hsH : s ≤ H
  · have hnonneg : 0 ≤ c * s ^ β := mul_nonneg hc.le (Real.rpow_nonneg hs β)
    linarith
  · push Not at hsH
    have hs_pos : 0 < s := hH.trans hsH
    have hpow : c⁻¹ ≤ s ^ (β - 1) := by
      calc c⁻¹ = c ^ (-1 : ℝ) := (Real.rpow_neg_one c).symm
        _ = H ^ (β - 1) := by
            dsimp [H]
            rw [← Real.rpow_mul hc.le, neg_mul, one_div_mul_cancel hβ1_pos.ne']
        _ ≤ s ^ (β - 1) := Real.rpow_le_rpow hH.le hsH.le hβ1_pos.le
    have hmul : 1 ≤ c * s ^ (β - 1) := by
      have := mul_le_mul_of_nonneg_left hpow hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at this
    have hs_le : s ≤ c * s ^ β := by
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (c * s ^ (β - 1)) * s := mul_le_mul_of_nonneg_right hmul hs
        _ = c * (s ^ (β - 1) * s ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = c * s ^ β := by rw [← Real.rpow_add hs_pos, sub_add_cancel]
    linarith

private lemma exp_sub_one_ge_pow_div_factorial {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x - 1 := by
  have hsum : ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx (n + 1)
  rw [Finset.sum_range_succ'] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  have hterm : x ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i + 1).factorial : ℝ) := by
    have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i : ℕ ↦ x ^ (i + 1) / ((i + 1).factorial : ℝ))
      (fun i _ ↦ by positivity) hmem
    rwa [Nat.sub_add_cancel hn] at hle
  linarith

private lemma exists_rpow_le_exp_sub_one {p : ℝ} (hp : 0 < p) :
    ∃ c β : ℝ, 0 < c ∧ 1 < β ∧ ∀ s : ℝ, 0 ≤ s → c * s ^ β ≤ Real.exp (s ^ p) - 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / p)
  let n : ℕ := m + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
  have hnp : 1 < (n : ℝ) * p := by
    have h1 : 1 / p < (n : ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    exact (div_lt_iff₀ hp).mp h1
  refine ⟨((n.factorial : ℝ))⁻¹, (n : ℝ) * p, by positivity, hnp, fun s hs ↦ ?_⟩
  have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs p
  have hpow : (s ^ p) ^ n = s ^ ((n : ℝ) * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs, mul_comm]
  calc ((n.factorial : ℝ))⁻¹ * s ^ ((n : ℝ) * p)
      = (s ^ p) ^ n / (n.factorial : ℝ) := by rw [hpow, div_eq_inv_mul]
    _ ≤ Real.exp (s ^ p) - 1 := exp_sub_one_ge_pow_div_factorial hsp hn1

private lemma hasFxTExtinction_sub_mul_of_deadZone {c ε : ℝ} {g : ℝ → ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε)
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_le : ∀ s : ℝ, 0 ≤ s → g s ≤ 1)
    (hg_dead : ∀ s : ℝ, 0 ≤ s → s ≤ ε → g s = 0) :
    HasFxTExtinction (fun s : ℝ ↦ s - c * g s) := by
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ s - c * g s) := by
    refine ⟨continuousOn_id.sub (continuousOn_const.mul hg_cont), ?_, fun s hs ↦ ?_⟩
    · simp [hg_dead 0 le_rfl hε.le]
    · by_cases hsε : s ≤ ε
      · simp [hg_dead s hs.le hsε, hs]
      · push Not at hsε
        have hcg : c * g s ≤ c := by simpa using mul_le_mul_of_nonneg_left (hg_le s hs.le) hc.le
        linarith
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε c hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · simp [hg_dead s hs hsε]
  · have hcg : c * g s ≤ c := by simpa using mul_le_mul_of_nonneg_left (hg_le s hs) hc.le
    linarith

private lemma hasFxTExtinction_sub_mul_deadZone {c ε : ℝ} {φ : ℝ → ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε)
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ0 : φ 0 = 0)
    (hφ_le : ∀ t : ℝ, 0 ≤ t → φ t ≤ 1) :
    HasFxTExtinction (fun s : ℝ ↦ s - c * φ (max (s - ε) 0)) := by
  have ht_cont : ContinuousOn (fun s : ℝ ↦ max (s - ε) 0) (Ici 0) :=
    (continuousOn_id.sub continuousOn_const).sup continuousOn_const
  refine hasFxTExtinction_sub_mul_of_deadZone hε hc hcε
    (hφ_cont.comp ht_cont fun _ _ ↦ le_max_right _ _)
    (fun s _ ↦ hφ_le _ (le_max_right _ _)) (fun s _ hsε ↦ ?_)
  rw [max_eq_right (sub_nonpos.mpr hsε), hφ0]

/-! ## Power, Exponential, Hyperbolic, Logarithmic, and Rational Families -/

/-- The identity map $\psi(s) = s$ has the fixed-time extinction property. -/
theorem hasFxTExtinction_id : HasFxTExtinction (fun s : ℝ ↦ s) :=
  hasFxTExtinction_iff.mpr ⟨1, memFxTExtinction_id⟩

/-- Nested two-power dissipation function $\psi(s) = (a s^p + b s^q)^r$ ($a, b, p, q, r > 0$,
$p r < 1 < q r$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_twoPower_rpow {a b p q r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpr : p * r < 1) (hqr : 1 < q * r) :
    HasFxTExtinction (fun s : ℝ ↦ (a * s ^ p + b * s ^ q) ^ r) := by
  have hinner : Continuous (fun s : ℝ ↦ a * s ^ p + b * s ^ q) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp.le)).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hq.le))
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ (a * s ^ p + b * s ^ q) ^ r) := by
    refine ⟨(hinner.rpow_const fun _ ↦ Or.inr hr.le).continuousOn, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne', Real.zero_rpow hr.ne']
    · positivity
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small (Real.rpow_pos_of_pos ha r) (mul_pos hp hr) hpr
  obtain ⟨H, _, hlarge⟩ := rpow_dominates_large (Real.rpow_pos_of_pos hb r) hqr
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have h1 : a * s ^ p ≤ a * s ^ p + b * s ^ q := by
      have : 0 ≤ b * s ^ q := mul_nonneg hb.le (Real.rpow_nonneg hs q)
      linarith
    have h2 : a ^ r * s ^ (p * r) = (a * s ^ p) ^ r := by
      rw [Real.mul_rpow ha.le (Real.rpow_nonneg hs p), ← Real.rpow_mul hs]
    calc s ≤ a ^ r * s ^ (p * r) := hsmall s hs hsε
      _ = (a * s ^ p) ^ r := h2
      _ ≤ (a * s ^ p + b * s ^ q) ^ r :=
          Real.rpow_le_rpow (mul_nonneg ha.le (Real.rpow_nonneg hs p)) h1 hr.le
  · have h1 : b * s ^ q ≤ a * s ^ p + b * s ^ q := by
      have : 0 ≤ a * s ^ p := mul_nonneg ha.le (Real.rpow_nonneg hs p)
      linarith
    have h2 : b ^ r * s ^ (q * r) = (b * s ^ q) ^ r := by
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg hs q), ← Real.rpow_mul hs]
    calc s - H ≤ b ^ r * s ^ (q * r) := hlarge s hs
      _ = (b * s ^ q) ^ r := h2
      _ ≤ (a * s ^ p + b * s ^ q) ^ r :=
          Real.rpow_le_rpow (mul_nonneg hb.le (Real.rpow_nonneg hs q)) h1 hr.le

/-- Scaled maximum-of-powers dissipation function $\psi(s) = a \max(s^p, s^q)$
($a > 0$, $0 < p < 1 < q$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_mul_max_rpow {a p q : ℝ} (ha : 0 < a)
    (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q) :
    HasFxTExtinction (fun s : ℝ ↦ a * max (s ^ p) (s ^ q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hcont : ContinuousOn (fun s : ℝ ↦ a * max (s ^ p) (s ^ q)) (Ici 0) :=
    continuousOn_const.mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.sup
        (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn)
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ a * max (s ^ p) (s ^ q)) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · exact mul_pos ha (lt_of_lt_of_le (Real.rpow_pos_of_pos hs p) (le_max_left _ _))
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small ha hp0 hp1
  obtain ⟨H, _, hlarge⟩ := rpow_dominates_large ha hq1
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · exact (hsmall s hs hsε).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
  · exact (hlarge s hs).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le)

/-- Product-power dissipation function $\psi(s) = a s^p (1 + s)^q$ ($a > 0$, $0 < p < 1$,
$1 - p < q$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_rpow_mul_one_add_rpow {a p q : ℝ} (ha : 0 < a)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 - p < q) :
    HasFxTExtinction (fun s : ℝ ↦ a * s ^ p * (1 + s) ^ q) := by
  have hq0 : 0 < q := by linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ a * s ^ p * (1 + s) ^ q) (Ici 0) :=
    (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hq0.le).continuousOn
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ a * s ^ p * (1 + s) ^ q) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne']
    · positivity
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small ha hp0 hp1
  obtain ⟨H, _, hlarge⟩ := rpow_dominates_large ha (by linarith : 1 < p + q)
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have h1 : (1 : ℝ) ≤ (1 + s) ^ q := by
      simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ 1 + s) hq0.le
    calc s ≤ a * s ^ p := hsmall s hs hsε
      _ = a * s ^ p * 1 := (mul_one _).symm
      _ ≤ a * s ^ p * (1 + s) ^ q :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le (Real.rpow_nonneg hs p))
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hpq : 0 < p + q := by linarith
      have h0 : 0 - H ≤ 0 := by
        simpa [Real.zero_rpow hpq.ne'] using hlarge 0 le_rfl
      simpa [Real.zero_rpow hp0.ne'] using h0
    · have h1 : s ^ q ≤ (1 + s) ^ q := Real.rpow_le_rpow hs (by linarith) hq0.le
      calc s - H ≤ a * s ^ (p + q) := hlarge s hs
        _ = a * s ^ p * s ^ q := by rw [Real.rpow_add hs_pos, mul_assoc]
        _ ≤ a * s ^ p * (1 + s) ^ q :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le (Real.rpow_nonneg hs p))

/-- Power-exponential dissipation function $\psi(s) = a s^p \exp(b s^q)$ ($a, b, q > 0$,
$0 < p < 1$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_rpow_mul_exp_rpow {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    HasFxTExtinction (fun s : ℝ ↦ a * s ^ p * Real.exp (b * s ^ q)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ a * s ^ p * Real.exp (b * s ^ q)) (Ici 0) :=
    (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hq.le))).continuousOn
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ a * s ^ p * Real.exp (b * s ^ q)) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne']
    · positivity
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small ha hp0 hp1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / q)
  have hnq : 1 < (n : ℝ) * q := (div_lt_iff₀ hq).mp hn
  have hc : 0 < a * b ^ n / (n.factorial : ℝ) := by positivity
  obtain ⟨H, _, hlarge⟩ := rpow_dominates_large hc (by linarith : 1 < p + (n : ℝ) * q)
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have hexp : (1 : ℝ) ≤ Real.exp (b * s ^ q) :=
      Real.one_le_exp (mul_nonneg hb.le (Real.rpow_nonneg hs q))
    calc s ≤ a * s ^ p := hsmall s hs hsε
      _ = a * s ^ p * 1 := (mul_one _).symm
      _ ≤ a * s ^ p * Real.exp (b * s ^ q) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg ha.le (Real.rpow_nonneg hs p))
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hpnq : 0 < p + (n : ℝ) * q := by linarith
      have h0 : 0 - H ≤ 0 := by
        simpa [Real.zero_rpow hpnq.ne'] using hlarge 0 le_rfl
      simpa [Real.zero_rpow hp0.ne'] using h0
    · have hbsq : 0 ≤ b * s ^ q := mul_nonneg hb.le (Real.rpow_nonneg hs q)
      have hexp : (b * s ^ q) ^ n / (n.factorial : ℝ) ≤ Real.exp (b * s ^ q) :=
        Real.pow_div_factorial_le_exp (b * s ^ q) hbsq n
      have hpow : (s ^ q) ^ n = s ^ ((n : ℝ) * q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs, mul_comm]
      calc s - H ≤ (a * b ^ n / (n.factorial : ℝ)) * s ^ (p + (n : ℝ) * q) := hlarge s hs
        _ = a * s ^ p * ((b * s ^ q) ^ n / (n.factorial : ℝ)) := by
            rw [Real.rpow_add hs_pos, mul_pow, hpow]; ring
        _ ≤ a * s ^ p * Real.exp (b * s ^ q) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg ha.le (Real.rpow_nonneg hs p))

/-- Exponential-power dissipation function $\psi(s) = \kappa^{-1} \exp(s^p) s^{1 - p}$
($\kappa > 0$, $0 < p < 1$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_inv_mul_exp_rpow_mul_rpow_sub {κ p : ℝ} (hκ : 0 < κ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasFxTExtinction (fun s : ℝ ↦ κ⁻¹ * Real.exp (s ^ p) * s ^ (1 - p)) := by
  have hfun : (fun s : ℝ ↦ κ⁻¹ * Real.exp (s ^ p) * s ^ (1 - p)) =
      (fun s : ℝ ↦ κ⁻¹ * s ^ (1 - p) * Real.exp (1 * s ^ p)) := by
    ext s; rw [one_mul]; ring
  rw [hfun]
  exact hasFxTExtinction_rpow_mul_exp_rpow (inv_pos.mpr hκ) zero_lt_one
    (sub_pos.mpr hp1) (by linarith) hp0

/-- Clamped exponential dissipation function $\psi(s) = \min(\kappa^{-1} e^s, s)$ ($\kappa > 0$)
has the fixed-time extinction property. -/
theorem hasFxTExtinction_min_inv_mul_exp {κ : ℝ} (hκ : 0 < κ) :
    HasFxTExtinction (fun s : ℝ ↦ min (κ⁻¹ * Real.exp s) s) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ min (κ⁻¹ * Real.exp s) s) (Ici 0) :=
    (continuousOn_const.mul Real.continuous_exp.continuousOn).inf continuousOn_id
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ min (κ⁻¹ * Real.exp s) s) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [min_eq_right (inv_pos.mpr hκ).le]
    · exact lt_min (mul_pos (inv_pos.mpr hκ) (Real.exp_pos s)) hs
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd κ⁻¹ (4 * κ) (inv_pos.mpr hκ)
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have hexp : κ⁻¹ ≤ κ⁻¹ * Real.exp s := by
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp hs) (inv_pos.mpr hκ).le
    exact le_min (hsε.trans hexp) le_rfl
  · by_cases hs4 : s ≤ 4 * κ
    · have hnonneg : 0 ≤ min (κ⁻¹ * Real.exp s) s :=
        le_min (mul_nonneg (inv_pos.mpr hκ).le (Real.exp_pos s).le) hs
      linarith
    · push Not at hs4
      have hsq : s ^ 2 / 4 ≤ Real.exp s := by
        have h1 : s / 2 + 1 ≤ Real.exp (s / 2) := Real.add_one_le_exp (s / 2)
        have h2 : (s / 2 + 1) ^ 2 ≤ Real.exp (s / 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        have h3 : Real.exp (s / 2) ^ 2 = Real.exp s := by
          rw [sq, ← Real.exp_add]; ring_nf
        nlinarith
      have hκs : κ * s ≤ Real.exp s := by nlinarith
      have hle : s ≤ κ⁻¹ * Real.exp s := by
        have := mul_le_mul_of_nonneg_left hκs (inv_pos.mpr hκ).le
        rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at this
      rw [min_eq_right hle]
      linarith

/-- Shifted exponential-power dissipation function $\psi(s) = a (\exp(s^p) - 1)$
($a > 0$, $0 < p < 1$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_mul_exp_rpow_sub_one {a p : ℝ} (ha : 0 < a)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasFxTExtinction (fun s : ℝ ↦ a * (Real.exp (s ^ p) - 1)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ a * (Real.exp (s ^ p) - 1)) (Ici 0) :=
    continuousOn_const.mul
      ((Real.continuous_exp.comp
        (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)).continuousOn.sub continuousOn_const)
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ a * (Real.exp (s ^ p) - 1)) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne']
    · exact mul_pos ha (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hs p)))
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small ha hp0 hp1
  obtain ⟨c, β, hc, hβ1, hexp_lb⟩ := exists_rpow_le_exp_sub_one hp0
  obtain ⟨H, _, hlarge⟩ := rpow_dominates_large (mul_pos ha hc) hβ1
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have h1 : s ^ p ≤ Real.exp (s ^ p) - 1 := by linarith [Real.add_one_le_exp (s ^ p)]
    exact (hsmall s hs hsε).trans (mul_le_mul_of_nonneg_left h1 ha.le)
  · calc s - H ≤ (a * c) * s ^ β := hlarge s hs
      _ = a * (c * s ^ β) := mul_assoc a c _
      _ ≤ a * (Real.exp (s ^ p) - 1) := mul_le_mul_of_nonneg_left (hexp_lb s hs) ha.le

/-- Hyperbolic-sine-power dissipation function $\psi(s) = a \sinh(s^p)$ ($a > 0$, $0 < p < 1$)
has the fixed-time extinction property. -/
theorem hasFxTExtinction_mul_sinh_rpow {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1) :
    HasFxTExtinction (fun s : ℝ ↦ a * Real.sinh (s ^ p)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ a * Real.sinh (s ^ p)) (Ici 0) :=
    continuousOn_const.mul
      (Real.continuous_sinh.comp
        (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)).continuousOn
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ a * Real.sinh (s ^ p)) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne']
    · exact mul_pos ha (Real.sinh_pos_iff.mpr (Real.rpow_pos_of_pos hs p))
  have hsinh_lb : ∀ s : ℝ, 0 ≤ s → (Real.exp (s ^ p) - 1) / 2 ≤ Real.sinh (s ^ p) := fun s hs ↦ by
    rw [Real.sinh_eq]
    have hneg : Real.exp (-(s ^ p)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hs p])
    linarith
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small (half_pos ha) hp0 hp1
  obtain ⟨c, β, hc, hβ1, hexp_lb⟩ := exists_rpow_le_exp_sub_one hp0
  obtain ⟨H, _, hlarge⟩ := rpow_dominates_large (mul_pos (half_pos ha) hc) hβ1
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have h1 : s ^ p ≤ Real.exp (s ^ p) - 1 := by linarith [Real.add_one_le_exp (s ^ p)]
    calc s ≤ (a / 2) * s ^ p := hsmall s hs hsε
      _ ≤ a * ((Real.exp (s ^ p) - 1) / 2) := by
          rw [show (a / 2) * s ^ p = a * (s ^ p / 2) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ ≤ a * Real.sinh (s ^ p) := mul_le_mul_of_nonneg_left (hsinh_lb s hs) ha.le
  · calc s - H ≤ (a / 2 * c) * s ^ β := hlarge s hs
      _ = a * ((c * s ^ β) / 2) := by ring
      _ ≤ a * ((Real.exp (s ^ p) - 1) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hexp_lb s hs]) ha.le
      _ ≤ a * Real.sinh (s ^ p) := mul_le_mul_of_nonneg_left (hsinh_lb s hs) ha.le

/-- Logarithmic-power dissipation function $\psi(s) = a \log(1 + s^p) + b s^q$
($a, b > 0$, $0 < p < 1 < q$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_log_one_add_rpow_add_rpow {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 < q) :
    HasFxTExtinction (fun s : ℝ ↦ a * Real.log (1 + s ^ p) + b * s ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hlog_cont : ContinuousOn (fun s : ℝ ↦ Real.log (1 + s ^ p)) (Ici 0) :=
    (continuousOn_const.add (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).log
      fun s hs ↦ by dsimp; linarith [Real.rpow_nonneg hs p]
  have hcont : ContinuousOn (fun s : ℝ ↦ a * Real.log (1 + s ^ p) + b * s ^ q) (Ici 0) :=
    (continuousOn_const.mul hlog_cont).add
      (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn)
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ a * Real.log (1 + s ^ p) + b * s ^ q) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · have hlog_pos : 0 < Real.log (1 + s ^ p) :=
        Real.log_pos (by linarith [Real.rpow_pos_of_pos hs p])
      positivity
  obtain ⟨ε₀, hε₀, hsmall⟩ := rpow_dominates_small (half_pos ha) hp0 hp1
  obtain ⟨H, _, hlarge⟩ := rpow_dominates_large hb hq1
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd (min ε₀ 1) H (lt_min hε₀ zero_lt_one)
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have hs1 : s ≤ 1 := hsε.trans (min_le_right ε₀ 1)
    have hsp1 : s ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow hs hs1 hp0.le
    have hsp0 : 0 ≤ s ^ p := Real.rpow_nonneg hs p
    have h1sp_pos : 0 < 1 + s ^ p := by linarith
    have hlog_lb : s ^ p / 2 ≤ Real.log (1 + s ^ p) := by
      have h1 : 1 - (1 + s ^ p)⁻¹ ≤ Real.log (1 + s ^ p) :=
        Real.one_sub_inv_le_log_of_pos h1sp_pos
      have h2 : s ^ p / (1 + s ^ p) = 1 - (1 + s ^ p)⁻¹ := by
        field_simp; ring
      have h3 : s ^ p / 2 ≤ s ^ p / (1 + s ^ p) :=
        div_le_div_of_nonneg_left hsp0 h1sp_pos (by linarith)
      linarith
    have hbq : 0 ≤ b * s ^ q := mul_nonneg hb.le (Real.rpow_nonneg hs q)
    calc s ≤ (a / 2) * s ^ p := hsmall s hs (hsε.trans (min_le_left ε₀ 1))
      _ = a * (s ^ p / 2) := by ring
      _ ≤ a * Real.log (1 + s ^ p) := mul_le_mul_of_nonneg_left hlog_lb ha.le
      _ ≤ a * Real.log (1 + s ^ p) + b * s ^ q := by linarith
  · have hlog_nonneg : 0 ≤ Real.log (1 + s ^ p) :=
      Real.log_nonneg (by linarith [Real.rpow_nonneg hs p])
    have halog : 0 ≤ a * Real.log (1 + s ^ p) := mul_nonneg ha.le hlog_nonneg
    linarith [hlarge s hs]

/-- Rational power-quadratic dissipation function
$\psi(s) = \frac{a s^p}{1 + s^p} + \frac{s^2}{1 + s}$ ($a > 0$, $0 < p < 1$) has the fixed-time
extinction property. -/
theorem hasFxTExtinction_rational_rpow_add_sq {a p : ℝ} (ha : 0 < a)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasFxTExtinction (fun s : ℝ ↦ a * s ^ p / (1 + s ^ p) + s ^ 2 / (1 + s)) := by
  have hcont1 : ContinuousOn (fun s : ℝ ↦ a * s ^ p / (1 + s ^ p)) (Ici 0) :=
    (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).div
      (continuousOn_const.add (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn)
      fun s hs ↦ by linarith [Real.rpow_nonneg hs p]
  have hcont2 : ContinuousOn (fun s : ℝ ↦ s ^ 2 / (1 + s)) (Ici 0) :=
    (continuousOn_id.pow 2).div (continuousOn_const.add continuousOn_id)
      fun s hs ↦ by linarith [mem_Ici.mp hs]
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ a * s ^ p / (1 + s ^ p) + s ^ 2 / (1 + s)) := by
    refine ⟨hcont1.add hcont2, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne']
    · have h1 : 0 < a * s ^ p / (1 + s ^ p) := by positivity
      have h2 : 0 < s ^ 2 / (1 + s) := by positivity
      linarith
  obtain ⟨ε₀, hε₀, hsmall⟩ := rpow_dominates_small (half_pos ha) hp0 hp1
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd (min ε₀ 1) 1 (lt_min hε₀ zero_lt_one)
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · have hs1 : s ≤ 1 := hsε.trans (min_le_right ε₀ 1)
    have hsp1 : s ^ p ≤ 1 := by simpa using Real.rpow_le_rpow hs hs1 hp0.le
    have h1sp_pos : 0 < 1 + s ^ p := by linarith [Real.rpow_nonneg hs p]
    have hterm1 : (a / 2) * s ^ p ≤ a * s ^ p / (1 + s ^ p) := by
      rw [show (a / 2) * s ^ p = (a * s ^ p) / 2 by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg ha.le (Real.rpow_nonneg hs p)) h1sp_pos
        (by linarith)
    have hterm2 : 0 ≤ s ^ 2 / (1 + s) := by positivity
    linarith [hsmall s hs (hsε.trans (min_le_left ε₀ 1))]
  · have h1s : 0 < 1 + s := by linarith
    have hterm1 : 0 ≤ a * s ^ p / (1 + s ^ p) := by
      exact div_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hs p))
        (by linarith [Real.rpow_nonneg hs p])
    have hterm2 : s - 1 ≤ s ^ 2 / (1 + s) := by
      rw [le_div_iff₀ h1s]
      nlinarith
    linarith

/-- Piecewise-maximum power-and-shift dissipation function $\psi(s) = \max(a s^p, s - H)$
($a, H > 0$, $0 < p < 1$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_max_rpow_sub {a H p : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasFxTExtinction (fun s : ℝ ↦ max (a * s ^ p) (s - H)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ max (a * s ^ p) (s - H)) (Ici 0) :=
    (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).sup
      (continuousOn_id.sub continuousOn_const)
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ max (a * s ^ p) (s - H)) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne', max_eq_left (neg_nonpos.mpr hH.le)]
    · exact lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hs p)) (le_max_left _ _)
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small ha hp0 hp1
  exact hasFxTExtinction_of_deadZone_and_lowerBound hpd ε H hε
    (fun s hs hsε ↦ (hsmall s hs hsε).trans (le_max_left _ _))
    (fun _ _ ↦ le_max_right _ _)

/-! ## Linear-Minus-Bounded and Dead-Zone Perturbation Families -/

/-- Linear plus sublinear power minus bounded exponential dissipation function
$\psi(s) = s + c s^p - r (1 - e^{-s})$ ($c > 0$, $0 < r \le 1$, $0 < p < 1$) has the fixed-time
extinction property. -/
theorem hasFxTExtinction_add_rpow_sub_one_sub_exp {c r p : ℝ} (hc : 0 < c)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    HasFxTExtinction (fun s : ℝ ↦ s + c * s ^ p - r * (1 - Real.exp (-s))) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s + c * s ^ p - r * (1 - Real.exp (-s))) (Ici 0) :=
    (continuousOn_id.add
      (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn)).sub
      (continuousOn_const.mul
        (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn))
  have hrem_le : ∀ s : ℝ, 0 ≤ s → r * (1 - Real.exp (-s)) ≤ s := fun s hs ↦ by
    have h1 : 0 ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]
    have h2 : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
    nlinarith
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ s + c * s ^ p - r * (1 - Real.exp (-s))) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [Real.zero_rpow hp0.ne']
    · have hcp : 0 < c * s ^ p := mul_pos hc (Real.rpow_pos_of_pos hs p)
      linarith [hrem_le s hs.le]
  obtain ⟨ε, hε, hsmall⟩ := rpow_dominates_small hc hp0 hp1
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε r hε
    (fun s hs hsε ↦ ?_) (fun s hs ↦ ?_)
  · linarith [hsmall s hs hsε, hrem_le s hs]
  · have hcp : 0 ≤ c * s ^ p := mul_nonneg hc.le (Real.rpow_nonneg hs p)
    have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
    nlinarith

/-- Dead-zone oscillatory rational perturbation
$\psi(s) = s - c \frac{[s - \varepsilon]_+}{1 + [s - \varepsilon]_+} \sin^2 s$
($\varepsilon > 0$, $0 < c \le \varepsilon$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_rational_mul_sin_sq {c ε : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hcε : c ≤ ε) :
    HasFxTExtinction
      (fun s : ℝ ↦ s - c * (max (s - ε) 0 / (1 + max (s - ε) 0)) * (Real.sin s) ^ 2) := by
  have hfun : (fun s : ℝ ↦ s - c * (max (s - ε) 0 / (1 + max (s - ε) 0)) * (Real.sin s) ^ 2) =
      (fun s : ℝ ↦ s - c * ((max (s - ε) 0 / (1 + max (s - ε) 0)) * (Real.sin s) ^ 2)) := by
    ext s; ring
  rw [hfun]
  have ht_cont : ContinuousOn (fun s : ℝ ↦ max (s - ε) 0) (Ici 0) :=
    (continuousOn_id.sub continuousOn_const).sup continuousOn_const
  have hg_cont : ContinuousOn
      (fun s : ℝ ↦ (max (s - ε) 0 / (1 + max (s - ε) 0)) * (Real.sin s) ^ 2) (Ici 0) :=
    (ht_cont.div (continuousOn_const.add ht_cont)
      fun s _ ↦ by dsimp; linarith [le_max_right (s - ε) 0]).mul
      (Real.continuous_sin.continuousOn.pow 2)
  refine hasFxTExtinction_sub_mul_of_deadZone hε hc hcε hg_cont (fun s _ ↦ ?_) (fun s _ hsε ↦ ?_)
  · have ht0 : 0 ≤ max (s - ε) 0 := le_max_right _ _
    have hfrac : max (s - ε) 0 / (1 + max (s - ε) 0) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by linarith)
    have hfrac0 : 0 ≤ max (s - ε) 0 / (1 + max (s - ε) 0) := div_nonneg ht0 (by linarith)
    have hsin : (Real.sin s) ^ 2 ≤ 1 := Real.sin_sq_le_one s
    nlinarith
  · rw [max_eq_right (sub_nonpos.mpr hsε), zero_div, zero_mul]

/-- Dead-zone saturated-ramp perturbation $\psi(s) = s - c \min([s - \varepsilon]_+, 1)$
($\varepsilon > 0$, $0 < c \le \varepsilon$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_min_one {c ε : ℝ} (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε) :
    HasFxTExtinction (fun s : ℝ ↦ s - c * min (max (s - ε) 0) 1) :=
  hasFxTExtinction_sub_mul_deadZone hε hc hcε
    (continuousOn_id.inf continuousOn_const) (by simp) (fun t _ ↦ min_le_right t 1)

/-- Dead-zone exponential saturation perturbation $\psi(s) = s - c (1 - e^{-[s - \varepsilon]_+})$
($\varepsilon > 0$, $0 < c \le \varepsilon$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_one_sub_exp {c ε : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hcε : c ≤ ε) :
    HasFxTExtinction (fun s : ℝ ↦ s - c * (1 - Real.exp (-max (s - ε) 0))) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 - Real.exp (-t)) (Ici 0) :=
    continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn
  exact hasFxTExtinction_sub_mul_deadZone hε hc hcε hcont
    (by simp) (fun t _ ↦ by linarith [Real.exp_pos (-t)])

/-- Dead-zone hyperbolic-tangent perturbation $\psi(s) = s - c \tanh([s - \varepsilon]_+)$
($\varepsilon > 0$, $0 < c \le \varepsilon$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_tanh {c ε : ℝ} (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε) :
    HasFxTExtinction (fun s : ℝ ↦ s - c * Real.tanh (max (s - ε) 0)) := by
  have htanh_cont : ContinuousOn Real.tanh (Ici 0) := by
    have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    exact (Real.continuous_sinh.div Real.continuous_cosh
      fun t ↦ (Real.cosh_pos t).ne').continuousOn
  refine hasFxTExtinction_sub_mul_deadZone hε hc hcε htanh_cont ?_ (fun t _ ↦ ?_)
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, zero_div]
  · rw [Real.tanh_eq_sinh_div_cosh]
    refine div_le_one_of_le₀ ?_ (Real.cosh_pos t).le
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-t)]

/-- Dead-zone power-rational perturbation
$\psi(s) = s - c \frac{[s - \varepsilon]_+^p}{1 + [s - \varepsilon]_+^p}$
($\varepsilon > 0$, $0 < c \le \varepsilon$, $p > 0$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_rpow_div {c ε p : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hcε : c ≤ ε) (hp : 0 < p) :
    HasFxTExtinction
      (fun s : ℝ ↦ s - c * ((max (s - ε) 0) ^ p / (1 + (max (s - ε) 0) ^ p))) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p / (1 + t ^ p)) (Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousOn.div
      (continuousOn_const.add (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousOn)
      fun t ht ↦ by linarith [Real.rpow_nonneg ht p]
  refine hasFxTExtinction_sub_mul_deadZone hε hc hcε hcont ?_ (fun t ht ↦ ?_)
  · simp [Real.zero_rpow hp.ne']
  · exact div_le_one_of_le₀ (by linarith) (by linarith [Real.rpow_nonneg ht p])

/-- Dead-zone logarithmic-rational perturbation
$\psi(s) = s - c \frac{\log(1 + [s - \varepsilon]_+)}{1 + \log(1 + [s - \varepsilon]_+)}$
($\varepsilon > 0$, $0 < c \le \varepsilon$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_log_div {c ε : ℝ} (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε) :
    HasFxTExtinction
      (fun s : ℝ ↦ s - c *
        (Real.log (1 + max (s - ε) 0) / (1 + Real.log (1 + max (s - ε) 0)))) := by
  have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) :=
    (continuousOn_const.add continuousOn_id).log fun t ht ↦ by dsimp; linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t) / (1 + Real.log (1 + t))) (Ici 0) :=
    hlog.div (continuousOn_const.add hlog) fun t ht ↦ by
      have : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [mem_Ici.mp ht])
      linarith
  refine hasFxTExtinction_sub_mul_deadZone hε hc hcε hcont (by simp) (fun t ht ↦ ?_)
  have hnonneg : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Dead-zone gamma-bump perturbation
$\psi(s) = s - c [s - \varepsilon]_+ \exp(1 - [s - \varepsilon]_+)$
($\varepsilon > 0$, $0 < c \le \varepsilon$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_mul_exp {c ε : ℝ} (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε) :
    HasFxTExtinction (fun s : ℝ ↦ s - c * max (s - ε) 0 * Real.exp (1 - max (s - ε) 0)) := by
  have hfun : (fun s : ℝ ↦ s - c * max (s - ε) 0 * Real.exp (1 - max (s - ε) 0)) =
      (fun s : ℝ ↦ s - c * (max (s - ε) 0 * Real.exp (1 - max (s - ε) 0))) := by
    ext s; ring
  rw [hfun]
  have hcont : ContinuousOn (fun t : ℝ ↦ t * Real.exp (1 - t)) (Ici 0) :=
    continuousOn_id.mul
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn
  refine hasFxTExtinction_sub_mul_deadZone hε hc hcε hcont (by simp) (fun t _ ↦ ?_)
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc t * Real.exp (1 - t) ≤ Real.exp (t - 1) * Real.exp (1 - t) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 - t)).le
    _ = Real.exp ((t - 1) + (1 - t)) := (Real.exp_add _ _).symm
    _ = 1 := by ring_nf; exact Real.exp_zero

/-- Dead-zone triangular-bump perturbation
$\psi(s) = s - c [1 - |[s - \varepsilon]_+ - 1|]_+$
($\varepsilon > 0$, $0 < c \le \varepsilon$) has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_deadZone_tent {c ε : ℝ} (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε) :
    HasFxTExtinction (fun s : ℝ ↦ s - c * max (1 - |max (s - ε) 0 - 1|) 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ max (1 - |t - 1|) 0) (Ici 0) :=
    (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).abs)).sup continuousOn_const
  refine hasFxTExtinction_sub_mul_deadZone hε hc hcε hcont (by norm_num) (fun t _ ↦ ?_)
  exact max_le (by linarith [abs_nonneg (t - 1)]) zero_le_one

/-- Unconstrained dead-zone capped-ramp perturbation
$\psi(s) = s - \min([s - \varepsilon]_+, L)$ ($\varepsilon, L > 0$, with no upper bound on $L$)
has the fixed-time extinction property. -/
theorem hasFxTExtinction_sub_min_deadZone {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    HasFxTExtinction (fun s : ℝ ↦ s - min (max (s - ε) 0) L) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s - min (max (s - ε) 0) L) (Ici 0) :=
    continuousOn_id.sub
      (((continuousOn_id.sub continuousOn_const).sup continuousOn_const).inf continuousOn_const)
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar
      (fun s : ℝ ↦ s - min (max (s - ε) 0) L) := by
    refine ⟨hcont, ?_, fun s hs ↦ ?_⟩
    · simp [max_eq_right (neg_nonpos.mpr hε.le), min_eq_left hL.le]
    · have hlt : max (s - ε) 0 < s := max_lt (by linarith) hs
      have hle : min (max (s - ε) 0) L ≤ max (s - ε) 0 := min_le_left _ _
      linarith
  refine hasFxTExtinction_of_deadZone_and_lowerBound hpd ε L hε (fun s _ hsε ↦ ?_) (fun s _ ↦ ?_)
  · rw [max_eq_right (sub_nonpos.mpr hsε), min_eq_left hL.le, sub_zero]
  · linarith [min_le_right (max (s - ε) 0) L]

/-! ## Sharpness Counterexamples -/

/-- The sub-identity linear map $\psi(s) = s / 2$ fails the fixed-time extinction property
because it violates the small-argument dominance condition $\psi(s) \ge s$ near $0$. -/
theorem not_hasFxTExtinction_half : ¬ HasFxTExtinction (fun s : ℝ ↦ s / 2) := by
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ s / 2) :=
    ⟨continuousOn_id.div_const 2, by norm_num, fun _ hs ↦ half_pos hs⟩
  intro h
  obtain ⟨ε, _, hε, hsmall, _⟩ := (hasFxTExtinction_iff_deadZone_and_lowerBound hpd).mp h
  have := hsmall ε hε.le le_rfl
  linarith

/-- The square-root map $\psi(s) = \sqrt{s}$ fails the fixed-time extinction property because it
violates the global linear lower bound $\psi(s) \ge s - H$ for large $s$. -/
theorem not_hasFxTExtinction_sqrt : ¬ HasFxTExtinction (fun s : ℝ ↦ Real.sqrt s) := by
  have hpd : Dynamics.HybridInclusion.IsPosDefScalar (fun s : ℝ ↦ Real.sqrt s) :=
    ⟨Real.continuous_sqrt.continuousOn, Real.sqrt_zero, fun _ hs ↦ Real.sqrt_pos.mpr hs⟩
  intro h
  obtain ⟨_, H, _, _, hlarge⟩ := (hasFxTExtinction_iff_deadZone_and_lowerBound hpd).mp h
  let x : ℝ := max H 0 + 2
  have hx_nonneg : 0 ≤ x := by dsimp [x]; linarith [le_max_right H 0]
  have hxH : H + 2 ≤ x := by dsimp [x]; linarith [le_max_left H 0]
  have hx2 : 2 ≤ x := by dsimp [x]; linarith [le_max_right H 0]
  have hbound := hlarge (x ^ 2) (sq_nonneg x)
  rw [Real.sqrt_sq hx_nonneg] at hbound
  nlinarith

end Papers.arxiv_2610_00657
