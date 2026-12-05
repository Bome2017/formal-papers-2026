module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2605_19552.BlackHolesAndIndex
public import Papers.arxiv_2605_19552.ConifoldAndGVAsymptotics
public import Papers.arxiv_2605_19552.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Castelnuovo Kink Phenomenology, Fast-Spinning Ratios, Black Rings, and Phase-Transition Kink

Formalizes Section 2 (§2.4) and Section 3 (§3.2–3.3) of `arXiv:2605.19552v3` (*Large Order
Enumerative Geometry, Black Holes and Black Rings*):
1. Castelnuovo genus bound `g_max(d)` (`\eqref{gCast}`) and fixed-degree GV kink/peak
   phenomenology (`gvKinkGenus`, `gvTopGenus`, §2.4).
2. Fast-spinning BMPV ratios (`fastSpinTest1`–`fastSpinTest3`) and D4-D2-D0 black ring charges,
   charge quantization (`blackRing_q0_quantized`), and spectral-flow invariance (§3.2–3.3).
3. Exact BMPV / black-ring entropy equality at the phase-transition kink `kinkChargeExact`
   (`\eqref{omkink}`), sharp repaired large-`d` expansion `kinkOmegaApprox` (`\eqref{omkink-app}`),
   and the `1/(8d)` vs `1/(16d)` discrepancy in `DTgrowthpap_v3.tex` (§3.3.3).

## Source correspondence

- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), §2.4 (`\eqref{gCast}`) and §3.2–3.3
  (`\eqref{omkink}`, `\eqref{omkink-app}`).

## Formalization notes

- `\eqref{omkink-app}` (`DTgrowthpap_v3.tex`, §3.3.3): the `1/d` coefficient in `ω_kink(d)` is
  `-(3κ + 4c₂)/(16 d)`, not `-(3κ + 4c₂)/(8 d)`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter
open scoped Topology

/-! ### 1. Castelnuovo Bound and Fixed-Degree GV Phenomenology (§2.4) -/

section CastelnuovoAndKinkPhenomenology

/-- Positivity of `castelnuovoMaxGenus κ d`. -/
theorem castelnuovoMaxGenus_pos (κ d : ℕ) : 0 < castelnuovoMaxGenus κ d :=
  by rw [castelnuovoMaxGenus_def]; exact Nat.succ_pos _

/-- At `d = 0`, `castelnuovoMaxGenus κ 0 = 1`. -/
@[simp] theorem castelnuovoMaxGenus_zero (κ : ℕ) : castelnuovoMaxGenus κ 0 = 1 :=
  by simp [castelnuovoMaxGenus_def]

/-- Monotonicity of `castelnuovoMaxGenus κ` in degree `d`. -/
theorem castelnuovoMaxGenus_mono (κ : ℕ) : Monotone (castelnuovoMaxGenus κ) := fun _ _ _ ↦ by
  simp only [castelnuovoMaxGenus_def]
  exact Nat.add_le_add_right (Nat.div_le_div_right (by nlinarith)) 1

/-- Leading degree-squared asymptotic `g_max(d) ~ d² / (2κ)` (`\eqref{gCast}`). -/
theorem castelnuovoMaxGenus_isEquivalent {κ : ℕ} (hκ : 0 < κ) :
    (fun d : ℕ ↦ (castelnuovoMaxGenus κ d : ℝ)) ~[atTop] fun d ↦ (d : ℝ) ^ 2 / (2 * (κ : ℝ)) := by
  have hκR : (0 : ℝ) < κ := Nat.cast_pos.mpr hκ
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun d _ ↦ by positivity⟩)]
  have hlo (d : ℕ) (hd : 1 ≤ d) :
      (1 : ℝ) ≤ (castelnuovoMaxGenus κ d : ℝ) / ((d : ℝ) ^ 2 / (2 * (κ : ℝ))) := by
    have hltR : (d * d + κ * d : ℝ) < (((d * d + κ * d) / (2 * κ) : ℕ) + 1) * (2 * κ) := by
      have hlt := Nat.lt_div_mul_add (by omega : 0 < 2 * κ) (a := d * d + κ * d)
      exact_mod_cast (by nlinarith : d * d + κ * d < ((d * d + κ * d) / (2 * κ) + 1) * (2 * κ))
    have hle : (d * d + κ * d : ℝ) / (2 * κ) - 1 < ((d * d + κ * d) / (2 * κ) : ℕ) := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * κ)).mpr hltR]
    have hq : (d : ℝ) ^ 2 / (2 * (κ : ℝ)) ≤ (castelnuovoMaxGenus κ d : ℝ) := by
      rw [castelnuovoMaxGenus_def]; push_cast
      linarith [show (d : ℝ) ^ 2 / (2 * κ) ≤ (d * d + κ * d : ℝ) / (2 * κ) by
        rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith]
    exact (one_le_div (by positivity : (0 : ℝ) < (d : ℝ) ^ 2 / (2 * (κ : ℝ)))).mpr hq
  have hhi (d : ℕ) (hd : 1 ≤ d) :
      (castelnuovoMaxGenus κ d : ℝ) / ((d : ℝ) ^ 2 / (2 * (κ : ℝ))) ≤
        1 + κ / (d : ℝ) + 2 * κ / (d : ℝ) ^ 2 := by
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hdmR : (((d * d + κ * d) / (2 * κ) : ℕ) : ℝ) * (2 * κ) ≤ d * d + κ * d := by
      exact_mod_cast Nat.div_mul_le_self (d * d + κ * d) (2 * κ)
    have hq : (castelnuovoMaxGenus κ d : ℝ) ≤ (d * d + κ * d : ℝ) / (2 * κ) + 1 := by
      rw [castelnuovoMaxGenus_def]; push_cast
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * κ)).mpr hdmR]
    calc (castelnuovoMaxGenus κ d : ℝ) / ((d : ℝ) ^ 2 / (2 * (κ : ℝ)))
        ≤ ((d * d + κ * d : ℝ) / (2 * κ) + 1) / ((d : ℝ) ^ 2 / (2 * (κ : ℝ))) := by gcongr
      _ = 1 + κ / (d : ℝ) + 2 * κ / (d : ℝ) ^ 2 := by field_simp
  have hlim : Tendsto (fun d : ℕ ↦ 1 + (κ : ℝ) / (d : ℝ) + 2 * (κ : ℝ) / (d : ℝ) ^ 2)
      atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (κ : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_const_nhds (x := 2 * (κ : ℝ))).mul
      (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.add h1).add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨1, hlo⟩) (eventually_atTop.mpr ⟨1, hhi⟩)

/-- Explicit Castelnuovo genus bounds on `X5` (`κ = 5`). -/
theorem castelnuovoMaxGenus_X5_values :
    castelnuovoMaxGenus X5.kappaNat 1 = 1 ∧ castelnuovoMaxGenus X5.kappaNat 2 = 2 ∧
    castelnuovoMaxGenus X5.kappaNat 3 = 3 ∧ castelnuovoMaxGenus X5.kappaNat 10 = 16 := by decide

/-- Castelnuovo vanishing predicate `\eqref{gCast}`: `GV_d^{(g)} = 0` for `g > g_max(d)`. -/
def VanishesAboveCastelnuovo (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) : Prop :=
  ∀ d g, gmax d < g → gv d g = 0

/-- Monotone vanishing property (`L952`): `GV_d^{(g)} = 0 → GV_d^{(g+1)} = 0`. -/
def MonotoneVanishingAbove (gv : ℕ → ℕ → ℤ) : Prop :=
  ∀ d g, gv d g = 0 → gv d (g + 1) = 0

/-- Kink genus `g_kink(d)` (`L1438`): first genus `g` where `GV_d^{(g)} < 0` (else `0`). -/
noncomputable def gvKinkGenus (gv : ℕ → ℕ → ℤ) (d : ℕ) : ℕ := by
  classical
  exact if h : ∃ g, gv d g < 0 then Nat.find h else 0

/-- Defining property of `gvKinkGenus` when a negative GV invariant exists at degree `d`. -/
theorem gvKinkGenus_spec {gv : ℕ → ℕ → ℤ} {d : ℕ} (h : ∃ g, gv d g < 0) :
    gv d (gvKinkGenus gv d) < 0 ∧ ∀ g < gvKinkGenus gv d, 0 ≤ gv d g := by
  classical
  have h1 : gvKinkGenus gv d = Nat.find h := by dsimp [gvKinkGenus]; split_ifs; rfl
  rw [h1]; exact ⟨Nat.find_spec h, fun g hg ↦ not_lt.mp (Nat.find_min h hg)⟩

/-- Under Castelnuovo vanishing, `gvKinkGenus gv d ≤ gmax d`. -/
theorem gvKinkGenus_le_castelnuovo {gmax : ℕ → ℕ} {gv : ℕ → ℕ → ℤ}
    (hvan : VanishesAboveCastelnuovo gmax gv) {d : ℕ} (h : ∃ g, gv d g < 0) :
    gvKinkGenus gv d ≤ gmax d := by
  by_contra hgt
  exact absurd (hvan d (gvKinkGenus gv d) (lt_of_not_ge hgt)) (gvKinkGenus_spec h).1.ne

/-- Peak-magnitude genus `g_top(d)` (`L1449`): `g ≤ gmax d` maximizing `|GV_d^{(g)}|`. -/
noncomputable def gvTopGenus (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) : ℕ := by
  classical
  exact (Finset.exists_max_image (Finset.range (gmax d + 1))
    (fun g ↦ Int.natAbs (gv d g)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).choose

/-- `gvTopGenus` lies in `0..gmax d` and maximizes `|gv d g|` on that range. -/
theorem gvTopGenus_spec (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) :
    gvTopGenus gmax gv d ≤ gmax d ∧
    ∀ g ≤ gmax d, Int.natAbs (gv d g) ≤ Int.natAbs (gv d (gvTopGenus gmax gv d)) := by
  classical
  have hs := (Finset.exists_max_image (Finset.range (gmax d + 1)) (fun g ↦ Int.natAbs (gv d g))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).choose_spec
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hs.1),
    fun g hg ↦ hs.2 g (Finset.mem_range.mpr (Nat.lt_succ_of_le hg))⟩

/-- Under Castelnuovo vanishing, `gvTopGenus` maximizes `|gv d g|` over all `g : ℕ`. -/
theorem gvTopGenus_max_of_vanishes {gmax : ℕ → ℕ} {gv : ℕ → ℕ → ℤ}
    (hvan : VanishesAboveCastelnuovo gmax gv) (d g : ℕ) :
    Int.natAbs (gv d g) ≤ Int.natAbs (gv d (gvTopGenus gmax gv d)) := by
  by_cases hg : g ≤ gmax d
  · exact (gvTopGenus_spec gmax gv d).2 g hg
  · simp [hvan d g (lt_of_not_ge hg)]

/-- Non-vacuity witness on a model sign-flip table (`g = 0,1` positive peak at `1`,
`g = 2` negative). -/
theorem gv_phenomenology_kink_witness :
    let gv : ℕ → ℕ → ℤ :=
      fun _ g ↦ if g = 0 then 10 else if g = 1 then 50 else if g = 2 then -3 else 0
    VanishesAboveCastelnuovo (fun _ ↦ 3) gv ∧ gvKinkGenus gv 1 = 2 ∧
      gvTopGenus (fun _ ↦ 3) gv 1 = 1 := by
  intro gv
  have hvan : VanishesAboveCastelnuovo (fun _ ↦ 3) gv := fun _ g hg ↦ by
    dsimp [gv] at *; split_ifs <;> omega
  have hk : gvKinkGenus gv 1 = 2 := by
    have hs := gvKinkGenus_spec (gv := gv) (d := 1) ⟨2, by decide⟩
    rcases show gvKinkGenus gv 1 = 0 ∨ gvKinkGenus gv 1 = 1 ∨ gvKinkGenus gv 1 = 2 ∨
        2 < gvKinkGenus gv 1 by omega with h0 | h1 | h2 | hgt
    · rw [h0] at hs; exact absurd hs.1 (by decide)
    · rw [h1] at hs; exact absurd hs.1 (by decide)
    · exact h2
    · exact absurd (hs.2 2 hgt) (by decide)
  have ht : gvTopGenus (fun _ ↦ 3) gv 1 = 1 := by
    have hs := gvTopGenus_spec (fun _ ↦ 3) gv 1
    have h1 := hs.2 1 (by omega); have hle := hs.1
    rcases show gvTopGenus (fun _ ↦ 3) gv 1 = 0 ∨ gvTopGenus (fun _ ↦ 3) gv 1 = 1 ∨
        gvTopGenus (fun _ ↦ 3) gv 1 = 2 ∨ gvTopGenus (fun _ ↦ 3) gv 1 = 3 by omega with
      h0 | h1' | h2 | h3
    · rw [h0] at h1; exact absurd h1 (by decide)
    · exact h1'
    · rw [h2] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
  exact ⟨hvan, hk, ht⟩

end CastelnuovoAndKinkPhenomenology

/-! ### 2. Fast-Spinning Ratios, Black Rings, Kink, and Erratum 2 (§3.2–3.3) -/

private lemma abs_sqrt_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - (1 + x / 2)| ≤ x ^ 2 := by
  have hp : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hsum : 3 / 4 ≤ Real.sqrt (1 + x) + (1 + x / 2) := by
    linarith [Real.sqrt_nonneg (1 + x), (abs_le.mp hx).1]
  have hdiff : (Real.sqrt (1 + x) - (1 + x / 2)) * (Real.sqrt (1 + x) + (1 + x / 2)) =
      -(x ^ 2 / 4) := by
    have := Real.mul_self_sqrt hp
    linarith [show (Real.sqrt (1 + x) - (1 + x / 2)) * (Real.sqrt (1 + x) + (1 + x / 2)) =
      Real.sqrt (1 + x) * Real.sqrt (1 + x) - (1 + x / 2) ^ 2 by ring]
  rw [eq_div_of_mul_eq (by linarith) hdiff, abs_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4), abs_of_pos (by linarith),
    div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

private lemma abs_one_add_inv_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 + x)⁻¹ - (1 - x)| ≤ 2 * x ^ 2 := by
  have hx1 : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  rw [show (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) by field_simp; ring,
    abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

private lemma rpow_isBigO_rpow_of_le {a b : ℝ} (h : a ≤ b) :
    (fun d : ℝ ↦ d ^ a) =O[atTop] (fun d : ℝ ↦ d ^ b) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hd h

private lemma isBigO_rpow_mul {f g : ℝ → ℝ} {a b c : ℝ} (h : a + b = c)
    (hf : f =O[atTop] (fun d : ℝ ↦ d ^ a)) (hg : g =O[atTop] (fun d : ℝ ↦ d ^ b)) :
    (fun d ↦ f d * g d) =O[atTop] (fun d : ℝ ↦ d ^ c) := by
  subst h; refine (hf.mul hg).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  rw [← Real.rpow_add hd, Real.norm_eq_abs, one_mul]

private lemma isBigO_d_rpow_one : (fun d : ℝ ↦ d) =O[atTop] (fun d : ℝ ↦ d ^ (1 : ℝ)) :=
  IsBigO.of_bound 1 (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with d _; simp)

private lemma isBigO_const_div_pow (c : ℝ) (k : ℕ) :
    (fun d : ℝ ↦ c / d ^ k) =O[atTop] (fun d : ℝ ↦ d ^ (-(k : ℝ))) := by
  refine IsBigO.of_bound |c| ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hd k),
    abs_of_pos (Real.rpow_pos_of_pos hd _), Real.rpow_neg hd.le, Real.rpow_natCast, div_eq_mul_inv]

private lemma isBigO_const_div (c : ℝ) :
    (fun d : ℝ ↦ c / d) =O[atTop] (fun d : ℝ ↦ d ^ (-1 : ℝ)) := by
  simpa using isBigO_const_div_pow c 1

private lemma tendsto_const_div_atTop (c : ℝ) : Tendsto (fun d : ℝ ↦ c / d) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.const_mul c).congr fun d ↦ (div_eq_mul_inv c d).symm

private lemma rpow_neg_eventually_le (c : ℝ) : ∀ᶠ d : ℝ in atTop, |c / d| ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |c|))] with d hd
  have hd0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hd)
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; linarith [(le_max_right _ _).trans hd]

private lemma isBigO_one_add_of_tendsto_zero {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (fun d ↦ 1 + u d) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  constructor <;> linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]

private lemma inv_one_add_isBigO_one {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (fun d ↦ (1 + u d)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  have h1 : 1 / 2 ≤ 1 + u d := by linarith [(abs_lt.mp hd).1]
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos (by linarith),
    inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith

private lemma sqrt_one_add_sub_isBigO {u : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hu : u =O[atTop] (fun d : ℝ ↦ d ^ (-k))) :
    (fun d ↦ Real.sqrt (1 + u d) - (1 + u d / 2)) =O[atTop] (fun d : ℝ ↦ d ^ (-(2 * k))) := by
  refine (IsBigO.of_bound 1 ?_).trans ((isBigO_rpow_mul (by ring : (-k) + (-k) = -(2 * k))
    hu hu).congr_left fun d ↦ (sq (u d)).symm)
  filter_upwards [(hu.trans_tendsto (tendsto_rpow_neg_atTop hk)).eventually
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg (u d))]
  exact abs_sqrt_one_add_sub_le hd.le

private lemma inv_one_add_sub_isBigO {u : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hu : u =O[atTop] (fun d : ℝ ↦ d ^ (-k))) :
    (fun d ↦ (1 + u d)⁻¹ - (1 - u d)) =O[atTop] (fun d : ℝ ↦ d ^ (-(2 * k))) := by
  refine (IsBigO.of_bound 2 ?_).trans ((isBigO_rpow_mul (by ring : (-k) + (-k) = -(2 * k))
    hu hu).congr_left fun d ↦ (sq (u d)).symm)
  filter_upwards [(hu.trans_tendsto (tendsto_rpow_neg_atTop hk)).eventually
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u d))]
  exact abs_one_add_inv_sub_le hd.le

private lemma tendsto_add_of_sub_mul_isBigO {f g : ℝ → ℝ} {L a b c : ℝ} (hab : a + b = c)
    (hc : c < 0) (hf : (fun d ↦ f d - L) =ᶠ[atTop] (fun d ↦ d ^ a * g d))
    (hg : g =O[atTop] (fun d : ℝ ↦ d ^ b)) : Tendsto f atTop (𝓝 L) := by
  have hpow : Tendsto (fun d : ℝ ↦ d ^ c) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hc)
  simpa using ((hf.isBigO.trans (isBigO_rpow_mul hab (isBigO_refl _ _) hg)).trans_tendsto
    hpow).add_const L

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 < x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-- Fast-spinning test ratio 1 (`DTgrowthpap_v1.tex:2147`). -/
@[expose] noncomputable def fastSpinTest1 (S : ℝ → ℝ → ℝ) (model : HigherDerivModel)
    (kappa c2 d om : ℝ) : ℝ :=
  let Q := bmpvChargeQ kappa d; let w := bmpvScaleW kappa
  let m := 2 * (w * d) ^ (3 / 2 : ℝ) * om
  16 * Q / (3 * w * c2 * bmpvCorrectionG model om) *
    (S d m / (2 * Real.pi * Real.sqrt (Q ^ 3 - (bmpvSpinJ m) ^ 2)) - 1)

/-- Definitional unfolding of `fastSpinTest1`. -/
theorem fastSpinTest1_def (S : ℝ → ℝ → ℝ) (model : HigherDerivModel) (kappa c2 d om : ℝ) :
    fastSpinTest1 S model kappa c2 d om =
      let Q := bmpvChargeQ kappa d; let w := bmpvScaleW kappa
      let m := 2 * (w * d) ^ (3 / 2 : ℝ) * om
      16 * Q / (3 * w * c2 * bmpvCorrectionG model om) *
        (S d m / (2 * Real.pi * Real.sqrt (Q ^ 3 - (bmpvSpinJ m) ^ 2)) - 1) := rfl

/-- Fast-spinning test ratio 2 (`DTgrowthpap_v1.tex:2149-2152`). -/
@[expose] noncomputable def fastSpinTest2 (S : ℝ → ℝ → ℝ) (model : HigherDerivModel)
    (kappa c2 d om : ℝ) : ℝ :=
  let Q := bmpvChargeQ kappa d; let w := bmpvScaleW kappa
  let m := 2 * (w * d) ^ (3 / 2 : ℝ) * om; let g := bmpvCorrectionG model om
  if g = 1 then S d m / (Real.sqrt (1 - om ^ 2) * S d 0)
  else (16 * Q + 3 * w * c2) / (3 * w * c2 * (g - 1)) *
    (S d m / (Real.sqrt (1 - om ^ 2) * S d 0) - 1)

/-- Definitional unfolding of `fastSpinTest2`. -/
theorem fastSpinTest2_def (S : ℝ → ℝ → ℝ) (model : HigherDerivModel) (kappa c2 d om : ℝ) :
    fastSpinTest2 S model kappa c2 d om =
      let Q := bmpvChargeQ kappa d; let w := bmpvScaleW kappa
      let m := 2 * (w * d) ^ (3 / 2 : ℝ) * om; let g := bmpvCorrectionG model om
      if g = 1 then S d m / (Real.sqrt (1 - om ^ 2) * S d 0)
      else (16 * Q + 3 * w * c2) / (3 * w * c2 * (g - 1)) *
        (S d m / (Real.sqrt (1 - om ^ 2) * S d 0) - 1) := rfl

/-- Fast-spinning test ratio 3 (`DTgrowthpap_v1.tex:2154-2157`). -/
@[expose] noncomputable def fastSpinTest3 (S : ℝ → ℝ → ℝ) (model : HigherDerivModel)
    (kappa c2 d om : ℝ) : ℝ :=
  let Q := bmpvChargeQ kappa d; let w := bmpvScaleW kappa
  let m := 2 * (w * d) ^ (3 / 2 : ℝ) * om; let g := bmpvCorrectionG model om
  if g = 1 then 8 * Q / (3 * Real.pi * w * c2) *
      (S d m / Real.sqrt (Q ^ 3 - (bmpvSpinJ m) ^ 2) - S d 0 / Q ^ (3 / 2 : ℝ)) + 1
  else 8 * Q / (3 * Real.pi * w * c2 * (g - 1)) *
      (S d m / Real.sqrt (Q ^ 3 - (bmpvSpinJ m) ^ 2) - S d 0 / Q ^ (3 / 2 : ℝ))

/-- Definitional unfolding of `fastSpinTest3`. -/
theorem fastSpinTest3_def (S : ℝ → ℝ → ℝ) (model : HigherDerivModel) (kappa c2 d om : ℝ) :
    fastSpinTest3 S model kappa c2 d om =
      let Q := bmpvChargeQ kappa d; let w := bmpvScaleW kappa
      let m := 2 * (w * d) ^ (3 / 2 : ℝ) * om; let g := bmpvCorrectionG model om
      if g = 1 then 8 * Q / (3 * Real.pi * w * c2) *
          (S d m / Real.sqrt (Q ^ 3 - (bmpvSpinJ m) ^ 2) - S d 0 / Q ^ (3 / 2 : ℝ)) + 1
      else 8 * Q / (3 * Real.pi * w * c2 * (g - 1)) *
          (S d m / Real.sqrt (Q ^ 3 - (bmpvSpinJ m) ^ 2) - S d 0 / Q ^ (3 / 2 : ℝ)) := rfl

private lemma fastSpin_q_j_aux {kappa d om : ℝ} (hk : 0 < kappa) (hd : 0 < d) (hom : |om| < 1) :
    let Q := bmpvChargeQ kappa d; let m := 2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ) * om
    bmpvOmega kappa d m = om ∧ 0 < Q ∧ 0 < 1 - om ^ 2 ∧
      Real.sqrt (Q ^ 3 - (bmpvSpinJ m) ^ 2) = Q ^ (3 / 2 : ℝ) * Real.sqrt (1 - om ^ 2) := by
  have hw0 := bmpvScaleW_pos hk; have hQ0 : 0 < bmpvChargeQ kappa d := mul_pos hw0 hd
  have h1m : 0 < 1 - om ^ 2 := sub_pos.mpr (by
    simpa [sq_abs] using pow_lt_pow_left₀ hom (abs_nonneg _) two_ne_zero)
  have hQ3 : (bmpvChargeQ kappa d) ^ 3 = ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ)) ^ 2 :=
    (rpow_three_halves_sq hQ0).symm
  have hJ : bmpvSpinJ (2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ) * om) =
      (bmpvChargeQ kappa d) ^ (3 / 2 : ℝ) * om := by rw [bmpvSpinJ_def, bmpvChargeQ_def]; ring
  refine ⟨?_, hQ0, h1m, ?_⟩
  · rw [bmpvOmega_def, bmpvChargeQ_def]
    have hq := (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).ne'; field_simp
  · rw [hJ, hQ3, show ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ)) ^ 2 -
      ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ) * om) ^ 2 =
      ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ)) ^ 2 * (1 - om ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).le]

/-- `fastSpinTest1` evaluates identically to `1` on `bmpvEntropyLin model` (`g(ω) ≠ 0`). -/
theorem fastSpinTest1_bmpvEntropyLin (model : HigherDerivModel) {kappa c2 d om : ℝ}
    (hk : 0 < kappa) (hd : 0 < d) (hc2 : c2 ≠ 0) (hom : |om| < 1)
    (hg0 : bmpvCorrectionG model om ≠ 0) :
    fastSpinTest1 (bmpvEntropyLin model kappa c2) model kappa c2 d om = 1 := by
  obtain ⟨hom_eq, hQ0, h1m, hsqrt⟩ := fastSpin_q_j_aux hk hd hom
  rw [fastSpinTest1_def]; dsimp only; rw [hsqrt, bmpvEntropyLin_def]; dsimp only; rw [hom_eq]
  have hw0 := (bmpvScaleW_pos hk).ne'; have hQ32 := (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).ne'
  have hs1m := (Real.sqrt_pos.mpr h1m).ne'; have hpi := Real.pi_ne_zero; field_simp; ring

/-- `fastSpinTest2` evaluates identically to `1` on `bmpvEntropyLin model`. -/
theorem fastSpinTest2_bmpvEntropyLin (model : HigherDerivModel) {kappa c2 d om : ℝ}
    (hk : 0 < kappa) (hd : 0 < d) (hc2 : c2 ≠ 0) (hom : |om| < 1)
    (hstat : 16 * bmpvChargeQ kappa d + 3 * bmpvScaleW kappa * c2 ≠ 0) :
    fastSpinTest2 (bmpvEntropyLin model kappa c2) model kappa c2 d om = 1 := by
  obtain ⟨hom_eq, hQ0, h1m, _⟩ := fastSpin_q_j_aux hk hd hom
  rw [fastSpinTest2_def]; dsimp only; rw [bmpvEntropyLin_def, bmpvEntropyLin_def]; dsimp only
  rw [hom_eq, show bmpvOmega kappa d 0 = 0 by rw [bmpvOmega_def, zero_div], zero_pow two_ne_zero,
    sub_zero, Real.sqrt_one, mul_one, bmpvCorrectionG_zero, mul_one]
  have hw0 := (bmpvScaleW_pos hk).ne'; have hQ32 := (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).ne'
  have hs1m := (Real.sqrt_pos.mpr h1m).ne'; have hpi := Real.pi_ne_zero
  split_ifs with hg
  · rw [hg, mul_one]; field_simp
  · have hg1 := sub_ne_zero.mpr hg; field_simp; ring

/-- `fastSpinTest3` evaluates identically to `1` on `bmpvEntropyLin model`. -/
theorem fastSpinTest3_bmpvEntropyLin (model : HigherDerivModel) {kappa c2 d om : ℝ}
    (hk : 0 < kappa) (hd : 0 < d) (hc2 : c2 ≠ 0) (hom : |om| < 1) :
    fastSpinTest3 (bmpvEntropyLin model kappa c2) model kappa c2 d om = 1 := by
  obtain ⟨hom_eq, hQ0, h1m, hsqrt⟩ := fastSpin_q_j_aux hk hd hom
  rw [fastSpinTest3_def]; dsimp only; rw [hsqrt, bmpvEntropyLin_def, bmpvEntropyLin_def]; dsimp only
  rw [hom_eq, show bmpvOmega kappa d 0 = 0 by rw [bmpvOmega_def, zero_div], zero_pow two_ne_zero,
    sub_zero, Real.sqrt_one, mul_one, bmpvCorrectionG_zero, mul_one]
  have hw0 := (bmpvScaleW_pos hk).ne'; have hQ32 := (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).ne'
  have hs1m := (Real.sqrt_pos.mpr h1m).ne'; have hpi := Real.pi_ne_zero
  split_ifs with hg
  · rw [hg, mul_one]; field_simp; ring
  · have hg1 := sub_ne_zero.mpr hg; field_simp; ring

/-- Nonlinear entropy `\eqref{Sbhfull}` satisfies `fastSpinTest1 → 1` as `d → ∞` for `g(ω)` in
`\eqref{Sexp4}`. -/
theorem fastSpinTest1_nonlin_tendsto_one {kappa c2 om : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0)
    (hom : |om| < 1) (hg0 : bmpvCorrectionG .cassaniRuiperezTuretta om ≠ 0) :
    Tendsto (fun d : ℝ ↦ fastSpinTest1 (bmpvEntropyNonlin kappa c2) .cassaniRuiperezTuretta
      kappa c2 d om) atTop (𝓝 1) := by
  set w := bmpvScaleW kappa; have hw0 := bmpvScaleW_pos hk
  set g := bmpvCorrectionG .cassaniRuiperezTuretta om; set C := 3 * c2 * g / 8
  have hC0 : C ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc2) hg0) (by norm_num)
  have hsq := sqrt_one_add_sub_isBigO one_pos (isBigO_const_div C); norm_num only at hsq
  refine tendsto_add_of_sub_mul_isBigO (by norm_num : (1 : ℝ) + (-2) = -1) (by norm_num) ?_
    (hsq.const_mul_left (2 / C))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  obtain ⟨hom_eq, hQ0, h1m, hsqrt⟩ := fastSpin_q_j_aux hk hd hom
  have hfac := bmpvEntropyNonlin_radicand_eq kappa c2 d (2 * (w * d) ^ (3 / 2 : ℝ) * om)
    (by rw [hom_eq]; exact h1m.ne')
  dsimp only at hfac; rw [hom_eq] at hfac
  have hwne := hw0.ne'; have hdne := hd.ne'; have hpi := Real.pi_ne_zero
  have hQ32 := (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).ne'; have hs1m := (Real.sqrt_pos.mpr h1m).ne'
  have hS : bmpvEntropyNonlin kappa c2 d (2 * (w * d) ^ (3 / 2 : ℝ) * om) /
      (2 * Real.pi * Real.sqrt ((bmpvChargeQ kappa d) ^ 3 -
        (bmpvSpinJ (2 * (w * d) ^ (3 / 2 : ℝ) * om)) ^ 2)) = Real.sqrt (1 + C / d) := by
    rw [hsqrt, bmpvEntropyNonlin_def]; dsimp only
    rw [hom_eq, hfac, Real.sqrt_mul h1m.le, bmpvChargeQ_def]
    rw [bmpvChargeQ_def] at hQ32
    rw [show 3 * w * c2 / (8 * (w * d)) * g = C / d by dsimp only [C, w]; field_simp]
    field_simp
  rw [fastSpinTest1_def]; dsimp only; rw [hS, bmpvChargeQ_def, Real.rpow_one]
  dsimp only [g, C, w] at *; field_simp; ring

/-- D2-brane charge `q₁ = d + κ r² / 2` for a one-parameter D4-D2-D0 black ring
(`\eqref{D420charge}`). -/
@[expose] noncomputable def blackRingD420Q1 (kappa r d : ℝ) : ℝ := d + kappa * r ^ 2 / 2

/-- Definitional unfolding of `blackRingD420Q1`. -/
theorem blackRingD420Q1_def (kappa r d : ℝ) :
    blackRingD420Q1 kappa r d = d + kappa * r ^ 2 / 2 := rfl

/-- D0-brane charge `q₀ = κ r³ / 6 + c₂ r / 24 - n` for a one-parameter D4-D2-D0 black ring
(`\eqref{D420charge}`). -/
@[expose] noncomputable def blackRingD420Q0 (kappa c2 r n : ℝ) : ℝ :=
  kappa * r ^ 3 / 6 + c2 * r / 24 - n

/-- Definitional unfolding of `blackRingD420Q0`. -/
theorem blackRingD420Q0_def (kappa c2 r n : ℝ) :
    blackRingD420Q0 kappa c2 r n = kappa * r ^ 3 / 6 + c2 * r / 24 - n := rfl

/-- Black ring D0-charge quantization `q₀ ∈ ℤ - c₂ r / 24` (`\eqref{D420charge}`), derived
directly from `M.existsUnique_int_divisorEuler`. -/
theorem blackRing_q0_quantized (M : HypergeometricCYModel) (r n : ℤ) :
    ∃! k : ℤ, (k : ℚ) =
      ((M.kappa : ℚ) * (r : ℚ) ^ 3 / 6 + (M.c2 : ℚ) * (r : ℚ) / 24 - (n : ℚ)) +
        (M.c2 : ℚ) * (r : ℚ) / 24 := by
  obtain ⟨m, hm, _⟩ := M.existsUnique_int_divisorEuler r
  refine ⟨m - n, ?_, fun y hy ↦ ?_⟩
  · have hdiv := M.divisorEuler_apply r; rw [← hm] at hdiv; push_cast; linarith
  · have hdiv := M.divisorEuler_apply r
    have hmy : (y + n : ℤ) = m := by
      exact_mod_cast (show ((y + n : ℤ) : ℚ) = (m : ℚ) by push_cast; linarith [hm, hdiv])
    omega

/-- Substituting `(q₁, q₀)` from `\eqref{D420charge}` into `q̂₀ = q₀ - q₁² / (2 κ r)` yields
`blackRingQHat0` (`\eqref{S0br}` → `\eqref{Sbr}`). -/
theorem blackRingQHat0_eq_fourD_formula {kappa r : ℝ} (hk : kappa ≠ 0) (hr : r ≠ 0) (c2 d n : ℝ) :
    blackRingD420Q0 kappa c2 r n - (blackRingD420Q1 kappa r d) ^ 2 / (2 * kappa * r) =
      blackRingQHat0 kappa c2 r d n := by
  rw [blackRingD420Q0_def, blackRingD420Q1_def, blackRingQHat0_def]; field_simp; ring

/-- Spectral-flow invariance of `q̂₀ = q₀ - q₁² / (2 κ r)` (`\eqref{S0br}`). -/
theorem blackRingQHat0_spectralFlow {kappa r : ℝ} (hk : kappa ≠ 0) (hr : r ≠ 0) (q1 q0 eps : ℝ) :
    (q0 + eps * q1 + kappa * r * eps ^ 2 / 2) - (q1 + kappa * r * eps) ^ 2 / (2 * kappa * r) =
      q0 - q1 ^ 2 / (2 * kappa * r) := by
  field_simp; ring

/-- Radicand inside `kinkChargeExact` (`\eqref{omkink}`). -/
@[expose] noncomputable def kinkRadicand (kappa c2 d : ℝ) : ℝ :=
  8 * d ^ 3 / kappa - (3 - 4 * c2 / kappa) * d ^ 2 - 3 * (kappa + 3 / 2 * c2) * d +
    (kappa + c2) * ((5 * kappa - c2) / 4 - 12 + ((kappa + c2) / 8 - 6) * c2 / d)

/-- Definitional unfolding of `kinkRadicand`. -/
theorem kinkRadicand_def (kappa c2 d : ℝ) :
    kinkRadicand kappa c2 d =
      8 * d ^ 3 / kappa - (3 - 4 * c2 / kappa) * d ^ 2 - 3 * (kappa + 3 / 2 * c2) * d +
        (kappa + c2) * ((5 * kappa - c2) / 4 - 12 + ((kappa + c2) / 8 - 6) * c2 / d) := rfl

/-- Expression of `kinkChargeExact` in terms of `kinkRadicand`. -/
theorem kinkChargeExact_eq (kappa c2 d : ℝ) :
    kinkChargeExact kappa c2 d =
      (Real.sqrt (kinkRadicand kappa c2 d) + kappa + c2) / (3 * (1 + c2 / (2 * d))) := by
  rw [kinkChargeExact_def, kinkRadicand_def]

private lemma kink_radicands_eq {kappa c2 d : ℝ} (hk : 0 < kappa) (hd : 0 < d)
    (hden : 1 + c2 / (2 * d) ≠ 0) (hr : 0 ≤ kinkRadicand kappa c2 d) :
    (bmpvChargeQ kappa d) ^ 3 * (1 + 3 * bmpvScaleW kappa * c2 / (8 * bmpvChargeQ kappa d) -
      (1 + bmpvScaleW kappa * c2 / (2 * bmpvChargeQ kappa d)) *
        (bmpvOmega kappa d (-kinkChargeExact kappa c2 d)) ^ 2) =
      -((kappa * 1 ^ 3 + c2 * 1) / 6) *
        blackRingQHat0 kappa c2 1 d (-kinkChargeExact kappa c2 d + 2) := by
  set m := kinkChargeExact kappa c2 d
  have h2dc : 2 * d + c2 ≠ 0 := fun h ↦ hden (by
    rw [show 1 + c2 / (2 * d) = (2 * d + c2) / (2 * d) by field_simp, h, zero_div])
  have hsq : (3 * (1 + c2 / (2 * d)) * m - (kappa + c2)) ^ 2 = kinkRadicand kappa c2 d := by
    rw [show 3 * (1 + c2 / (2 * d)) * m - (kappa + c2) = Real.sqrt (kinkRadicand kappa c2 d) by
      dsimp only [m]; rw [kinkChargeExact_eq]; field_simp [h2dc, hd.ne']; ring, Real.sq_sqrt hr]
  have hw3 := bmpvScaleW_pow_three hk; have hw0 := (bmpvScaleW_pos hk).ne'
  have hQ0 : 0 < bmpvChargeQ kappa d := mul_pos (bmpvScaleW_pos hk) hd
  rw [show (bmpvOmega kappa d (-m)) ^ 2 = m ^ 2 / (4 * (bmpvChargeQ kappa d) ^ 3) by
    rw [bmpvOmega_def, div_pow, neg_sq, mul_pow, rpow_three_halves_sq hQ0]; ring,
    bmpvChargeQ_def, blackRingQHat0_def]
  have hQne := mul_ne_zero hw0 hd.ne'
  have hQ3' : (bmpvScaleW kappa * d) ^ 3 = 2 * d ^ 3 / (9 * kappa) := by rw [mul_pow, hw3]; ring
  rw [show (bmpvScaleW kappa * d) ^ 3 * (1 + 3 * bmpvScaleW kappa * c2 / (8 *
      (bmpvScaleW kappa * d)) - (1 + bmpvScaleW kappa * c2 / (2 * (bmpvScaleW kappa * d))) *
      (m ^ 2 / (4 * (bmpvScaleW kappa * d) ^ 3))) =
      2 * d ^ 3 / (9 * kappa) * (1 + 3 * c2 / (8 * d)) - (1 + c2 / (2 * d)) * m ^ 2 / 4 by
    rw [← hQ3']; field_simp]
  have hzero : 36 * (1 + c2 / (2 * d)) *
      ((2 * d ^ 3 / (9 * kappa) * (1 + 3 * c2 / (8 * d)) - (1 + c2 / (2 * d)) * m ^ 2 / 4) -
        -((kappa * 1 ^ 3 + c2 * 1) / 6) * (-(-m + 2) - d ^ 2 / (2 * kappa * 1) - 1 * d / 2 +
          (kappa * 1 ^ 3 + c2 * 1) / 24)) +
      ((3 * (1 + c2 / (2 * d)) * m - (kappa + c2)) ^ 2 - kinkRadicand kappa c2 d) = 0 := by
    rw [kinkRadicand_def]; have hk0 := hk.ne'; have hd0 := hd.ne'; field_simp; ring
  have hmul : 36 * (1 + c2 / (2 * d)) *
      ((2 * d ^ 3 / (9 * kappa) * (1 + 3 * c2 / (8 * d)) - (1 + c2 / (2 * d)) * m ^ 2 / 4) -
        -((kappa * 1 ^ 3 + c2 * 1) / 6) * (-(-m + 2) - d ^ 2 / (2 * kappa * 1) - 1 * d / 2 +
          (kappa * 1 ^ 3 + c2 * 1) / 24)) = 0 := by
    linear_combination hzero - hsq
  rcases mul_eq_zero.mp hmul with hc | hdiff
  · exact absurd (by linarith : 1 + c2 / (2 * d) = 0) hden
  · exact sub_eq_zero.mp hdiff

/-- Exact BMPV / black-ring entropy equality at the phase-transition kink (`\eqref{omkink}`). -/
theorem bmpvEntropyNonlin_eq_blackRingEntropyC2_at_kink {kappa c2 d : ℝ}
    (hk : 0 < kappa) (hd : 0 < d) (hden : 1 + c2 / (2 * d) ≠ 0)
    (hr : 0 ≤ kinkRadicand kappa c2 d) :
    bmpvEntropyNonlin kappa c2 d (-kinkChargeExact kappa c2 d) =
      blackRingEntropyC2 kappa c2 1 d (-kinkChargeExact kappa c2 d + 2) := by
  have hQ0 : 0 < bmpvChargeQ kappa d := mul_pos (bmpvScaleW_pos hk) hd
  rw [bmpvEntropyNonlin_def, blackRingEntropyC2_def]; dsimp only
  rw [mul_assoc (2 * Real.pi), ← Real.sqrt_sq (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).le,
    ← Real.sqrt_mul (sq_nonneg _), rpow_three_halves_sq hQ0, kink_radicands_eq hk hd hden hr]

/-- Squared entropy equality at the kink (`\eqref{omkink}`). -/
theorem bmpvEntropyNonlin_sq_eq_blackRingEntropyC2_sq_at_kink {kappa c2 d : ℝ}
    (hk : 0 < kappa) (hd : 0 < d) (hden : 1 + c2 / (2 * d) ≠ 0)
    (hr : 0 ≤ kinkRadicand kappa c2 d) :
    (bmpvEntropyNonlin kappa c2 d (-kinkChargeExact kappa c2 d)) ^ 2 =
      (blackRingEntropyC2 kappa c2 1 d (-kinkChargeExact kappa c2 d + 2)) ^ 2 := by
  rw [bmpvEntropyNonlin_eq_blackRingEntropyC2_at_kink hk hd hden hr]

private lemma three_mul_two_bmpvScaleW_mul_eq {kappa d : ℝ} (hk : 0 < kappa) (hd : 0 < d) :
    3 * (2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ)) = Real.sqrt (8 * d ^ 3 / kappa) := by
  have hw0 := bmpvScaleW_pos hk
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ)))]
  congr 1; rw [mul_pow, mul_pow, Real.mul_rpow hw0.le hd.le, mul_pow,
    rpow_three_halves_sq hw0, rpow_three_halves_sq hd, bmpvScaleW_pow_three hk]; field_simp; ring

/-- Sharp large-`d` asymptotic expansion `\eqref{omkink-app}` for `ω_kink(d)` up to `O(d^{-2})`
(fixing the factor-of-2 discrepancy in `DTgrowthpap_v1.tex:2290`). -/
theorem kinkOmega_approx_isBigO {kappa : ℝ} (hk : 0 < kappa) (c2 : ℝ) :
    (fun d : ℝ ↦ bmpvOmega kappa d (kinkChargeExact kappa c2 d) - kinkOmegaApprox kappa c2 d)
      =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ)) := by
  set a := (3 * kappa - 4 * c2) / 8; set b2 := -3 * kappa * (kappa + 3 / 2 * c2) / 8
  set b3 := kappa * (kappa + c2) * ((5 * kappa - c2) / 4 - 12) / 8
  set b4 := kappa * (kappa + c2) * ((kappa + c2) / 8 - 6) * c2 / 8
  let r2 := fun d : ℝ ↦ b2 / d ^ 2 + b3 / d ^ 3 + b4 / d ^ 4
  let u := fun d : ℝ ↦ -a / d + r2 d
  have hr2O : r2 =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ)) :=
    ((isBigO_const_div_pow b2 2).add ((isBigO_const_div_pow b3 3).trans
      (rpow_isBigO_rpow_of_le (by norm_num : (-3 : ℝ) ≤ -2)))).add
      ((isBigO_const_div_pow b4 4).trans (rpow_isBigO_rpow_of_le (by norm_num : (-4 : ℝ) ≤ -2)))
  have huO : u =O[atTop] (fun d : ℝ ↦ d ^ (-1 : ℝ)) :=
    (isBigO_const_div (-a)).add (hr2O.trans (rpow_isBigO_rpow_of_le (by norm_num : (-2 : ℝ) ≤ -1)))
  have hcO : (fun d : ℝ ↦ c2 / (2 * d)) =O[atTop] (fun d : ℝ ↦ d ^ (-1 : ℝ)) :=
    (isBigO_const_div (c2 / 2)).congr_left fun d ↦ by ring
  have hsqO := sqrt_one_add_sub_isBigO one_pos huO; norm_num only at hsqO
  have hinv2O := inv_one_add_sub_isBigO one_pos hcO; norm_num only at hinv2O
  have hinv1O : (fun d : ℝ ↦ (1 + c2 / (2 * d))⁻¹ - 1) =O[atTop] (fun d : ℝ ↦ d ^ (-1 : ℝ)) :=
    ((hinv2O.trans (rpow_isBigO_rpow_of_le (by norm_num : (-2 : ℝ) ≤ -1))).sub hcO).congr_left
      fun d ↦ by ring
  have hinvO := inv_one_add_isBigO_one (hcO.trans_tendsto (tendsto_rpow_neg_atTop one_pos))
  have hs1O : (fun d ↦ (Real.sqrt (1 + u d) - (1 + u d / 2)) + r2 d / 2) =O[atTop]
      (fun d : ℝ ↦ d ^ (-2 : ℝ)) :=
    hsqO.add ((hr2O.const_mul_left (1 / 2)).congr_left fun _ ↦ by ring)
  have h1aO : (fun d ↦ 1 - a / (2 * d)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_one_add_of_tendsto_zero (tendsto_const_div_atTop (-a / 2))).congr_left fun d ↦ by ring
  have heq : (fun d : ℝ ↦ bmpvOmega kappa d (kinkChargeExact kappa c2 d) -
      kinkOmegaApprox kappa c2 d) =ᶠ[atTop]
      (fun d ↦ ((Real.sqrt (1 + u d) - (1 + u d / 2)) + r2 d / 2) * (1 + c2 / (2 * d))⁻¹ +
        (1 - a / (2 * d)) * ((1 + c2 / (2 * d))⁻¹ - (1 - c2 / (2 * d))) +
        (3 * kappa - 4 * c2) * c2 / (32 * d ^ 2) +
        (Real.sqrt (kappa / 8) * (kappa + c2) * d ^ (-3 / 2 : ℝ)) *
          ((1 + c2 / (2 * d))⁻¹ - 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), rpow_neg_eventually_le (c2 / 2)] with d hd0 hc2
    have hdne := hd0.ne'; have hk0 := hk.ne'
    have h1c : 1 + c2 / (2 * d) ≠ 0 := by
      linarith [(abs_le.mp hc2).1, show c2 / (2 * d) = (c2 / 2) / d by ring]
    have hrad : kinkRadicand kappa c2 d = (8 * d ^ 3 / kappa) * (1 + u d) := by
      rw [kinkRadicand_def]; dsimp only [u, r2, a, b2, b3, b4]; field_simp; ring
    have hden_sqrt := (three_mul_two_bmpvScaleW_mul_eq hk hd0).symm
    have hsqrt_k8 : Real.sqrt (8 * d ^ 3 / kappa) = Real.sqrt (8 / kappa) * d ^ (3 / 2 : ℝ) := by
      rw [show 8 * d ^ 3 / kappa = (8 / kappa) * d ^ 3 by ring, Real.sqrt_mul (by positivity),
        show d ^ 3 = d ^ 2 * d by ring, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0.le,
        show d ^ (3 / 2 : ℝ) = d * Real.sqrt d by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd0, Real.rpow_one,
            Real.sqrt_eq_rpow]]
    have hk8_val : 2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ) =
        d ^ (3 / 2 : ℝ) / (3 * Real.sqrt (kappa / 8)) := by
      have hs : Real.sqrt (8 / kappa) * Real.sqrt (kappa / 8) = 1 := by
        rw [← Real.sqrt_mul (by positivity), show 8 / kappa * (kappa / 8) = 1 by field_simp,
          Real.sqrt_one]
      have h1 : 3 * (2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ)) =
          Real.sqrt (8 / kappa) * d ^ (3 / 2 : ℝ) := hden_sqrt.symm.trans hsqrt_k8
      have hsk0 : Real.sqrt (kappa / 8) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [eq_div_iff (mul_ne_zero three_ne_zero hsk0)]
      linear_combination Real.sqrt (kappa / 8) * h1 + d ^ (3 / 2 : ℝ) * hs
    have hd32 : d ^ (-3 / 2 : ℝ) = (d ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hd0.le]
    have hd32ne : d ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
    have hsk0 : Real.sqrt (kappa / 8) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [bmpvOmega_def, bmpvChargeQ_def, kinkChargeExact_eq, kinkOmegaApprox_def, hrad,
      Real.sqrt_mul (by positivity), hden_sqrt, hk8_val, hd32]
    dsimp only [u, a]; field_simp; ring
  have t1 := (hs1O.mul hinvO).congr_right fun _ ↦ mul_one _
  have t2 := (h1aO.mul hinv2O).congr_right fun _ ↦ one_mul _
  have t3 : (fun d : ℝ ↦ (3 * kappa - 4 * c2) * c2 / (32 * d ^ 2)) =O[atTop]
      (fun d : ℝ ↦ d ^ (-2 : ℝ)) :=
    (isBigO_const_div_pow ((3 * kappa - 4 * c2) * c2 / 32) 2).congr
      (fun d ↦ by ring) (fun _ ↦ by norm_num)
  have t4 : (fun d : ℝ ↦ Real.sqrt (kappa / 8) * (kappa + c2) * d ^ (-3 / 2 : ℝ) *
      ((1 + c2 / (2 * d))⁻¹ - 1)) =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ)) :=
    ((isBigO_rpow_mul (by norm_num : (-3 / 2 : ℝ) + (-1) = -5 / 2)
      ((isBigO_refl (fun d : ℝ ↦ d ^ (-3 / 2 : ℝ)) atTop).const_mul_left
        (Real.sqrt (kappa / 8) * (kappa + c2))) hinv1O).trans
      (rpow_isBigO_rpow_of_le (by norm_num : (-5 / 2 : ℝ) ≤ -2))).congr_left fun _ ↦ by ring
  exact heq.isBigO.trans (((t1.add t2).add t3).add t4)

/-- Non-vacuity of `bmpvEntropyNonlin_eq_blackRingEntropyC2_at_kink`: for `κ > 0` and `κ + c₂ > 0`,
eventually all radicands, charges, and entropies at the kink are strictly positive and equal. -/
theorem kink_eventually_pos_entropies {kappa c2 : ℝ} (hk : 0 < kappa) (hkc : 0 < kappa + c2) :
    ∀ᶠ d : ℝ in atTop,
      0 < d ∧ 1 + c2 / (2 * d) ≠ 0 ∧ 0 < kinkRadicand kappa c2 d ∧
        0 < kinkChargeExact kappa c2 d ∧
        0 < bmpvEntropyNonlin kappa c2 d (-kinkChargeExact kappa c2 d) ∧
        bmpvEntropyNonlin kappa c2 d (-kinkChargeExact kappa c2 d) =
          blackRingEntropyC2 kappa c2 1 d (-kinkChargeExact kappa c2 d + 2) := by
  have hd_om_sub : Tendsto (fun d : ℝ ↦ d * (1 - bmpvOmega kappa d (kinkChargeExact kappa c2 d)))
      atTop (𝓝 ((3 * kappa + 4 * c2) / 16)) := by
    have herr := (isBigO_rpow_mul (by norm_num : (1 : ℝ) + (-2) = -1)
      isBigO_d_rpow_one (kinkOmega_approx_isBigO hk c2)).trans_tendsto
      (tendsto_rpow_neg_atTop one_pos)
    have hrem : Tendsto (fun d : ℝ ↦ d * (1 - kinkOmegaApprox kappa c2 d)) atTop
        (𝓝 ((3 * kappa + 4 * c2) / 16)) := by
      have hsq : Tendsto (fun d : ℝ ↦ -(Real.sqrt (kappa / 8) * (kappa + c2)) *
          d ^ (-(1 / 2 : ℝ)) + (3 * kappa + 4 * c2) / 16) atTop
          (𝓝 ((3 * kappa + 4 * c2) / 16)) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (-(Real.sqrt (kappa / 8) * (kappa + c2)))).add_const ((3 * kappa + 4 * c2) / 16)
      refine hsq.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      have h12 : d / d ^ (3 / 2 : ℝ) = d ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_sub' hd.le (by norm_num : (1 : ℝ) - 3 / 2 ≠ 0)]; norm_num
      have hdne := hd.ne'; rw [kinkOmegaApprox_def, ← h12]; field_simp; ring
    simpa using (hrem.sub herr).congr fun d ↦ by ring
  have h_om : Tendsto (fun d : ℝ ↦ bmpvOmega kappa d (kinkChargeExact kappa c2 d)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun d : ℝ ↦ 1 - bmpvOmega kappa d (kinkChargeExact kappa c2 d))
        atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.mul hd_om_sub).congr' ?_ |>.trans (by simp)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd; field_simp [hd.ne']
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  have hc2_t : Tendsto (fun d : ℝ ↦ 1 + c2 / (2 * d)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_div_atTop (c2 / 2)).congr fun d ↦ by ring)
  have hrad_lim : Tendsto (fun d : ℝ ↦ d * (1 + 3 * bmpvScaleW kappa * c2 / (8 *
      bmpvChargeQ kappa d) - (1 + bmpvScaleW kappa * c2 / (2 * bmpvChargeQ kappa d)) *
        (bmpvOmega kappa d (-kinkChargeExact kappa c2 d)) ^ 2))
      atTop (𝓝 (3 * (kappa + c2) / 8)) := by
    have ht := (tendsto_const_nhds (x := -(c2 / 8))).add
      ((hc2_t.mul ((tendsto_const_nhds (x := (1 : ℝ))).add h_om)).mul hd_om_sub)
    rw [show -(c2 / 8) + 1 * (1 + 1) * ((3 * kappa + 4 * c2) / 16) = 3 * (kappa + c2) / 8 by ring]
      at ht
    refine ht.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    simp only [bmpvChargeQ_def, bmpvOmega_def, neg_div, neg_sq]
    have hw0 := (bmpvScaleW_pos hk).ne'; have hd0 := hd.ne'; field_simp; ring
  have hrad_pos : ∀ᶠ d : ℝ in atTop,
      0 < 1 + 3 * bmpvScaleW kappa * c2 / (8 * bmpvChargeQ kappa d) -
        (1 + bmpvScaleW kappa * c2 / (2 * bmpvChargeQ kappa d)) *
          (bmpvOmega kappa d (-kinkChargeExact kappa c2 d)) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hrad_lim.eventually (Ioi_mem_nhds (by positivity : 0 < 3 * (kappa + c2) / 8))] with d hd h
    exact pos_of_mul_pos_right h hd.le
  have hrad_kink : ∀ᶠ d : ℝ in atTop, 0 < kinkRadicand kappa c2 d := by
    have hu0 : Tendsto (fun d : ℝ ↦ (kinkRadicand kappa c2 d) / d ^ 3) atTop (𝓝 (8 / kappa)) := by
      have hk0 := hk.ne'
      have hs : Tendsto (fun d : ℝ ↦ 8 / kappa - (3 - 4 * c2 / kappa) / d -
          3 * (kappa + 3 / 2 * c2) / d ^ 2 +
          (kappa + c2) * ((5 * kappa - c2) / 4 - 12) / d ^ 3 +
          (kappa + c2) * ((kappa + c2) / 8 - 6) * c2 / d ^ 4) atTop (𝓝 (8 / kappa)) := by
        simpa using ((((tendsto_const_nhds.sub (tendsto_const_div_atTop _)).sub
          ((isBigO_const_div_pow _ 2).trans_tendsto
            (tendsto_rpow_neg_atTop (by norm_num)))).add
          ((isBigO_const_div_pow _ 3).trans_tendsto
            (tendsto_rpow_neg_atTop (by norm_num)))).add
          ((isBigO_const_div_pow _ 4).trans_tendsto
            (tendsto_rpow_neg_atTop (by norm_num))))
      refine hs.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      rw [kinkRadicand_def]; have hdne := hd.ne'; field_simp; ring
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hu0.eventually (Ioi_mem_nhds (by positivity : 0 < 8 / kappa))] with d hd0 hu
    exact div_pos_iff.mp hu |>.elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_lt.mpr (by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℝ), rpow_neg_eventually_le (c2 / 2), hrad_kink,
    hrad_pos] with d hd0 hc2' hr hbh
  have hden : 1 + c2 / (2 * d) ≠ 0 := by
    linarith [(abs_le.mp hc2').1, show c2 / (2 * d) = (c2 / 2) / d by ring]
  have hm : 0 < kinkChargeExact kappa c2 d := by
    rw [kinkChargeExact_eq]
    exact div_pos (by linarith [Real.sqrt_nonneg (kinkRadicand kappa c2 d)])
      (by linarith [(abs_le.mp hc2').1, show c2 / (2 * d) = (c2 / 2) / d by ring])
  have hw0 := bmpvScaleW_pos hk
  have hS : 0 < bmpvEntropyNonlin kappa c2 d (-kinkChargeExact kappa c2 d) := by
    rw [bmpvEntropyNonlin_def]; dsimp only [bmpvChargeQ_def]
    exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (mul_pos hw0 hd0) _))
      (Real.sqrt_pos.mpr hbh)
  exact ⟨hd0, hden, hr, hm, hS, bmpvEntropyNonlin_eq_blackRingEntropyC2_at_kink hk hd0 hden hr.le⟩

/-- Concrete non-vacuity of the kink equality for every `M : HypergeometricCYModel`. -/
theorem kink_eventually_pos_entropies_model (M : HypergeometricCYModel) :
    ∀ᶠ d : ℝ in atTop,
      0 < d ∧ 1 + (M.c2 : ℝ) / (2 * d) ≠ 0 ∧ 0 < kinkRadicand M.kappa M.c2 d ∧
        0 < kinkChargeExact M.kappa M.c2 d ∧
        0 < bmpvEntropyNonlin M.kappa M.c2 d (-kinkChargeExact M.kappa M.c2 d) ∧
        bmpvEntropyNonlin M.kappa M.c2 d (-kinkChargeExact M.kappa M.c2 d) =
          blackRingEntropyC2 M.kappa M.c2 1 d (-kinkChargeExact M.kappa M.c2 d + 2) :=
  kink_eventually_pos_entropies (Int.cast_pos.mpr M.kappa_pos)
    (by exact_mod_cast add_pos M.kappa_pos M.c2_pos)

/-- Erratum 2 limit: `d * (ω_kink(d) - kinkOmegaApproxUnrepaired κ c₂ d) → (3κ + 4c₂) / 16 ≠ 0`
(`DTgrowthpap_v1.tex:2290`). -/
theorem kinkOmegaApproxUnrepaired_tendsto_error {kappa : ℝ} (hk : 0 < kappa) (c2 : ℝ) :
    Tendsto (fun d : ℝ ↦ d * (bmpvOmega kappa d (kinkChargeExact kappa c2 d) -
      kinkOmegaApproxUnrepaired kappa c2 d)) atTop (𝓝 ((3 * kappa + 4 * c2) / 16)) := by
  refine tendsto_add_of_sub_mul_isBigO (by norm_num : (1 : ℝ) + (-2) = -1) (by norm_num) ?_
    (kinkOmega_approx_isBigO hk c2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  rw [kinkOmegaApprox_def, kinkOmegaApproxUnrepaired_def, Real.rpow_one]
  have hdne := hd.ne'; field_simp; ring

/-- Erratum 2 universal counterexample: for every `M : HypergeometricCYModel`, the unrepaired
`\eqref{omkink-app}` fails to approximate `ω_kink(d)` to `O(d^{-2})`. -/
theorem kinkOmegaApproxUnrepaired_not_isBigO (M : HypergeometricCYModel) :
    ¬ ((fun d : ℝ ↦ bmpvOmega (M.kappa : ℝ) d (kinkChargeExact M.kappa M.c2 d) -
        kinkOmegaApproxUnrepaired M.kappa M.c2 d) =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ))) := by
  intro hbig
  have hk : (0 : ℝ) < M.kappa := Int.cast_pos.mpr M.kappa_pos
  have hc2 : (0 : ℝ) < M.c2 := Int.cast_pos.mpr M.c2_pos
  have h0 := (isBigO_rpow_mul (by norm_num : (1 : ℝ) + (-2) = -1) isBigO_d_rpow_one
    hbig).trans_tendsto (tendsto_rpow_neg_atTop one_pos)
  linarith [tendsto_nhds_unique (kinkOmegaApproxUnrepaired_tendsto_error hk M.c2) h0]

/-- Erratum 2 concrete quintic counterexample (`X_5`: limit `215 / 16 ≠ 0`). -/
theorem kinkOmegaApproxUnrepaired_X5_counterexample :
    Tendsto (fun d : ℝ ↦ d * (bmpvOmega X5.kappa d (kinkChargeExact X5.kappa X5.c2 d) -
      kinkOmegaApproxUnrepaired X5.kappa X5.c2 d)) atTop (𝓝 (215 / 16)) ∧
    ¬ ((fun d : ℝ ↦ bmpvOmega X5.kappa d (kinkChargeExact X5.kappa X5.c2 d) -
        kinkOmegaApproxUnrepaired X5.kappa X5.c2 d) =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ))) := by
  refine ⟨?_, kinkOmegaApproxUnrepaired_not_isBigO X5⟩
  have h := kinkOmegaApproxUnrepaired_tendsto_error (Int.cast_pos.mpr X5.kappa_pos) X5.c2
  have hk5 : (X5.kappa : ℝ) = 5 := by exact_mod_cast (rfl : X5.kappa = 5)
  have hc50 : (X5.c2 : ℝ) = 50 := by exact_mod_cast (rfl : X5.c2 = 50)
  rw [hk5, hc50] at h; norm_num at h; exact h

/-- Erratum 2 concrete `X_{4,2}` counterexample (`X_{4,2}`: limit `31 / 2 ≠ 0`). -/
theorem kinkOmegaApproxUnrepaired_X4_2_counterexample :
    Tendsto (fun d : ℝ ↦ d * (bmpvOmega X4_2.kappa d (kinkChargeExact X4_2.kappa X4_2.c2 d) -
      kinkOmegaApproxUnrepaired X4_2.kappa X4_2.c2 d)) atTop (𝓝 (31 / 2)) ∧
    ¬ ((fun d : ℝ ↦ bmpvOmega X4_2.kappa d (kinkChargeExact X4_2.kappa X4_2.c2 d) -
        kinkOmegaApproxUnrepaired X4_2.kappa X4_2.c2 d) =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ))) := by
  refine ⟨?_, kinkOmegaApproxUnrepaired_not_isBigO X4_2⟩
  have h := kinkOmegaApproxUnrepaired_tendsto_error (Int.cast_pos.mpr X4_2.kappa_pos) X4_2.c2
  have hk8 : (X4_2.kappa : ℝ) = 8 := by exact_mod_cast (rfl : X4_2.kappa = 8)
  have hc56 : (X4_2.c2 : ℝ) = 56 := by exact_mod_cast (rfl : X4_2.c2 = 56)
  rw [hk8, hc56] at h; norm_num at h; exact h

end Papers.arxiv_2605_19552
