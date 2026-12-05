module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Monotone Inversion Between Range and Inverse Range

This module formalizes Lemma 2.4 of `arXiv:2610.36790v1` under standard Lean
axioms, converting almost-sure `limsup` and `liminf` asymptotics of the inverse range
`S_k = inf {n ≥ 0 : R_n = k}` into the dual almost-sure `liminf` and `limsup` asymptotics of the
range `R_n = M_n - m_n`, both in `ℝ` (with explicit `IsBoundedUnder`/`IsCoboundedUnder` guards)
and in `EReal`.

## Main declarations

* `Papers.arxiv_2610_36790.IsNearestNeighborPath.strictMono_pathInvRange`,
  `Papers.arxiv_2610_36790.IsNearestNeighborPath.pathRange_eq_iff_pathInvRange`,
  `Papers.arxiv_2610_36790.IsNearestNeighborPath.tendsto_pathRange_atTop`:
  pathwise bracket `S_k ≤ n < S_{k+1} ↔ R_n = k` (`\eqref{2.13}`) and divergence `R_n → ∞`.
* `Papers.arxiv_2610_36790.pathwise_liminf_range_of_limsup_invRange`,
  `Papers.arxiv_2610_36790.pathwise_limsup_range_of_liminf_invRange`:
  deterministic pathwise monotone inversion for parts (i) and (ii).
* `Papers.arxiv_2610_36790.liminf_rangeWalk_of_limsup_invRange_of_ae`,
  `Papers.arxiv_2610_36790.limsup_rangeWalk_of_liminf_invRange_of_ae`,
  `Papers.arxiv_2610_36790.liminf_rangeWalk_div_sqrt_div_of_limsup_invRange_of_ae`:
  almost-sure monotone inversion relations (parts (i) and (ii) of Lemma 2.4).
* `Papers.arxiv_2610_36790.ereal_limsup_eq_coe_iff`,
  `Papers.arxiv_2610_36790.ereal_liminf_eq_coe_iff`,
  `Papers.arxiv_2610_36790.liminf_ereal_rangeWalk_div_sqrt_div_of_limsup_ereal_invRange_of_ae`,
  `Papers.arxiv_2610_36790.limsup_ereal_rangeWalk_of_liminf_ereal_invRange_of_ae`:
  junk-free `EReal` `limsup`/`liminf` equivalences and almost-sure monotone inversion corollaries.

## Source correspondence

* Section 2, Lemma 2.4, Equations `\eqref{i.1}`, `\eqref{i.2}`,
  `\eqref{ii.1}`, `\eqref{ii.2}`, and `\eqref{2.13}`–`\eqref{2.24}` of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_36790

/-! ### 1. Deterministic pathwise bracket and log-log monotonicity lemmas -/

section PathwiseBracket

/-- For a nearest-neighbor path hitting every nonnegative level, the inverse range `pathInvRange`
is strictly increasing. -/
theorem IsNearestNeighborPath.strictMono_pathInvRange {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) (hfin : ∀ k : ℕ, ∃ n : ℕ, pathRange x n = k) :
    StrictMono (pathInvRange x) := by
  intro a b hab
  by_contra hle; push Not at hle
  have hmono : pathRange x (pathInvRange x b) ≤ pathRange x (pathInvRange x a) :=
    monotone_pathRange x hle
  rw [hx.pathRange_pathInvRange (hfin b), hx.pathRange_pathInvRange (hfin a)] at hmono
  omega

/-- Pathwise bracket relating the range and inverse range of a nearest-neighbor path:
`pathRange x n = k` if and only if `pathInvRange x k ≤ n < pathInvRange x (k + 1)`. -/
theorem IsNearestNeighborPath.pathRange_eq_iff_pathInvRange {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) (hfin : ∀ k : ℕ, ∃ m : ℕ, pathRange x m = k) (n k : ℕ) :
    pathRange x n = k ↔ pathInvRange x k ≤ n ∧ n < pathInvRange x (k + 1) := by
  rw [hx.pathInvRange_le_iff (hfin k), ← not_le, hx.pathInvRange_le_iff (hfin (k + 1))]
  omega

/-- The pathwise range of a nearest-neighbor path that attains every level diverges to `∞`. -/
theorem IsNearestNeighborPath.tendsto_pathRange_atTop {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) (hfin : ∀ k : ℕ, ∃ m : ℕ, pathRange x m = k) :
    Tendsto (pathRange x) atTop atTop :=
  tendsto_atTop_atTop.mpr fun K ↦
    ⟨pathInvRange x K, fun _ hn ↦ (hx.pathInvRange_le_iff (hfin K)).mp hn⟩

private noncomputable def ll (t : ℝ) : ℝ := Real.log (Real.log t)

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 6) < 6 / 5 := by
    rw [show (1 / 6 : ℝ) = -(-1 / 6) by norm_num, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  calc Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    _ < (6 / 5 : ℝ) ^ 6 := pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num)
    _ < 3 := by norm_num

private lemma log_gt_one_of_ge_three {t : ℝ} (ht : 3 ≤ t) : 1 < Real.log t := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le exp_one_lt_three ht)

private lemma three_lt_log_of_ge_27 {t : ℝ} (ht : 27 ≤ t) : 3 < Real.log t := by
  have he3 : Real.exp 3 < 27 := by
    calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 3 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_nonneg 1) (by norm_num)
      _ = 27 := by norm_num
  rw [← Real.log_exp 3]
  exact Real.log_lt_log (Real.exp_pos 3) (lt_of_lt_of_le he3 ht)

private lemma one_lt_ll_of_ge_27 {t : ℝ} (ht : 27 ≤ t) : 1 < ll t :=
  log_gt_one_of_ge_three (three_lt_log_of_ge_27 ht).le

private lemma ll_pos_of_ge_three {t : ℝ} (ht : 3 ≤ t) : 0 < ll t :=
  Real.log_pos (log_gt_one_of_ge_three ht)

private lemma ll_mono_of_ge_three {s t : ℝ} (hs : 3 ≤ s) (hst : s ≤ t) : ll s ≤ ll t :=
  Real.log_le_log (lt_trans zero_lt_one (log_gt_one_of_ge_three hs))
    (Real.log_le_log (by linarith) hst)

private lemma antitoneOn_ll_div_self : AntitoneOn (fun t : ℝ ↦ ll t / t) (Set.Ici 27) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 27) ?_ ?_ ?_
  · intro t ht
    rw [Set.mem_Ici] at ht
    have hlogt : 1 < Real.log t := log_gt_one_of_ge_three (by linarith)
    exact (((Real.continuousAt_log (by linarith)).comp
      (Real.continuousAt_log (by linarith))).div continuousAt_id
        (by simp; linarith)).continuousWithinAt
  · intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hlogt : 1 < Real.log t := log_gt_one_of_ge_three (by linarith)
    have h1 : HasDerivAt ll ((Real.log t)⁻¹ * t⁻¹) t :=
      HasDerivAt.comp t (Real.hasDerivAt_log (by linarith)) (Real.hasDerivAt_log (by linarith))
    exact (h1.div (hasDerivAt_id t) (by simp; linarith)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hlogt : 3 < Real.log t := three_lt_log_of_ge_27 ht.le
    have hll_gt_one : 1 < ll t := one_lt_ll_of_ge_27 ht.le
    have h1 : HasDerivAt ll ((Real.log t)⁻¹ * t⁻¹) t :=
      HasDerivAt.comp t (Real.hasDerivAt_log (by linarith)) (Real.hasDerivAt_log (by linarith))
    have hdiv : HasDerivAt (fun x : ℝ ↦ ll x / x)
        (((Real.log t)⁻¹ * t⁻¹ * t - ll t * 1) / t ^ 2) t :=
      h1.div (hasDerivAt_id t) (by simp; linarith)
    rw [hdiv.deriv]
    have hnum : (Real.log t)⁻¹ * t⁻¹ * t - ll t * 1 ≤ 0 := by
      rw [mul_assoc, inv_mul_cancel₀ (by linarith), mul_one, mul_one]
      linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < Real.log t)]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)

private lemma monotoneOn_self_mul_ll : MonotoneOn (fun t : ℝ ↦ t * ll t) (Set.Ici 3) := by
  intro s hs t ht hst
  rw [Set.mem_Ici] at hs ht
  exact mul_le_mul hst (ll_mono_of_ge_three hs hst) (ll_pos_of_ge_three hs).le (by linarith)

private lemma tendsto_ll_atTop : Tendsto (fun k : ℕ ↦ ll (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_ll_pred_div_ll :
    Tendsto (fun k : ℕ ↦ ll ((k - 1 : ℕ) : ℝ) / ll (k : ℝ)) atTop (𝓝 1) := by
  have hsand : ∀ᶠ k : ℕ in atTop,
      1 - Real.log 2 / ll (k : ℝ) ≤ ll ((k - 1 : ℕ) : ℝ) / ll (k : ℝ) ∧
        ll ((k - 1 : ℕ) : ℝ) / ll (k : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 4] with k hk4
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    have hkm1_3 : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k - 1 by omega)
    have hll_pos : 0 < ll (k : ℝ) := ll_pos_of_ge_three hk3
    have hlog_m1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
      lt_trans zero_lt_one (log_gt_one_of_ge_three hkm1_3)
    have hsq : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hm3 : 3 ≤ m := by omega
      exact_mod_cast (show m + 1 ≤ m ^ 2 by nlinarith)
    have hll_sq : ll (((k - 1 : ℕ) : ℝ) ^ 2) = Real.log 2 + ll ((k - 1 : ℕ) : ℝ) := by
      dsimp only [ll]
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hlog_m1_pos.ne']
    have hle1 : ll (k : ℝ) ≤ Real.log 2 + ll ((k - 1 : ℕ) : ℝ) := by
      rw [← hll_sq]; exact ll_mono_of_ge_three hk3 hsq
    refine ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hll_pos, one_mul]; linarith
    · rw [div_le_one hll_pos]
      exact ll_mono_of_ge_three hkm1_3 (by exact_mod_cast Nat.sub_le k 1)
  have hlo : Tendsto (fun k : ℕ ↦ 1 - Real.log 2 / ll (k : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_ll_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hsand.mono fun _ h ↦ h.1) (hsand.mono fun _ h ↦ h.2)

private lemma tendsto_ll_ratio_of_poly_bound_along {t s : ℕ → ℝ} {C : ℝ}
    (ht : Tendsto t atTop atTop) (hlo : ∀ᶠ k : ℕ in atTop, t k ≤ s k)
    (hhi : ∀ᶠ k : ℕ in atTop, s k ≤ C * (t k) ^ 4) :
    Tendsto (fun k : ℕ ↦ ll (s k) / ll (t k)) atTop (𝓝 1) := by
  have hge3 := ht.eventually (eventually_ge_atTop 3)
  have hgeC := ht.eventually (eventually_ge_atTop C)
  have ht_ll : Tendsto (fun k : ℕ ↦ ll (t k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  have hsand : ∀ᶠ k : ℕ in atTop,
      1 ≤ ll (s k) / ll (t k) ∧ ll (s k) / ll (t k) ≤ Real.log 5 / ll (t k) + 1 := by
    filter_upwards [hge3, hgeC, hlo, hhi] with k hk3 hkC hklo hkhi
    have hll_pos : 0 < ll (t k) := ll_pos_of_ge_three hk3
    have hsk5 : s k ≤ (t k) ^ 5 := by
      calc s k ≤ C * (t k) ^ 4 := hkhi
        _ ≤ (t k) * (t k) ^ 4 := by gcongr
        _ = (t k) ^ 5 := by ring
    have hll5 : ll ((t k) ^ 5) = Real.log 5 + ll (t k) := by
      have hlogt_pos : 0 < Real.log (t k) := lt_trans zero_lt_one (log_gt_one_of_ge_three hk3)
      dsimp only [ll]
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hlogt_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hll_pos, one_mul]; exact ll_mono_of_ge_three hk3 hklo
    · calc ll (s k) / ll (t k) ≤ ll ((t k) ^ 5) / ll (t k) := by
            gcongr; exact ll_mono_of_ge_three (hk3.trans hklo) hsk5
        _ = (Real.log 5 + ll (t k)) / ll (t k) := by rw [hll5]
        _ = Real.log 5 / ll (t k) + 1 := by rw [add_div, div_self hll_pos.ne']
  have htop : Tendsto (fun k : ℕ ↦ Real.log 5 / ll (t k) + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop ht_ll).add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hsand.mono fun _ h ↦ h.1) (hsand.mono fun _ h ↦ h.2)

private lemma inv_sqrt_mul_identity_i {a b c d m n : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    a * Real.sqrt (c / n) =
      ((a / b) * Real.sqrt (c / d) * Real.sqrt (m / n)) * (m / (b ^ 2 * d)) ^ (-(1 / 2 : ℝ)) := by
  have hw : 0 < m / (b ^ 2 * d) := div_pos hm (mul_pos (sq_pos_of_pos hb) hd)
  rw [Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hm.le, Real.sqrt_div hm.le,
    Real.sqrt_mul (sq_nonneg b) d, Real.sqrt_sq hb.le, inv_div,
    Real.sqrt_div hc.le, Real.sqrt_div hc.le]
  have hs1 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hs2 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hs3 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  field_simp

private lemma inv_sqrt_mul_identity_ii {a c d m : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hm : 0 < m) :
    a / Real.sqrt (m * d) =
      (m * c / a ^ 2) ^ (-(1 / 2 : ℝ)) * Real.sqrt ((d / c)⁻¹) := by
  have hw : 0 < m * c / a ^ 2 := div_pos (mul_pos hm hc) (sq_pos_of_pos ha)
  rw [Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (mul_nonneg hm.le hc.le),
    Real.sqrt_sq ha.le, inv_div, inv_div, Real.sqrt_mul hm.le _, Real.sqrt_mul hm.le _,
    Real.sqrt_div hc.le]
  have hs1 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hs2 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hs3 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  field_simp

end PathwiseBracket

/-! ### 2. Filter `liminf`/`limsup` transformation lemmas -/

section FilterTools

private lemma isBoundedUnder_le_of_limsup_ne_zero {u : ℕ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hsup : Filter.limsup u atTop = a) : IsBoundedUnder (· ≤ ·) atTop u := by
  by_contra hnot
  have hemp : {b : ℝ | ∀ᶠ k in atTop, u k ≤ b} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ hnot ⟨b, hb⟩
  exact ha (hsup.symm.trans (by rw [Filter.limsup_eq, hemp, Real.sInf_empty]))

private lemma isCoboundedUnder_le_of_limsup_ne_zero {u : ℕ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hsup : Filter.limsup u atTop = a) : IsCoboundedUnder (· ≤ ·) atTop u := by
  by_contra hnot
  have hnbdd : ¬ BddBelow {b : ℝ | ∀ᶠ k in atTop, u k ≤ b} :=
    fun ⟨c, hc⟩ ↦ hnot ⟨c, fun _ hb ↦ hc hb⟩
  exact ha (hsup.symm.trans (by rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hnbdd]))

private lemma isBoundedUnder_ge_of_liminf_ne_zero {u : ℕ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hinf : Filter.liminf u atTop = b) : IsBoundedUnder (· ≥ ·) atTop u := by
  by_contra hnot
  have hemp : {a : ℝ | ∀ᶠ k in atTop, a ≤ u k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hnot ⟨a, ha⟩
  exact hb (hinf.symm.trans (by rw [Filter.liminf_eq, hemp, Real.sSup_empty]))

private lemma isCoboundedUnder_ge_of_liminf_ne_zero {u : ℕ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hinf : Filter.liminf u atTop = b) : IsCoboundedUnder (· ≥ ·) atTop u := by
  by_contra hnot
  have hnbdd : ¬ BddAbove {a : ℝ | ∀ᶠ k in atTop, a ≤ u k} :=
    fun ⟨c, hc⟩ ↦ hnot ⟨c, fun _ ha ↦ hc ha⟩
  exact hb (hinf.symm.trans (by rw [Filter.liminf_eq, Real.sSup_of_not_bddAbove hnbdd]))

private lemma isCoboundedUnder_ge_of_frequently_le {u : ℕ → ℝ} {M : ℝ}
    (hfreq : ∃ᶠ k in atTop, u k ≤ M) : IsCoboundedUnder (· ≥ ·) atTop u :=
  ⟨M, fun _ ha ↦ let ⟨_, hak, hkM⟩ := ((eventually_map.mp ha).and_frequently hfreq).exists
    hak.trans hkM⟩

private lemma isCoboundedUnder_ge_of_le {u v : ℕ → ℝ}
    (huv : ∀ᶠ k in atTop, u k ≤ v k) (hcob : IsCoboundedUnder (· ≥ ·) atTop v) :
    IsCoboundedUnder (· ≥ ·) atTop u :=
  let ⟨b, hb⟩ := hcob
  ⟨b, fun a ha ↦ hb a (eventually_map.mpr
    ((eventually_map.mp ha).mp (huv.mono fun _ h1 h2 ↦ h2.trans h1)))⟩

private lemma isBoundedUnder_le_of_le {u v : ℕ → ℝ}
    (huv : ∀ᶠ k in atTop, u k ≤ v k) (hbdd : IsBoundedUnder (· ≤ ·) atTop v) :
    IsBoundedUnder (· ≤ ·) atTop u :=
  let ⟨b, hb⟩ := hbdd
  ⟨b, eventually_map.mpr ((eventually_map.mp hb).mp (huv.mono fun _ h1 h2 ↦ h1.trans h2))⟩

private lemma limsup_nat_succ (u : ℕ → ℝ) :
    Filter.limsup (fun k : ℕ ↦ u (k + 1)) atTop = Filter.limsup u atTop := by
  have hset : {b : ℝ | ∀ᶠ k in atTop, u (k + 1) ≤ b} = {b : ℝ | ∀ᶠ k in atTop, u k ≤ b} := by
    ext b; simp only [Set.mem_ofPred_eq, eventually_atTop]
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun m hm ↦ ?_⟩,
      fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact hN k (by omega)
  rw [Filter.limsup_eq, Filter.limsup_eq, hset]

private lemma inv_sqrt_left_delta {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ ε > 0, ε < a ∧ (a - ε) ^ (-(1 / 2 : ℝ)) < a ^ (-(1 / 2 : ℝ)) + δ := by
  rcases Metric.tendsto_nhds_nhds.mp (Real.continuousAt_rpow_const a (-(1 / 2 : ℝ))
    (Or.inl ha.ne')) δ hδ with ⟨η, hη, hball⟩
  refine ⟨min (η / 2) (a / 2), lt_min (half_pos hη) (half_pos ha),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha), ?_⟩
  have hdist : dist ((a - min (η / 2) (a / 2)) ^ (-(1 / 2 : ℝ))) (a ^ (-(1 / 2 : ℝ))) < δ := by
    refine hball ?_
    rw [Real.dist_eq, abs_of_neg (by linarith [lt_min (half_pos hη) (half_pos ha)]),
      neg_sub, sub_sub_cancel]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  rw [Real.dist_eq, abs_lt] at hdist; linarith

private lemma inv_sqrt_right_delta {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ ε > 0, a ^ (-(1 / 2 : ℝ)) < (a + ε) ^ (-(1 / 2 : ℝ)) + δ := by
  rcases Metric.tendsto_nhds_nhds.mp (Real.continuousAt_rpow_const a (-(1 / 2 : ℝ))
    (Or.inl ha.ne')) δ hδ with ⟨η, hη, hball⟩
  refine ⟨η / 2, half_pos hη, ?_⟩
  have hdist : dist ((a + η / 2) ^ (-(1 / 2 : ℝ))) (a ^ (-(1 / 2 : ℝ))) < δ := by
    refine hball ?_; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  rw [Real.dist_eq, abs_lt] at hdist; linarith

private lemma liminf_inv_sqrt_of_limsup {u : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hpos : ∀ᶠ k in atTop, 0 < u k) (hsup : Filter.limsup u atTop = a) :
    Filter.liminf (fun k : ℕ ↦ (u k) ^ (-(1 / 2 : ℝ))) atTop = a ^ (-(1 / 2 : ℝ)) := by
  have hu_bdd := isBoundedUnder_le_of_limsup_ne_zero ha.ne' hsup
  have hu_cob := isCoboundedUnder_le_of_limsup_ne_zero ha.ne' hsup
  have hv_bdd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (u k) ^ (-(1 / 2 : ℝ))) :=
    ⟨0, hpos.mono fun _ hk ↦ (Real.rpow_pos_of_pos hk _).le⟩
  have hv_cob : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ (u k) ^ (-(1 / 2 : ℝ))) :=
    isCoboundedUnder_ge_of_frequently_le ((frequently_lt_of_lt_limsup hu_cob
      (by rw [hsup]; linarith : a / 2 < Filter.limsup u atTop)).mono fun _ huk ↦
      Real.rpow_le_rpow_of_nonpos (half_pos ha) huk.le (by norm_num))
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  · rcases inv_sqrt_left_delta ha hδ with ⟨ε, _, _, hlt_rhs⟩
    have hfreq_le : ∃ᶠ k in atTop, (u k) ^ (-(1 / 2 : ℝ)) ≤ (a - ε) ^ (-(1 / 2 : ℝ)) :=
      (frequently_lt_of_lt_limsup hu_cob
        (by rw [hsup]; linarith : a - ε < Filter.limsup u atTop)).mono fun _ huk ↦
        Real.rpow_le_rpow_of_nonpos (by linarith) huk.le (by norm_num)
    exact lt_of_le_of_lt (liminf_le_of_frequently_le hfreq_le hv_bdd) hlt_rhs
  · rcases inv_sqrt_right_delta ha hδ with ⟨ε, _, hge_lhs⟩
    have hev_ge : ∀ᶠ k in atTop, (a + ε) ^ (-(1 / 2 : ℝ)) ≤ (u k) ^ (-(1 / 2 : ℝ)) :=
      (hpos.and (eventually_lt_of_limsup_lt
        (by rw [hsup]; linarith : Filter.limsup u atTop < a + ε) hu_bdd)).mono
        fun _ ⟨hupos, huk⟩ ↦ Real.rpow_le_rpow_of_nonpos hupos huk.le (by norm_num)
    linarith [le_liminf_of_le hv_cob hev_ge]

private lemma limsup_inv_sqrt_of_liminf {u : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hpos : ∀ᶠ k in atTop, 0 < u k) (hinf : Filter.liminf u atTop = b) :
    Filter.limsup (fun k : ℕ ↦ (u k) ^ (-(1 / 2 : ℝ))) atTop = b ^ (-(1 / 2 : ℝ)) := by
  have hu_bdd := isBoundedUnder_ge_of_liminf_ne_zero hb.ne' hinf
  have hu_cob := isCoboundedUnder_ge_of_liminf_ne_zero hb.ne' hinf
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ (u k) ^ (-(1 / 2 : ℝ))) :=
    ⟨(b / 2) ^ (-(1 / 2 : ℝ)), (eventually_lt_of_lt_liminf
      (by rw [hinf]; linarith : b / 2 < Filter.liminf u atTop) hu_bdd).mono fun _ hk ↦
      Real.rpow_le_rpow_of_nonpos (half_pos hb) hk.le (by norm_num)⟩
  have hv_cob : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ (u k) ^ (-(1 / 2 : ℝ))) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, hpos.mono fun _ hk ↦ (Real.rpow_pos_of_pos hk _).le⟩
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
  · rcases inv_sqrt_left_delta hb hδ with ⟨ε, _, _, hle_rhs⟩
    have hev_le : ∀ᶠ k in atTop, (u k) ^ (-(1 / 2 : ℝ)) ≤ (b - ε) ^ (-(1 / 2 : ℝ)) :=
      (eventually_lt_of_lt_liminf
        (by rw [hinf]; linarith : b - ε < Filter.liminf u atTop) hu_bdd).mono fun _ huk ↦
        Real.rpow_le_rpow_of_nonpos (by linarith) huk.le (by norm_num)
    exact (limsup_le_of_le hv_cob hev_le).trans hle_rhs.le
  · rcases inv_sqrt_right_delta hb hδ with ⟨ε, _, hgt_lhs⟩
    have hfreq_ge : ∃ᶠ k in atTop, (b + ε) ^ (-(1 / 2 : ℝ)) ≤ (u k) ^ (-(1 / 2 : ℝ)) :=
      ((frequently_lt_of_liminf_lt hu_cob
        (by rw [hinf]; linarith : Filter.liminf u atTop < b + ε)).and_eventually hpos).mono
        fun _ ⟨huk, hupos⟩ ↦ Real.rpow_le_rpow_of_nonpos hupos huk.le (by norm_num)
    linarith [le_limsup_of_frequently_le hfreq_ge hv_bdd]

private lemma liminf_const_mul_pos {c : ℝ} (hc : 0 < c) {v : ℕ → ℝ}
    (hb : IsBoundedUnder (· ≥ ·) atTop v) (hcob : IsCoboundedUnder (· ≥ ·) atTop v) :
    Filter.liminf (fun k ↦ c * v k) atTop = c * Filter.liminf v atTop :=
  (Monotone.map_limsInf_of_continuousAt (F := atTop.map v) (f := fun x : ℝ ↦ c * x)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le) (continuous_const_mul c).continuousAt
    hcob hb).symm

private lemma isCoboundedUnder_ge_const_mul_pos {c : ℝ} (hc : 0 < c) {v : ℕ → ℝ}
    (hcob : IsCoboundedUnder (· ≥ ·) atTop v) :
    IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ c * v k) := by
  rcases hcob with ⟨b, hb⟩
  refine ⟨c * b, fun a ha ↦ ?_⟩
  have h1 : ∀ᶠ k in atTop, a / c ≤ v k := (eventually_map.mp ha).mono fun k hk ↦
    (div_le_iff₀ hc).mpr (by change a ≤ c * v k at hk; linarith)
  have h2 : a ≤ b * c := (div_le_iff₀ hc).mp (hb (a / c) (eventually_map.mpr h1))
  change a ≤ c * b; linarith

private lemma liminf_mul_tendsto_pos {u v : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu : Tendsto u atTop (𝓝 L)) (hv_nonneg : ∀ᶠ k in atTop, 0 ≤ v k)
    (hv_cob : IsCoboundedUnder (· ≥ ·) atTop v) :
    Filter.liminf (fun k ↦ u k * v k) atTop = L * Filter.liminf v atTop := by
  have hv_bdd : IsBoundedUnder (· ≥ ·) atTop v := ⟨0, hv_nonneg⟩
  have hv_ge : 0 ≤ Filter.liminf v atTop := le_liminf_of_le hv_cob hv_nonneg
  have hev_u_pos : ∀ᶠ k in atTop, 0 < u k := hu.eventually (eventually_gt_nhds (by linarith))
  have huv_bdd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ u k * v k) :=
    ⟨0, (hev_u_pos.and hv_nonneg).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1.le h2⟩
  have hev_u_ub : ∀ᶠ k in atTop, u k ≤ L + 1 :=
    (hu.eventually (eventually_lt_nhds (by linarith))).mono fun _ h ↦ h.le
  have huv_cob := isCoboundedUnder_ge_of_le
    ((hev_u_ub.and hv_nonneg).mono fun _ ⟨h1, h2⟩ ↦ mul_le_mul_of_nonneg_right h1 h2)
    (isCoboundedUnder_ge_const_mul_pos (by linarith : 0 < L + 1) hv_cob)
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  · set c := L + δ / (Filter.liminf v atTop + 1)
    have hc : 0 < c := by positivity
    have hev_u : ∀ᶠ k in atTop, u k < c :=
      hu.eventually (eventually_lt_nhds (lt_add_of_pos_right L (by positivity)))
    have hle1 : Filter.liminf (fun k ↦ u k * v k) atTop ≤ c * Filter.liminf v atTop := by
      rw [← liminf_const_mul_pos hc hv_bdd hv_cob]
      exact liminf_le_liminf
        ((hev_u.and hv_nonneg).mono fun _ ⟨huk, hvk⟩ ↦ mul_le_mul_of_nonneg_right huk.le hvk)
        huv_bdd (isCoboundedUnder_ge_const_mul_pos hc hv_cob)
    have hfrac : δ / (Filter.liminf v atTop + 1) * Filter.liminf v atTop < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    exact lt_of_le_of_lt hle1 (by dsimp only [c]; rw [add_mul]; linarith)
  · set ε := min (L / 2) (δ / (Filter.liminf v atTop + 1))
    have hε_pos : 0 < ε := lt_min (half_pos hL) (by positivity)
    have hc : 0 < L - ε := by linarith [min_le_left (L / 2) (δ / (Filter.liminf v atTop + 1))]
    have hev_u : ∀ᶠ k in atTop, L - ε < u k := hu.eventually (eventually_gt_nhds (by linarith))
    have hle1 : (L - ε) * Filter.liminf v atTop ≤ Filter.liminf (fun k ↦ u k * v k) atTop := by
      rw [← liminf_const_mul_pos hc hv_bdd hv_cob]
      exact liminf_le_liminf
        ((hev_u.and hv_nonneg).mono fun _ ⟨huk, hvk⟩ ↦ mul_le_mul_of_nonneg_right huk.le hvk)
        ⟨0, hv_nonneg.mono fun _ h ↦ mul_nonneg hc.le h⟩ huv_cob
    have hfrac : ε * Filter.liminf v atTop ≤ δ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_ge).trans
        (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith)
    rw [sub_mul] at hle1; linarith

end FilterTools

/-! ### 3. Pathwise monotone inversion theorems (parts (i) and (ii)) -/

section PathwiseInversion

/-- Pathwise monotone inversion from an inverse-range upper limit to a range lower limit: if a
nearest-neighbor path hits every level and `limsup S_k / (k^2 log log k) = a` with `0 < a`, then
`liminf sqrt(log log n / n) * R_n = a ^ (-1/2)`. -/
theorem pathwise_liminf_range_of_limsup_invRange {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) (hfin : ∀ k : ℕ, ∃ n : ℕ, pathRange x n = k)
    {a : ℝ} (ha : 0 < a)
    (hsup : Filter.limsup
      (fun k : ℕ ↦ (pathInvRange x k : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) atTop = a) :
    Filter.liminf
      (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log n) / (n : ℝ)) * (pathRange x n : ℝ)) atTop =
      a ^ (-(1 / 2 : ℝ)) := by
  let R : ℕ → ℕ := pathRange x
  let S : ℕ → ℕ := pathInvRange x
  let w : ℕ → ℝ := fun k ↦ (S k : ℝ) / ((k : ℝ) ^ 2 * ll (k : ℝ))
  let f : ℕ → ℝ := fun n ↦ Real.sqrt (ll (n : ℝ) / (n : ℝ)) * (R n : ℝ)
  let g : ℕ → ℝ := fun k ↦
    (k : ℝ) * Real.sqrt (ll ((S (k + 1) - 1 : ℕ) : ℝ) / ((S (k + 1) - 1 : ℕ) : ℝ))
  change Filter.limsup w atTop = a at hsup
  change Filter.liminf f atTop = a ^ (-(1 / 2 : ℝ))
  have hS_strict : StrictMono S := hx.strictMono_pathInvRange hfin
  have hS_ge : ∀ k : ℕ, k ≤ S k := fun k ↦ hx.le_pathInvRange (hfin k)
  have hw_pos : ∀ᶠ k : ℕ in atTop, 0 < w k := by
    filter_upwards [eventually_ge_atTop 3] with k hk3
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hSk : 3 ≤ S k := hk3.trans (hS_ge k)
    exact div_pos (by exact_mod_cast (by omega : 0 < S k))
      (mul_pos (sq_pos_of_pos (by linarith)) (ll_pos_of_ge_three hk3'))
  have hw_bdd := isBoundedUnder_le_of_limsup_ne_zero ha.ne' hsup
  have hS_upper : ∀ᶠ k : ℕ in atTop, (S k : ℝ) ≤ (a + 1) * (k : ℝ) ^ 2 * ll (k : ℝ) := by
    have hev := eventually_lt_of_limsup_lt
      (by rw [hsup]; linarith : Filter.limsup w atTop < a + 1) hw_bdd
    filter_upwards [hev, eventually_ge_atTop 3] with k hk hk3
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hden_pos : 0 < (k : ℝ) ^ 2 * ll (k : ℝ) :=
      mul_pos (sq_pos_of_pos (by linarith)) (ll_pos_of_ge_three hk3')
    have hk' := (div_lt_iff₀ hden_pos).mp hk
    linarith [show (a + 1) * ((k : ℝ) ^ 2 * ll (k : ℝ)) =
      (a + 1) * (k : ℝ) ^ 2 * ll (k : ℝ) by ring]
  have hS_poly : ∀ᶠ k : ℕ in atTop, (S k : ℝ) ≤ (a + 1) * (k : ℝ) ^ 4 := by
    filter_upwards [hS_upper, eventually_ge_atTop 3] with k hk hk3
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hll_le : ll (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : Real.log (k : ℝ) ≤ (k : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (sub_le_self _ zero_le_one)
      have h2 : ll (k : ℝ) ≤ Real.log (k : ℝ) :=
        (Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (log_gt_one_of_ge_three hk3'))).trans
          (sub_le_self _ zero_le_one)
      calc ll (k : ℝ) ≤ (k : ℝ) := h2.trans h1
        _ ≤ (k : ℝ) ^ 2 := by nlinarith
    calc (S k : ℝ) ≤ (a + 1) * (k : ℝ) ^ 2 * ll (k : ℝ) := hk
      _ ≤ (a + 1) * (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by gcongr
      _ = (a + 1) * (k : ℝ) ^ 4 := by ring
  have hll_Sm1 :
      Tendsto (fun k : ℕ ↦ ll ((S (k + 1) - 1 : ℕ) : ℝ) / ll ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ ll ((S (k + 1) - 1 : ℕ) : ℝ) / ll (k : ℝ)) atTop (𝓝 1) := by
      refine tendsto_ll_ratio_of_poly_bound_along (C := (a + 1) * 16)
        tendsto_natCast_atTop_atTop
        (Eventually.of_forall fun k : ℕ ↦ by
          have hk1 : k + 1 ≤ S (k + 1) := hS_ge (k + 1)
          exact_mod_cast (show k ≤ S (k + 1) - 1 by omega)) ?_
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hS_poly, eventually_ge_atTop 1]
        with k hk hk1
      have hsub : ((S (k + 1) - 1 : ℕ) : ℝ) ≤ (S (k + 1) : ℝ) := by
        exact_mod_cast Nat.sub_le (S (k + 1)) 1
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hk4 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * (k : ℝ) ^ 4 := by
        calc ((k + 1 : ℕ) : ℝ) ^ 4 = ((k : ℝ) + 1) ^ 4 := by push_cast; rfl
          _ ≤ ((k : ℝ) + (k : ℝ)) ^ 4 := by gcongr
          _ = 16 * (k : ℝ) ^ 4 := by ring
      calc ((S (k + 1) - 1 : ℕ) : ℝ) ≤ (S (k + 1) : ℝ) := hsub
        _ ≤ (a + 1) * ((k + 1 : ℕ) : ℝ) ^ 4 := hk
        _ ≤ (a + 1) * (16 * (k : ℝ) ^ 4) := by gcongr
        _ = (a + 1) * 16 * (k : ℝ) ^ 4 := by ring
    have hmul := h1.mul (tendsto_ll_pred_div_ll.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with k hk3
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    exact div_mul_div_cancel₀ (ll_pos_of_ge_three hk3').ne'
  let u : ℕ → ℝ := fun k ↦
    ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      Real.sqrt (ll ((S (k + 1) - 1 : ℕ) : ℝ) / ll ((k + 1 : ℕ) : ℝ)) *
      Real.sqrt ((S (k + 1) : ℝ) / ((S (k + 1) - 1 : ℕ) : ℝ))
  let v : ℕ → ℝ := fun k ↦ (w (k + 1)) ^ (-(1 / 2 : ℝ))
  have hg_eq_uv : ∀ᶠ k : ℕ in atTop, g k = u k * v k := by
    filter_upwards [eventually_ge_atTop 3] with k hk3
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk1_3 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 1)
    have hSk1_ge : k + 1 ≤ S (k + 1) := hS_ge (k + 1)
    have hSm1_3 : (3 : ℝ) ≤ ((S (k + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ S (k + 1) - 1 by omega)
    have hSk1_pos : (0 : ℝ) < (S (k + 1) : ℝ) := by exact_mod_cast (by omega : 0 < S (k + 1))
    have hSm1_pos : (0 : ℝ) < ((S (k + 1) - 1 : ℕ) : ℝ) := by linarith
    exact inv_sqrt_mul_identity_i hk1_pos (ll_pos_of_ge_three hSm1_3) (ll_pos_of_ge_three hk1_3)
      hSk1_pos hSm1_pos
  have hu_tendsto : Tendsto u atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((1 : ℝ) + ((k : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one, add_zero, Function.comp_def] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    have hS_atTop : Tendsto (fun k : ℕ ↦ (S (k + 1) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun k ↦ le_trans (Nat.le_succ k) (hS_ge (k + 1))) tendsto_id)
    have h3 : Tendsto (fun k : ℕ ↦ (S (k + 1) : ℝ) / ((S (k + 1) - 1 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((1 : ℝ) - ((S (k + 1) : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one, sub_zero, Function.comp_def] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_inv_atTop_zero.comp hS_atTop)).inv₀ (by norm_num)
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with k hk2
      have hSk1_ge : 2 ≤ S (k + 1) := le_trans (by omega) (hS_ge (k + 1))
      have hne : (S (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
    have hsq1 : Tendsto Real.sqrt (𝓝 1) (𝓝 1) := by simpa using Real.continuous_sqrt.tendsto 1
    have h2' : Tendsto (fun k : ℕ ↦
        Real.sqrt (ll ((S (k + 1) - 1 : ℕ) : ℝ) / ll ((k + 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
      hsq1.comp hll_Sm1
    have h3' : Tendsto (fun k : ℕ ↦
        Real.sqrt ((S (k + 1) : ℝ) / ((S (k + 1) - 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
      hsq1.comp h3
    change Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      Real.sqrt (ll ((S (k + 1) - 1 : ℕ) : ℝ) / ll ((k + 1 : ℕ) : ℝ)) *
      Real.sqrt ((S (k + 1) : ℝ) / ((S (k + 1) - 1 : ℕ) : ℝ))) atTop (𝓝 1)
    simpa only [mul_one] using (h1.mul h2').mul h3'
  have hv_liminf : Filter.liminf v atTop = a ^ (-(1 / 2 : ℝ)) :=
    liminf_inv_sqrt_of_limsup ha ((tendsto_add_atTop_nat 1).eventually hw_pos)
      (by rw [limsup_nat_succ, hsup])
  have hv_nonneg : ∀ᶠ k : ℕ in atTop, 0 ≤ v k :=
    ((tendsto_add_atTop_nat 1).eventually hw_pos).mono fun _ h ↦ (Real.rpow_pos_of_pos h _).le
  have hv_cob : IsCoboundedUnder (· ≥ ·) atTop v := by
    have hw_cob := isCoboundedUnder_le_of_limsup_ne_zero ha.ne' (by rw [limsup_nat_succ, hsup])
    have hfreq := frequently_lt_of_lt_limsup hw_cob
      (by rw [limsup_nat_succ, hsup]; linarith : a / 2 < Filter.limsup (fun k ↦ w (k + 1)) atTop)
    exact isCoboundedUnder_ge_of_frequently_le (hfreq.mono fun _ hk ↦
      Real.rpow_le_rpow_of_nonpos (half_pos ha) hk.le (by norm_num))
  have hg_liminf : Filter.liminf g atTop = a ^ (-(1 / 2 : ℝ)) := by
    rw [Filter.liminf_congr hg_eq_uv, liminf_mul_tendsto_pos one_pos hu_tendsto hv_nonneg hv_cob,
      one_mul, hv_liminf]
  have hf_bdd : IsBoundedUnder (· ≥ ·) atTop f := ⟨0, eventually_map.mpr
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))⟩
  have hg_bdd : IsBoundedUnder (· ≥ ·) atTop g := ⟨0, eventually_map.mpr
    (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))⟩
  have hg_cob := isCoboundedUnder_ge_of_liminf_ne_zero (Real.rpow_pos_of_pos ha _).ne' hg_liminf
  have hg_to_f : ∀ {c : ℝ}, (∃ᶠ k in atTop, g k < c) → ∃ᶠ n in atTop, f n ≤ c := by
    intro c hfreq_g; rw [frequently_atTop]; intro N
    rcases (frequently_atTop.mp hfreq_g) (max N 28) with ⟨k, hkN, hgk⟩
    set n := S (k + 1) - 1
    have hSk_lt : S k < S (k + 1) := hS_strict (Nat.lt_add_one k)
    have hbr : pathInvRange x k ≤ n ∧ n < pathInvRange x (k + 1) := by
      change S k ≤ n ∧ n < S (k + 1); omega
    have hRn : R n = k := (hx.pathRange_eq_iff_pathInvRange hfin n k).mpr hbr
    refine ⟨n, (le_max_left N 28).trans (hkN.trans ((hS_ge k).trans (by omega))), ?_⟩
    have hfn : f n = g k := by dsimp only [f, g]; rw [hRn, mul_comm]
    rw [hfn]; exact hgk.le
  have hf_cob : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_frequently_le (hg_to_f (frequently_lt_of_liminf_lt hg_cob
      (by rw [hg_liminf]; linarith : Filter.liminf g atTop < a ^ (-(1 / 2 : ℝ)) + 1)))
  have hf_eq_g : Filter.liminf f atTop = Filter.liminf g atTop := by
    refine le_antisymm ?_ ?_
    · by_contra hlt; push Not at hlt
      set c := (Filter.liminf g atTop + Filter.liminf f atTop) / 2
      have hcf : c < Filter.liminf f atTop := by dsimp only [c]; linarith
      have hgc : Filter.liminf g atTop < c := by dsimp only [c]; linarith
      have hfreq_f := hg_to_f (frequently_lt_of_liminf_lt hg_cob hgc)
      exact absurd (liminf_le_of_frequently_le hfreq_f hf_bdd) (not_le_of_gt hcf)
    · by_contra hlt; push Not at hlt
      set c := (Filter.liminf f atTop + Filter.liminf g atTop) / 2
      have hcg : c < Filter.liminf g atTop := by dsimp only [c]; linarith
      have hfc : Filter.liminf f atTop < c := by dsimp only [c]; linarith
      have hfreq_f := frequently_lt_of_liminf_lt hf_cob hfc
      have hR_atTop := hx.tendsto_pathRange_atTop hfin
      have hfreq_g : ∃ᶠ k in atTop, g k ≤ c := by
        rw [frequently_atTop]; intro K
        rcases (hfreq_f.and_eventually
          (hR_atTop.eventually (eventually_ge_atTop (max K 27)))).exists
          with ⟨n, hfn, hnR⟩
        set k := R n
        have hk27 : 27 ≤ k := le_trans (le_max_right K 27) hnR
        have hbr : S k ≤ n ∧ n < S (k + 1) :=
          (hx.pathRange_eq_iff_pathInvRange hfin n k).mp rfl
        have hn_le' : (n : ℝ) ≤ ((S (k + 1) - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ S (k + 1) - 1)
        have h27_n : (27 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans hk27 (le_trans (hS_ge k) hbr.1)
        have hanti := antitoneOn_ll_div_self h27_n (le_trans h27_n hn_le') hn_le'
        have hgk_le_fn : g k ≤ f n := by
          dsimp only [g, f]; rw [mul_comm (Real.sqrt _) (R n : ℝ)]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hanti) (Nat.cast_nonneg k)
        exact ⟨k, le_trans (le_max_left K 27) hnR, hgk_le_fn.trans hfn.le⟩
      exact absurd (liminf_le_of_frequently_le hfreq_g hg_bdd) (not_le_of_gt hcg)
  rw [hf_eq_g, hg_liminf]

/-- Pathwise monotone inversion from an inverse-range lower limit to a range upper limit: if a
nearest-neighbor path hits every level and `liminf S_k * log log k / k^2 = b` with `0 < b`, then
`limsup R_n / sqrt(n * log log n) = b ^ (-1/2)`. -/
theorem pathwise_limsup_range_of_liminf_invRange {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) (hfin : ∀ k : ℕ, ∃ n : ℕ, pathRange x n = k)
    {b : ℝ} (hb : 0 < b)
    (hinf : Filter.liminf
      (fun k : ℕ ↦ (pathInvRange x k : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2)
      atTop = b) :
    Filter.limsup
      (fun n : ℕ ↦ (pathRange x n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n)))
      atTop = b ^ (-(1 / 2 : ℝ)) := by
  let R : ℕ → ℕ := pathRange x
  let S : ℕ → ℕ := pathInvRange x
  let w : ℕ → ℝ := fun k ↦ (S k : ℝ) * ll (k : ℝ) / (k : ℝ) ^ 2
  let v : ℕ → ℝ := fun k ↦ (w k) ^ (-(1 / 2 : ℝ))
  let f : ℕ → ℝ := fun n ↦ (R n : ℝ) / Real.sqrt ((n : ℝ) * ll (n : ℝ))
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) / Real.sqrt ((S k : ℝ) * ll (S k : ℝ))
  change Filter.liminf w atTop = b at hinf
  change Filter.limsup f atTop = b ^ (-(1 / 2 : ℝ))
  have hS_ge : ∀ k : ℕ, k ≤ S k := fun k ↦ hx.le_pathInvRange (hfin k)
  have hw_pos : ∀ᶠ k : ℕ in atTop, 0 < w k := by
    filter_upwards [eventually_ge_atTop 3] with k hk3
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hSk : 3 ≤ S k := hk3.trans (hS_ge k)
    exact div_pos (mul_pos (by exact_mod_cast (by omega : 0 < S k)) (ll_pos_of_ge_three hk3'))
      (sq_pos_of_pos (by linarith))
  have hw_bdd := isBoundedUnder_ge_of_liminf_ne_zero hb.ne' hinf
  have hw_cob := isCoboundedUnder_ge_of_liminf_ne_zero hb.ne' hinf
  have hv_limsup : Filter.limsup v atTop = b ^ (-(1 / 2 : ℝ)) :=
    limsup_inv_sqrt_of_liminf hb hw_pos hinf
  have hg_le_v : ∀ᶠ k : ℕ in atTop, g k ≤ v k := by
    filter_upwards [eventually_ge_atTop 3] with k hk3
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hSk_pos : (0 : ℝ) < (S k : ℝ) := by
      exact_mod_cast (show 0 < S k by have := hk3.trans (hS_ge k); omega)
    have hll_k : 0 < ll (k : ℝ) := ll_pos_of_ge_three hk3'
    have hll_Sk : ll (k : ℝ) ≤ ll (S k : ℝ) :=
      ll_mono_of_ge_three hk3' (by exact_mod_cast hS_ge k)
    have hw_k_pos : 0 < w k := div_pos (mul_pos hSk_pos hll_k) (sq_pos_of_pos hk_pos)
    have hv_eq : v k = (k : ℝ) / Real.sqrt ((S k : ℝ) * ll (k : ℝ)) := by
      dsimp only [v, w]
      rw [Real.rpow_neg hw_k_pos.le, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (mul_nonneg hSk_pos.le hll_k.le), Real.sqrt_sq hk_pos.le, inv_div]
    rw [hv_eq]
    exact div_le_div_of_nonneg_left hk_pos.le (Real.sqrt_pos.mpr (mul_pos hSk_pos hll_k))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hll_Sk hSk_pos.le))
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v := by
    have hev := eventually_lt_of_lt_liminf
      (by rw [hinf]; linarith : b / 2 < Filter.liminf w atTop) hw_bdd
    exact ⟨(b / 2) ^ (-(1 / 2 : ℝ)), hev.mono fun _ hk ↦
      Real.rpow_le_rpow_of_nonpos (half_pos hb) hk.le (by norm_num)⟩
  have hg_bdd : IsBoundedUnder (· ≤ ·) atTop g := isBoundedUnder_le_of_le hg_le_v hv_bdd
  have hg_cob : IsCoboundedUnder (· ≤ ·) atTop g := IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))⟩
  have hf_le_g : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 3 ≤ k ∧ R n = k ∧ f n ≤ g k := by
    filter_upwards [(hx.tendsto_pathRange_atTop hfin).eventually (eventually_ge_atTop 3)]
      with n hn3
    set k := R n
    have hbr : S k ≤ n ∧ n < S (k + 1) := (hx.pathRange_eq_iff_pathInvRange hfin n k).mp rfl
    have hSk3 : (3 : ℝ) ≤ (S k : ℝ) := by exact_mod_cast le_trans hn3 (hS_ge k)
    have hn_ge_Sk : (S k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbr.1
    have hprod_le := monotoneOn_self_mul_ll hSk3 (hSk3.trans hn_ge_Sk) hn_ge_Sk
    refine ⟨k, hn3, rfl, ?_⟩
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.sqrt_pos.mpr (mul_pos (by linarith) (ll_pos_of_ge_three hSk3)))
      (Real.sqrt_le_sqrt hprod_le)
  have hf_bdd : IsBoundedUnder (· ≤ ·) atTop f := by
    rcases hg_bdd with ⟨B, hB⟩
    rcases eventually_atTop.mp (eventually_map.mp hB) with ⟨K, hK⟩
    refine ⟨B, eventually_map.mpr ?_⟩
    have hR_ge : ∀ᶠ n in atTop, K ≤ R n :=
      (hx.tendsto_pathRange_atTop hfin).eventually (eventually_ge_atTop K)
    filter_upwards [hf_le_g, hR_ge] with n ⟨k, _, hkR, hfn⟩ hnK
    exact hfn.trans (hK k (hkR ▸ hnK))
  have hf_cob : IsCoboundedUnder (· ≤ ·) atTop f := IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))⟩
  have hf_eq_g : Filter.limsup f atTop = Filter.limsup g atTop := by
    refine le_antisymm ?_ ?_
    · by_contra hlt; push Not at hlt
      set c := (Filter.limsup g atTop + Filter.limsup f atTop) / 2
      have hcg : Filter.limsup g atTop < c := by dsimp [c]; linarith
      have hcf : c < Filter.limsup f atTop := by dsimp [c]; linarith
      have hfreq_f := frequently_lt_of_lt_limsup hf_cob hcf
      have hR_atTop := hx.tendsto_pathRange_atTop hfin
      have hfreq_g : ∃ᶠ k in atTop, c ≤ g k := by
        rw [frequently_atTop]; intro K
        have hcomb : ∀ᶠ n in atTop, max K 3 ≤ R n ∧ ∃ k, 3 ≤ k ∧ R n = k ∧ f n ≤ g k :=
          (hR_atTop.eventually (eventually_ge_atTop (max K 3))).and hf_le_g
        rcases (hfreq_f.and_eventually hcomb).exists with ⟨n, hcfn, hnK, k, _, hkR, hfn_le_gk⟩
        exact ⟨k, hkR ▸ le_trans (le_max_left K 3) hnK, hcfn.le.trans hfn_le_gk⟩
      exact absurd (le_limsup_of_frequently_le hfreq_g hg_bdd) (not_le_of_gt hcg)
    · by_contra hlt; push Not at hlt
      set c := (Filter.limsup f atTop + Filter.limsup g atTop) / 2
      have hcf : Filter.limsup f atTop < c := by dsimp [c]; linarith
      have hcg : c < Filter.limsup g atTop := by dsimp [c]; linarith
      have hfreq_g := frequently_lt_of_lt_limsup hg_cob hcg
      have hfreq_f : ∃ᶠ n in atTop, c ≤ f n := by
        rw [frequently_atTop]; intro N
        rcases (frequently_atTop.mp hfreq_g) N with ⟨k, hkN, hcgk⟩
        refine ⟨S k, hkN.trans (hS_ge k), ?_⟩
        have hfn : f (S k) = g k := by
          dsimp only [f, g]
          change (pathRange x (pathInvRange x k) : ℝ) / _ = _
          rw [hx.pathRange_pathInvRange (hfin k)]
        rw [hfn]; exact hcgk.le
      exact absurd (le_limsup_of_frequently_le hfreq_f hf_bdd) (not_le_of_gt hcf)
  have hupper : Filter.limsup g atTop ≤ b ^ (-(1 / 2 : ℝ)) := by
    rw [← hv_limsup]; exact limsup_le_limsup hg_le_v hg_cob hv_bdd
  have hlower : b ^ (-(1 / 2 : ℝ)) ≤ Filter.limsup g atTop := by
    have hex : ∀ j M : ℕ, ∃ m : ℕ, M ≤ m ∧ w m < b + 1 / ((j : ℝ) + 1) := by
      intro j M
      have hlt : Filter.liminf w atTop < b + 1 / ((j : ℝ) + 1) := by
        rw [hinf]; linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
      exact frequently_atTop.mp (frequently_lt_of_liminf_lt hw_cob hlt) M
    let step : ℕ → ℕ → ℕ := fun j M ↦ Classical.choose (hex j M)
    let k : ℕ → ℕ := Nat.rec (step 0 27) (fun j prev ↦ step (j + 1) (prev + 1))
    have hk_zero : 27 ≤ k 0 ∧ w (k 0) < b + 1 / (((0 : ℕ) : ℝ) + 1) :=
      Classical.choose_spec (hex 0 27)
    have hk_succ : ∀ j : ℕ, k j + 1 ≤ k (j + 1) ∧
        w (k (j + 1)) < b + 1 / (((j + 1 : ℕ) : ℝ) + 1) :=
      fun j ↦ Classical.choose_spec (hex (j + 1) (k j + 1))
    have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun j ↦ (hk_succ j).1
    have hk_ge27 : ∀ j : ℕ, 27 ≤ k j := fun j ↦ by
      induction j with
      | zero => exact hk_zero.1
      | succ j ih => exact ih.trans (by have := (hk_succ j).1; omega)
    have hk_upper : ∀ j : ℕ, w (k j) < b + 1 / ((j : ℝ) + 1) := fun j ↦ by
      cases j with
      | zero => exact hk_zero.2
      | succ j => exact (hk_succ j).2
    have hk_atTop : Tendsto k atTop atTop := hk_strict.tendsto_atTop
    have hwk_tendsto : Tendsto (fun j ↦ w (k j)) atTop (𝓝 b) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf
        (by rw [hinf]; linarith : b - ε < Filter.liminf w atTop) hw_bdd)
      obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hk_atTop.eventually (eventually_ge_atTop M₁))
      obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (1 / ε)
      refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
      have hlo := hM₁ (k j) (hJ₁ j (le_trans (le_max_left J₁ J₂) hj))
      have hjJ2 : (J₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_trans (le_max_right J₁ J₂) hj
      have hfrac : 1 / ((j : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < ε * (J₂ : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hJ₂
        nlinarith
      have hhi : w (k j) < b + ε := (hk_upper j).trans (by linarith)
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hll_ratio :
        Tendsto (fun j : ℕ ↦ ll (S (k j) : ℝ) / ll (Nat.cast (k j))) atTop (𝓝 1) := by
      refine tendsto_ll_ratio_of_poly_bound_along (t := fun j ↦ Nat.cast (k j))
        (s := fun j ↦ (S (k j) : ℝ)) (C := b + 1)
        (tendsto_natCast_atTop_atTop.comp hk_atTop)
        (Eventually.of_forall fun j ↦ by exact_mod_cast hS_ge (k j)) ?_
      refine Eventually.of_forall fun j ↦ ?_
      have hk27 : (27 : ℝ) ≤ Nat.cast (k j) := by exact_mod_cast hk_ge27 j
      have hll_gt1 : 1 < ll (Nat.cast (k j)) := one_lt_ll_of_ge_27 hk27
      have hkj_pos : (0 : ℝ) < Nat.cast (k j) := by linarith
      have hwk_le : w (k j) ≤ b + 1 := by
        have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
        linarith [hk_upper j]
      have hwk_nn : 0 ≤ w (k j) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)
      have hSk_eq : (S (k j) : ℝ) = w (k j) * (Nat.cast (k j) : ℝ) ^ 2 / ll (Nat.cast (k j)) := by
        dsimp only [w]
        have hll_ne : ll (Nat.cast (k j)) ≠ 0 := by linarith
        have hkj_ne : (Nat.cast (k j) : ℝ) ≠ 0 := hkj_pos.ne'
        field_simp
      have h1_le_kj2 : (1 : ℝ) ≤ (Nat.cast (k j) : ℝ) ^ 2 := by nlinarith
      calc (S (k j) : ℝ) = w (k j) * (Nat.cast (k j) : ℝ) ^ 2 / ll (Nat.cast (k j)) := hSk_eq
        _ ≤ w (k j) * (Nat.cast (k j) : ℝ) ^ 2 :=
          div_le_self (mul_nonneg hwk_nn (sq_nonneg _)) hll_gt1.le
        _ ≤ (b + 1) * (Nat.cast (k j) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hwk_le (sq_nonneg _)
        _ = (b + 1) * (Nat.cast (k j) : ℝ) ^ 2 * 1 := by ring
        _ ≤ (b + 1) * (Nat.cast (k j) : ℝ) ^ 2 * (Nat.cast (k j) : ℝ) ^ 2 := by gcongr
        _ = (b + 1) * (Nat.cast (k j) : ℝ) ^ 4 := by ring
    have hgk_eq : ∀ j : ℕ, g (k j) = (w (k j)) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt ((ll (S (k j) : ℝ) / ll (Nat.cast (k j)))⁻¹) := fun j ↦ by
      have hk27 : (27 : ℝ) ≤ Nat.cast (k j) := by exact_mod_cast hk_ge27 j
      have hSk27 : (27 : ℝ) ≤ (S (k j) : ℝ) := by
        exact_mod_cast (hk_ge27 j).trans (hS_ge (k j))
      exact inv_sqrt_mul_identity_ii (by linarith) ((one_lt_ll_of_ge_27 hk27).trans' zero_lt_one)
        ((one_lt_ll_of_ge_27 hSk27).trans' zero_lt_one) (by linarith)
    have hgk_tendsto : Tendsto (fun j : ℕ ↦ g (k j)) atTop (𝓝 (b ^ (-(1 / 2 : ℝ)))) := by
      have hpow : Tendsto (fun j : ℕ ↦ (w (k j)) ^ (-(1 / 2 : ℝ))) atTop
          (𝓝 (b ^ (-(1 / 2 : ℝ)))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hb.ne')).tendsto.comp hwk_tendsto
      have hsq1 : Tendsto Real.sqrt (𝓝 1) (𝓝 1) := by simpa using Real.continuous_sqrt.tendsto 1
      have hinv1 : Tendsto (fun j : ℕ ↦ (ll (S (k j) : ℝ) / ll (Nat.cast (k j)))⁻¹)
          atTop (𝓝 1) := by
        simpa only [inv_one] using hll_ratio.inv₀ one_ne_zero
      have hsqrt : Tendsto (fun j : ℕ ↦ Real.sqrt ((ll (S (k j) : ℝ) /
          ll (Nat.cast (k j)))⁻¹)) atTop (𝓝 1) := hsq1.comp hinv1
      simpa only [mul_one, ← hgk_eq] using hpow.mul hsqrt
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsub : b ^ (-(1 / 2 : ℝ)) - ε ≤ Filter.limsup g atTop := by
      refine le_limsup_of_frequently_le ?_ hg_bdd
      rw [frequently_atTop]; intro M
      have hev1 := hk_atTop.eventually (eventually_ge_atTop M)
      have hev2 := (hgk_tendsto.eventually
        (eventually_gt_nhds (by linarith : b ^ (-(1 / 2 : ℝ)) - ε < b ^ (-(1 / 2 : ℝ))))).mono
          fun _ h ↦ h.le
      rcases (hev1.and hev2).exists with ⟨j, hjM, hjg⟩
      exact ⟨k j, hjM, hjg⟩
    linarith
  rw [hf_eq_g]
  exact le_antisymm hupper hlower

end PathwiseInversion

/-! ### 4. Almost-sure monotone inversion theorems (Lemma 2.4) -/

section AlmostSureInversion

private lemma pathInvRange_eq_zero_of_not_exists {x : ℕ → ℤ} (hx : IsNearestNeighborPath x)
    (hnot : ¬ ∀ k : ℕ, ∃ n : ℕ, pathRange x n = k) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → pathInvRange x k = 0 := by
  push Not at hnot; rcases hnot with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hemp : {n : ℕ | pathRange x n = k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun n hnk ↦
      let ⟨m, _, hm⟩ := hx.exists_pathRange_eq (hnk ▸ hk); hk₀ m hm
  rw [pathInvRange_def, hemp, Nat.sInf_empty]

private lemma exists_pathRange_eq_of_limsup_pos {x : ℕ → ℤ} (hx : IsNearestNeighborPath x)
    {a : ℝ} (ha : 0 < a) (hsup : Filter.limsup
      (fun k : ℕ ↦ (pathInvRange x k : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) atTop = a) :
    ∀ k : ℕ, ∃ n : ℕ, pathRange x n = k := by
  by_contra hnot; rcases pathInvRange_eq_zero_of_not_exists hx hnot with ⟨k₀, hk₀⟩
  have hev0 : ∀ᶠ k : ℕ in atTop,
      (pathInvRange x k : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) = 0 :=
    (eventually_ge_atTop k₀).mono fun k hk ↦ by rw [hk₀ k hk, Nat.cast_zero, zero_div]
  rw [Filter.limsup_congr hev0, tendsto_const_nhds.limsup_eq] at hsup; linarith

private lemma exists_pathRange_eq_of_liminf_pos {x : ℕ → ℤ} (hx : IsNearestNeighborPath x)
    {b : ℝ} (hb : 0 < b) (hinf : Filter.liminf
      (fun k : ℕ ↦ (pathInvRange x k : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2) atTop = b) :
    ∀ k : ℕ, ∃ n : ℕ, pathRange x n = k := by
  by_contra hnot; rcases pathInvRange_eq_zero_of_not_exists hx hnot with ⟨k₀, hk₀⟩
  have hev0 : ∀ᶠ k : ℕ in atTop,
      (pathInvRange x k : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 = 0 :=
    (eventually_ge_atTop k₀).mono fun k hk ↦ by rw [hk₀ k hk, Nat.cast_zero, zero_mul, zero_div]
  rw [Filter.liminf_congr hev0, tendsto_const_nhds.liminf_eq] at hinf; linarith

/-- Almost-sure monotone inversion from an inverse-range upper limit to a range lower limit:
if `limsup S_k / (k^2 log log k) = a` almost surely with `0 < a`, then
`liminf sqrt(log log n / n) * R_n = a ^ (-1/2)` almost surely. -/
theorem liminf_rangeWalk_of_limsup_invRange_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℤ} (hnn : ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω))
    {a : ℝ} (ha : 0 < a) (hsup : ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) atTop = a) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log n) / (n : ℝ)) * (rangeWalk X n ω : ℝ))
      atTop = a ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [hnn, hsup] with ω hω_nn hω_sup
  simp only [invRange_def] at hω_sup; simp only [rangeWalk_def]
  exact pathwise_liminf_range_of_limsup_invRange hω_nn
    (exists_pathRange_eq_of_limsup_pos hω_nn ha hω_sup) ha hω_sup

/-- Almost-sure monotone inversion from an inverse-range lower limit to a range upper limit:
if `liminf S_k * log log k / k^2 = b` almost surely with `0 < b`, then
`limsup R_n / sqrt(n * log log n) = b ^ (-1/2)` almost surely. -/
theorem limsup_rangeWalk_of_liminf_invRange_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℤ} (hnn : ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω))
    {b : ℝ} (hb : 0 < b) (hinf : ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦ (invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2) atTop = b) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n)))
      atTop = b ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [hnn, hinf] with ω hω_nn hω_inf
  simp only [invRange_def] at hω_inf; simp only [rangeWalk_def]
  exact pathwise_limsup_range_of_liminf_invRange hω_nn
    (exists_pathRange_eq_of_liminf_pos hω_nn hb hω_inf) hb hω_inf

/-- Almost-sure monotone inversion written with the normalized quotient
`R_n / sqrt(n / log log n)`: if `limsup S_k / (k^2 log log k) = a` almost surely with `0 < a`,
then `liminf R_n / sqrt(n / log log n) = a ^ (-1/2)` almost surely. -/
theorem liminf_rangeWalk_div_sqrt_div_of_limsup_invRange_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℤ} (hnn : ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω))
    {a : ℝ} (ha : 0 < a) (hsup : ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) atTop = a) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
      atTop = a ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [liminf_rangeWalk_of_limsup_invRange_of_ae hnn ha hsup] with ω hω
  rw [← hω]; refine Filter.liminf_congr ((eventually_ge_atTop 3).mono fun n _ ↦ ?_)
  change (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / ll (n : ℝ)) =
    Real.sqrt (ll (n : ℝ) / (n : ℝ)) * (rangeWalk X n ω : ℝ)
  rw [← inv_div (n : ℝ) (ll (n : ℝ)), Real.sqrt_inv, div_eq_mul_inv, mul_comm]

end AlmostSureInversion

/-! ### 5. `EReal` bridges and junk-free monotone inversion corollaries -/

section ERealBridges

private lemma ereal_le_coe_of_forall_pos {e : EReal} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → e ≤ ((L + ε : ℝ) : EReal)) : e ≤ (L : EReal) := by
  induction e using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.coe_lt_top _))

private lemma coe_le_ereal_of_forall_pos {e : EReal} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ((L - ε : ℝ) : EReal) ≤ e) : (L : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    linarith [EReal.coe_le_coe_iff.mp (h ε hε)]
  | top => exact le_top

/-- When a real sequence `u` is both bounded above and cobounded above along `atTop`, its `EReal`
upper limit equals the coercion of its real `limsup`. -/
theorem ereal_limsup_eq_coe_of_bounded {u : ℕ → ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) (hcob : IsCoboundedUnder (· ≤ ·) atTop u) :
    Filter.limsup (fun k ↦ (u k : EReal)) atTop = ((Filter.limsup u atTop : ℝ) : EReal) := by
  refine le_antisymm (ereal_le_coe_of_forall_pos fun ε hε ↦ ?_)
    (coe_le_ereal_of_forall_pos fun ε hε ↦ ?_)
  · exact limsup_le_of_le isCobounded_le_of_bot ((eventually_lt_of_limsup_lt
      (by linarith : Filter.limsup u atTop < Filter.limsup u atTop + ε) hbdd).mono
      fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le)
  · exact le_limsup_of_frequently_le ((frequently_lt_of_lt_limsup hcob
      (by linarith : Filter.limsup u atTop - ε < Filter.limsup u atTop)).mono
      fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le)

/-- When a real sequence `u` is both bounded below and cobounded below along `atTop`, its `EReal`
lower limit equals the coercion of its real `liminf`. -/
theorem ereal_liminf_eq_coe_of_bounded {u : ℕ → ℝ}
    (hbdd : IsBoundedUnder (· ≥ ·) atTop u) (hcob : IsCoboundedUnder (· ≥ ·) atTop u) :
    Filter.liminf (fun k ↦ (u k : EReal)) atTop = ((Filter.liminf u atTop : ℝ) : EReal) := by
  refine le_antisymm (ereal_le_coe_of_forall_pos fun ε hε ↦ ?_)
    (coe_le_ereal_of_forall_pos fun ε hε ↦ ?_)
  · exact liminf_le_of_frequently_le' ((frequently_lt_of_liminf_lt hcob
      (by linarith : Filter.liminf u atTop < Filter.liminf u atTop + ε)).mono
      fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le)
  · exact le_liminf_of_le isCobounded_ge_of_top ((eventually_lt_of_lt_liminf
      (by linarith : Filter.liminf u atTop - ε < Filter.liminf u atTop) hbdd).mono
      fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le)

/-- For an eventually nonnegative real sequence `u`, the `EReal` upper limit is at most
`(c : EReal)` if and only if `u` is eventually bounded above and its real `limsup` is at most
`c`. -/
theorem ereal_limsup_le_coe_iff {u : ℕ → ℝ} (hu : ∀ᶠ k in atTop, 0 ≤ u k) {c : ℝ} :
    Filter.limsup (fun k ↦ (u k : EReal)) atTop ≤ (c : EReal) ↔
      IsBoundedUnder (· ≤ ·) atTop u ∧ Filter.limsup u atTop ≤ c := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u := IsBoundedUnder.isCoboundedUnder_le ⟨0, hu⟩
  refine ⟨fun hE ↦ ?_, fun ⟨hbdd, hreal⟩ ↦ ?_⟩
  · have hlt := lt_of_le_of_lt hE (EReal.coe_lt_coe_iff.mpr (lt_add_one c))
    have hbdd : IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨c + 1, (eventually_lt_of_limsup_lt hlt).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le⟩
    rw [ereal_limsup_eq_coe_of_bounded hbdd hcob, EReal.coe_le_coe_iff] at hE
    exact ⟨hbdd, hE⟩
  · rw [ereal_limsup_eq_coe_of_bounded hbdd hcob, EReal.coe_le_coe_iff]; exact hreal

/-- For an eventually nonnegative real sequence `u`, the `EReal` upper limit equals `(c : EReal)`
if and only if `u` is eventually bounded above and its real `limsup` equals `c`. -/
theorem ereal_limsup_eq_coe_iff {u : ℕ → ℝ} (hu : ∀ᶠ k in atTop, 0 ≤ u k) {c : ℝ} :
    Filter.limsup (fun k ↦ (u k : EReal)) atTop = (c : EReal) ↔
      IsBoundedUnder (· ≤ ·) atTop u ∧ Filter.limsup u atTop = c := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u := IsBoundedUnder.isCoboundedUnder_le ⟨0, hu⟩
  refine ⟨fun hE ↦ ?_, fun ⟨hbdd, hreal⟩ ↦ ?_⟩
  · rcases (ereal_limsup_le_coe_iff hu).mp hE.le with ⟨hbdd, _⟩
    rw [ereal_limsup_eq_coe_of_bounded hbdd hcob, EReal.coe_eq_coe_iff] at hE
    exact ⟨hbdd, hE⟩
  · rw [ereal_limsup_eq_coe_of_bounded hbdd hcob, hreal]

/-- For an eventually nonnegative real sequence `u`, the `EReal` lower limit equals `(c : EReal)`
if and only if `u` is cobounded below (frequently bounded above) and its real `liminf` equals
`c`. -/
theorem ereal_liminf_eq_coe_iff {u : ℕ → ℝ} (hu : ∀ᶠ k in atTop, 0 ≤ u k) {c : ℝ} :
    Filter.liminf (fun k ↦ (u k : EReal)) atTop = (c : EReal) ↔
      IsCoboundedUnder (· ≥ ·) atTop u ∧ Filter.liminf u atTop = c := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, hu⟩
  refine ⟨fun hE ↦ ?_, fun ⟨hcob, hreal⟩ ↦ ?_⟩
  · have hlt : Filter.liminf (fun k ↦ (u k : EReal)) atTop < ((c + 1 : ℝ) : EReal) :=
      hE ▸ EReal.coe_lt_coe_iff.mpr (lt_add_one c)
    have hcob : IsCoboundedUnder (· ≥ ·) atTop u := isCoboundedUnder_ge_of_frequently_le
      ((frequently_lt_of_liminf_lt (hu := isCobounded_ge_of_top) hlt).mono
        fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le)
    rw [ereal_liminf_eq_coe_of_bounded hbdd hcob, EReal.coe_eq_coe_iff] at hE
    exact ⟨hcob, hE⟩
  · rw [ereal_liminf_eq_coe_of_bounded hbdd hcob, hreal]

/-- Almost-sure monotone inversion in `EReal` from an inverse-range upper limit to the normalized
range lower limit: if `limsup S_k / (k^2 log log k) = a` in `EReal` almost surely with `0 < a`,
then `liminf R_n / sqrt(n / log log n) = a ^ (-1/2)` in `EReal` almost surely. -/
theorem liminf_ereal_rangeWalk_div_sqrt_div_of_limsup_ereal_invRange_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hnn : ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω)) {a : ℝ} (ha : 0 < a)
    (hsup : ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop = (a : EReal)) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦ (((rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)) : ℝ) :
        EReal)) atTop = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) := by
  have hsup_real : ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) atTop = a := by
    filter_upwards [hsup] with ω hω
    refine ((ereal_limsup_eq_coe_iff ?_).mp hω).2
    exact (eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (sq_nonneg _) (ll_pos_of_ge_three (by exact_mod_cast hk3)).le)
  filter_upwards [liminf_rangeWalk_div_sqrt_div_of_limsup_invRange_of_ae hnn ha hsup_real]
    with ω hω
  exact (ereal_liminf_eq_coe_iff (Eventually.of_forall fun _ ↦
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).mpr
    ⟨isCoboundedUnder_ge_of_liminf_ne_zero (Real.rpow_pos_of_pos ha _).ne' hω, hω⟩

/-- Almost-sure monotone inversion from an `EReal` inverse-range upper limit to a bounded and
cobounded real `liminf` for `R_n / sqrt(n / log log n)`. -/
theorem liminf_rangeWalk_div_sqrt_div_bounded_of_limsup_ereal_invRange_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hnn : ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω)) {a : ℝ} (ha : 0 < a)
    (hsup : ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop = (a : EReal)) :
    ∀ᵐ ω ∂P,
      IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n))) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n))) ∧
      Filter.liminf
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
        atTop = a ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [liminf_ereal_rangeWalk_div_sqrt_div_of_limsup_ereal_invRange_of_ae hnn ha hsup]
    with ω hω
  have hf_nn : ∀ᶠ n : ℕ in atTop,
      0 ≤ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)) :=
    Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rcases (ereal_liminf_eq_coe_iff hf_nn).mp hω with ⟨hcob, hlim⟩
  exact ⟨⟨0, hf_nn⟩, hcob, hlim⟩

/-- Almost-sure monotone inversion in `EReal` from an inverse-range lower limit to a range upper
limit: if `liminf S_k * log log k / k^2 = b` in `EReal` almost surely with `0 < b`, then
`limsup R_n / sqrt(n * log log n) = b ^ (-1/2)` in `EReal` almost surely. -/
theorem limsup_ereal_rangeWalk_of_liminf_ereal_invRange_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hnn : ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω)) {b : ℝ} (hb : 0 < b)
    (hinf : ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦ (((invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop = (b : EReal)) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦ (((rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n)) : ℝ) :
        EReal)) atTop = ((b ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) := by
  have hinf_real : ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦ (invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2) atTop = b := by
    filter_upwards [hinf] with ω hω
    refine ((ereal_liminf_eq_coe_iff ?_).mp hω).2
    exact (eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (ll_pos_of_ge_three (by exact_mod_cast hk3)).le)
      (sq_nonneg _)
  filter_upwards [limsup_rangeWalk_of_liminf_invRange_of_ae hnn hb hinf_real] with ω hω
  exact (ereal_limsup_eq_coe_iff (Eventually.of_forall fun _ ↦
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).mpr
    ⟨isBoundedUnder_le_of_limsup_ne_zero (Real.rpow_pos_of_pos hb _).ne' hω, hω⟩

/-- Almost-sure monotone inversion from an `EReal` inverse-range lower limit to a bounded and
cobounded real `limsup` for `R_n / sqrt(n * log log n)`. -/
theorem limsup_rangeWalk_bounded_of_liminf_ereal_invRange_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hnn : ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω)) {b : ℝ} (hb : 0 < b)
    (hinf : ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦ (((invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop = (b : EReal)) :
    ∀ᵐ ω ∂P,
      IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n))) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n))) ∧
      Filter.limsup
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n)))
        atTop = b ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [limsup_ereal_rangeWalk_of_liminf_ereal_invRange_of_ae hnn hb hinf] with ω hω
  have hf_nn : ∀ᶠ n : ℕ in atTop,
      0 ≤ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n)) :=
    Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rcases (ereal_limsup_eq_coe_iff hf_nn).mp hω with ⟨hbdd, hlim⟩
  exact ⟨hbdd, IsBoundedUnder.isCoboundedUnder_le ⟨0, hf_nn⟩, hlim⟩

end ERealBridges

end Papers.arxiv_2610_36790
