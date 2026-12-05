module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinyang He, Yonatan Mintz, "Prescriptive
   Optimization for Adaptive Auto-insurance Pricing with Telematics Data", arXiv:2605.06954,
   https://arxiv.org/abs/2605.06954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06954.DualityGap

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Counterexample to Printed Corollary 1, Table I Metrics, and Portfolio Witness

This module completes the formalization of Qinyang He and Yonatan Mintz, *"Prescriptive
Optimization for Adaptive Auto-insurance Pricing with Telematics Data"* (`arXiv:2605.06954`),
proved under standard Lean axioms.

## Main declarations

- **Counterexample to printed Corollary 1**: `not_literal_corollary1_bound` exhibits an explicit
  portfolio (`N = 20`, `M = 180`, `B = 80`, `η = 9/10 < 1`, `Y_max = 1000`, `B_i = 800`,
  `β_i^p = 0`, `β_i^y = 1`, `θ_i^p = θ_i^y = 1`) satisfying `IsAdmissible η Y_max`, `c ∈ [0, 1)`,
  and `s₀ i ∈ stateDomain Y_max` whose per-driver duality gap `(J*_20 - J^D_20) / 20` strictly
  exceeds the printed Corollary 1 numerator `((M + 1) * Y_max + max_i B_i) / N = 9090`.
- **Section IV-B Table I verification**: `ConfusionMatrix`, `ConfusionMatrix.total`,
  `ConfusionMatrix.accuracy`, `ConfusionMatrix.precision`, `ConfusionMatrix.recall`,
  `ConfusionMatrix.f1`, `ConfusionMatrix.mcc`, `paperTable1CM`, and `paperTable1_metrics_verified`.
- **Non-vacuity portfolio witness**: `benchmarkDriverPortfolio` and
  `benchmarkPortfolio_gap_bound`.

## Source correspondence

- `main.tex`:
  - Section III-B (Corollary 1): `not_literal_corollary1_bound`.
  - Section IV-B (Table I): `ConfusionMatrix`, `paperTable1CM`, `paperTable1_metrics_verified`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06954

/-! ### Sub-Unit Counterexample to the Literal Printed Corollary 1 Numerator -/

/-- Helper linear minorant `L_m(S) = (1 - r)^m * (1 + m * r - S)` for `∏_{s < t} (1 - c_s)`
when `0 ≤ c_s ≤ r ≤ 1` and `S = ∑_{s < t} c_s`. -/
private def prodLinearMinorant (r : ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  (1 - r) ^ m * (1 + (m : ℝ) * r - S)

private lemma prodLinearMinorant_base {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    prodLinearMinorant r m 0 ≤ 1 := by
  induction m with
  | zero => simp [prodLinearMinorant]
  | succ k ih =>
    refine le_trans ?_ ih
    dsimp [prodLinearMinorant]
    rw [pow_succ']
    have hpow_nn : 0 ≤ (1 - r) ^ k := pow_nonneg (sub_nonneg.mpr hr1) k
    have hstep : (1 - r) * (1 + ((k + 1 : ℕ) : ℝ) * r - 0) ≤
        1 + (k : ℝ) * r - 0 := by
      push_cast; nlinarith [mul_nonneg hr0 (Nat.cast_nonneg (α := ℝ) k)]
    nlinarith

private lemma prodLinearMinorant_mul_le {r : ℝ} (hr1 : r ≤ 1) {P S c : ℝ}
    (hP : ∀ m : ℕ, prodLinearMinorant r m S ≤ P) (hS : 0 ≤ S) (hc0 : 0 ≤ c) (hcr : c ≤ r)
    (m : ℕ) :
    prodLinearMinorant r m (S + c) ≤ P * (1 - c) := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr (hcr.trans hr1)
  by_cases hm : (m : ℝ) * r ≤ S
  · have hstep : prodLinearMinorant r m (S + c) ≤ prodLinearMinorant r m S * (1 - c) := by
      dsimp [prodLinearMinorant]
      have hpow_nn : 0 ≤ (1 - r) ^ m := pow_nonneg (sub_nonneg.mpr hr1) m
      have hdiff : (1 + (m : ℝ) * r - S) * (1 - c) - (1 + (m : ℝ) * r - (S + c)) =
          c * (S - (m : ℝ) * r) := by ring
      have hnn : 0 ≤ c * (S - (m : ℝ) * r) := mul_nonneg hc0 (sub_nonneg.mpr hm)
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_right (hP m) h1c)
  · push Not at hm
    rcases m with _ | k
    · exfalso; simp at hm; linarith [hS]
    · have hstep : prodLinearMinorant r (k + 1) (S + c) ≤
          prodLinearMinorant r k S * (1 - c) := by
        dsimp [prodLinearMinorant]
        rw [pow_succ']
        have hpow_nn : 0 ≤ (1 - r) ^ k := pow_nonneg (sub_nonneg.mpr hr1) k
        have hdiff : (1 + (k : ℝ) * r - S) * (1 - c) -
            (1 - r) * (1 + ((k + 1 : ℕ) : ℝ) * r - (S + c)) =
            (((k + 1 : ℕ) : ℝ) * r - S) * (r - c) := by push_cast; ring
        have hnn : 0 ≤ (((k + 1 : ℕ) : ℝ) * r - S) * (r - c) :=
          mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hcr)
        nlinarith
      exact hstep.trans (mul_le_mul_of_nonneg_right (hP k) h1c)

private lemma prodLinearMinorant_le_prod_fin {M : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {c : Fin M → ℝ} (hc0 : ∀ t : Fin M, 0 ≤ c t) (hcr : ∀ t : Fin M, c t ≤ r)
    (k : ℕ) (hk : k ≤ M) (m : ℕ) :
    prodLinearMinorant r m (∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ t.1 < k), c t) ≤
      ∏ t ∈ Finset.univ.filter (fun t : Fin M ↦ t.1 < k), (1 - c t) := by
  induction k generalizing m with
  | zero =>
    have hempty : Finset.univ.filter (fun t : Fin M ↦ t.1 < 0) = ∅ := by ext t; simp
    rw [hempty, Finset.sum_empty, Finset.prod_empty]
    exact prodLinearMinorant_base hr0 hr1 m
  | succ k ih =>
    have hklt : k < M := hk
    let tk : Fin M := ⟨k, hklt⟩
    have hfilt : Finset.univ.filter (fun t : Fin M ↦ t.1 < k + 1) =
        insert tk (Finset.univ.filter (fun t : Fin M ↦ t.1 < k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, tk]
      omega
    have hnot : tk ∉ Finset.univ.filter (fun t : Fin M ↦ t.1 < k) := by simp [tk]
    rw [hfilt, Finset.sum_insert hnot, Finset.prod_insert hnot, add_comm, mul_comm]
    exact prodLinearMinorant_mul_le hr1 (fun m' ↦ ih (Nat.le_of_lt hklt) m')
      (Finset.sum_nonneg fun t _ ↦ hc0 t) (hc0 tk) (hcr tk) m

private def cexDriverParams : DriverParams where
  basePremium := 800; baselineProb := 1; baselineAmount := 1000
  betaProb := 0; betaAmount := 1; thetaProb := 1; thetaAmount := 1

private lemma cexDriverParams_isAdmissible : cexDriverParams.IsAdmissible (9 / 10) 1000 := by
  rw [DriverParams.isAdmissible_iff]; norm_num [cexDriverParams]

private lemma cex_stateTraj_eq {M : ℕ} (c : Fin M → ℝ) (k : ℕ) (hk : k ≤ M) :
    stateTraj cexDriverParams (1, 1000) c ⟨k, Nat.lt_succ_of_le hk⟩ =
      (1, 1000 * ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < k), (1 - c s)) := by
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun s : Fin M ↦ s.1 < 0) = ∅ := by ext s; simp
    rw [hempty, Finset.prod_empty, mul_one]
    change stateTraj cexDriverParams (1, 1000) c 0 = (1, 1000)
    rw [stateTraj_zero]
  | succ k ih =>
    have hklt : k < M := hk
    let tk : Fin M := ⟨k, hklt⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)) = tk.succ := by ext; rfl
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hklt)⟩ : Fin (M + 1)) = tk.castSucc := by
      ext; rfl
    rw [hsucc, stateTraj_succ, ← hcast, ih (Nat.le_of_lt hklt)]
    have hfilt : Finset.univ.filter (fun s : Fin M ↦ s.1 < k + 1) =
        insert tk (Finset.univ.filter (fun s : Fin M ↦ s.1 < k)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, tk]; omega
    have hnot : tk ∉ Finset.univ.filter (fun s : Fin M ↦ s.1 < k) := by simp [tk]
    rw [hfilt, Finset.prod_insert hnot]
    simp only [stateStep_apply, probStep_apply, amountStep_apply, cexDriverParams]
    ext <;> dsimp <;> ring

private lemma cex_driverCost_eq {M : ℕ} (c : Fin M → ℝ) :
    driverCost cexDriverParams (1, 1000) c =
      ∑ t : Fin M, (c t * 800 +
        1000 * ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - c s)) := by
  rw [driverCost_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hst := cex_stateTraj_eq c (t.1 + 1) t.isLt
  have hidx : (⟨t.1 + 1, Nat.lt_succ_of_le t.isLt⟩ : Fin (M + 1)) = t.succ := by ext; simp
  rw [hidx] at hst; rw [hst]; simp [cexDriverParams]; ring

private lemma cex_driverCost_impulse {M : ℕ} (k : Fin M) :
    driverCost cexDriverParams (1, 1000) (fun t : Fin M ↦ if t = k then (9 / 10 : ℝ) else 0) =
      100 * (M : ℝ) + 720 + 900 * (k.1 : ℝ) := by
  rw [cex_driverCost_eq]
  let e : Fin M → ℝ := fun t ↦ if t = k then 9 / 10 else 0
  have hdisc : ∑ t : Fin M, e t * 800 = 720 := by
    rw [Finset.sum_eq_single k]
    · simp [e]; norm_num
    · intro t _ ht; simp [e, ht]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hprod : ∀ t : Fin M,
      ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - e s) =
        if t.1 < k.1 then (1 : ℝ) else 1 / 10 := by
    intro t; split_ifs with htk
    · refine Finset.prod_eq_one fun s hs ↦ ?_
      have hs_lt : s.1 < t.1 + 1 := (Finset.mem_filter.mp hs).2
      have hne : s ≠ k := fun h ↦ by subst h; omega
      simp [e, hne]
    · have hkmem : k ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
      rw [← Finset.mul_prod_erase _ _ hkmem]
      have hother :
          ∏ s ∈ (Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1)).erase k, (1 - e s) = 1 := by
        refine Finset.prod_eq_one fun s hs ↦ ?_
        have hne : s ≠ k := (Finset.mem_erase.mp hs).1
        simp [e, hne]
      rw [hother, mul_one]; simp [e]; norm_num
  have hCard : (Finset.univ.filter (fun t : Fin M ↦ t.1 < k.1)).card = k.1 := by
    have hinj : Finset.univ.filter (fun t : Fin M ↦ t.1 < k.1) =
        (Finset.range k.1).attach.map
          ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans k.isLt⟩,
            fun x y h ↦ Subtype.ext (congr_arg Fin.val h)⟩ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_range]
      exact ⟨fun ht ↦ ⟨t.1, ht, rfl⟩, fun ⟨a, ha, haeq⟩ ↦ haeq ▸ ha⟩
    rw [hinj, Finset.card_map, Finset.card_attach, Finset.card_range]
  calc ∑ t : Fin M, (e t * 800 +
        1000 * ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - e s))
    _ = ∑ t : Fin M, e t * 800 +
          ∑ t : Fin M, 1000 * ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1),
            (1 - e s) := Finset.sum_add_distrib
    _ = 720 + ∑ t : Fin M, (100 + if t.1 < k.1 then (900 : ℝ) else 0) := by
        rw [hdisc]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hprod t]; split_ifs <;> ring
    _ = 720 + (∑ _ ∈ (Finset.univ : Finset (Fin M)), (100 : ℝ) +
          ∑ t : Fin M, if t.1 < k.1 then (900 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib]
    _ = 100 * (M : ℝ) + 720 + 900 * (k.1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.sum_filter (p := fun t : Fin M ↦ t.1 < k.1), Finset.sum_const, hCard,
          nsmul_eq_mul]
        ring

/-- Counterexample with strict sub-unit control cap `η = 9/10 < 1` showing that the printed
bound `((M + 1) * Y_max + max_i B_i) / N` fails at `N = 20`, `M = 180`, `Y_max = 1000`,
`B_i = 800`, and `B = 80`: every driver satisfies `IsAdmissible η Y_max`, `η < 1`, and
`s₀ i ∈ stateDomain Y_max`, yet `(J*_20 - J^D_20) / 20` strictly exceeds `9090`. -/
theorem not_literal_corollary1_bound :
    ∃ (N M : ℕ), 0 < N ∧ ∃ (d : Fin N → DriverParams) (s₀ : Fin N → ℝ × ℝ) (η Y_max B : ℝ),
      (∀ i : Fin N, (d i).IsAdmissible η Y_max) ∧
      (∀ i : Fin N, s₀ i ∈ stateDomain Y_max) ∧
      0 ≤ Y_max ∧ 0 ≤ η ∧ η < 1 ∧ 0 < B ∧
      (((M + 1 : ℕ) : ℝ) * Y_max +
        sSup (Set.range (fun i : Fin N ↦ (d i).basePremium))) / (N : ℝ) <
      (optimalPrimalCost (M := M) d s₀ η B - optimalDualCost (M := M) d s₀ η B) / (N : ℝ) := by
  let N : ℕ := 20; let M : ℕ := 180
  let d : Fin N → DriverParams := fun _ ↦ cexDriverParams
  let s₀ : Fin N → ℝ × ℝ := fun _ ↦ (1, 1000)
  let η : ℝ := 9 / 10; let Y_max : ℝ := 1000; let B : ℝ := 80
  refine ⟨N, M, by decide, d, s₀, η, Y_max, B, fun _ ↦ cexDriverParams_isAdmissible,
    fun _ ↦ by rw [mem_stateDomain]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_⟩
  have hSupB : sSup (Set.range (fun i : Fin N ↦ (d i).basePremium)) = 800 := by
    have hr : Set.range (fun i : Fin N ↦ (d i).basePremium) = {800} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff, d, cexDriverParams]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [hr, csSup_singleton]
  let cConv : Fin N → Fin M → ℝ := fun _ _ ↦ (1 / 200 : ℝ)
  have hcConv_feas : cConv ∈ primalFeasibleSet (M := M) d η B := by
    refine ⟨fun _ _ ↦ by dsimp [cConv, η]; constructor <;> norm_num, fun _ ↦ ?_⟩
    simp only [budgetUsage_apply, d, cexDriverParams, cConv]; norm_num [N, B]
  have hcConv_cost : convexifiedPrimalObj (M := M) d s₀ η cConv ≤ 1985400 := by
    rw [convexifiedPrimalObj_apply]
    have hEach : ∀ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (cConv i) ≤ 99270 := by
      intro i
      let w : Fin M → ℝ := fun _ ↦ 1 / 180
      let p : Fin M → Fin M → ℝ := fun k t ↦ if t = k then (9 / 10 : ℝ) else 0
      have hw0 : ∀ k : Fin M, 0 ≤ w k := fun _ ↦ by norm_num
      have hw1 : ∑ k : Fin M, w k = 1 := by simp [w, M]
      have hp : ∀ k : Fin M, p k ∈ controlBox M η := fun k t ↦ by
        dsimp [p, η]; split_ifs <;> constructor <;> norm_num
      have hsum : ∑ k : Fin M, w k • p k = cConv i := by
        ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, p, cConv]
        rw [Finset.sum_eq_single t]
        · simp; norm_num
        · intro k _ hkt; have htk : t ≠ k := hkt.symm; simp [htk]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      have hconv := (convexOn_convexifiedDriverCost (d i) (s₀ i) η).map_sum_le
        (fun k _ ↦ hw0 k) hw1 (fun k _ ↦ hp k)
      rw [hsum] at hconv
      have hSumNat : (∑ k ∈ Finset.range 180, k) = 16110 := by
        have h := Finset.sum_range_id_mul_two 180
        omega
      have hSumReal : (∑ k ∈ Finset.range 180, (k : ℝ)) = 16110 := by
        rw [← Nat.cast_sum, hSumNat]
        norm_num
      calc convexifiedDriverCost (d i) (s₀ i) η (cConv i)
        _ ≤ ∑ k : Fin M, w k * convexifiedDriverCost (d i) (s₀ i) η (p k) := by
            simpa [smul_eq_mul] using hconv
        _ ≤ ∑ k : Fin M, w k * driverCost (d i) (s₀ i) (p k) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (convexifiedDriverCost_le (d i) (s₀ i) (hp k)) (hw0 k)
        _ = ∑ k : Fin M, (1 / 180 : ℝ) * (100 * (M : ℝ) + 720 + 900 * (k.1 : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change w k * driverCost cexDriverParams (1, 1000) (p k) =
              (1 / 180 : ℝ) * (100 * (M : ℝ) + 720 + 900 * (k.1 : ℝ))
            rw [show p k = fun t : Fin M ↦ if t = k then (9 / 10 : ℝ) else 0 from rfl,
              cex_driverCost_impulse k]
        _ = 99270 := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
            dsimp [M]; rw [hSumReal]; norm_num
    calc ∑ i : Fin N, convexifiedDriverCost (d i) (s₀ i) η (cConv i)
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin N)), (99270 : ℝ) := Finset.sum_le_sum fun i _ ↦ hEach i
      _ = 1985400 := by norm_num [N]
  have hη0 : 0 ≤ η := by norm_num [η]
  have hB0 : 0 ≤ B := by norm_num [B]
  have hDual_ub : optimalDualCost (M := M) d s₀ η B ≤ 1985400 := by
    refine (optimalDualCost_le_optimalConvexifiedPrimalCost (M := M) d s₀ hη0 hB0).trans ?_
    obtain ⟨cOpt, _, hMinOpt, hEqOpt⟩ :=
      exists_isMinOn_convexifiedPrimalObj (M := M) d s₀ hη0 hB0
    rw [← hEqOpt]; exact (hMinOpt hcConv_feas).trans hcConv_cost
  have hPrimal_lb : (232167634669 : ℝ) / 100000 ≤ optimalPrimalCost (M := M) d s₀ η B := by
    obtain ⟨cStar, hcStar, _, hEqStar⟩ := exists_isMinOn_primalObj (M := M) d s₀ hη0 hB0
    rw [← hEqStar, primalObj_apply]
    have hc_le_tenth : ∀ i : Fin N, ∀ t : Fin M, cStar i t ≤ 1 / 10 := fun i t ↦ by
      have hsingle : budgetUsage (d i) (cStar i) t ≤ ∑ j : Fin N, budgetUsage (d j) (cStar j) t :=
        Finset.single_le_sum (fun j _ ↦
          mul_nonneg (hcStar.1 j t).1 (by norm_num [d, cexDriverParams])) (Finset.mem_univ i)
      have hbud := hsingle.trans (hcStar.2 t)
      simp only [budgetUsage_apply, d, cexDriverParams] at hbud; linarith
    have hsum_c_le : ∀ t : Fin M, ∑ i : Fin N, cStar i t ≤ 1 / 10 := fun t ↦ by
      have hbud := hcStar.2 t
      simp only [budgetUsage_apply, d, cexDriverParams, ← Finset.sum_mul] at hbud; linarith
    have hStepLB : ∀ t : Fin M,
        (20 : ℝ) * prodLinearMinorant (1 / 10) (t.1 / 20) (((t.1 + 1 : ℕ) : ℝ) / 200) ≤
          ∑ i : Fin N,
            ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - cStar i s) := by
      intro t; let m : ℕ := t.1 / 20
      have hEach : ∀ i : Fin N,
          prodLinearMinorant (1 / 10) m
              (∑ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), cStar i s) ≤
            ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - cStar i s) := fun i ↦
        prodLinearMinorant_le_prod_fin (by norm_num) (by norm_num)
          (fun s ↦ (hcStar.1 i s).1) (fun s ↦ hc_le_tenth i s) (t.1 + 1) t.isLt m
      have hSumS :
          ∑ i : Fin N, ∑ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), cStar i s ≤
            ((t.1 + 1 : ℕ) : ℝ) / 10 := by
        rw [Finset.sum_comm]
        have hcard : (Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1)).card = t.1 + 1 := by
          have hinj : Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1) =
              (Finset.range (t.1 + 1)).attach.map
                ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le t.isLt⟩,
                  fun x y h ↦ Subtype.ext (congr_arg Fin.val h)⟩ := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_range]
            exact ⟨fun hs ↦ ⟨s.1, hs, rfl⟩, fun ⟨a, ha, haeq⟩ ↦ haeq ▸ ha⟩
          rw [hinj, Finset.card_map, Finset.card_attach, Finset.card_range]
        calc ∑ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), ∑ i : Fin N, cStar i s
          _ ≤ ∑ _ ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 / 10 : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ hsum_c_le s
          _ = ((t.1 + 1 : ℕ) : ℝ) / 10 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      calc (20 : ℝ) * prodLinearMinorant (1 / 10) m (((t.1 + 1 : ℕ) : ℝ) / 200)
        _ = ((9 / 10 : ℝ) ^ m) * (20 * (1 + (m : ℝ) * (1 / 10)) - ((t.1 + 1 : ℕ) : ℝ) / 10) := by
            dsimp [prodLinearMinorant]; norm_num; ring
        _ ≤ ((9 / 10 : ℝ) ^ m) * (20 * (1 + (m : ℝ) * (1 / 10)) -
              ∑ i : Fin N,
                ∑ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), cStar i s) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left hSumS _) (by positivity)
        _ = ∑ i : Fin N, prodLinearMinorant (1 / 10) m
              (∑ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), cStar i s) := by
            simp only [prodLinearMinorant, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num [N]
        _ ≤ ∑ i : Fin N,
              ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - cStar i s) :=
            Finset.sum_le_sum fun i _ ↦ hEach i
    have hCostLB :
        (1000 : ℝ) * ∑ t : Fin M,
          (20 : ℝ) * prodLinearMinorant (1 / 10) (t.1 / 20) (((t.1 + 1 : ℕ) : ℝ) / 200) ≤
        ∑ i : Fin N, driverCost (d i) (s₀ i) (cStar i) := by
      calc (1000 : ℝ) * ∑ t : Fin M,
            (20 : ℝ) * prodLinearMinorant (1 / 10) (t.1 / 20) (((t.1 + 1 : ℕ) : ℝ) / 200)
        _ ≤ (1000 : ℝ) * ∑ t : Fin M, ∑ i : Fin N,
              ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - cStar i s) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hStepLB t) (by norm_num)
        _ = ∑ i : Fin N, ∑ t : Fin M,
              (1000 : ℝ) * ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1),
                (1 - cStar i s) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin N, driverCost (d i) (s₀ i) (cStar i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            change ∑ t : Fin M, (1000 : ℝ) *
                ∏ s ∈ Finset.univ.filter (fun s : Fin M ↦ s.1 < t.1 + 1), (1 - cStar i s) ≤
              driverCost cexDriverParams (1, 1000) (cStar i)
            rw [cex_driverCost_eq]
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hc800 : 0 ≤ cStar i t * 800 := mul_nonneg (hcStar.1 i t).1 (by norm_num)
            linarith
    have hBlockSum :
        (1000 : ℝ) * ∑ t : Fin M,
          (20 : ℝ) * prodLinearMinorant (1 / 10) (t.1 / 20) (((t.1 + 1 : ℕ) : ℝ) / 200) =
        232167634669 / 100000 := by
      have hsplit : ∑ t : Fin M,
            (20 : ℝ) * prodLinearMinorant (1 / 10) (t.1 / 20) (((t.1 + 1 : ℕ) : ℝ) / 200) =
          ∑ m ∈ Finset.range 9, ∑ k ∈ Finset.range 20,
            (20 : ℝ) * prodLinearMinorant (1 / 10) ((20 * m + k) / 20)
              (((20 * m + k + 1 : ℕ) : ℝ) / 200) := by
        let f : ℕ → ℝ := fun t ↦
          (20 : ℝ) * prodLinearMinorant (1 / 10) (t / 20) (((t + 1 : ℕ) : ℝ) / 200)
        let e : Fin 9 × Fin 20 ≃ Fin M :=
          { toFun := fun p ↦ ⟨20 * p.1.1 + p.2.1, by omega⟩
            invFun := fun t ↦ (⟨t.1 / 20, by omega⟩, ⟨t.1 % 20, by omega⟩)
            left_inv := fun ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ ↦ by ext <;> simp <;> omega
            right_inv := fun ⟨t, ht⟩ ↦ by ext; simp; omega }
        calc ∑ t : Fin M, f t.1
          _ = ∑ p : Fin 9 × Fin 20, f (e p).1 := (Equiv.sum_comp e (fun t : Fin M ↦ f t.1)).symm
          _ = ∑ m : Fin 9, ∑ k : Fin 20, f (20 * m.1 + k.1) := by
              rw [Fintype.sum_prod_type]; rfl
          _ = ∑ m ∈ Finset.range 9, ∑ k : Fin 20, f (20 * m + k.1) :=
              Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ∑ k : Fin 20, f (20 * m + k.1)) 9
          _ = ∑ m ∈ Finset.range 9, ∑ k ∈ Finset.range 20, f (20 * m + k) :=
              Finset.sum_congr rfl fun m _ ↦
                Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (20 * m + k)) 20
      rw [hsplit]
      have hInner : ∀ m ∈ Finset.range 9,
          ∑ k ∈ Finset.range 20,
            (20 : ℝ) * prodLinearMinorant (1 / 10) ((20 * m + k) / 20)
              (((20 * m + k + 1 : ℕ) : ℝ) / 200) =
          (9 / 10 : ℝ) ^ m * 379 := by
        intro m _
        have hdiv : ∀ k ∈ Finset.range 20, (20 * m + k) / 20 = m := fun k hk ↦ by
          have hk20 : k < 20 := Finset.mem_range.mp hk
          omega
        calc ∑ k ∈ Finset.range 20,
              (20 : ℝ) * prodLinearMinorant (1 / 10) ((20 * m + k) / 20)
                (((20 * m + k + 1 : ℕ) : ℝ) / 200)
          _ = ∑ k ∈ Finset.range 20, (9 / 10 : ℝ) ^ m * (20 - ((k + 1 : ℕ) : ℝ) / 10) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [hdiv k hk]; dsimp [prodLinearMinorant]; push_cast; norm_num; ring
          _ = (9 / 10 : ℝ) ^ m * ∑ k ∈ Finset.range 20, (20 - ((k + 1 : ℕ) : ℝ) / 10) := by
              rw [← Finset.mul_sum]
          _ = (9 / 10 : ℝ) ^ m * 379 := by
              have h20 : ∑ k ∈ Finset.range 20, (20 - ((k + 1 : ℕ) : ℝ) / 10) = 379 := by
                norm_num [Finset.sum_range_succ]
              rw [h20]
      rw [Finset.sum_congr rfl hInner, ← Finset.sum_mul]
      have hgeom : ∑ m ∈ Finset.range 9, (9 / 10 : ℝ) ^ m = (612579511 : ℝ) / 100000000 := by
        norm_num [Finset.sum_range_succ]
      rw [hgeom]; norm_num
    linarith [hCostLB, hBlockSum]
  rw [hSupB]; norm_num [N, M, Y_max] at hDual_ub hPrimal_lb ⊢; linarith

/-! ### Section IV-B: Confusion Matrix and Classification Metrics (Table I) -/

/-- Binary confusion matrix counts (`tp`, `tn`, `fp`, `fn`). -/
@[ext]
structure ConfusionMatrix where
  /-- True positives (`TP`). -/
  tp : ℕ
  /-- True negatives (`TN`). -/
  tn : ℕ
  /-- False positives (`FP`). -/
  fp : ℕ
  /-- False negatives (`FN`). -/
  fn : ℕ

/-- Total sample size `TP + TN + FP + FN`. -/
def ConfusionMatrix.total (cm : ConfusionMatrix) : ℕ := cm.tp + cm.tn + cm.fp + cm.fn

/-- Classification accuracy `(TP + TN) / N`. -/
def ConfusionMatrix.accuracy (cm : ConfusionMatrix) : ℝ :=
  ((cm.tp + cm.tn : ℕ) : ℝ) / (cm.total : ℝ)

/-- Positive predictive value (precision) `TP / (TP + FP)`. -/
def ConfusionMatrix.precision (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fp : ℕ) : ℝ)

/-- True positive rate (recall) `TP / (TP + FN)`. -/
def ConfusionMatrix.recall (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fn : ℕ) : ℝ)

/-- F1 harmonic mean `2 * TP / (2 * TP + FP + FN)`. -/
def ConfusionMatrix.f1 (cm : ConfusionMatrix) : ℝ :=
  2 * (cm.tp : ℝ) / ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ)

/-- Matthews correlation coefficient (`MCC`). -/
def ConfusionMatrix.mcc (cm : ConfusionMatrix) : ℝ :=
  ((cm.tp : ℝ) * (cm.tn : ℝ) - (cm.fp : ℝ) * (cm.fn : ℝ)) /
    Real.sqrt (((cm.tp + cm.fp : ℕ) : ℝ) * ((cm.tp + cm.fn : ℕ) : ℝ) *
      ((cm.tn + cm.fp : ℕ) : ℝ) * ((cm.tn + cm.fn : ℕ) : ℝ))

/-- Claim-classification confusion matrix (`TP = 430`, `TN = 14290`, `FP = 69`, `FN = 211`,
`N = 15000`). -/
def paperTable1CM : ConfusionMatrix where
  tp := 430; tn := 14290; fp := 69; fn := 211

/-- Exact rational and square-root verification of the `N = 15000` confusion-matrix metrics. -/
theorem paperTable1_metrics_verified :
    paperTable1CM.total = 15000 ∧
      |paperTable1CM.accuracy - 0.9813| < 0.0001 ∧
      |paperTable1CM.precision - 0.8617| < 0.0001 ∧
      |paperTable1CM.recall - 0.6708| < 0.0001 ∧
      |paperTable1CM.f1 - 0.7544| < 0.0001 ∧
      |paperTable1CM.mcc - 0.75| < 0.002 := by
  have htot : paperTable1CM.total = 15000 := by decide
  have hacc : |paperTable1CM.accuracy - 0.9813| < 0.0001 := by
    rw [ConfusionMatrix.accuracy, htot]; simp [paperTable1CM]; norm_num
  have hppv : |paperTable1CM.precision - 0.8617| < 0.0001 := by
    rw [ConfusionMatrix.precision]; simp [paperTable1CM]; norm_num
  have hrec : |paperTable1CM.recall - 0.6708| < 0.0001 := by
    rw [ConfusionMatrix.recall]; simp [paperTable1CM]; norm_num
  have hf1 : |paperTable1CM.f1 - 0.7544| < 0.0001 := by
    rw [ConfusionMatrix.f1]; simp [paperTable1CM]; norm_num
  have hmcc : |paperTable1CM.mcc - 0.75| < 0.002 := by
    rw [ConfusionMatrix.mcc]; simp only [paperTable1CM]
    have hdenSq : (((430 + 69 : ℕ) : ℝ) * ((430 + 211 : ℕ) : ℝ) *
        ((14290 + 69 : ℕ) : ℝ) * ((14290 + 211 : ℕ) : ℝ)) = 66600995879881 := by norm_num
    have hnum : ((430 : ℕ) : ℝ) * ((14290 : ℕ) : ℝ) - ((69 : ℕ) : ℝ) * ((211 : ℕ) : ℝ) =
        6130141 := by norm_num
    rw [hdenSq, show ((430 : ℕ) : ℝ) * ((14290 : ℕ) : ℝ) - ((69 : ℕ) : ℝ) * ((211 : ℕ) : ℝ) =
        6130141 from hnum, abs_lt]
    have hsq : Real.sqrt 66600995879881 ^ 2 = 66600995879881 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 66600995879881 := Real.sqrt_nonneg _
    have hlo : (8160943 : ℝ) < Real.sqrt 66600995879881 := by nlinarith
    have hhi : Real.sqrt 66600995879881 < (8160944 : ℝ) := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt 66600995879881 := by linarith
    refine ⟨?_, ?_⟩
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hsqrt_pos]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hsqrt_pos]; nlinarith
  exact ⟨htot, hacc, hppv, hrec, hf1, hmcc⟩

/-! ### Non-Vacuity Portfolio Benchmark Witness -/

/-- Explicit `N = 3`-driver admissible portfolio witness for the sharp duality gap bound
(`M = 2`). -/
def benchmarkDriverPortfolio : Fin 3 → DriverParams := fun i ↦
  { basePremium := 700 + (i.1 : ℝ) * 100, baselineProb := 1 / 20, baselineAmount := 500
    betaProb := 1 / 5, betaAmount := 1 / 5, thetaProb := 1 / 2, thetaAmount := 1 / 2 }

/-- Non-vacuity check instantiating `relativeDualityGap_le_sharp` on a concrete `3`-driver,
`2`-period admissible portfolio with positive budget `B = 200`. -/
theorem benchmarkPortfolio_gap_bound :
    (∀ i : Fin 3, (benchmarkDriverPortfolio i).IsAdmissible (1 / 5) 1000) ∧
      ((1 / 10, (400 : ℝ)) ∈ stateDomain 1000) ∧
      optimalDualCost (M := 2) benchmarkDriverPortfolio (fun _ ↦ (1 / 10, 400)) (1 / 5) 200 ≤
        optimalPrimalCost (M := 2) benchmarkDriverPortfolio (fun _ ↦ (1 / 10, 400)) (1 / 5) 200 ∧
      (optimalPrimalCost (M := 2) benchmarkDriverPortfolio (fun _ ↦ (1 / 10, 400)) (1 / 5) 200 -
        optimalDualCost (M := 2) benchmarkDriverPortfolio (fun _ ↦ (1 / 10, 400)) (1 / 5) 200) /
          3 ≤ ((3 : ℝ) * (2 * 1000)) / 3 := by
  have hd : ∀ i : Fin 3, (benchmarkDriverPortfolio i).IsAdmissible (1 / 5) 1000 := fun i ↦ by
    rw [DriverParams.isAdmissible_iff]; fin_cases i <;> norm_num [benchmarkDriverPortfolio]
  have hs : ((1 / 10 : ℝ), (400 : ℝ)) ∈ stateDomain 1000 := by
    rw [mem_stateDomain]; norm_num
  refine ⟨hd, hs, optimalDualCost_le_optimalPrimalCost _ _ (by norm_num) (by norm_num), ?_⟩
  exact relativeDualityGap_le_sharp (N := 3) (M := 2) (by decide) hd (fun _ ↦ hs)
    (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2605_06954

end
