module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   a new modular equation of degree five and Eisenstein series identities of associated levels",
   arXiv:2604.22267, https://arxiv.org/abs/2604.22267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22267.ThetaDefs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Ramanujan Theta Addition Formulas and Level-10 Theta Relations

This module proves Lemma 2.1 (i)–(iii), the repaired identities of Lemma 2.2
(`\eqref{2.1}`–`\eqref{2.4}`), quadratic/quartic theta identities for `phi` and `psi`, and
equation `\eqref{T3.4.1}` of `arXiv:2604.22267`.

## Main declarations

* `const_of_differentiableOn_mul_eq`: annulus Liouville lemma for `q`-periodic holomorphic
  functions on `ℂ \ {0}`.
* `lemmaA_i`, `lemmaA_ii`, `lemmaA_iii`: Lemma 2.1, parts (i)–(iii).
* `lemma22_i`, `lemma22_ii`, `lemma22_iii`, `lemma22_iv`: repaired Lemma 2.2
  (`\eqref{2.1}`–`\eqref{2.4}`).
* `phi_add_phi_neg`, `phi_sq_add_phi_neg_sq`, `phi_mul_phi_neg`, `phi_sq_sub_phi_neg_sq`,
  `phi_pow_four_sub_phi_neg_pow_four`, `psi_sq_eq_phi_mul_psi_sq`,
  `psi_neg_sq_eq_phi_neg_mul_psi_sq`, `eq_T3_4_1`, `gamma1_mul_gamma2`, `omega1_mul_omega2`.

## Formalization Notes

* Lemma 2.2 (`\eqref{2.1}`, `\eqref{2.2}`, `\eqref{2.4}`) omits the compatibility constraint
  `x * y = q ^ 10` (resp. `x * y = z * w`) and standard nonvanishing/nonzero hypotheses.
* Lemma 2.2 (`\eqref{2.3}`) has a sign error on the LHS (`-` instead of `+`).
-/

@[expose] public section

namespace Papers.arxiv_2604_22267

open TauCeti

/-! ### Annulus Liouville Lemma and `qTheta` helpers -/

private lemma zpow_mul_const_of_mul_eq {q : ℂ} (hq0 : q ≠ 0) {F : ℂ → ℂ}
    (hper : ∀ x ≠ 0, F (q * x) = F x) (k : ℤ) {x : ℂ} (hx : x ≠ 0) :
    F (q ^ k * x) = F x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hne : q ^ (k : ℤ) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
    rw [zpow_add₀ hq0, zpow_one, mul_comm (q ^ (k : ℤ)) q, mul_assoc, hper _ hne, ih hx]
  | pred k ih =>
    have hne : q ^ (-(k : ℤ) - 1) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
    rw [← hper _ hne, ← mul_assoc, ← zpow_one_add₀ hq0,
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih hx]

private lemma exists_zpow_mul_mem_annulus {q x : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hx : x ≠ 0) :
    ∃ k : ℤ, 1 ≤ ‖q ^ k * x‖ ∧ ‖q ^ k * x‖ ≤ ‖q‖⁻¹ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg hq0 hq1
  have hpos : 0 < -Real.log ‖q‖ := neg_pos.mpr hlog_neg
  let k : ℤ := ⌊Real.log ‖x‖ / (-Real.log ‖q‖)⌋
  have hk_le : (k : ℝ) ≤ Real.log ‖x‖ / (-Real.log ‖q‖) := Int.floor_le _
  have h_lt : Real.log ‖x‖ / (-Real.log ‖q‖) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (k : ℝ) * (-Real.log ‖q‖) ≤ Real.log ‖x‖ := (le_div_iff₀ hpos).mp hk_le
  have h2 : Real.log ‖x‖ < ((k : ℝ) + 1) * (-Real.log ‖q‖) := (div_lt_iff₀ hpos).mp h_lt
  have h_lo : 0 ≤ (k : ℝ) * Real.log ‖q‖ + Real.log ‖x‖ := by linarith
  have h_hi : (k : ℝ) * Real.log ‖q‖ + Real.log ‖x‖ ≤ -Real.log ‖q‖ := by linarith
  have hexp : Real.exp ((k : ℝ) * Real.log ‖q‖ + Real.log ‖x‖) = ‖q ^ k * x‖ := by
    rw [Real.exp_add, show ((k : ℝ) * Real.log ‖q‖).exp = ‖q‖ ^ k by
      rw [mul_comm (k : ℝ), ← Real.rpow_def_of_pos hq0, Real.rpow_intCast],
      Real.exp_log hx0, norm_mul, norm_zpow]
  refine ⟨k, ?_, ?_⟩
  · simpa [hexp] using Real.exp_le_exp.mpr h_lo
  · simpa [hexp, Real.exp_neg, Real.exp_log hq0] using Real.exp_le_exp.mpr h_hi

/-- **Annulus Liouville Lemma**: if `0 < ‖q‖ < 1` and `F : ℂ → ℂ` is holomorphic on `ℂ \ {0}`
and satisfies `F (q * x) = F x` for all `x ≠ 0`, then `F` is constant on `ℂ \ {0}`. -/
theorem const_of_differentiableOn_mul_eq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {0}ᶜ) (hper : ∀ x ≠ 0, F (q * x) = F x)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : F x = F y := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  let K : Set ℂ := Metric.closedBall 0 ‖q‖⁻¹ \ Metric.ball 0 1
  have hK_cpct : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖q‖⁻¹).diff Metric.isOpen_ball
  have hK_sub : K ⊆ {0}ᶜ := fun w hw hw0 ↦ by
    have hnot : w ∉ Metric.ball (0 : ℂ) 1 := hw.2
    rw [hw0, Metric.mem_ball, dist_self] at hnot
    exact hnot zero_lt_one
  obtain ⟨C, hC⟩ := hK_cpct.exists_bound_of_continuousOn (hF.continuousOn.mono hK_sub)
  have hbdd_all : ∀ z : ℂ, z ≠ 0 → ‖F z‖ ≤ C := fun z hz ↦ by
    obtain ⟨k, hk1, hk2⟩ := exists_zpow_mul_mem_annulus hq0 hq1 hz
    have hmem : q ^ k * z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hk2,
      by simpa [Metric.mem_ball, dist_zero_right] using hk1⟩
    rw [← zpow_mul_const_of_mul_eq hq_ne hper k hz]
    exact hC (q ^ k * z) hmem
  let G : ℂ → ℂ := Function.update F 0 (Filter.limUnder (nhdsWithin (0 : ℂ) {0}ᶜ) F)
  have hG_diff : DifferentiableOn ℂ G Set.univ := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem
      (by simpa [Set.compl_eq_univ_sdiff] using hF) ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbdd_all z (by simpa using hz.2)
  have hG_entire : Differentiable ℂ G := differentiableOn_univ.mp hG_diff
  have hG_bdd : Bornology.IsBounded (Set.range G) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max C ‖G 0‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : z = 0
    · subst hz; exact le_max_right _ _
    · simpa [G, hz] using (hbdd_all z hz).trans (le_max_left _ _)
  obtain ⟨c, hc⟩ := hG_entire.exists_eq_const_of_bounded hG_bdd
  have hGx : G x = F x := by simp [G, hx]
  have hGy : G y = F y := by simp [G, hy]
  have hcon : G x = c := congrFun hc x
  have hcon2 : G y = c := congrFun hc y
  rw [← hGx, ← hGy, hcon, hcon2]

private lemma ramanujanF_eq_qPochhammerInf_mul_qTheta {q a : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    ramanujanF a (q / a) = qPochhammerInf q q * qTheta q (-a) := by
  have haq : a * (q / a) = q := by field_simp [ha]
  rw [ramanujanF_eq_qPochhammerInf (by simpa [haq] using hq), haq]
  have h1 : qPochhammerInf (-a) q = (1 + a) * ∏' n : ℕ, (1 - q ^ (n + 1) * (-a)) := by
    rw [QSeries.qPochhammerInf_eq_tprod (-a) hq,
      tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - -a * q ^ n)
        (by simpa [pow_succ', mul_comm (-a)] using multipliable_one_sub_pow_mul hq (-a))]
    simp [pow_succ', sub_neg_eq_add, mul_comm]
  have h2 : qPochhammerInf (-(q / a)) q = ∏' n : ℕ, (1 - q ^ (n + 1) * (-a)⁻¹) := by
    rw [QSeries.qPochhammerInf_eq_tprod (-(q / a)) hq]
    refine tprod_congr fun n ↦ ?_
    rw [pow_succ']
    field_simp [ha]
  rw [qTheta_eq_mul_tprod_mul_tprod hq (-a), h1, h2, sub_neg_eq_add]
  ring

private lemma qTheta_inv {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    qTheta q w⁻¹ = -w⁻¹ * qTheta q w := by
  rw [qTheta_eq_mul_tprod_mul_tprod hq w⁻¹, qTheta_eq_mul_tprod_mul_tprod hq w, inv_inv]
  have h_sub : (1 - w⁻¹) = -w⁻¹ * (1 - w) := by field_simp [hw]; ring
  rw [h_sub]
  ring

private lemma qTheta_zpow_mul {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ) {w : ℂ}
    (hw : w ≠ 0) :
    qTheta q (q ^ k * w) =
      (-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * w ^ (-k) * qTheta q w := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m : ℤ := k
    have hne : q ^ m * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw
    rw [zpow_add₀ hq0, zpow_one, mul_comm (q ^ m) q, mul_assoc, qTheta_mul_left hq hq0 hne, ih,
      mul_inv, ← zpow_neg]
    have hexp : -((m + 1) * (m + 1 - 1) / 2) = -(m * (m - 1) / 2) + (-m) := by
      obtain ⟨a, ha⟩ := (Int.even_mul_pred_self m).two_dvd
      have h1 : m * (m - 1) / 2 = a := by omega
      have h2 : (m + 1) * (m + 1 - 1) / 2 = a + m := by
        rw [show m + 1 - 1 = m by ring]
        have : (m + 1) * m = 2 * (a + m) := by linear_combination ha
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [h1, h2]; ring
    change -(q ^ (-m) * w⁻¹) *
        ((-1 : ℂ) ^ m * q ^ (-(m * (m - 1) / 2)) * w ^ (-m) * qTheta q w) =
      (-1 : ℂ) ^ (m + 1) * q ^ (-((m + 1) * (m + 1 - 1) / 2)) * w ^ (-(m + 1)) * qTheta q w
    rw [hexp, zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
      show -(m + 1) = -m + (-1 : ℤ) by ring, zpow_add₀ hw, zpow_neg_one]
    ring
  | pred k ih =>
    let m : ℤ := -k
    have hne : q ^ (m - 1) * w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hw
    have hmul := qTheta_mul_left hq hq0 hne
    rw [← mul_assoc, ← zpow_one_add₀ hq0, add_sub_cancel, ih] at hmul
    have hq_inv : qTheta q (q ^ (m - 1) * w) = -(q ^ (m - 1) * w) *
        ((-1 : ℂ) ^ m * q ^ (-(m * (m - 1) / 2)) * w ^ (-m) * qTheta q w) := by
      calc qTheta q (q ^ (m - 1) * w)
          = -(q ^ (m - 1) * w) * (-(q ^ (m - 1) * w)⁻¹ * qTheta q (q ^ (m - 1) * w)) := by
            field_simp [hne]
        _ = -(q ^ (m - 1) * w) *
            ((-1 : ℂ) ^ m * q ^ (-(m * (m - 1) / 2)) * w ^ (-m) * qTheta q w) := by
            rw [← hmul]
    change qTheta q (q ^ (m - 1) * w) =
      (-1 : ℂ) ^ (m - 1) * q ^ (-((m - 1) * (m - 1 - 1) / 2)) * w ^ (-(m - 1)) * qTheta q w
    rw [hq_inv]
    have hsign : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    have hexp : -((m - 1) * (m - 1 - 1) / 2) = (m - 1) + -(m * (m - 1) / 2) := by
      obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (m - 1)).two_dvd
      have h1 : (m - 1) * (m - 1 - 1) / 2 = a := by omega
      have h2 : m * (m - 1) / 2 = a + (m - 1) := by
        have : m * (m - 1) = 2 * (a + (m - 1)) := by linear_combination ha
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [h1, h2]; ring
    rw [hsign, hexp, zpow_add₀ hq0, show -(m - 1) = 1 + (-m) by ring, zpow_add₀ hw, zpow_one]
    ring

private lemma deriv_qTheta_zpow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ) :
    deriv (qTheta q) (q ^ k) ≠ 0 := by
  let c : ℂ → ℂ := fun w ↦ (-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * w ^ (-k)
  have hc1 : c 1 ≠ 0 := by
    simp [c, zpow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0), zpow_ne_zero _ hq0]
  have hd1 : HasDerivAt (qTheta q) (-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) 1 :=
    hasDerivAt_qTheta_one hq
  have hd1_ne : -(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 ≠ 0 := by
    have hp : (∏' n : ℕ, (1 - q ^ (n + 1))) = qPochhammerInf q q := by
      rw [QSeries.qPochhammerInf_self_eq_tprod hq]
    rw [hp]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
  have hc_diff : DifferentiableAt ℂ c 1 :=
    (hasDerivAt_zpow (-k) (1 : ℂ) (Or.inl one_ne_zero)).differentiableAt.const_mul _
  have hprod : HasDerivAt (fun w ↦ c w * qTheta q w)
      (deriv c 1 * qTheta q 1 + c 1 * (-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)) 1 :=
    hc_diff.hasDerivAt.mul hd1
  rw [qTheta_one, mul_zero, zero_add] at hprod
  have hcomp : HasDerivAt (fun w ↦ qTheta q (q ^ k * w))
      (deriv (qTheta q) (q ^ k) * q ^ k) 1 := by
    have hdiff : DifferentiableAt ℂ (qTheta q) (q ^ k * 1) :=
      (differentiableOn_qTheta hq).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simp [zpow_ne_zero _ hq0]))
    have hmul : HasDerivAt (fun w : ℂ ↦ q ^ k * w) (q ^ k) 1 :=
      ((hasDerivAt_id (1 : ℂ)).const_mul (q ^ k)).congr_deriv (mul_one _)
    exact (hdiff.hasDerivAt.comp (1 : ℂ) hmul).congr_deriv (by simp [mul_one])
  have heq : (fun w ↦ qTheta q (q ^ k * w)) =ᶠ[nhds 1] fun w ↦ c w * qTheta q w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with w hw
    exact qTheta_zpow_mul hq hq0 k hw
  have heq_deriv := hcomp.unique (hprod.congr_of_eventuallyEq heq)
  intro h0
  rw [h0, zero_mul] at heq_deriv
  exact mul_ne_zero hc1 hd1_ne heq_deriv.symm

private lemma qTheta_neg_one_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    qTheta q (-1) ≠ 0 := by
  refine qTheta_ne_zero hq1 fun k h ↦ ?_
  have hn := congrArg norm h
  rw [norm_neg, norm_one, norm_zpow] at hn
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hlt : 1 < ‖q‖ ^ k := by
      rw [← Int.neg_neg k, zpow_neg, one_lt_inv₀ (zpow_pos hq0 _)]
      have hpos : 0 < (-k).toNat := by omega
      have hcast : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      rw [← hcast, zpow_natCast]
      exact pow_lt_one₀ hq0.le hq1 hpos.ne'
    linarith
  · norm_num at h
  · have hpos : 0 < k.toNat := by omega
    have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
    rw [← hcast, zpow_natCast] at hn
    exact (pow_lt_one₀ hq0.le hq1 hpos.ne').ne hn.symm

/-! ### Lemma 2.1, parts (i)–(iii) -/

private lemma ramanujanF_zero_left (s : ℂ) : ramanujanF 0 s = 1 + s := by
  rw [ramanujanF_def, tsum_eq_sum (s := {(0 : ℤ), -1})]
  · simp [Finset.sum_pair (by omega : (0 : ℤ) ≠ -1)]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : n * (n + 1) / 2 ≠ 0 := by
      have h2 : 2 ≤ n * (n + 1) := by
        rcases lt_or_gt_of_ne hn.1 with h | h <;> rcases lt_or_gt_of_ne hn.2 with h' | h' <;>
          nlinarith
      omega
    simp [zero_zpow _ hpos]

private lemma ramanujanF_zero_right (r : ℂ) : ramanujanF r 0 = 1 + r := by
  rw [ramanujanF_comm, ramanujanF_zero_left]

/-- `f(1, r) = 2 * ψ(r)` for `‖r‖ < 1`. -/
theorem ramanujanF_one_left {r : ℂ} (hr : ‖r‖ < 1) : ramanujanF 1 r = 2 * psi r := by
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr two_ne_zero
  rw [psi_eq_qPochhammerInf hr, ramanujanF_eq_qPochhammerInf (by simpa using hr), one_mul]
  have hneg : qPochhammerInf (-1) r = 2 * qPochhammerInf (-r) r := by
    rw [QSeries.qPochhammerInf_eq_tprod (-1) hr, QSeries.qPochhammerInf_eq_tprod (-r) hr,
      tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - -1 * r ^ n)
        (by simpa [mul_comm] using multipliable_one_sub_pow_mul hr (-1))]
    simp [pow_zero, mul_one, sub_neg_eq_add, one_add_one_eq_two, pow_succ', mul_comm]
  have hsq : qPochhammerInf (r ^ 2) (r ^ 2) = qPochhammerInf r r * qPochhammerInf (-r) r :=
    QSeries.qPochhammerInf_sq_eq_mul_neg hr
  have hne_odd : qPochhammerInf r (r ^ 2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hr2 hr
  rw [hneg]
  field_simp [hne_odd]
  calc qPochhammerInf (-r) r ^ 2 * qPochhammerInf r r * qPochhammerInf r (r ^ 2)
      = (qPochhammerInf r r * qPochhammerInf (-r) r) *
          (qPochhammerInf (-r) r * qPochhammerInf r (r ^ 2)) := by ring
    _ = qPochhammerInf (r ^ 2) (r ^ 2) := by
        rw [← hsq, QCalculus.qPochhammerInf_neg_mul_odd_eq_one hr, mul_one]

/-- `f(r, 1) = 2 * ψ(r)` for `‖r‖ < 1`. -/
theorem ramanujanF_one_right {r : ℂ} (hr : ‖r‖ < 1) : ramanujanF r 1 = 2 * psi r := by
  rw [ramanujanF_comm, ramanujanF_one_left hr]

/-- `f(-1, r) = 0` for `‖r‖ < 1`. -/
theorem ramanujanF_neg_one_left {r : ℂ} (hr : ‖r‖ < 1) : ramanujanF (-1) r = 0 := by
  rw [ramanujanF_eq_qPochhammerInf (by simpa using hr), neg_neg, qPochhammerInf_one_left, zero_mul,
    zero_mul]

private lemma tri_add_self_aux (n : ℤ) : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  rw [show n * (n - 1) / 2 = m by omega,
    show n * (n + 1) = 2 * (m + n) by linear_combination hm,
    Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma ramanujanF_term_eq_q {a b : ℂ} (ha : a ≠ 0) (n : ℤ) :
    a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) = (a * b) ^ (n * (n - 1) / 2) * a ^ n := by
  rw [mul_zpow, mul_right_comm, ← zpow_add₀ ha, tri_add_self_aux n]

private lemma neg_one_zpow_sq_aux (n : ℤ) : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  have hsq : n ^ 2 = n + 2 * m := by linear_combination hm
  rw [hsq, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two, neg_one_mul, neg_neg,
    one_zpow, mul_one]

private lemma lemmaA_pm_setup {x y z w : ℂ} (hxy : ‖x * y‖ < 1) (hzw : x * y = z * w)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (s : ℂ) :
    ramanujanF x y * ramanujanF z w + s * (ramanujanF (-x) (-y) * ramanujanF (-z) (-w)) =
      ∑' p : ℤ × ℤ, (1 + s * (-1 : ℂ) ^ (p.1 + p.2)) *
        ((x * y) ^ (p.1 * (p.1 - 1) / 2 + p.2 * (p.2 - 1) / 2) * x ^ p.1 * z ^ p.2) := by
  have hzw_norm : ‖z * w‖ < 1 := hzw ▸ hxy
  have hs1 := summable_norm_ramanujanF hxy
  have hs2 := summable_norm_ramanujanF hzw_norm
  have hs3 : Summable fun n : ℤ ↦
      ‖(-x) ^ (n * (n + 1) / 2) * (-y) ^ (n * (n - 1) / 2)‖ :=
    summable_norm_ramanujanF (by simpa [neg_mul_neg] using hxy)
  have hs4 : Summable fun n : ℤ ↦
      ‖(-z) ^ (n * (n + 1) / 2) * (-w) ^ (n * (n - 1) / 2)‖ :=
    summable_norm_ramanujanF (by simpa [neg_mul_neg] using hzw_norm)
  have hq0 : x * y ≠ 0 := mul_ne_zero hx hy
  have hsum1 : Summable fun p : ℤ × ℤ ↦
      (x ^ (p.1 * (p.1 + 1) / 2) * y ^ (p.1 * (p.1 - 1) / 2)) *
        (z ^ (p.2 * (p.2 + 1) / 2) * w ^ (p.2 * (p.2 - 1) / 2)) :=
    summable_mul_of_summable_norm hs1 hs2
  have hsum2 : Summable fun p : ℤ × ℤ ↦
      s * (((-x) ^ (p.1 * (p.1 + 1) / 2) * (-y) ^ (p.1 * (p.1 - 1) / 2)) *
        ((-z) ^ (p.2 * (p.2 + 1) / 2) * (-w) ^ (p.2 * (p.2 - 1) / 2))) :=
    (summable_mul_of_summable_norm hs3 hs4).mul_left s
  rw [ramanujanF_def x y, ramanujanF_def z w, ramanujanF_def (-x) (-y), ramanujanF_def (-z) (-w),
    tsum_mul_tsum_of_summable_norm hs1 hs2, tsum_mul_tsum_of_summable_norm hs3 hs4,
    ← tsum_mul_left, ← hsum1.tsum_add hsum2]
  refine tsum_congr fun ⟨m, k⟩ ↦ ?_
  have hneg1 : (-x) ^ (m * (m + 1) / 2) * (-y) ^ (m * (m - 1) / 2) =
      (-1 : ℂ) ^ m * (x ^ (m * (m + 1) / 2) * y ^ (m * (m - 1) / 2)) := by
    rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul y, mul_zpow, mul_zpow]
    have htri : m * (m + 1) / 2 + m * (m - 1) / 2 = m ^ 2 := by
      obtain ⟨a, ha⟩ := (Int.even_mul_pred_self m).two_dvd
      rw [← tri_add_self_aux m, show m * (m - 1) / 2 = a by omega]; linear_combination -ha
    have hsgn : (-1 : ℂ) ^ (m * (m + 1) / 2) * (-1 : ℂ) ^ (m * (m - 1) / 2) = (-1 : ℂ) ^ m := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), htri, neg_one_zpow_sq_aux]
    calc ((-1 : ℂ) ^ (m * (m + 1) / 2) * x ^ (m * (m + 1) / 2)) *
          ((-1 : ℂ) ^ (m * (m - 1) / 2) * y ^ (m * (m - 1) / 2))
        = ((-1 : ℂ) ^ (m * (m + 1) / 2) * (-1 : ℂ) ^ (m * (m - 1) / 2)) *
            (x ^ (m * (m + 1) / 2) * y ^ (m * (m - 1) / 2)) := by ring
      _ = (-1 : ℂ) ^ m * (x ^ (m * (m + 1) / 2) * y ^ (m * (m - 1) / 2)) := by rw [hsgn]
  have hneg2 : (-z) ^ (k * (k + 1) / 2) * (-w) ^ (k * (k - 1) / 2) =
      (-1 : ℂ) ^ k * (z ^ (k * (k + 1) / 2) * w ^ (k * (k - 1) / 2)) := by
    rw [neg_eq_neg_one_mul z, neg_eq_neg_one_mul w, mul_zpow, mul_zpow]
    have htri : k * (k + 1) / 2 + k * (k - 1) / 2 = k ^ 2 := by
      obtain ⟨a, ha⟩ := (Int.even_mul_pred_self k).two_dvd
      rw [← tri_add_self_aux k, show k * (k - 1) / 2 = a by omega]; linear_combination -ha
    have hsgn : (-1 : ℂ) ^ (k * (k + 1) / 2) * (-1 : ℂ) ^ (k * (k - 1) / 2) = (-1 : ℂ) ^ k := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), htri, neg_one_zpow_sq_aux]
    calc ((-1 : ℂ) ^ (k * (k + 1) / 2) * z ^ (k * (k + 1) / 2)) *
          ((-1 : ℂ) ^ (k * (k - 1) / 2) * w ^ (k * (k - 1) / 2))
        = ((-1 : ℂ) ^ (k * (k + 1) / 2) * (-1 : ℂ) ^ (k * (k - 1) / 2)) *
            (z ^ (k * (k + 1) / 2) * w ^ (k * (k - 1) / 2)) := by ring
      _ = (-1 : ℂ) ^ k * (z ^ (k * (k + 1) / 2) * w ^ (k * (k - 1) / 2)) := by rw [hsgn]
  rw [hneg1, hneg2, ramanujanF_term_eq_q hx m, ramanujanF_term_eq_q hz k, ← hzw,
    zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  ring

/-- **Lemma 2.1, part (i)**:
for `‖x * y‖ < 1` and `x * y = z * w`,
`f(x, y) f(z, w) + f(-x, -y) f(-z, -w) = 2 f(xz, yw) f(xw, yz)`. -/
theorem lemmaA_i {x y z w : ℂ} (hxy : ‖x * y‖ < 1) (hzw : x * y = z * w) :
    ramanujanF x y * ramanujanF z w + ramanujanF (-x) (-y) * ramanujanF (-z) (-w) =
      2 * ramanujanF (x * z) (y * w) * ramanujanF (x * w) (y * z) := by
  have h1 : (x * z) * (y * w) = (x * y) ^ 2 := by rw [mul_mul_mul_comm, ← hzw, sq]
  have h2 : (x * w) * (y * z) = (x * y) ^ 2 := by rw [mul_mul_mul_comm, mul_comm w z, ← hzw, sq]
  have h_prod1 : ‖(x * z) * (y * w)‖ < 1 := by
    simpa [h1, norm_pow] using pow_lt_one₀ (norm_nonneg (x * y)) hxy two_ne_zero
  have h_prod2 : ‖(x * w) * (y * z)‖ < 1 := by
    simpa [h2, norm_pow] using pow_lt_one₀ (norm_nonneg (x * y)) hxy two_ne_zero
  by_cases hq0 : x * y = 0
  · have hq0' : z * w = 0 := hzw ▸ hq0
    rcases mul_eq_zero.mp hq0 with rfl | rfl <;> rcases mul_eq_zero.mp hq0' with rfl | rfl <;>
      simp [ramanujanF_zero_left, ramanujanF_zero_right] <;> ring
  · have hx : x ≠ 0 := left_ne_zero_of_mul hq0
    have hy : y ≠ 0 := right_ne_zero_of_mul hq0
    have hz : z ≠ 0 := left_ne_zero_of_mul (hzw ▸ hq0)
    have hw : w ≠ 0 := right_ne_zero_of_mul (hzw ▸ hq0)
    have hxz : x * z ≠ 0 := mul_ne_zero hx hz
    have hxw : x * w ≠ 0 := mul_ne_zero hx hw
    have hL := lemmaA_pm_setup hxy hzw hx hy hz 1
    have hR : 2 * ramanujanF (x * z) (y * w) * ramanujanF (x * w) (y * z) =
        ∑' uv : ℤ × ℤ, 2 * ((x * y) ^ (uv.1 * (uv.1 - 1) + uv.2 ^ 2) *
          x ^ (uv.1 + uv.2) * z ^ (uv.1 - uv.2)) := by
      have hs1 := summable_norm_ramanujanF h_prod1
      have hs2 := summable_norm_ramanujanF h_prod2
      rw [mul_assoc, ramanujanF_def, ramanujanF_def, tsum_mul_tsum_of_summable_norm hs1 hs2,
        ← tsum_mul_left]
      refine tsum_congr fun ⟨u, v⟩ ↦ ?_
      rw [ramanujanF_term_eq_q hxz u, ramanujanF_term_eq_q hxw v]
      have hw_eq : w = (x * y) * z⁻¹ := by rw [hzw]; field_simp [hz]
      have hxw_v : (x * w) ^ v = x ^ v * ((x * y) ^ v * z ^ (-v)) := by
        rw [hw_eq, mul_zpow, mul_zpow, inv_zpow, zpow_neg]
      rw [h1, h2, mul_zpow x z u, hxw_v, ← zpow_natCast (x * y) 2, ← zpow_mul, ← zpow_mul,
        zpow_add₀ hx, zpow_sub₀ hz]
      have hqexp : (2 : ℤ) * (u * (u - 1) / 2) + (2 * (v * (v - 1) / 2) + v) =
          u * (u - 1) + v ^ 2 := by
        obtain ⟨a, ha⟩ := (Int.even_mul_pred_self u).two_dvd
        obtain ⟨b, hb⟩ := (Int.even_mul_pred_self v).two_dvd
        rw [show u * (u - 1) / 2 = a by omega, show v * (v - 1) / 2 = b by omega]
        linear_combination -ha - hb
      calc 2 * (((x * y) ^ ((2 : ℕ) * (u * (u - 1) / 2)) * (x ^ u * z ^ u)) *
            ((x * y) ^ ((2 : ℕ) * (v * (v - 1) / 2)) * (x ^ v * ((x * y) ^ v * z ^ (-v)))))
          = 2 * (((x * y) ^ ((2 : ℤ) * (u * (u - 1) / 2)) *
              (x * y) ^ ((2 : ℤ) * (v * (v - 1) / 2)) * (x * y) ^ v) *
              (x ^ u * x ^ v) * (z ^ u * z ^ (-v))) := by push_cast; ring
        _ = 2 * ((x * y) ^ ((2 : ℤ) * (u * (u - 1) / 2) +
              (2 * (v * (v - 1) / 2) + v)) * (x ^ u * x ^ v) * (z ^ u * z ^ (-v))) := by
            rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, add_assoc]
        _ = 2 * ((x * y) ^ (u * (u - 1) + v ^ 2) * (x ^ u * x ^ v) * (z ^ u / z ^ v)) := by
            rw [hqexp, zpow_neg, ← div_eq_mul_inv]
    let e : ℤ × ℤ → ℤ × ℤ := fun uv ↦ (uv.1 + uv.2, uv.1 - uv.2)
    have he_inj : Function.Injective e := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
      simp only [e, Prod.mk.injEq] at h
      ext <;> omega
    have h0 : ∀ p : ℤ × ℤ, p ∉ Set.range e →
        (1 + 1 * (-1 : ℂ) ^ (p.1 + p.2)) *
          ((x * y) ^ (p.1 * (p.1 - 1) / 2 + p.2 * (p.2 - 1) / 2) * x ^ p.1 * z ^ p.2) = 0 := by
      intro ⟨m, k⟩ hmk
      have hodd : ¬ Even (m + k) := fun ⟨u, hu⟩ ↦ hmk ⟨⟨u, m - u⟩, by simp [e]; omega⟩
      have hmod : m + k = 2 * ((m + k) / 2) + 1 := by
        rcases Int.even_or_odd (m + k) with h | ⟨r, hr⟩
        · exact absurd h hodd
        · omega
      have hneg1 : (-1 : ℂ) ^ (m + k) = -1 := by
        rw [hmod, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two, neg_one_mul,
          neg_neg, one_zpow, one_mul, zpow_one]
      rw [one_mul, hneg1]; ring
    rw [← one_mul (ramanujanF (-x) (-y) * ramanujanF (-z) (-w)), hL, hR,
      ← he_inj.tsum_eq (Function.support_subset_iff'.mpr h0)]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    have heven : (-1 : ℂ) ^ ((u + v) + (u - v)) = 1 := by
      rw [show (u + v) + (u - v) = 2 * u by ring, zpow_mul, zpow_two, neg_one_mul, neg_neg,
        one_zpow]
    have hexp : (u + v) * (u + v - 1) / 2 + (u - v) * (u - v - 1) / 2 = u * (u - 1) + v ^ 2 := by
      obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (u + v)).two_dvd
      obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (u - v)).two_dvd
      rw [show (u + v) * (u + v - 1) / 2 = a by omega,
        show (u - v) * (u - v - 1) / 2 = b by omega]
      linarith
    simp only [e, one_mul, heven, hexp]
    ring

/-- **Lemma 2.1, part (ii)**:
for `‖x * y‖ < 1`, `x * y = z * w`, `z ≠ 0`, `w ≠ 0`,
`f(x, y) f(z, w) - f(-x, -y) f(-z, -w) = 2 x f(y/z, x z² w) f(y/w, x z w²)`. -/
theorem lemmaA_ii {x y z w : ℂ} (hxy : ‖x * y‖ < 1) (hzw : x * y = z * w)
    (hz : z ≠ 0) (hw : w ≠ 0) :
    ramanujanF x y * ramanujanF z w - ramanujanF (-x) (-y) * ramanujanF (-z) (-w) =
      2 * x * ramanujanF (y / z) (x * z ^ 2 * w) * ramanujanF (y / w) (x * z * w ^ 2) := by
  have h1 : (y / z) * (x * z ^ 2 * w) = (x * y) ^ 2 := by
    field_simp [hz]; linear_combination -x * y * hzw
  have h2 : (y / w) * (x * z * w ^ 2) = (x * y) ^ 2 := by
    field_simp [hw]; linear_combination -x * y * hzw
  have h_prod1 : ‖(y / z) * (x * z ^ 2 * w)‖ < 1 := by
    simpa [h1, norm_pow] using pow_lt_one₀ (norm_nonneg (x * y)) hxy two_ne_zero
  have h_prod2 : ‖(y / w) * (x * z * w ^ 2)‖ < 1 := by
    simpa [h2, norm_pow] using pow_lt_one₀ (norm_nonneg (x * y)) hxy two_ne_zero
  by_cases hq0 : x * y = 0
  · exfalso; exact mul_ne_zero hz hw (hzw.symm.trans hq0)
  · have hx : x ≠ 0 := left_ne_zero_of_mul hq0
    have hy : y ≠ 0 := right_ne_zero_of_mul hq0
    have hyz : y / z ≠ 0 := div_ne_zero hy hz
    have hyw : y / w ≠ 0 := div_ne_zero hy hw
    have hL : ramanujanF x y * ramanujanF z w - ramanujanF (-x) (-y) * ramanujanF (-z) (-w) =
        ∑' p : ℤ × ℤ, (1 + (-1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2)) *
          ((x * y) ^ (p.1 * (p.1 - 1) / 2 + p.2 * (p.2 - 1) / 2) * x ^ p.1 * z ^ p.2) := by
      simpa [sub_eq_add_neg, neg_one_mul] using lemmaA_pm_setup hxy hzw hx hy hz (-1)
    have hR : 2 * x * ramanujanF (y / z) (x * z ^ 2 * w) * ramanujanF (y / w) (x * z * w ^ 2) =
        ∑' uv : ℤ × ℤ, 2 * ((x * y) ^ (uv.1 ^ 2 + uv.2 * (uv.2 - 1)) *
          x ^ (1 - uv.1 - uv.2) * z ^ (uv.2 - uv.1)) := by
      have hs1 := summable_norm_ramanujanF h_prod1
      have hs2 := summable_norm_ramanujanF h_prod2
      rw [mul_assoc, ramanujanF_def, ramanujanF_def, tsum_mul_tsum_of_summable_norm hs1 hs2,
        ← tsum_mul_left]
      refine tsum_congr fun ⟨u, v⟩ ↦ ?_
      rw [ramanujanF_term_eq_q hyz u, ramanujanF_term_eq_q hyw v, h1, h2]
      have hyz_u : (y / z) ^ u = (x * y) ^ u * x ^ (-u) * z ^ (-u) := by
        rw [show y / z = (x * y) * x⁻¹ * z⁻¹ by field_simp [hx, hz],
          mul_zpow, mul_zpow, inv_zpow, inv_zpow, zpow_neg, zpow_neg]
      have hyw_v : (y / w) ^ v = x ^ (-v) * z ^ v := by
        rw [show y / w = x⁻¹ * z by field_simp [hx, hw]; rw [mul_comm w z, ← hzw]; ring,
          mul_zpow, inv_zpow, zpow_neg]
      rw [hyz_u, hyw_v, ← zpow_natCast (x * y) 2, ← zpow_mul, ← zpow_mul]
      have hx_exp : x * (x ^ (-u) * x ^ (-v)) = x ^ (1 - u - v) := by
        rw [← zpow_add₀ hx, ← zpow_one_add₀ hx]
        congr 1; ring
      have hz_exp : z ^ (-u) * z ^ v = z ^ (v - u) := by
        rw [← zpow_add₀ hz]
        congr 1; ring
      have hqexp : (2 : ℤ) * (u * (u - 1) / 2) + u + 2 * (v * (v - 1) / 2) =
          u ^ 2 + v * (v - 1) := by
        obtain ⟨a, ha⟩ := (Int.even_mul_pred_self u).two_dvd
        obtain ⟨b, hb⟩ := (Int.even_mul_pred_self v).two_dvd
        rw [show u * (u - 1) / 2 = a by omega, show v * (v - 1) / 2 = b by omega]
        linear_combination -ha - hb
      calc (2 * x) * (((x * y) ^ ((2 : ℕ) * (u * (u - 1) / 2)) *
            ((x * y) ^ u * x ^ (-u) * z ^ (-u))) *
            ((x * y) ^ ((2 : ℕ) * (v * (v - 1) / 2)) * (x ^ (-v) * z ^ v)))
          = 2 * (((x * y) ^ ((2 : ℤ) * (u * (u - 1) / 2)) * (x * y) ^ u *
              (x * y) ^ ((2 : ℤ) * (v * (v - 1) / 2))) *
              (x * (x ^ (-u) * x ^ (-v))) * (z ^ (-u) * z ^ v)) := by push_cast; ring
        _ = 2 * ((x * y) ^ (u ^ 2 + v * (v - 1)) * x ^ (1 - u - v) * z ^ (v - u)) := by
            rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, hqexp, hx_exp, hz_exp]
    let e : ℤ × ℤ → ℤ × ℤ := fun uv ↦ (1 - uv.1 - uv.2, uv.2 - uv.1)
    have he_inj : Function.Injective e := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
      simp only [e, Prod.mk.injEq] at h
      ext <;> omega
    have h0 : ∀ p : ℤ × ℤ, p ∉ Set.range e →
        (1 + (-1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2)) *
          ((x * y) ^ (p.1 * (p.1 - 1) / 2 + p.2 * (p.2 - 1) / 2) * x ^ p.1 * z ^ p.2) = 0 := by
      intro ⟨m, k⟩ hmk
      have heven : Even (m + k) := by
        by_contra hodd
        rcases Int.not_even_iff_odd.mp hodd with ⟨r, hr⟩
        exact hmk ⟨⟨-r, r + 1 - m⟩, by simp [e]; omega⟩
      rcases heven with ⟨r, hr⟩
      have hpos1 : (-1 : ℂ) ^ (m + k) = 1 := by
        rw [hr, ← two_mul, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
      rw [hpos1]; ring
    rw [hL, hR, ← he_inj.tsum_eq (Function.support_subset_iff'.mpr h0)]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    have hodd : (-1 : ℂ) ^ ((1 - u - v) + (v - u)) = -1 := by
      rw [show (1 - u - v) + (v - u) = 2 * (-u) + 1 by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, one_mul, zpow_one]
    have hexp : (1 - u - v) * (1 - u - v - 1) / 2 + (v - u) * (v - u - 1) / 2 =
        u ^ 2 + v * (v - 1) := by
      obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (1 - u - v)).two_dvd
      obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (v - u)).two_dvd
      rw [show (1 - u - v) * (1 - u - v - 1) / 2 = a by omega,
        show (v - u) * (v - u - 1) / 2 = b by omega]
      linarith
    simp only [e, hodd, hexp]
    ring

private lemma qTheta_four_term_good {q z n : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hz : z ≠ 0) (hn : n ≠ 0)
    (hn_pow : ∀ k : ℤ, -n ≠ q ^ k) (hz_pow1 : ∀ k : ℤ, -z ≠ q ^ k)
    (hz_pow2 : ∀ k : ℤ, -(z * n) ≠ q ^ k) (hz2n_pow : ∀ k : ℤ, z ^ 2 * n ≠ q ^ k) :
    ∀ x ≠ 0,
      qTheta q (-x) * qTheta q (-z) * qTheta q (-x * n) * qTheta q (-z * n) -
        qTheta q x * qTheta q z * qTheta q (x * n) * qTheta q (z * n) =
      x * qTheta q (-z / x) * qTheta q (-x * z * n) * qTheta q (-n) * qTheta q (-1) := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  let L : ℂ → ℂ := fun x ↦
    qTheta q (-x) * qTheta q (-z) * qTheta q (-x * n) * qTheta q (-z * n) -
      qTheta q x * qTheta q z * qTheta q (x * n) * qTheta q (z * n)
  let R : ℂ → ℂ := fun x ↦
    x * qTheta q (-z / x) * qTheta q (-x * z * n) * qTheta q (-n) * qTheta q (-1)
  have hL_diff : DifferentiableOn ℂ L {0}ᶜ := by
    intro x hx
    have hx' : x ≠ 0 := hx
    have h1 := ((differentiableOn_qTheta hq1).differentiableAt
      (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hx'))).comp x differentiableAt_id.neg
    have h2 := ((differentiableOn_qTheta hq1).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero (neg_ne_zero.mpr hx') hn))).comp
        x ((differentiableAt_id.neg).mul_const n)
    have h3 := (differentiableOn_qTheta hq1).differentiableAt (isOpen_compl_singleton.mem_nhds hx')
    have h4 := ((differentiableOn_qTheta hq1).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hx' hn))).comp x
        (differentiableAt_id.mul_const n)
    exact ((((h1.mul_const _).mul h2).mul_const _).sub
      (((h3.mul_const _).mul h4).mul_const _)).differentiableWithinAt
  have hR_diff : DifferentiableOn ℂ R {0}ᶜ := by
    intro x hx
    have hx' : x ≠ 0 := hx
    have h1 : DifferentiableAt ℂ (fun w ↦ qTheta q (-z / w)) x :=
      ((differentiableOn_qTheta hq1).differentiableAt
        (isOpen_compl_singleton.mem_nhds (div_ne_zero (neg_ne_zero.mpr hz) hx'))).comp x
          ((differentiableAt_const (-z)).div differentiableAt_id hx')
    have h2 : DifferentiableAt ℂ (fun w ↦ qTheta q (-w * z * n)) x :=
      ((differentiableOn_qTheta hq1).differentiableAt
        (isOpen_compl_singleton.mem_nhds
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx') hz) hn))).comp x
            (((differentiableAt_id.neg).mul_const z).mul_const n)
    exact ((((differentiableAt_id.mul h1).mul h2).mul_const _).mul_const _).differentiableWithinAt
  have hL_mul : ∀ x ≠ 0, L (q * x) = (x ^ 2 * n)⁻¹ * L x := fun x hx ↦ by
    have hnx : x * n ≠ 0 := mul_ne_zero hx hn
    have hnx' : -x * n ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hx) hn
    dsimp only [L]
    rw [show -(q * x) * n = q * (-x * n) by ring, show -(q * x) = q * (-x) by ring,
      show (q * x) * n = q * (x * n) by ring,
      qTheta_mul_left hq1 hq_ne (neg_ne_zero.mpr hx),
      qTheta_mul_left hq1 hq_ne hnx',
      qTheta_mul_left hq1 hq_ne hx,
      qTheta_mul_left hq1 hq_ne hnx]
    field_simp [hx, hn]
  have hR_mul : ∀ x ≠ 0, R (q * x) = (x ^ 2 * n)⁻¹ * R x := fun x hx ↦ by
    dsimp only [R]
    have hzxq : -z / (q * x) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz) (mul_ne_zero hq_ne hx)
    have hinv : qTheta q (-z / (q * x)) = (z / (q * x)) * qTheta q (-z / x) := by
      have hmul := qTheta_mul_left hq1 hq_ne hzxq
      rw [show q * (-z / (q * x)) = -z / x by field_simp [hq_ne, hx]] at hmul
      have hsol : qTheta q (-z / (q * x)) = -(-z / (q * x)) * qTheta q (-z / x) := by
        rw [hmul]; field_simp [hz, hq_ne, hx]
      rw [hsol]; ring
    have hxzn : -x * z * n ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hz) hn
    rw [hinv, show -(q * x) * z * n = q * (-x * z * n) by ring,
      qTheta_mul_left hq1 hq_ne hxzn]
    field_simp [hx, hq_ne, hz, hn]
  have hL_zero : ∀ x ≠ 0, R x = 0 → L x = 0 := fun x hx hRx ↦ by
    have hqn : qTheta q (-n) ≠ 0 := qTheta_ne_zero hq1 hn_pow
    have hq1_ne : qTheta q (-1) ≠ 0 := qTheta_neg_one_ne_zero hq0 hq1
    dsimp only [R] at hRx
    rcases mul_eq_zero.mp hRx with hRx | h_one
    · rcases mul_eq_zero.mp hRx with hRx | h_n
      · rcases mul_eq_zero.mp hRx with hRx | h_xzn
        · rcases mul_eq_zero.mp hRx with rfl | h_zx
          · exact absurd rfl hx
          · have hnot : ¬ ∀ k : ℤ, -z / x ≠ q ^ k := fun h ↦ absurd h_zx (qTheta_ne_zero hq1 h)
            push Not at hnot
            obtain ⟨k, hk⟩ := hnot
            have hx_eq : x = -z * q ^ (-k) := by
              rw [zpow_neg]
              field_simp [hx, zpow_ne_zero k hq_ne] at hk ⊢
              linear_combination -hk
            have hmx : -x = q ^ (-k) * z := by rw [hx_eq]; ring
            have hpx : x = q ^ (-k) * (-z) := by rw [hx_eq]; ring
            have hmxn : -x * n = q ^ (-k) * (z * n) := by rw [hx_eq]; ring
            have hpxn : x * n = q ^ (-k) * (-(z * n)) := by rw [hx_eq]; ring
            dsimp only [L]
            rw [hmxn, hpxn, hmx, hpx,
              qTheta_zpow_mul hq1 hq_ne (-k) hz,
              qTheta_zpow_mul hq1 hq_ne (-k) (neg_ne_zero.mpr hz),
              qTheta_zpow_mul hq1 hq_ne (-k) (mul_ne_zero hz hn),
              qTheta_zpow_mul hq1 hq_ne (-k) (neg_ne_zero.mpr (mul_ne_zero hz hn))]
            have hneg_sq : ((-z) ^ (-(-k)) * (-(z * n)) ^ (-(-k))) =
                z ^ (-(-k)) * (z * n) ^ (-(-k)) := by
              rw [neg_neg, neg_eq_neg_one_mul z, neg_eq_neg_one_mul (z * n), mul_zpow, mul_zpow]
              have h11 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
                rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul, zpow_two,
                  neg_one_mul, neg_neg, one_zpow]
              calc ((-1 : ℂ) ^ k * z ^ k) * ((-1 : ℂ) ^ k * (z * n) ^ k)
                  = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (z ^ k * (z * n) ^ k) := by ring
                _ = z ^ k * (z * n) ^ k := by rw [h11, one_mul]
            have hzn : -z * n = -(z * n) := by ring
            have hqsq : q ^ (-(-k * (-k - 1) / 2)) * q ^ (-(-k * (-k - 1) / 2)) =
                (q ^ (-(-k * (-k - 1) / 2))) ^ 2 := (sq _).symm
            rw [hzn]
            calc (((-1 : ℂ) ^ (-k) * q ^ (-(-k * (-k - 1) / 2)) * z ^ (-(-k)) * qTheta q z) *
                  qTheta q (-z) *
                  ((-1 : ℂ) ^ (-k) * q ^ (-(-k * (-k - 1) / 2)) * (z * n) ^ (-(-k)) *
                    qTheta q (z * n)) * qTheta q (-(z * n))) -
                (((-1 : ℂ) ^ (-k) * q ^ (-(-k * (-k - 1) / 2)) * (-z) ^ (-(-k)) * qTheta q (-z)) *
                  qTheta q z *
                  ((-1 : ℂ) ^ (-k) * q ^ (-(-k * (-k - 1) / 2)) * (-(z * n)) ^ (-(-k)) *
                    qTheta q (-(z * n))) * qTheta q (z * n))
                = (((-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ (-k)) *
                    (q ^ (-(-k * (-k - 1) / 2)) * q ^ (-(-k * (-k - 1) / 2))) *
                    (z ^ (-(-k)) * (z * n) ^ (-(-k))) * qTheta q z * qTheta q (-z) *
                    qTheta q (z * n) * qTheta q (-(z * n))) -
                  (((-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ (-k)) *
                    (q ^ (-(-k * (-k - 1) / 2)) * q ^ (-(-k * (-k - 1) / 2))) *
                    ((-z) ^ (-(-k)) * (-(z * n)) ^ (-(-k))) * qTheta q z * qTheta q (-z) *
                    qTheta q (-(z * n)) * qTheta q (z * n)) := by ring
              _ = 0 := by rw [hneg_sq]; ring
        · have hnot : ¬ ∀ k : ℤ, -x * z * n ≠ q ^ k := fun h ↦ absurd h_xzn (qTheta_ne_zero hq1 h)
          push Not at hnot
          obtain ⟨k, hk⟩ := hnot
          have hzn : z * n ≠ 0 := mul_ne_zero hz hn
          have hmx : -x = q ^ k * (z * n)⁻¹ := by
            field_simp [hzn]; linear_combination hk
          have hpx : x = q ^ k * (-(z * n)⁻¹) := by
            field_simp [hzn]; linear_combination -hk
          have hmxn : -x * n = q ^ k * z⁻¹ := by
            field_simp [hz]; linear_combination hk
          have hpxn : x * n = q ^ k * (-z⁻¹) := by
            field_simp [hz]; linear_combination -hk
          have hinv_zn : (-(z * n))⁻¹ = -(z * n)⁻¹ := inv_neg
          have hinv_z : (-z)⁻¹ = -z⁻¹ := inv_neg
          dsimp only [L]
          rw [hmxn, hpxn, hmx, hpx,
            qTheta_zpow_mul hq1 hq_ne k (inv_ne_zero hzn),
            qTheta_zpow_mul hq1 hq_ne k (neg_ne_zero.mpr (inv_ne_zero hzn)),
            qTheta_zpow_mul hq1 hq_ne k (inv_ne_zero hz),
            qTheta_zpow_mul hq1 hq_ne k (neg_ne_zero.mpr (inv_ne_zero hz)),
            qTheta_inv hq1 hzn, ← hinv_zn, qTheta_inv hq1 (neg_ne_zero.mpr hzn),
            qTheta_inv hq1 hz, ← hinv_z, qTheta_inv hq1 (neg_ne_zero.mpr hz),
            hinv_zn, hinv_z]
          have hneg_sq : ((-(z * n)⁻¹) ^ (-k) * (-z⁻¹) ^ (-k)) = (z * n)⁻¹ ^ (-k) * z⁻¹ ^ (-k) := by
            rw [neg_eq_neg_one_mul (z * n)⁻¹, neg_eq_neg_one_mul z⁻¹, mul_zpow, mul_zpow]
            have h11 : (-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ (-k) = 1 := by
              rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul, zpow_two,
                neg_one_mul, neg_neg, one_zpow]
            calc ((-1 : ℂ) ^ (-k) * (z * n)⁻¹ ^ (-k)) * ((-1 : ℂ) ^ (-k) * z⁻¹ ^ (-k))
                = ((-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ (-k)) * ((z * n)⁻¹ ^ (-k) * z⁻¹ ^ (-k)) := by ring
              _ = (z * n)⁻¹ ^ (-k) * z⁻¹ ^ (-k) := by rw [h11, one_mul]
          have hzn_eq : -z * n = -(z * n) := by ring
          rw [hzn_eq]
          calc (((-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * (z * n)⁻¹ ^ (-k) *
                  (-(z * n)⁻¹ * qTheta q (z * n))) * qTheta q (-z) *
                  ((-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * z⁻¹ ^ (-k) *
                    (-z⁻¹ * qTheta q z)) * qTheta q (-(z * n))) -
              (((-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * (-(z * n)⁻¹) ^ (-k) *
                  (-( -(z * n)⁻¹) * qTheta q (-(z * n)))) * qTheta q z *
                  ((-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * (-z⁻¹) ^ (-k) *
                    (-(-z⁻¹) * qTheta q (-z))) * qTheta q (z * n))
              = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k *
                  (q ^ (-(k * (k - 1) / 2)) * q ^ (-(k * (k - 1) / 2))) *
                  ((z * n)⁻¹ ^ (-k) * z⁻¹ ^ (-k)) * (z * n)⁻¹ * z⁻¹ *
                  qTheta q (z * n) * qTheta q (-z) * qTheta q z * qTheta q (-(z * n))) -
                ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k *
                  (q ^ (-(k * (k - 1) / 2)) * q ^ (-(k * (k - 1) / 2))) *
                  ((-(z * n)⁻¹) ^ (-k) * (-z⁻¹) ^ (-k)) * (z * n)⁻¹ * z⁻¹ *
                  qTheta q (-(z * n)) * qTheta q z * qTheta q (-z) * qTheta q (z * n)) := by ring
            _ = 0 := by rw [hneg_sq]; ring
      · exact absurd h_n hqn
    · exact absurd h_one hq1_ne
  have hR_deriv_ne : ∀ x ≠ 0, R x = 0 → deriv R x ≠ 0 := fun x hx hRx ↦ by
    have hqn : qTheta q (-n) ≠ 0 := qTheta_ne_zero hq1 hn_pow
    have hq1_ne : qTheta q (-1) ≠ 0 := qTheta_neg_one_ne_zero hq0 hq1
    dsimp only [R] at hRx
    rcases mul_eq_zero.mp hRx with hRx | h_one
    · rcases mul_eq_zero.mp hRx with hRx | h_n
      · rcases mul_eq_zero.mp hRx with hRx | h_xzn
        · rcases mul_eq_zero.mp hRx with rfl | h_zx
          · exact absurd rfl hx
          · have hnot : ¬ ∀ k : ℤ, -z / x ≠ q ^ k := fun h ↦ absurd h_zx (qTheta_ne_zero hq1 h)
            push Not at hnot
            obtain ⟨k, hk⟩ := hnot
            have hxzn_ne : qTheta q (-x * z * n) ≠ 0 := by
              refine qTheta_ne_zero hq1 fun m hm ↦ hz2n_pow (k + m) ?_
              rw [zpow_add₀ hq_ne, ← hk, ← hm]
              field_simp [hx]
            let P : ℂ → ℂ := fun w ↦ w * qTheta q (-w * z * n) * qTheta q (-n) * qTheta q (-1)
            have hP_diff : DifferentiableAt ℂ P x := by
              have h2 : DifferentiableAt ℂ (fun w ↦ qTheta q (-w * z * n)) x :=
                ((differentiableOn_qTheta hq1).differentiableAt (isOpen_compl_singleton.mem_nhds
                  (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hz) hn))).comp x
                    (((differentiableAt_id.neg).mul_const z).mul_const n)
              exact ((differentiableAt_id.mul h2).mul_const _).mul_const _
            have hP_ne : P x ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero hx hxzn_ne) hqn) hq1_ne
            have hQ_deriv : HasDerivAt (fun w ↦ qTheta q (-z / w))
                (deriv (qTheta q) (q ^ k) * (z / x ^ 2)) x := by
              have hd_inner : HasDerivAt (fun w ↦ -z / w) (z / x ^ 2) x := by
                have h := ((hasDerivAt_id x).inv hx).const_mul (-z)
                refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
                  |>.congr_deriv ?_
                · simp [div_eq_mul_inv]
                · simp only [id_eq]; field_simp [hx]
              have hq_diff : DifferentiableAt ℂ (qTheta q) (-z / x) :=
                (differentiableOn_qTheta hq1).differentiableAt
                  (isOpen_compl_singleton.mem_nhds (div_ne_zero (neg_ne_zero.mpr hz) hx))
              exact (hq_diff.hasDerivAt.comp x hd_inner).congr_deriv (by rw [hk])
            have hmul : HasDerivAt R (deriv P x * qTheta q (-z / x) +
                P x * (deriv (qTheta q) (q ^ k) * (z / x ^ 2))) x :=
              (hP_diff.hasDerivAt.mul hQ_deriv).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun w ↦ by dsimp only [R, Pi.mul_apply, P]; ring)
            rw [h_zx, mul_zero, zero_add] at hmul
            rw [hmul.deriv]
            exact mul_ne_zero hP_ne (mul_ne_zero (deriv_qTheta_zpow_ne_zero hq1 hq_ne k)
              (div_ne_zero hz (pow_ne_zero 2 hx)))
        · have hnot : ¬ ∀ k : ℤ, -x * z * n ≠ q ^ k := fun h ↦ absurd h_xzn (qTheta_ne_zero hq1 h)
          push Not at hnot
          obtain ⟨k, hk⟩ := hnot
          have hzx_ne : qTheta q (-z / x) ≠ 0 := by
            refine qTheta_ne_zero hq1 fun m hm ↦ hz2n_pow (k + m) ?_
            rw [zpow_add₀ hq_ne, ← hk, ← hm]
            field_simp [hx]
          let P : ℂ → ℂ := fun w ↦ w * qTheta q (-z / w) * qTheta q (-n) * qTheta q (-1)
          have hP_diff : DifferentiableAt ℂ P x := by
            have h1 : DifferentiableAt ℂ (fun w ↦ qTheta q (-z / w)) x :=
              ((differentiableOn_qTheta hq1).differentiableAt
                (isOpen_compl_singleton.mem_nhds (div_ne_zero (neg_ne_zero.mpr hz) hx))).comp x
                  ((differentiableAt_const (-z)).div differentiableAt_id hx)
            exact ((differentiableAt_id.mul h1).mul_const _).mul_const _
          have hP_ne : P x ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hx hzx_ne) hqn) hq1_ne
          have hQ_deriv : HasDerivAt (fun w ↦ qTheta q (-w * z * n))
              (deriv (qTheta q) (q ^ k) * (-z * n)) x := by
            have hd_inner : HasDerivAt (fun w ↦ -w * z * n) (-z * n) x := by
              have h := ((hasDerivAt_id x).neg.mul_const z).mul_const n
              simpa using h
            have hq_diff : DifferentiableAt ℂ (qTheta q) (-x * z * n) :=
              (differentiableOn_qTheta hq1).differentiableAt (isOpen_compl_singleton.mem_nhds
                (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hz) hn))
            exact (hq_diff.hasDerivAt.comp x hd_inner).congr_deriv (by rw [hk])
          have hmul : HasDerivAt R (deriv P x * qTheta q (-x * z * n) +
              P x * (deriv (qTheta q) (q ^ k) * (-z * n))) x :=
            (hP_diff.hasDerivAt.mul hQ_deriv).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun w ↦ by dsimp only [R, Pi.mul_apply, P]; ring)
          rw [h_xzn, mul_zero, zero_add] at hmul
          rw [hmul.deriv]
          exact mul_ne_zero hP_ne (mul_ne_zero (deriv_qTheta_zpow_ne_zero hq1 hq_ne k)
            (mul_ne_zero (neg_ne_zero.mpr hz) hn))
      · exact absurd h_n hqn
    · exact absurd h_one hq1_ne
  let H : ℂ → ℂ := fun x ↦ if R x ≠ 0 then L x / R x else deriv L x / deriv R x
  have hH_diff : DifferentiableOn ℂ H {0}ᶜ := fun x hx ↦ by
    have hx' : x ≠ 0 := hx
    by_cases hRx : R x = 0
    · have hLx : L x = 0 := hL_zero x hx' hRx
      have hdR : deriv R x ≠ 0 := hR_deriv_ne x hx' hRx
      have hR_at : HasDerivAt R (deriv R x) x :=
        (hR_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx')).hasDerivAt
      have h_ten : Filter.Tendsto (fun w ↦ (R w - R x) / (w - x)) (nhdsWithin x {x}ᶜ)
          (nhds (deriv R x)) :=
        (hasDerivAt_iff_tendsto_slope.mp hR_at).congr fun w ↦ slope_def_field R x w
      have h_ne_ev : ∀ᶠ w in nhdsWithin x {x}ᶜ, R w ≠ 0 := by
        filter_upwards [h_ten.eventually_ne hdR, self_mem_nhdsWithin] with w hw _ hRw
        simp only [hRw, hRx, sub_self, zero_div, ne_eq, not_true_eq_false] at hw
      have h_eq_ev : H =ᶠ[nhds x] fun w ↦ dslope L x w / dslope R x w := by
        rw [eventually_nhdsWithin_iff] at h_ne_ev
        filter_upwards [h_ne_ev] with w hw
        by_cases hwx : w = x
        · subst hwx; simp [H, hRx, dslope_same]
        · have hRw : R w ≠ 0 := hw hwx
          simp only [H, hRw, ↓reduceIte, ne_eq, not_false_eq_true]
          rw [dslope_of_ne _ hwx, dslope_of_ne _ hwx, slope_def_field, slope_def_field, hLx, hRx,
            sub_zero, sub_zero]
          field_simp [sub_ne_zero.mpr hwx]
      have hdL_diff : DifferentiableAt ℂ (dslope L x) x :=
        ((Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds hx')).mpr
          hL_diff).differentiableAt (isOpen_compl_singleton.mem_nhds hx')
      have hdR_diff : DifferentiableAt ℂ (dslope R x) x :=
        ((Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds hx')).mpr
          hR_diff).differentiableAt (isOpen_compl_singleton.mem_nhds hx')
      have hdR_val : dslope R x x ≠ 0 := by simpa [dslope_same] using hdR
      exact ((hdL_diff.div hdR_diff hdR_val).congr_of_eventuallyEq h_eq_ev).differentiableWithinAt
    · have hR_cont : ContinuousAt R x :=
        (hR_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx')).continuousAt
      have h_ne_ev : ∀ᶠ w in nhds x, R w ≠ 0 := hR_cont.eventually_ne hRx
      have h_eq_ev : H =ᶠ[nhds x] fun w ↦ L w / R w := by
        filter_upwards [h_ne_ev] with w hw
        simp [H, hw]
      have hL_at := hL_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx')
      have hR_at := hR_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx')
      exact ((hL_at.div hR_at hRx).congr_of_eventuallyEq h_eq_ev).differentiableWithinAt
  have hH_per : ∀ x ≠ 0, H (q * x) = H x := fun x hx ↦ by
    have hqx : q * x ≠ 0 := mul_ne_zero hq_ne hx
    have hfac : (x ^ 2 * n)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) hn)
    by_cases hRx : R x = 0
    · have h_cont_x : ContinuousAt H x :=
        (hH_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx)).continuousAt
      have h_cont_qx : ContinuousAt H (q * x) :=
        (hH_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hqx)).continuousAt
      have hR_at : HasDerivAt R (deriv R x) x :=
        (hR_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hx)).hasDerivAt
      have h_ten : Filter.Tendsto (fun w ↦ (R w - R x) / (w - x)) (nhdsWithin x {x}ᶜ)
          (nhds (deriv R x)) :=
        (hasDerivAt_iff_tendsto_slope.mp hR_at).congr fun w ↦ slope_def_field R x w
      have h_ne_ev : ∀ᶠ w in nhdsWithin x {x}ᶜ, R w ≠ 0 ∧ w ≠ 0 := by
        filter_upwards [h_ten.eventually_ne (hR_deriv_ne x hx hRx),
          nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hx)] with w hw hw0
        refine ⟨fun hRw ↦ ?_, hw0⟩
        simp only [hRw, hRx, sub_self, zero_div, ne_eq, not_true_eq_false] at hw
      have h_eq_ev : (fun w ↦ H (q * w)) =ᶠ[nhdsWithin x {x}ᶜ] H := by
        filter_upwards [h_ne_ev] with w ⟨hRw, hw0⟩
        have hfacw : (w ^ 2 * n)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hw0) hn)
        have hRqw : R (q * w) ≠ 0 := by rw [hR_mul w hw0]; exact mul_ne_zero hfacw hRw
        simp only [H, hRqw, hRw, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [hL_mul w hw0, hR_mul w hw0]
        field_simp [hfacw, hRw]
      have h_tend1 : Filter.Tendsto (fun w ↦ H (q * w)) (nhdsWithin x {x}ᶜ) (nhds (H (q * x))) :=
        h_cont_qx.tendsto.comp ((continuous_const_mul q).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
      have h_tend2 : Filter.Tendsto H (nhdsWithin x {x}ᶜ) (nhds (H x)) :=
        h_cont_x.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique h_tend1 (h_tend2.congr' h_eq_ev.symm)
    · have hRqx : R (q * x) ≠ 0 := by rw [hR_mul x hx]; exact mul_ne_zero hfac hRx
      simp only [H, hRqx, hRx, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [hL_mul x hx, hR_mul x hx]
      field_simp [hfac, hRx]
  have hR1 : R 1 ≠ 0 := by
    dsimp only [R]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero ?_) ?_) ?_) ?_
    · simpa using qTheta_ne_zero hq1 hz_pow1
    · simpa [mul_assoc] using qTheta_ne_zero hq1 hz_pow2
    · exact qTheta_ne_zero hq1 hn_pow
    · exact qTheta_neg_one_ne_zero hq0 hq1
  have hH1 : H 1 = 1 := by
    have hLR1 : L 1 = R 1 := by
      dsimp only [L, R]
      rw [qTheta_one, zero_mul, zero_mul, zero_mul, sub_zero, one_mul, div_one, neg_one_mul,
        show -z * n = -(z * n) by ring, show (-1 : ℂ) * z * n = -(z * n) by ring]
      ring
    simp only [H, hR1, ↓reduceIte, ne_eq, not_false_eq_true, hLR1, div_self hR1]
  intro x hx
  have hHx : H x = 1 := by
    rw [const_of_differentiableOn_mul_eq hq0 hq1 hH_diff hH_per hx one_ne_zero, hH1]
  by_cases hRx : R x = 0
  · change L x = R x
    rw [hL_zero x hx hRx, hRx]
  · simp only [H, hRx, ↓reduceIte, ne_eq, not_false_eq_true] at hHx
    exact (div_eq_one_iff_eq hRx).mp hHx

private lemma qTheta_four_term {q x z n : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hx : x ≠ 0) (hz : z ≠ 0) (hn : n ≠ 0) :
    qTheta q (-x) * qTheta q (-z) * qTheta q (-x * n) * qTheta q (-z * n) -
      qTheta q x * qTheta q z * qTheta q (x * n) * qTheta q (z * n) =
    x * qTheta q (-z / x) * qTheta q (-x * z * n) * qTheta q (-n) * qTheta q (-1) := by
  have h_drop_z : ∀ n' : ℂ, n' ≠ 0 → (∀ k : ℤ, -n' ≠ q ^ k) → ∀ z' ≠ 0,
      qTheta q (-x) * qTheta q (-z') * qTheta q (-x * n') * qTheta q (-z' * n') -
        qTheta q x * qTheta q z' * qTheta q (x * n') * qTheta q (z' * n') =
      x * qTheta q (-z' / x) * qTheta q (-x * z' * n') * qTheta q (-n') * qTheta q (-1) := by
    intro n' hn' hn'_pow z' hz'
    let S : Set ℂ :=
      (⋃ k : ℤ, {-q ^ k}) ∪ (⋃ k : ℤ, {-q ^ k / n'}) ∪
        (⋃ k : ℤ, {w : ℂ | w ^ 2 = q ^ k / n'})
    have hS_cnt : S.Countable := by
      refine ((Set.countable_iUnion fun k ↦ Set.countable_singleton _).union
        (Set.countable_iUnion fun k ↦ Set.countable_singleton _)).union
        (Set.countable_iUnion fun k ↦ ?_)
      have hfin : {w : ℂ | w ^ 2 = q ^ k / n'}.Finite := by
        by_cases hne : ∃ w₀ : ℂ, w₀ ^ 2 = q ^ k / n'
        · obtain ⟨w₀, hw₀⟩ := hne
          refine (Set.Finite.insert w₀ (Set.finite_singleton (-w₀))).subset fun w hw ↦ ?_
          have hsq : w ^ 2 = w₀ ^ 2 := hw.trans hw₀.symm
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        · push Not at hne
          have hempty : {w : ℂ | w ^ 2 = q ^ k / n'} = ∅ := Set.eq_empty_of_forall_notMem hne
          rw [hempty]; exact Set.finite_empty
      exact hfin.countable
    have h_dense : Dense (Sᶜ) := hS_cnt.dense_compl ℂ
    let Lz : ℂ → ℂ := fun w ↦
      qTheta q (-x) * qTheta q (-w) * qTheta q (-x * n') * qTheta q (-w * n') -
        qTheta q x * qTheta q w * qTheta q (x * n') * qTheta q (w * n')
    let Rz : ℂ → ℂ := fun w ↦
      x * qTheta q (-w / x) * qTheta q (-x * w * n') * qTheta q (-n') * qTheta q (-1)
    have hLz_cont : ContinuousOn Lz {0}ᶜ := fun w hw ↦ by
      have hw' : w ≠ 0 := hw
      have hθ := (differentiableOn_qTheta hq1).continuousOn
      have h1 : ContinuousAt (fun u ↦ qTheta q (-u)) w :=
        ContinuousAt.comp (f := fun u : ℂ ↦ -u) (g := qTheta q)
          (hθ.continuousAt (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hw')))
          continuousAt_id.neg
      have h2 : ContinuousAt (fun u ↦ qTheta q (-u * n')) w :=
        ContinuousAt.comp (f := fun u : ℂ ↦ -u * n') (g := qTheta q)
          (hθ.continuousAt
            (isOpen_compl_singleton.mem_nhds (mul_ne_zero (neg_ne_zero.mpr hw') hn')))
          (continuousAt_id.neg.mul continuousAt_const)
      have h3 : ContinuousAt (qTheta q) w := hθ.continuousAt (isOpen_compl_singleton.mem_nhds hw')
      have h4 : ContinuousAt (fun u ↦ qTheta q (u * n')) w :=
        ContinuousAt.comp (f := fun u : ℂ ↦ u * n') (g := qTheta q)
          (hθ.continuousAt (isOpen_compl_singleton.mem_nhds (mul_ne_zero hw' hn')))
          (continuousAt_id.mul continuousAt_const)
      exact ((((continuousAt_const.mul h1).mul continuousAt_const).mul h2).sub
        (((continuousAt_const.mul h3).mul continuousAt_const).mul h4)).continuousWithinAt
    have hRz_cont : ContinuousOn Rz {0}ᶜ := fun w hw ↦ by
      have hw' : w ≠ 0 := hw
      have hθ := (differentiableOn_qTheta hq1).continuousOn
      have h1 : ContinuousAt (fun u ↦ qTheta q (-u / x)) w :=
        ContinuousAt.comp (f := fun u : ℂ ↦ -u / x) (g := qTheta q)
          (hθ.continuousAt (isOpen_compl_singleton.mem_nhds
            (div_ne_zero (neg_ne_zero.mpr hw') hx)))
          (continuousAt_id.neg.div_const x)
      have h2 : ContinuousAt (fun u ↦ qTheta q (-x * u * n')) w :=
        ContinuousAt.comp (f := fun u : ℂ ↦ -x * u * n') (g := qTheta q)
          (hθ.continuousAt (isOpen_compl_singleton.mem_nhds
            (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hw') hn')))
          ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
      exact ((((continuousAt_const.mul h1).mul h2).mul continuousAt_const).mul
        continuousAt_const).continuousWithinAt
    have h_eq_on : Set.EqOn Lz Rz ({0}ᶜ ∩ Sᶜ) := fun w ⟨hw0, hwS⟩ ↦ by
      have h1 : ∀ k : ℤ, -w ≠ q ^ k := fun k hk ↦ hwS (Or.inl (Or.inl
        (Set.mem_iUnion.mpr ⟨k, by simp [neg_eq_iff_eq_neg.mp hk]⟩)))
      have h2 : ∀ k : ℤ, -(w * n') ≠ q ^ k := fun k hk ↦ hwS (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨k, by
          have : w = -q ^ k / n' := by rw [← hk]; field_simp [hn']
          simp [this]⟩)))
      have h3 : ∀ k : ℤ, w ^ 2 * n' ≠ q ^ k := fun k hk ↦ hwS (Or.inr
        (Set.mem_iUnion.mpr ⟨k, by
          change w ^ 2 = q ^ k / n'; rw [← hk]; field_simp [hn']⟩))
      exact qTheta_four_term_good hq0 hq1 hw0 hn' hn'_pow h1 h2 h3 x hx
    exact h_eq_on.of_subset_closure hLz_cont hRz_cont Set.inter_subset_left
      (h_dense.open_subset_closure_inter isOpen_compl_singleton) hz'
  let Sn : Set ℂ := ⋃ k : ℤ, {-q ^ k}
  have hSn_cnt : Sn.Countable := Set.countable_iUnion fun k ↦ Set.countable_singleton _
  have h_dense_n : Dense (Snᶜ) := hSn_cnt.dense_compl ℂ
  let Ln : ℂ → ℂ := fun w ↦
    qTheta q (-x) * qTheta q (-z) * qTheta q (-x * w) * qTheta q (-z * w) -
      qTheta q x * qTheta q z * qTheta q (x * w) * qTheta q (z * w)
  let Rn : ℂ → ℂ := fun w ↦
    x * qTheta q (-z / x) * qTheta q (-x * z * w) * qTheta q (-w) * qTheta q (-1)
  have hLn_cont : ContinuousOn Ln {0}ᶜ := fun w hw ↦ by
    have hw' : w ≠ 0 := hw
    have hθ := (differentiableOn_qTheta hq1).continuousOn
    have h1 : ContinuousAt (fun u ↦ qTheta q (-x * u)) w :=
      ContinuousAt.comp (f := fun u : ℂ ↦ -x * u) (g := qTheta q)
        (hθ.continuousAt (isOpen_compl_singleton.mem_nhds
          (mul_ne_zero (neg_ne_zero.mpr hx) hw')))
        (continuousAt_const.mul continuousAt_id)
    have h2 : ContinuousAt (fun u ↦ qTheta q (-z * u)) w :=
      ContinuousAt.comp (f := fun u : ℂ ↦ -z * u) (g := qTheta q)
        (hθ.continuousAt (isOpen_compl_singleton.mem_nhds
          (mul_ne_zero (neg_ne_zero.mpr hz) hw')))
        (continuousAt_const.mul continuousAt_id)
    have h3 : ContinuousAt (fun u ↦ qTheta q (x * u)) w :=
      ContinuousAt.comp (f := fun u : ℂ ↦ x * u) (g := qTheta q)
        (hθ.continuousAt (isOpen_compl_singleton.mem_nhds
          (mul_ne_zero hx hw')))
        (continuousAt_const.mul continuousAt_id)
    have h4 : ContinuousAt (fun u ↦ qTheta q (z * u)) w :=
      ContinuousAt.comp (f := fun u : ℂ ↦ z * u) (g := qTheta q)
        (hθ.continuousAt (isOpen_compl_singleton.mem_nhds
          (mul_ne_zero hz hw')))
        (continuousAt_const.mul continuousAt_id)
    exact ((((continuousAt_const.mul h1).mul h2)).sub
      (((continuousAt_const.mul h3).mul h4))).continuousWithinAt
  have hRn_cont : ContinuousOn Rn {0}ᶜ := fun w hw ↦ by
    have hw' : w ≠ 0 := hw
    have hθ := (differentiableOn_qTheta hq1).continuousOn
    have h1 : ContinuousAt (fun u ↦ qTheta q (-x * z * u)) w :=
      ContinuousAt.comp (f := fun u : ℂ ↦ -x * z * u) (g := qTheta q)
        (hθ.continuousAt (isOpen_compl_singleton.mem_nhds
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hz) hw')))
        (continuousAt_const.mul continuousAt_id)
    have h2 : ContinuousAt (fun u ↦ qTheta q (-u)) w :=
      ContinuousAt.comp (f := fun u : ℂ ↦ -u) (g := qTheta q)
        (hθ.continuousAt (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hw')))
        continuousAt_id.neg
    exact ((((continuousAt_const.mul h1).mul h2).mul continuousAt_const)).continuousWithinAt
  have h_eq_on_n : Set.EqOn Ln Rn ({0}ᶜ ∩ Snᶜ) := fun w ⟨hw0, hwS⟩ ↦ by
    have h1 : ∀ k : ℤ, -w ≠ q ^ k := fun k hk ↦ hwS (Set.mem_iUnion.mpr ⟨k, by
      simp [neg_eq_iff_eq_neg.mp hk]⟩)
    exact h_drop_z w hw0 h1 z hz
  exact h_eq_on_n.of_subset_closure hLn_cont hRn_cont Set.inter_subset_left
    (h_dense_n.open_subset_closure_inter isOpen_compl_singleton) hn

/-- **Lemma 2.1, part (iii)** (Adiga et al. 1985):
for `‖x * y‖ < 1`, `x * y = z * w`, `x ≠ 0`, `n ≠ 0`,
`f(x,y) f(z,w) f(xn,y/n) f(zn,w/n) - f(-x,-y) f(-z,-w) f(-xn,-y/n) f(-zn,-w/n) =`
`2 x f(z/x, xw) f(w/(xn), xzn) f(n, xy/n) ψ(xy)`. -/
theorem lemmaA_iii {x y z w n : ℂ} (hxy : ‖x * y‖ < 1) (hzw : x * y = z * w)
    (hx : x ≠ 0) (hn : n ≠ 0) :
    ramanujanF x y * ramanujanF z w * ramanujanF (x * n) (y / n) * ramanujanF (z * n) (w / n) -
      ramanujanF (-x) (-y) * ramanujanF (-z) (-w) * ramanujanF (-x * n) (-y / n) *
        ramanujanF (-z * n) (-w / n) =
      2 * x * ramanujanF (z / x) (x * w) * ramanujanF (w / (x * n)) (x * z * n) *
        ramanujanF n (x * y / n) * psi (x * y) := by
  by_cases hq0 : x * y = 0
  · have hy : y = 0 := (mul_eq_zero.mp hq0).resolve_left hx
    subst hy
    have hzw0 : z * w = 0 := hzw.symm.trans (mul_zero x)
    have hpsi0 : psi (0 : ℂ) = 1 := by
      rw [psi_eq_tsum (by norm_num), tsum_eq_single 0]
      · simp
      · intro k hk
        have hpos : 0 < k * (k + 1) / 2 :=
          Nat.div_pos (by nlinarith [Nat.pos_of_ne_zero hk]) (by decide)
        exact zero_pow hpos.ne'
    rcases mul_eq_zero.mp hzw0 with rfl | rfl
    · simp only [mul_zero, zero_mul, zero_div, neg_zero, ramanujanF_zero_left,
        ramanujanF_zero_right, hpsi0, mul_one]
      field_simp [hx, hn]
      ring
    · rw [show (-x * n) = (-x) * n by ring, show (-z * n) = (-z) * n by ring]
      simp only [mul_zero, zero_div, neg_zero, ramanujanF_zero_left,
        ramanujanF_zero_right, hpsi0, mul_one]
      field_simp [hx, hn]
      ring
  · set q := x * y
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hz : z ≠ 0 := left_ne_zero_of_mul (hzw ▸ hq0)
    have hy_eq : y = q / x := by field_simp [hx]; ring
    have hw_eq : w = q / z := by field_simp [hz]; rw [hzw]; ring
    have h1 : ramanujanF x y = qPochhammerInf q q * qTheta q (-x) := by
      rw [hy_eq, ramanujanF_eq_qPochhammerInf_mul_qTheta hxy hx]
    have h2 : ramanujanF z w = qPochhammerInf q q * qTheta q (-z) := by
      rw [hw_eq, ramanujanF_eq_qPochhammerInf_mul_qTheta hxy hz]
    have h3 : ramanujanF (x * n) (y / n) = qPochhammerInf q q * qTheta q (-x * n) := by
      have h : y / n = q / (x * n) := by rw [hy_eq]; field_simp [hx, hn]
      rw [h, ramanujanF_eq_qPochhammerInf_mul_qTheta hxy (mul_ne_zero hx hn), neg_mul]
    have h4 : ramanujanF (z * n) (w / n) = qPochhammerInf q q * qTheta q (-z * n) := by
      have h : w / n = q / (z * n) := by rw [hw_eq]; field_simp [hz, hn]
      rw [h, ramanujanF_eq_qPochhammerInf_mul_qTheta hxy (mul_ne_zero hz hn), neg_mul]
    have h5 : ramanujanF (-x) (-y) = qPochhammerInf q q * qTheta q x := by
      have h : -y = q / (-x) := by rw [hy_eq]; field_simp [hx]
      simpa [neg_neg] using
        (congrArg (ramanujanF (-x)) h).trans (ramanujanF_eq_qPochhammerInf_mul_qTheta hxy
          (neg_ne_zero.mpr hx))
    have h6 : ramanujanF (-z) (-w) = qPochhammerInf q q * qTheta q z := by
      have h : -w = q / (-z) := by rw [hw_eq]; field_simp [hz]
      simpa [neg_neg] using
        (congrArg (ramanujanF (-z)) h).trans (ramanujanF_eq_qPochhammerInf_mul_qTheta hxy
          (neg_ne_zero.mpr hz))
    have h7 : ramanujanF (-x * n) (-y / n) = qPochhammerInf q q * qTheta q (x * n) := by
      have h : -y / n = q / (-x * n) := by rw [hy_eq]; field_simp [hx, hn]
      simpa [show -(-x * n) = x * n by ring] using
        (congrArg (ramanujanF (-x * n)) h).trans
          (ramanujanF_eq_qPochhammerInf_mul_qTheta hxy (mul_ne_zero (neg_ne_zero.mpr hx) hn))
    have h8 : ramanujanF (-z * n) (-w / n) = qPochhammerInf q q * qTheta q (z * n) := by
      have h : -w / n = q / (-z * n) := by rw [hw_eq]; field_simp [hz, hn]
      simpa [show -(-z * n) = z * n by ring] using
        (congrArg (ramanujanF (-z * n)) h).trans
          (ramanujanF_eq_qPochhammerInf_mul_qTheta hxy (mul_ne_zero (neg_ne_zero.mpr hz) hn))
    have h9 : ramanujanF (z / x) (x * w) = qPochhammerInf q q * qTheta q (-z / x) := by
      have h : x * w = q / (z / x) := by rw [hw_eq]; field_simp [hx, hz]
      simpa [neg_div] using (congrArg (ramanujanF (z / x)) h).trans
        (ramanujanF_eq_qPochhammerInf_mul_qTheta hxy (div_ne_zero hz hx))
    have h10 : ramanujanF (w / (x * n)) (x * z * n) =
        qPochhammerInf q q * qTheta q (-x * z * n) := by
      have h : w / (x * n) = q / (x * z * n) := by rw [hw_eq]; field_simp [hx, hz, hn]
      rw [ramanujanF_comm, h,
        ramanujanF_eq_qPochhammerInf_mul_qTheta hxy (mul_ne_zero (mul_ne_zero hx hz) hn),
        neg_mul, neg_mul]
    have h11 : ramanujanF n (x * y / n) = qPochhammerInf q q * qTheta q (-n) :=
      ramanujanF_eq_qPochhammerInf_mul_qTheta hxy hn
    have h12 : 2 * psi q = qPochhammerInf q q * qTheta q (-1) := by
      rw [← ramanujanF_one_left hxy]
      simpa using ramanujanF_eq_qPochhammerInf_mul_qTheta hxy one_ne_zero
    have hθ := qTheta_four_term hq_pos hxy hx hz hn
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      show 2 * x * (qPochhammerInf q q * qTheta q (-z / x)) *
          (qPochhammerInf q q * qTheta q (-x * z * n)) *
          (qPochhammerInf q q * qTheta q (-n)) * psi q =
        x * (qPochhammerInf q q * qTheta q (-z / x)) *
          (qPochhammerInf q q * qTheta q (-x * z * n)) *
          (qPochhammerInf q q * qTheta q (-n)) * (2 * psi q) by ring,
      h12]
    linear_combination qPochhammerInf q q ^ 4 * hθ

/-! ### Repaired Lemma 2.2 (`\eqref{2.1}`–`\eqref{2.4}`) -/

private lemma norm_pow_lt_one_add {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

/-- **Lemma 2.2, equation `\eqref{2.1}` (repaired with `x * y = q ^ 10`)**:
for `‖q‖ < 1`, `x * y = q ^ 10`, and `f(x, y) ≠ 0`,
`φ(q⁵) / φ(-q⁵) + f(-x, -y) / f(x, y) = 2 f(x q⁵, y q⁵)² / (φ(-q⁵) f(x, y))`. -/
theorem lemma22_i {q x y : ℂ} (hq : ‖q‖ < 1) (hxy : x * y = q ^ 10)
    (hf : ramanujanF x y ≠ 0) :
    phi (q ^ 5) / phi (-(q ^ 5)) + ramanujanF (-x) (-y) / ramanujanF x y =
      2 * ramanujanF (x * q ^ 5) (y * q ^ 5) ^ 2 / (phi (-(q ^ 5)) * ramanujanF x y) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_add hq (by decide : 5 ≠ 0)
  have hq10 : ‖x * y‖ < 1 := hxy ▸ norm_pow_lt_one_add hq (by decide : 10 ≠ 0)
  have hzw : x * y = q ^ 5 * q ^ 5 := by rw [hxy]; ring
  have hA := lemmaA_i hq10 hzw
  rw [← phi_def (q ^ 5), ← phi_def (-(q ^ 5))] at hA
  have hne : phi (-(q ^ 5)) ≠ 0 := phi_neg_ne_zero hq5
  rw [div_add_div _ _ hne hf, div_eq_div_iff (mul_ne_zero hne hf) (mul_ne_zero hne hf)]
  linear_combination (phi (-(q ^ 5)) * ramanujanF x y) * hA

/-- **Lemma 2.2, equation `\eqref{2.2}` (repaired with `x * y = q ^ 10` and `q ≠ 0`)**:
for `‖q‖ < 1`, `q ≠ 0`, `x * y = q ^ 10`, and `f(x, y) ≠ 0`,
`φ(q⁵) / φ(-q⁵) - f(-x, -y) / f(x, y) = 2 x f(y / q⁵, x q¹⁵)² / (φ(-q⁵) f(x, y))`. -/
theorem lemma22_ii {q x y : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hxy : x * y = q ^ 10)
    (hf : ramanujanF x y ≠ 0) :
    phi (q ^ 5) / phi (-(q ^ 5)) - ramanujanF (-x) (-y) / ramanujanF x y =
      2 * x * ramanujanF (y / q ^ 5) (x * q ^ 15) ^ 2 / (phi (-(q ^ 5)) * ramanujanF x y) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_add hq (by decide : 5 ≠ 0)
  have hq10 : ‖x * y‖ < 1 := hxy ▸ norm_pow_lt_one_add hq (by decide : 10 ≠ 0)
  have hzw : x * y = q ^ 5 * q ^ 5 := by rw [hxy]; ring
  have hA := lemmaA_ii hq10 hzw (pow_ne_zero 5 hq0) (pow_ne_zero 5 hq0)
  rw [← phi_def (q ^ 5), ← phi_def (-(q ^ 5)),
    show x * (q ^ 5) ^ 2 * q ^ 5 = x * q ^ 15 by ring,
    show x * q ^ 5 * (q ^ 5) ^ 2 = x * q ^ 15 by ring] at hA
  have hne : phi (-(q ^ 5)) ≠ 0 := phi_neg_ne_zero hq5
  rw [div_sub_div _ _ hne hf, div_eq_div_iff (mul_ne_zero hne hf) (mul_ne_zero hne hf)]
  linear_combination (phi (-(q ^ 5)) * ramanujanF x y) * hA

/-- **Lemma 2.2, equation `\eqref{2.3}` (repaired sign on LHS: `+` instead of `-`)**:
for `‖x * y‖ < 1`, `x ≠ 0`, `y ≠ 0`, and `f(y/x, x³ y) ≠ 0`,
`2 x ψ(x² y²) / φ(x y) + f(x², y²) / f(y/x, x³ y) = f(x, y)² / (φ(x y) f(y/x, x³ y))`. -/
theorem lemma22_iii {x y : ℂ} (hxy : ‖x * y‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hf : ramanujanF (y / x) (x ^ 3 * y) ≠ 0) :
    2 * x * psi (x ^ 2 * y ^ 2) / phi (x * y) +
        ramanujanF (x ^ 2) (y ^ 2) / ramanujanF (y / x) (x ^ 3 * y) =
      ramanujanF x y ^ 2 / (phi (x * y) * ramanujanF (y / x) (x ^ 3 * y)) := by
  have hxy2 : ‖x ^ 2 * y ^ 2‖ < 1 := by
    simpa [show x ^ 2 * y ^ 2 = (x * y) ^ 2 by ring, norm_pow] using
      pow_lt_one₀ (norm_nonneg (x * y)) hxy two_ne_zero
  have hAi := lemmaA_i hxy (rfl : x * y = x * y)
  have hAii := lemmaA_ii hxy (rfl : x * y = x * y) hx hy
  have h1 : ramanujanF (x * y) (y * x) = phi (x * y) := by
    rw [mul_comm y x, phi_def]
  have h2 : ramanujanF (y / y) (x * x * y ^ 2) = 2 * psi (x ^ 2 * y ^ 2) := by
    rw [div_self hy, show x * x * y ^ 2 = x ^ 2 * y ^ 2 by ring, ramanujanF_one_left hxy2]
  rw [← sq, ← sq, ← sq, ← sq, h1] at hAi
  rw [← sq, ← sq, show x * x ^ 2 * y = x ^ 3 * y by ring,
    show x * x * y ^ 2 = x ^ 2 * y ^ 2 by ring, div_self hy, ramanujanF_one_left hxy2] at hAii
  have hsum : 2 * ramanujanF x y ^ 2 =
      2 * ramanujanF (x ^ 2) (y ^ 2) * phi (x * y) +
        4 * x * ramanujanF (y / x) (x ^ 3 * y) * psi (x ^ 2 * y ^ 2) := by
    linear_combination hAi + hAii
  have hphi : phi (x * y) ≠ 0 := phi_ne_zero hxy
  rw [div_add_div _ _ hphi hf, div_eq_div_iff (mul_ne_zero hphi hf) (mul_ne_zero hphi hf)]
  linear_combination -(phi (x * y) * ramanujanF (y / x) (x ^ 3 * y)) / 2 * hsum

/-- **Lemma 2.2, equation `\eqref{2.4}` (repaired with `x * y = z * w` and nonvanishing)**:
for `‖x * y‖ < 1`, `x * y = z * w`, `x ≠ 0`, `n ≠ 0`, and nonvanishing denominator factors,
`f(x,y)f(z,w)f(xn,y/n)f(zn,w/n) / (f(-x,-y)f(-z,-w)f(-xn,-y/n)f(-zn,-w/n)) - 1 =`
`2 x f(z/x, xw) f(w/(xn), xzn) f(n, xy/n) ψ(xy) / (f(-x,-y)f(-z,-w)f(-xn,-y/n)f(-zn,-w/n))`. -/
theorem lemma22_iv {x y z w n : ℂ} (hxy : ‖x * y‖ < 1) (hzw : x * y = z * w)
    (hx : x ≠ 0) (hn : n ≠ 0)
    (hden : ramanujanF (-x) (-y) * ramanujanF (-z) (-w) * ramanujanF (-x * n) (-y / n) *
      ramanujanF (-z * n) (-w / n) ≠ 0) :
    ramanujanF x y * ramanujanF z w * ramanujanF (x * n) (y / n) * ramanujanF (z * n) (w / n) /
        (ramanujanF (-x) (-y) * ramanujanF (-z) (-w) * ramanujanF (-x * n) (-y / n) *
          ramanujanF (-z * n) (-w / n)) - 1 =
      2 * x * ramanujanF (z / x) (x * w) * ramanujanF (w / (x * n)) (x * z * n) *
        ramanujanF n (x * y / n) * psi (x * y) /
        (ramanujanF (-x) (-y) * ramanujanF (-z) (-w) * ramanujanF (-x * n) (-y / n) *
          ramanujanF (-z * n) (-w / n)) := by
  have hA := lemmaA_iii hxy hzw hx hn
  rw [div_sub_one hden, hA]

/-! ### Quadratic/quartic `phi`/`psi` identities, `\eqref{T3.4.1}`, and level-10 products -/

/-- `φ(q) + φ(-q) = 2 * φ(q⁴)` for `‖q‖ < 1`. -/
theorem phi_add_phi_neg {q : ℂ} (hq : ‖q‖ < 1) : phi q + phi (-q) = 2 * phi (q ^ 4) := by
  rw [phi_eq_tsum q, phi_eq_tsum (-q), phi_eq_tsum (q ^ 4)]
  have hq2 : ‖q * q‖ < 1 := by simpa [← sq] using norm_pow_lt_one_add hq two_ne_zero
  have hs : Summable fun n : ℤ ↦ q ^ n.natAbs ^ 2 := by
    refine (summable_norm_ramanujanF hq2).of_norm.congr fun n ↦ ?_
    by_cases hq0 : q = 0
    · subst hq0
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hpos : n.natAbs ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)
        have hor : n * (n + 1) / 2 ≠ 0 ∨ n * (n - 1) / 2 ≠ 0 := by
          rcases lt_or_gt_of_ne hn with h | h
          · right; have h2 : 2 ≤ n * (n - 1) := by nlinarith
            omega
          · left; have h2 : 2 ≤ n * (n + 1) := by nlinarith
            omega
        rcases hor with h | h <;> simp [zero_zpow _ h, zero_pow hpos]
    · rw [← zpow_add₀ hq0,
        show n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 by
          obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
          rw [← tri_add_self_aux n, show n * (n - 1) / 2 = m by omega]; linear_combination -hm,
        ← Int.natAbs_sq n]
      norm_cast
  have hs_neg : Summable fun n : ℤ ↦ (-q) ^ n.natAbs ^ 2 := by
    refine hs.norm.of_norm_bounded fun n ↦ ?_
    simp [norm_pow, norm_neg]
  rw [← hs.tsum_add hs_neg, ← tsum_mul_left]
  let e : ℤ → ℤ := fun k ↦ 2 * k
  have he_inj : Function.Injective e := fun a b h ↦ by dsimp [e] at h; omega
  have h0 : ∀ n : ℤ, n ∉ Set.range e → q ^ n.natAbs ^ 2 + (-q) ^ n.natAbs ^ 2 = 0 := by
    intro n hn
    have hodd : Odd n.natAbs := by
      rw [Nat.odd_iff]
      by_contra hev
      have hmod : n % 2 = 0 := by omega
      exact hn ⟨n / 2, by dsimp [e]; omega⟩
    rw [neg_pow, (hodd.pow (n := 2)).neg_one_pow, neg_one_mul]
    ring
  rw [← he_inj.tsum_eq (Function.support_subset_iff'.mpr h0)]
  refine tsum_congr fun k ↦ ?_
  have heven : Even ((2 * k).natAbs ^ 2) := by
    have hna : (2 * k).natAbs = 2 * k.natAbs := by simp [Int.natAbs_mul]
    rw [hna, mul_pow]
    exact even_iff_two_dvd.mpr ⟨2 * k.natAbs ^ 2, by ring⟩
  have hpow : (q ^ 4) ^ k.natAbs ^ 2 = q ^ (2 * k).natAbs ^ 2 := by
    have hna : (2 * k).natAbs = 2 * k.natAbs := by simp [Int.natAbs_mul]
    rw [hna, mul_pow, ← pow_mul]
    ring_nf
  dsimp only [e]
  rw [neg_pow, heven.neg_one_pow, one_mul, hpow]
  ring

/-- `φ(q)² + φ(-q)² = 2 * φ(q²)²` for `‖q‖ < 1`. -/
theorem phi_sq_add_phi_neg_sq {q : ℂ} (hq : ‖q‖ < 1) :
    phi q ^ 2 + phi (-q) ^ 2 = 2 * phi (q ^ 2) ^ 2 := by
  have hq2 : ‖q * q‖ < 1 := by simpa [← sq] using norm_pow_lt_one_add hq two_ne_zero
  have h := lemmaA_i hq2 (rfl : q * q = q * q)
  rw [← phi_def q, ← phi_def (-q), ← sq, ← sq, ← sq, ← phi_def (q ^ 2)] at h
  linear_combination h

/-- `φ(q) * φ(-q) = φ(-q²)²` for `‖q‖ < 1`. -/
theorem phi_mul_phi_neg {q : ℂ} (hq : ‖q‖ < 1) :
    phi q * phi (-q) = phi (-(q ^ 2)) ^ 2 := by
  have hq2 := norm_pow_lt_one_add hq two_ne_zero
  rw [phi_eq_fSub hq, phi_neg_eq_fSub hq, phi_neg_eq_fSub hq2,
    fSub_def (q ^ 2) 1, fSub_def (q ^ 2) 2, pow_one,
    show (q ^ 2) ^ 2 = q ^ 4 by ring, ← fSub_def q 2, ← fSub_def q 4]
  have h1 := fSub_ne_zero hq (by decide : 1 ≠ 0)
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h4 := fSub_ne_zero hq (by decide : 4 ≠ 0)
  field_simp [h1, h2, h4]

/-- `ψ(q)² = φ(q) * ψ(q²)` for `‖q‖ < 1`. -/
theorem psi_sq_eq_phi_mul_psi_sq {q : ℂ} (hq : ‖q‖ < 1) :
    psi q ^ 2 = phi q * psi (q ^ 2) := by
  have hq2 := norm_pow_lt_one_add hq two_ne_zero
  rw [psi_eq_fSub hq, phi_eq_fSub hq, psi_eq_fSub hq2,
    fSub_def (q ^ 2) 1, fSub_def (q ^ 2) 2, pow_one,
    show (q ^ 2) ^ 2 = q ^ 4 by ring, ← fSub_def q 2, ← fSub_def q 4]
  have h1 := fSub_ne_zero hq (by decide : 1 ≠ 0)
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h4 := fSub_ne_zero hq (by decide : 4 ≠ 0)
  field_simp [h1, h2, h4]

/-- `ψ(-q)² = φ(-q) * ψ(q²)` for `‖q‖ < 1`. -/
theorem psi_neg_sq_eq_phi_neg_mul_psi_sq {q : ℂ} (hq : ‖q‖ < 1) :
    psi (-q) ^ 2 = phi (-q) * psi (q ^ 2) := by
  have hq2 := norm_pow_lt_one_add hq two_ne_zero
  rw [psi_neg_eq_fSub hq, phi_neg_eq_fSub hq, psi_eq_fSub hq2,
    fSub_def (q ^ 2) 1, fSub_def (q ^ 2) 2, pow_one,
    show (q ^ 2) ^ 2 = q ^ 4 by ring, ← fSub_def q 2, ← fSub_def q 4]
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  field_simp [h2]

/-- `φ(q)² - φ(-q)² = 8 * q * ψ(q⁴)²` for `‖q‖ < 1`. -/
theorem phi_sq_sub_phi_neg_sq {q : ℂ} (hq : ‖q‖ < 1) :
    phi q ^ 2 - phi (-q) ^ 2 = 8 * q * psi (q ^ 4) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq2 : ‖q * q‖ < 1 := by simpa [← sq] using norm_pow_lt_one_add hq two_ne_zero
    have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_add hq (by decide : 4 ≠ 0)
    have h := lemmaA_ii hq2 (rfl : q * q = q * q) hq0 hq0
    rw [div_self hq0, ← phi_def q, ← phi_def (-q), show q * q ^ 2 * q = q ^ 4 by ring,
      show q * q * q ^ 2 = q ^ 4 by ring, ramanujanF_one_left hq4] at h
    linear_combination h

/-- `φ(q)⁴ - φ(-q)⁴ = 16 * q * ψ(q²)⁴` for `‖q‖ < 1`. -/
theorem phi_pow_four_sub_phi_neg_pow_four {q : ℂ} (hq : ‖q‖ < 1) :
    phi q ^ 4 - phi (-q) ^ 4 = 16 * q * psi (q ^ 2) ^ 4 := by
  have hq2 := norm_pow_lt_one_add hq two_ne_zero
  have hsum : phi q ^ 2 + phi (-q) ^ 2 = 2 * phi (q ^ 2) ^ 2 := phi_sq_add_phi_neg_sq hq
  have hsub : phi q ^ 2 - phi (-q) ^ 2 = 8 * q * psi (q ^ 4) ^ 2 := phi_sq_sub_phi_neg_sq hq
  have hpsi : psi (q ^ 2) ^ 2 = phi (q ^ 2) * psi (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using psi_sq_eq_phi_mul_psi_sq hq2
  calc phi q ^ 4 - phi (-q) ^ 4
      = (phi q ^ 2 + phi (-q) ^ 2) * (phi q ^ 2 - phi (-q) ^ 2) := by ring
    _ = (2 * phi (q ^ 2) ^ 2) * (8 * q * psi (q ^ 4) ^ 2) := by rw [hsum, hsub]
    _ = 16 * q * (phi (q ^ 2) * psi (q ^ 4)) ^ 2 := by ring
    _ = 16 * q * psi (q ^ 2) ^ 4 := by rw [← hpsi]; ring

/-- Nonvanishing of `ramanujanF r s` for `‖r * s‖ < 1` when `(-r; r*s)_∞ ≠ 0` and
`(-s; r*s)_∞ ≠ 0` (in particular for `r = ± q ^ a, s = ± q ^ b` with `a, b > 0`). -/
theorem ramanujanF_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (c₁ c₂ : ℂ) (hc₁ : ‖c₁‖ ≤ 1)
    (hc₂ : ‖c₂‖ ≤ 1) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ramanujanF (c₁ * q ^ a) (c₂ * q ^ b) ≠ 0 := by
  have hqa : ‖c₁ * q ^ a‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖c₁‖ * ‖q‖ ^ a
        ≤ 1 * ‖q‖ ^ a := mul_le_mul_of_nonneg_right hc₁ (pow_nonneg (norm_nonneg q) a)
      _ = ‖q‖ ^ a := one_mul _
      _ < 1 := pow_lt_one₀ (norm_nonneg q) hq ha.ne'
  have hqb : ‖c₂ * q ^ b‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖c₂‖ * ‖q‖ ^ b
        ≤ 1 * ‖q‖ ^ b := mul_le_mul_of_nonneg_right hc₂ (pow_nonneg (norm_nonneg q) b)
      _ = ‖q‖ ^ b := one_mul _
      _ < 1 := pow_lt_one₀ (norm_nonneg q) hq hb.ne'
  have hprod : ‖(c₁ * q ^ a) * (c₂ * q ^ b)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hqb.le (norm_nonneg _)).trans_lt (by simpa using hqa)
  rw [ramanujanF_eq_qPochhammerInf hprod]
  exact mul_ne_zero
    (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hprod (by simpa [norm_neg] using hqa))
      (qPochhammerInf_ne_zero_of_norm_lt_one hprod (by simpa [norm_neg] using hqb)))
    (qPochhammerInf_ne_zero_of_norm_lt_one hprod hprod)

/-- Equation `\eqref{T3.4.1}` (used in Theorem 4.1):
for `‖q‖ < 1`, `x * y = q ^ 10`, `x ≠ 0`, `f(-x, -y) ≠ 0`,
`f(x, y)² / f(-x, -y)² - φ(-q⁵)² / φ(q⁵)² = 4 x ψ(xy)² f(q⁵/x, x q⁵)² / (φ(q⁵)² f(-x, -y)²)`. -/
theorem eq_T3_4_1 {q x y : ℂ} (hq : ‖q‖ < 1) (hxy : x * y = q ^ 10) (hx : x ≠ 0)
    (hf : ramanujanF (-x) (-y) ≠ 0) :
    ramanujanF x y ^ 2 / ramanujanF (-x) (-y) ^ 2 - phi (-(q ^ 5)) ^ 2 / phi (q ^ 5) ^ 2 =
      4 * x * psi (x * y) ^ 2 * ramanujanF (q ^ 5 / x) (x * q ^ 5) ^ 2 /
        (phi (q ^ 5) ^ 2 * ramanujanF (-x) (-y) ^ 2) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_add hq (by decide : 5 ≠ 0)
  have hq10 : ‖x * y‖ < 1 := hxy ▸ norm_pow_lt_one_add hq (by decide : 10 ≠ 0)
  have hzw : x * y = q ^ 5 * q ^ 5 := by rw [hxy]; ring
  have hA := lemmaA_iii hq10 hzw hx one_ne_zero
  simp only [mul_one, div_one] at hA
  rw [← phi_def (q ^ 5), ← phi_def (-(q ^ 5)), ramanujanF_one_left hq10] at hA
  have hA' : ramanujanF x y ^ 2 * phi (q ^ 5) ^ 2 - ramanujanF (-x) (-y) ^ 2 * phi (-(q ^ 5)) ^ 2 =
      4 * x * psi (x * y) ^ 2 * ramanujanF (q ^ 5 / x) (x * q ^ 5) ^ 2 := by
    calc ramanujanF x y ^ 2 * phi (q ^ 5) ^ 2 - ramanujanF (-x) (-y) ^ 2 * phi (-(q ^ 5)) ^ 2
        = ramanujanF x y * phi (q ^ 5) * ramanujanF x y * phi (q ^ 5) -
            ramanujanF (-x) (-y) * phi (-(q ^ 5)) * ramanujanF (-x) (-y) * phi (-(q ^ 5)) := by
          ring
      _ = 2 * x * ramanujanF (q ^ 5 / x) (x * q ^ 5) *
            ramanujanF (q ^ 5 / x) (x * q ^ 5) * (2 * psi (x * y)) * psi (x * y) := by
          simpa only [← phi_def (q ^ 5), ← phi_def (-(q ^ 5))] using hA
      _ = 4 * x * psi (x * y) ^ 2 * ramanujanF (q ^ 5 / x) (x * q ^ 5) ^ 2 := by ring
  have hphi5 : phi (q ^ 5) ^ 2 ≠ 0 := pow_ne_zero 2 (phi_ne_zero hq5)
  have hf2 : ramanujanF (-x) (-y) ^ 2 ≠ 0 := pow_ne_zero 2 hf
  rw [div_sub_div _ _ hf2 hphi5, div_eq_div_iff (mul_ne_zero hf2 hphi5) (mul_ne_zero hphi5 hf2)]
  linear_combination (phi (q ^ 5) ^ 2 * ramanujanF (-x) (-y) ^ 2) * hA'

private lemma chi_eq_fSub {q : ℂ} (hq : ‖q‖ < 1) :
    chi q = fSub q 2 ^ 2 / (fSub q 1 * fSub q 4) := by
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have h := chi_neg_eq_fSub hneg
  rw [neg_neg, fSub_def (-q) 1, fSub_def (-q) 2, pow_one, neg_neg, show (-q) ^ 2 = q ^ 2 by ring,
    ← fSub_def q 2, fSub1_eq_fSub hq] at h
  have h1 := fSub_ne_zero hq (by decide : 1 ≠ 0)
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h4 := fSub_ne_zero hq (by decide : 4 ≠ 0)
  rw [h]; field_simp [h1, h2, h4]

private lemma ramanujanF_neg_odd_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF (-q) (-(q ^ 9)) * ramanujanF (-(q ^ 3)) (-(q ^ 7)) =
      fSub q 1 * fSub q 10 ^ 3 / (fSub q 2 * fSub q 5) := by
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_add hq (by decide : 5 ≠ 0)
  have hB := lemmaB_iii hneg
  have hp3 : (-q) ^ 3 = -(q ^ 3) := by ring
  have hp5 : (-q) ^ 5 = -(q ^ 5) := by ring
  have hp7 : (-q) ^ 7 = -(q ^ 7) := by ring
  have hp9 : (-q) ^ 9 = -(q ^ 9) := by ring
  have hp20 : (-q) ^ 20 = q ^ 20 := by ring
  rw [hp9, hp3, hp7] at hB
  rw [hB, chi_neg_eq_fSub hq, fSub_def (-q) 5, fSub_def (-q) 20, hp5, hp20,
    neg_neg, ← fSub_def q 20, fSub1_eq_fSub hq5,
    fSub_def (q ^ 5) 1, fSub_def (q ^ 5) 2, fSub_def (q ^ 5) 4, pow_one,
    show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring,
    ← fSub_def q 5, ← fSub_def q 10, ← fSub_def q 20]
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h5 := fSub_ne_zero hq (by decide : 5 ≠ 0)
  have h20 := fSub_ne_zero hq (by decide : 20 ≠ 0)
  field_simp [h2, h5, h20]

/-- Equation `\eqref{G2}`: `Γ₁(q) * Γ₂(q) = ψ(q) * ψ(-q⁵) / (ψ(-q) * ψ(q⁵))` for `‖q‖ < 1`. -/
theorem gamma1_mul_gamma2 {q : ℂ} (hq : ‖q‖ < 1) :
    gamma1 q * gamma2 q = psi q * psi (-(q ^ 5)) / (psi (-q) * psi (q ^ 5)) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_add hq (by decide : 5 ≠ 0)
  rw [gamma1_def, gamma2_def, div_mul_div_comm, lemmaB_iii hq, ramanujanF_neg_odd_prod hq,
    chi_eq_fSub hq, psi_eq_fSub hq, psi_neg_eq_fSub hq, psi_neg_eq_fSub hq5, psi_eq_fSub hq5,
    fSub_def (q ^ 5) 1, fSub_def (q ^ 5) 2, fSub_def (q ^ 5) 4, pow_one,
    show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring,
    ← fSub_def q 5, ← fSub_def q 10, ← fSub_def q 20]
  have h1 := fSub_ne_zero hq (by decide : 1 ≠ 0)
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h4 := fSub_ne_zero hq (by decide : 4 ≠ 0)
  have h5 := fSub_ne_zero hq (by decide : 5 ≠ 0)
  have h10 := fSub_ne_zero hq (by decide : 10 ≠ 0)
  field_simp [h1, h2, h4, h5, h10]

/-- Level-10 product identity for `Ω₁ * Ω₂`:
`Ω₁(q) * Ω₂(q) = q * φ(-q^{10}) * ψ(-q) / (φ(-q) * ψ(q⁵))` for `‖q‖ < 1`. -/
theorem omega1_mul_omega2 {q : ℂ} (hq : ‖q‖ < 1) :
    omega1 q * omega2 q = q * phi (-(q ^ 10)) * psi (-q) / (phi (-q) * psi (q ^ 5)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_add hq two_ne_zero
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_add hq (by decide : 5 ≠ 0)
  have hnum : ramanujanF (q ^ 4) (q ^ 6) * ramanujanF (q ^ 2) (q ^ 8) =
      phi (-(q ^ 10)) * fSub q 10 * fSub q 4 / fSub q 2 := by
    have hB := lemmaB_i hq2
    rw [show (q ^ 2) ^ 4 = q ^ 8 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show (q ^ 2) ^ 3 = q ^ 6 by ring, show (q ^ 2) ^ 5 = q ^ 10 by ring,
      fSub_def (q ^ 2) 5, show (q ^ 2) ^ 5 = q ^ 10 by ring, ← fSub_def q 10,
      chi_neg_eq_fSub hq2, fSub_def (q ^ 2) 1, fSub_def (q ^ 2) 2, pow_one,
      show (q ^ 2) ^ 2 = q ^ 4 by ring, ← fSub_def q 2, ← fSub_def q 4] at hB
    have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
    have h4 := fSub_ne_zero hq (by decide : 4 ≠ 0)
    rw [mul_comm, hB]
    field_simp [h2, h4]
  rw [omega1_def, omega2_def, div_mul_div_comm, ← mul_assoc, mul_comm _ q, mul_assoc q, hnum,
    ramanujanF_neg_odd_prod hq, phi_neg_eq_fSub hq, psi_neg_eq_fSub hq, psi_eq_fSub hq5,
    fSub_def (q ^ 5) 1, fSub_def (q ^ 5) 2, pow_one, show (q ^ 5) ^ 2 = q ^ 10 by ring,
    ← fSub_def q 5, ← fSub_def q 10]
  have h1 := fSub_ne_zero hq (by decide : 1 ≠ 0)
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h5 := fSub_ne_zero hq (by decide : 5 ≠ 0)
  have h10 := fSub_ne_zero hq (by decide : 10 ≠ 0)
  field_simp [h1, h2, h5, h10]

end Papers.arxiv_2604_22267
