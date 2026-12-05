module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Hu, Y. Q. Ji, D. H. Liang, "On the
   Power Set of Quasinilpotent Operators in Banach Spaces", arXiv:2607.01614v1,
   https://arxiv.org/abs/2607.01614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01614.Defs

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Section 2 of arXiv:2607.01614: Right Closedness and $1 \in \Lambda(T)$

Formalizes Section 2 of *On the Power Set of Quasinilpotent Operators in Banach Spaces*
(`arXiv:2607.01614`, Hu--Ji--Liang) under standard Lean axioms:
* `IsQuasinilpotentOp.isRightClosed_powerSet` (`\label{RClosed}`, `L388-390`).
* Nilpotent formulas (`L393`, `[DY3, Example 6.1]`): `isQuasinilpotentOp_of_pow_eq_zero`,
  `powerSet_of_pow_eq_zero`, `IsQuasinilpotentOp.powerSet_of_nilpotent`,
  `IsQuasinilpotentOp.one_mem_powerSet_of_nilpotent`.
* `IsQuasinilpotentOp.one_mem_powerSet` (`\label{dlA}`, `L351-353`, proof `L392-535`).
* Concrete witness theorems for `ContinuousLinearMap.complexShear`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_01614

open Filter Set Topology

section ResolventHelpers

private lemma norm_mid_le_split {X : Type*} [NormedAddCommGroup X] {y a b c : X}
    (h : y = a + b + c) : ‖b‖ ≤ ‖y‖ + ‖a‖ + ‖c‖ := by
  rw [show b = y - a - c by rw [h]; abel]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

private lemma one_lt_of_one_le_log {x : ℝ} (hx0 : 0 ≤ x) (hlog : 1 ≤ Real.log x) : 1 < x := by
  by_contra! h; rcases eq_or_lt_of_le hx0 with rfl | hp
  · norm_num [Real.log_zero] at hlog
  · linarith [Real.log_nonpos hp.le h]

private lemma norm_tsum_le_geom {X : Type*} [NormedAddCommGroup X] (v : ℕ → X) {c a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hbd : ∀ k : ℕ, ‖v k‖ ≤ c * a ^ k) :
    ‖∑' k : ℕ, v k‖ ≤ c / (1 - a) := by
  have hsum := (summable_geometric_of_lt_one ha0 ha1).mul_left c
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum
  calc ‖∑' k : ℕ, v k‖ ≤ ∑' k : ℕ, ‖v k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, c * a ^ k := Summable.tsum_le_tsum hbd hnorm hsum
    _ = c / (1 - a) := by rw [tsum_mul_left, tsum_geometric_of_lt_one ha0 ha1, div_eq_mul_inv]

private lemma tsum_ne_zero_of_tail_lt {X : Type*} [NormedAddCommGroup X] {x : ℕ → X}
    (hx : Summable x) {a b : ℝ} (hba : b < a) (h0 : a ≤ ‖x 0‖)
    (htail : ‖∑' k : ℕ, x (k + 1)‖ ≤ b) : (∑' k : ℕ, x k) ≠ 0 :=
  norm_ne_zero_iff.mp <| by
    have htri := (norm_sub_le (∑' k, x k) (∑' k, x (k + 1))).trans_eq'
      (by rw [hx.tsum_eq_zero_add, add_sub_cancel_right])
    linarith

private lemma tsum_eq_sum_add_mid_tsum {X : Type*} [NormedAddCommGroup X] {x : ℕ → X}
    (hx : Summable x) (n : ℕ) :
    (∑' k : ℕ, x k) = (∑ i ∈ Finset.range n, x i) + x n + ∑' k : ℕ, x (n + 1 + k) := by
  simpa [Finset.sum_range_succ, add_comm] using (hx.sum_add_tsum_nat_add (n + 1)).symm

private lemma summable_nat_add_shift {X : Type*} [NormedAddCommGroup X] {x : ℕ → X}
    (hx : Summable x) (m : ℕ) : Summable (fun k : ℕ ↦ x (m + k)) :=
  ((summable_nat_add_iff m).mpr hx).congr fun k ↦ by rw [add_comm]

private lemma summable_inv_four_pow_add (m : ℕ) :
    Summable (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ (k + m)) :=
  ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    (by norm_num)).mul_left ((4⁻¹ : ℝ) ^ m)).congr fun k ↦ by rw [pow_add, mul_comm]

private lemma sum_range_update_of_le {X : Type*} [AddCommMonoid X] {α : Type*}
    (g : ℕ → α → X) (f : ℕ → α) (n : ℕ) (z : α) {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ Finset.range j, g i (Function.update f n z i) = ∑ i ∈ Finset.range j, g i (f i) :=
  Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne ((Finset.mem_range.mp hi).trans_le hj).ne]

private def natUpdateSeq {α : Type*} (shift : ℕ) (Inv : ℕ → (ℕ → α) → Prop)
    (base : {f : ℕ → α // Inv 0 f})
    (step : ∀ n f, Inv n f → {z : α // Inv (n + 1) (Function.update f (n + shift) z)}) :
    (n : ℕ) → {f : ℕ → α // Inv n f}
  | 0 => base
  | n + 1 => let p := natUpdateSeq shift Inv base step n
    ⟨Function.update p.1 (n + shift) (step n p.1 p.2).1, (step n p.1 p.2).2⟩

private lemma natUpdateSeq_agree {α : Type*} (shift : ℕ) (Inv : ℕ → (ℕ → α) → Prop)
    (base : {f : ℕ → α // Inv 0 f})
    (step : ∀ n f, Inv n f → {z : α // Inv (n + 1) (Function.update f (n + shift) z)})
    {k m i : ℕ} (hik : i < k + shift) (hkm : k ≤ m) :
    (natUpdateSeq shift Inv base step m).1 i = (natUpdateSeq shift Inv base step k).1 i := by
  induction m with
  | zero => have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm; subst hk0; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · change Function.update _ (m + shift) _ i = _
      rw [Function.update_of_ne (by omega)]; exact ih (Nat.le_of_lt_succ hlt)
    · rfl

private lemma eventually_nhdsWithin_zero_ball {P : ℂ → Prop} (h : ∀ᶠ z : ℂ in 𝓝[≠] 0, P z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ δ → P w := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨r / 2, half_pos hr, fun w hw hle ↦
    hball (y := w) (by rw [dist_zero_right]; exact lt_of_le_of_lt hle (half_lt_self hr)) hw⟩

private lemma log_div_log_ge_of_mul_rpow_le {a R y p : ℝ} (ha : 0 < a) (hR : 1 < R)
    (hy : a * R ^ p ≤ y) : p + Real.log a / Real.log R ≤ Real.log y / Real.log R := by
  have hRpos := zero_lt_one.trans hR; have hlogR := Real.log_pos hR
  have hlog : Real.log a + p * Real.log R ≤ Real.log y := by
    rw [← Real.log_rpow hRpos, ← Real.log_mul ha.ne' (Real.rpow_pos_of_pos hRpos _).ne']
    exact Real.log_le_log (mul_pos ha (Real.rpow_pos_of_pos hRpos _)) hy
  have h1 := div_le_div_of_nonneg_right hlog hlogR.le
  rwa [add_div, mul_div_cancel_right₀ _ hlogR.ne', add_comm] at h1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_ofReal_smul (r : ℝ) (hr : 0 ≤ r) (v : X) : ‖(r : ℂ) • v‖ = r * ‖v‖ := by
  rw [norm_smul (r : ℂ) v, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma norm_inv_four_pow_smul (k : ℕ) {v : X} (hv : ‖v‖ = 1) :
    ‖(((4⁻¹ : ℝ) ^ k : ℝ) : ℂ) • v‖ = (4⁻¹ : ℝ) ^ k :=
  (norm_ofReal_smul _ (by positivity) v).trans (by rw [hv, mul_one])

private lemma norm_map_tsum_le_geom (R : X →L[ℂ] X) {v : ℕ → X} (hv : Summable v) {c a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hbd : ∀ k : ℕ, ‖v k‖ ≤ c * a ^ k) :
    ‖R (∑' k : ℕ, v k)‖ ≤ (‖R‖ * c) / (1 - a) :=
  R.map_tsum hv ▸ norm_tsum_le_geom (fun k ↦ R (v k)) ha0 ha1 fun k ↦ (R.le_opNorm _).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd k) (norm_nonneg _)

private lemma norm_range_inv_four_tail_le {n : ℕ} {v : ℕ → X} (hv : ∀ i < n, ‖v i‖ = 1) :
    ‖∑ i ∈ Finset.range n, (((4⁻¹ : ℝ) ^ (i + 2) : ℝ) : ℂ) • v i‖ ≤ 1 / 12 :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i hi ↦
    (norm_inv_four_pow_smul (i + 2) (hv i (Finset.mem_range.mp hi))).le).trans <|
    ((summable_inv_four_pow_add 2).sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity).trans_eq
      (by rw [show (fun i : ℕ ↦ (4⁻¹ : ℝ) ^ (i + 2)) = fun i ↦ (4⁻¹ : ℝ) ^ 2 * (4⁻¹ : ℝ) ^ i from
            funext fun i ↦ by rw [pow_add]; ring,
          tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

private lemma exists_unit_vector [Nontrivial X] : ∃ e : X, ‖e‖ = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  exact ⟨(((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀), (norm_ofReal_smul _ (by positivity) x₀).trans
    (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀))⟩

private lemma exists_unit_norm_le_opNorm [Nontrivial X] (f : X →L[ℂ] X) {c : ℝ}
    (hc : c < 1) : ∃ e : X, ‖e‖ = 1 ∧ c * ‖f‖ ≤ ‖f e‖ := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (X := X)
  by_cases hle : c * ‖f‖ ≤ 0
  · exact ⟨e₀, he₀, hle.trans (norm_nonneg _)⟩
  · push Not at hle; by_contra! h
    have hbd := f.opNorm_le_of_unit_norm hle.le fun e he ↦ (h e he).le
    have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) fun hf0 ↦ by simp [← hf0] at hle
    linarith [mul_lt_mul_of_pos_right hc hfpos]

variable [CompleteSpace X]

private lemma continuousOn_resolvent {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) :
    ContinuousOn (resolvent T) ({0}ᶜ : Set ℂ) := fun lam hlam ↦ by
  have hu := hT.isUnit_sub hlam
  have hinv : ContinuousAt Ring.inverse (algebraMap ℂ (X →L[ℂ] X) lam - T) := by
    simpa only [hu.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  have hmap : Continuous (fun z : ℂ ↦ algebraMap ℂ (X →L[ℂ] X) z - T) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (continuous_id.smul continuous_const).sub continuous_const
  exact (hinv.comp (x := lam) hmap.continuousAt).continuousWithinAt

private lemma exists_norm_resolvent_le_on_norm_ge {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ lam : ℂ, r ≤ ‖lam‖ → ‖resolvent T lam‖ ≤ K := by
  obtain ⟨R₀, _, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp <|
    (tendsto_zero_iff_norm_tendsto_zero.mp (spectrum.resolvent_tendsto_cobounded T)).eventually
      (eventually_lt_nhds zero_lt_one)
  set R := max r R₀ + 1
  let S : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ (Metric.ball (0 : ℂ) r)ᶜ
  have hS_sub : S ⊆ ({0}ᶜ : Set ℂ) := fun z hz h0 ↦ by
    subst h0; simp [S, Metric.mem_ball] at hz; linarith
  have hcpt : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) R).inter_right Metric.isOpen_ball.isClosed_compl
  obtain ⟨z₀, _, hz₀⟩ := hcpt.exists_isMaxOn ⟨(r : ℂ), by
    simp [S, Metric.mem_closedBall, Metric.mem_ball, Complex.norm_real, abs_of_pos hr]
    linarith [le_max_left r R₀]⟩ (((continuousOn_resolvent hT).mono hS_sub).norm)
  refine ⟨max 1 ‖resolvent T z₀‖, le_max_left _ _, fun lam hlam ↦ ?_⟩
  by_cases hle : ‖lam‖ ≤ R
  · exact (hz₀ ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
      by simpa [Metric.mem_ball, dist_zero_right] using hlam⟩).trans (le_max_right _ _)
  · exact (hR₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using
      lt_of_le_of_lt (by linarith [le_max_right r R₀]) (lt_of_not_ge hle))).le.trans
      (le_max_left _ _)

private lemma exists_sphere_isMaxOn_norm_resolvent {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ lam : ℂ, ‖lam‖ = ρ ∧ ∀ z : ℂ, ‖z‖ = ρ → ‖resolvent T z‖ ≤ ‖resolvent T lam‖ := by
  obtain ⟨lam, hlam, hmax⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMaxOn
    ⟨(ρ : ℂ), by simp [Complex.norm_real, abs_of_pos hρ]⟩
    (((continuousOn_resolvent hT).mono fun z hz h0 ↦ by subst h0; simp at hz; linarith).norm)
  exact ⟨lam, by simpa [Metric.mem_sphere, dist_zero_right] using hlam,
    fun z hz ↦ hmax (by simpa [Metric.mem_sphere, dist_zero_right] using hz)⟩

private lemma eventually_norm_resolvent_apply_lt_rpow {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {x : X} (hx : x ≠ 0) {b : ℝ} (hb : powerIndex T x < b) :
    ∀ᶠ lam : ℂ in 𝓝[≠] 0, ‖resolvent T lam x‖ < ‖resolvent T lam‖ ^ b := by
  filter_upwards [eventually_lt_of_limsup_lt (powerIndex_def (T := T) (x := x) ▸ hb)
      (hT.isBoundedUnder_ratio hx).1, hT.eventually_log_norm_resolvent_pos,
    self_mem_nhdsWithin] with lam hlt ⟨hR, hlogR⟩ hlam
  rw [← Real.exp_log (hT.norm_resolvent_apply_pos hlam hx), Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_lt_exp.mpr (by linarith [(div_lt_iff₀ hlogR).mp hlt])

private lemma frequently_rpow_lt_norm_resolvent_apply {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {x : X} (hx : x ≠ 0) {a : ℝ} (ha : a < powerIndex T x) :
    ∃ᶠ lam : ℂ in 𝓝[≠] 0,
      lam ≠ 0 ∧ 1 < ‖resolvent T lam‖ ∧ ‖resolvent T lam‖ ^ a < ‖resolvent T lam x‖ := by
  refine ((frequently_lt_of_lt_limsup (hT.isBoundedUnder_ratio hx).2.isCoboundedUnder_le
      (powerIndex_def (T := T) (x := x) ▸ ha)).and_eventually
    (hT.eventually_log_norm_resolvent_pos.and self_mem_nhdsWithin)).mono ?_
  rintro lam ⟨hlt, ⟨hR, hlogR⟩, hlam⟩; refine ⟨hlam, hR, ?_⟩
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (hT.norm_resolvent_apply_pos hlam hx)]
  exact Real.exp_lt_exp.mpr (by linarith [(lt_div_iff₀ hlogR).mp hlt])

private lemma le_powerIndex_of_seq {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {y : X} (hy : y ≠ 0) {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_bd : ∀ n, ‖lam n‖ < 1 / ((n : ℝ) + 1)) {L : ℕ → ℝ} {s : ℝ}
    (hL : Tendsto L atTop (𝓝 s)) (hbd : ∀ᶠ n : ℕ in atTop,
      L n ≤ Real.log ‖resolvent T (lam n) y‖ / Real.log ‖resolvent T (lam n)‖) :
    s ≤ powerIndex T y := by
  have hlam_tend : Tendsto lam atTop (𝓝[≠] (0 : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ ↦ norm_nonneg _) fun n ↦ (hlam_bd n).le), Filter.Eventually.of_forall hlam_ne⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0,
      s - ε ≤ Real.log ‖resolvent T z y‖ / Real.log ‖resolvent T z‖ := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨N, hN₁, hN₂, hN₃⟩ := ((hL.eventually (eventually_ge_nhds
      (by linarith : s - ε < s))).and (hbd.and (hlam_tend.eventually hU))).exists
    exact ⟨lam N, hN₃, hN₁.trans hN₂⟩
  rw [powerIndex_def]; linarith [le_limsup_of_frequently_le hfreq (hT.isBoundedUnder_ratio hy).1]

end ResolventHelpers

section RightClosed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma powerIndex_prefix_le {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {e : ℕ → X} {tau : ℕ → ℝ} (htau_mono : Monotone tau)
    (he_ne : ∀ i, e i ≠ 0) (he_idx : ∀ i, powerIndex T (e i) = tau i) (g : ℕ → ℝ) :
    ∀ k : ℕ, (∀ i < k, g i ≠ 0) →
      (∑ i ∈ Finset.range k, (g i : ℂ) • e i) = 0 ∨
        (0 < k ∧ (∑ i ∈ Finset.range k, (g i : ℂ) • e i) ≠ 0 ∧
          powerIndex T (∑ i ∈ Finset.range k, (g i : ℂ) • e i) ≤ tau (k - 1)) := by
  intro k; induction k with
  | zero => intro _; exact Or.inl (by simp)
  | succ k ih =>
    intro hg; rw [Finset.sum_range_succ]
    set yk := ∑ i ∈ Finset.range k, (g i : ℂ) • e i
    by_cases hy : yk + (g k : ℂ) • e k = 0
    · exact Or.inl hy
    · refine Or.inr ⟨Nat.succ_pos k, hy, ?_⟩
      have hgk : (g k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hg k (Nat.lt_succ_self k))
      have hterm : powerIndex T ((g k : ℂ) • e k) = tau k :=
        (hT.powerIndex_smul hgk (he_ne k)).trans (he_idx k)
      rcases ih (fun i hi ↦ hg i (hi.trans (Nat.lt_succ_self k))) with hy0 | ⟨_, hyk_ne, hyk_le⟩
      · rw [hy0, zero_add, hterm]; exact le_rfl
      · simpa [Nat.succ_sub_one, hterm] using
          (hT.powerIndex_add_le hyk_ne (smul_ne_zero hgk (he_ne k)) hy).trans
            (max_le (hyk_le.trans (htau_mono (Nat.sub_le k 1))) hterm.le)

/-- Lemma `\ref{RClosed}` (`L388-390`, `HuJi2025`): the power set $\Lambda(T)$ of any
quasinilpotent operator $T \in \mathcal{B}(X)$ on a complex Banach space is right closed. -/
theorem IsQuasinilpotentOp.isRightClosed_powerSet {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) : IsRightClosed (powerSet T) := by
  rw [isRightClosed_iff]; intro E hE hbdd hET
  set s := sSup E
  by_cases hs : s ∈ E
  · exact hET hs
  have mem_lt_s {x : ℝ} (hx : x ∈ E) : x < s :=
    lt_of_le_of_ne (le_csSup hbdd hx) fun h ↦ hs (h ▸ hx)
  have hs_pos : 0 < s :=
    let ⟨t₀, ht₀⟩ := hE; lt_of_le_of_lt (hT.powerSet_subset_Icc (hET ht₀)).1 (mem_lt_s ht₀)
  let S := {x : ℝ // x ∈ E ∧ 0 < x ∧ x < s}
  let tau0 : S := let ex := exists_lt_of_lt_csSup hE hs_pos
    ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2, mem_lt_s ex.choose_spec.1⟩
  let tauStep (n : ℕ) (p : S) : {x : S // max p.1 (s - 1 / ((n : ℝ) + 2)) < x.1} :=
    let ex := exists_lt_of_lt_csSup hE (max_lt p.2.2.2 (sub_lt_self s (by positivity)))
    ⟨⟨ex.choose, ex.choose_spec.1, p.2.2.1.trans ((le_max_left _ _).trans_lt ex.choose_spec.2),
      mem_lt_s ex.choose_spec.1⟩, ex.choose_spec.2⟩
  let tauRec : ℕ → S := Nat.rec tau0 (fun n p ↦ (tauStep n p).1)
  let tau (n : ℕ) : ℝ := (tauRec n).1
  have htau_pos (n : ℕ) : 0 < tau n := (tauRec n).2.2.1
  have htau_lt (n : ℕ) : tau n < s := (tauRec n).2.2.2
  have htau_smono : StrictMono tau :=
    strictMono_nat_of_lt_succ fun n ↦ (le_max_left _ _).trans_lt (tauStep n (tauRec n)).2
  have htau_tend : Tendsto tau atTop (𝓝 s) := (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by
        simpa [add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := s)).sub
          ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat))
      tendsto_const_nhds (fun n ↦ ((le_max_right (tau n) _).trans_lt
        (tauStep n (tauRec n)).2).le) fun n ↦ (htau_lt (n + 1)).le
  have he_ex (n : ℕ) : ∃ e : X, ‖e‖ = 1 ∧ powerIndex T e = tau n := by
    have hmem := hET (tauRec n).2.1; rwa [hT.powerSet_eq_image_sphere] at hmem
  choose e he_norm he_idx using he_ex
  have he_ne (n : ℕ) : e n ≠ 0 := norm_ne_zero_iff.mp (he_norm n ▸ one_ne_zero)
  choose ρ hρ_pos hρ_bd using fun n ↦ eventually_nhdsWithin_zero_ball <|
    (eventually_norm_resolvent_apply_lt_rpow hT (he_ne n) (he_idx n ▸ htau_lt n)).mono
      fun _ h ↦ h.le
  choose K hK_one hK_bd using fun n ↦ exists_norm_resolvent_le_on_norm_ge hT (hρ_pos n)
  let q (n : ℕ) : ℝ := if n = 0 then tau 0 / 2 else (tau (n - 1) + tau n) / 2
  let p (n : ℕ) : ℝ := (q n + tau n) / 2
  have hq_pos (n : ℕ) : 0 < q n := by
    dsimp [q]; split_ifs
    exacts [half_pos (htau_pos 0), half_pos (add_pos (htau_pos _) (htau_pos _))]
  have hqp_tau (n : ℕ) : q n < p n ∧ p n < tau n := by
    dsimp [p, q]; split_ifs with hn
    · subst hn; constructor <;> linarith [htau_pos 0]
    · have := htau_smono (Nat.sub_lt (Nat.pos_of_ne_zero hn) one_pos); constructor <;> linarith
  have htau_lt_q {n : ℕ} (hn : 0 < n) : tau (n - 1) < q n := by
    simp only [q, hn.ne', ↓reduceIte]; linarith [htau_smono (Nat.sub_lt hn one_pos)]
  let term (i : ℕ) (z : ℝ × ℂ) : X := (z.1 : ℂ) • e i
  let Cell (j : ℕ) (z : ℝ × ℂ) : Prop :=
    0 < z.1 ∧ z.1 ≤ (4⁻¹ : ℝ) ^ (j + 1) ∧ z.1 ≤ 1 / (2 ^ (j + 1) * K j) ∧ z.2 ≠ 0 ∧
    ‖z.2‖ < 1 / ((j : ℝ) + 1) ∧ ‖resolvent T z.2‖ ^ p j ≤ ‖resolvent T z.2 (e j)‖ ∧
    2 * ‖resolvent T z.2‖ ^ q j + 2 ≤ z.1 * ‖resolvent T z.2‖ ^ p j ∧
    max 1 (((j : ℝ) + 1) * |Real.log (z.1 / 2)|) ≤ Real.log ‖resolvent T z.2‖
  let Inv (n : ℕ) (f : ℕ → ℝ × ℂ) : Prop :=
    ∀ j < n, Cell j (f j) ∧ (0 < j → (f j).1 ≤ (f 0).1 / 2 ^ (j + 2)) ∧
      (∀ i < j, (f j).1 ≤ 1 / (2 ^ (j + 2) * max 1 ‖resolvent T (f i).2‖)) ∧
      ‖resolvent T (f j).2 (∑ i ∈ Finset.range j, term i (f i))‖ ≤ ‖resolvent T (f j).2‖ ^ q j
  have hnext_ex (n : ℕ) (f : ℕ → ℝ × ℂ) (hf : Inv n f) :
      ∃ z : ℝ × ℂ, Inv (n + 1) (Function.update f n z) := by
    let histBd : ℝ := if hn : n = 0 then 1 else
      min ((f 0).1 / 2 ^ (n + 2)) ((Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn)
        fun i ↦ 1 / (2 ^ (n + 2) * max 1 ‖resolvent T (f i).2‖))
    have hhist_pos : 0 < histBd := by
      dsimp [histBd]; split_ifs with hn; · exact one_pos
      have := (hf 0 (Nat.pos_of_ne_zero hn)).1.1
      exact lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos one_pos
        (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))
    let cn : ℝ := min ((4⁻¹ : ℝ) ^ (n + 1)) (min (1 / (2 ^ (n + 1) * K n)) histBd)
    have hKp : 0 < K n := lt_of_lt_of_le zero_lt_one (hK_one n)
    have hcn_pos : 0 < cn := lt_min (by positivity) (lt_min (by positivity) hhist_pos)
    have hcn_hist : cn ≤ histBd := (min_le_right _ _).trans (min_le_right _ _)
    let yn : X := ∑ i ∈ Finset.range n, term i (f i)
    have hyn_ev : ∀ᶠ lam : ℂ in 𝓝[≠] 0, ‖resolvent T lam yn‖ ≤ ‖resolvent T lam‖ ^ q n := by
      by_cases hyn0 : yn = 0
      · exact Filter.Eventually.of_forall fun _ ↦ by rw [hyn0, map_zero, norm_zero]; positivity
      · rcases powerIndex_prefix_le hT htau_smono.monotone he_ne he_idx (fun i ↦ (f i).1) n
            (fun i hi ↦ (hf i hi).1.1.ne') with hy0 | ⟨hn_pos, _, hidx⟩
        · exact absurd hy0 hyn0
        · exact (eventually_norm_resolvent_apply_lt_rpow hT hyn0
            (hidx.trans_lt (htau_lt_q hn_pos))).mono fun _ h ↦ h.le
    have hball : ∀ᶠ lam : ℂ in 𝓝[≠] 0, ‖lam‖ < 1 / ((n : ℝ) + 1) :=
      (tendsto_norm_nhdsNE_zero.mono_right nhdsWithin_le_nhds).eventually
        (eventually_lt_nhds (by positivity))
    obtain ⟨lamn, ⟨hlamn, hRn, hpn_lt⟩, hballn, hyn_le, _, hpq4, hlog_bd⟩ :=
      ((frequently_rpow_lt_norm_resolvent_apply hT (he_ne n)
          (he_idx n ▸ (hqp_tau n).2)).and_eventually
        (hball.and (hyn_ev.and ((hT.eventually_log_norm_resolvent_pos.mono fun _ ⟨hR, _⟩ ↦
            Real.one_le_rpow hR.le (hq_pos n).le).and
          ((((tendsto_rpow_atTop (sub_pos.mpr (hqp_tau n).1)).comp
              hT.tendsto_norm_resolvent).eventually_ge_atTop (4 / cn)).and
            ((Real.tendsto_log_atTop.comp hT.tendsto_norm_resolvent).eventually_ge_atTop
              (max 1 (((n : ℝ) + 1) * |Real.log (cn / 2)|)))))))).exists
    have hmain_bd : 2 * ‖resolvent T lamn‖ ^ q n + 2 ≤ cn * ‖resolvent T lamn‖ ^ p n := by
      have hRpos := zero_lt_one.trans hRn
      have h4 := mul_le_mul_of_nonneg_right ((div_le_iff₀' hcn_pos).mp hpq4)
        (Real.rpow_nonneg hRpos.le (q n))
      rw [Function.comp_apply, mul_assoc, ← Real.rpow_add hRpos, sub_add_cancel] at h4; linarith
    refine ⟨(cn, lamn), fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · rcases hf j hjlt with ⟨hcell, h0, hi, hsum⟩; rw [Function.update_of_ne hjlt.ne]
      refine ⟨hcell, fun hj0 ↦ ?_, fun i hii ↦ ?_, ?_⟩
      · rw [Function.update_of_ne (lt_of_le_of_lt (Nat.zero_le j) hjlt).ne]; exact h0 hj0
      · rw [Function.update_of_ne (hii.trans hjlt).ne]; exact hi i hii
      · rwa [sum_range_update_of_le term f n (cn, lamn) hjlt.le]
    · subst hjeq; rw [Function.update_self]
      refine ⟨⟨hcn_pos, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), hlamn,
          hballn, hpn_lt.le, hmain_bd, hlog_bd⟩, fun hj0 ↦ hcn_hist.trans ?_,
        fun i hii ↦ hcn_hist.trans ?_, ?_⟩
      · rw [Function.update_of_ne hj0.ne]; simp only [histBd, hj0.ne', ↓reduceDIte, min_le_left]
      · rw [Function.update_of_ne hii.ne]; dsimp only [histBd]; rw [dite_eq_right (by omega)]
        exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hii))
      · rwa [sum_range_update_of_le term f j (cn, lamn) le_rfl]
  let seq := natUpdateSeq 0 Inv ⟨fun _ ↦ (1, 1), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    fun n f hf ↦ ⟨Classical.choose (hnext_ex n f hf), Classical.choose_spec (hnext_ex n f hf)⟩
  have hseq_agree {k m i : ℕ} (hik : i < k) (hkm : k ≤ m) : (seq m).1 i = (seq k).1 i :=
    natUpdateSeq_agree 0 Inv _ _ hik hkm
  let c (n : ℕ) : ℝ := ((seq (n + 1)).1 n).1
  let lamSeq (n : ℕ) : ℂ := ((seq (n + 1)).1 n).2
  have hsp (n : ℕ) := (seq (n + 1)).2 n (Nat.lt_succ_self n)
  have hc_pos (n : ℕ) : 0 < c n := (hsp n).1.1
  have hc_le4 (n : ℕ) : c n ≤ (4⁻¹ : ℝ) ^ (n + 1) := (hsp n).1.2.1
  have hc_lef0 {n : ℕ} (hn : 0 < n) : c n ≤ c 0 / 2 ^ (n + 2) := by
    have h1 := (hsp n).2.1 hn; change c n ≤ ((seq (n + 1)).1 0).1 / 2 ^ (n + 2) at h1
    rwa [hseq_agree one_pos (Nat.succ_le_succ hn.le)] at h1
  have hc_lei {i n : ℕ} (hin : i < n) :
      c n ≤ 1 / (2 ^ (n + 2) * max 1 ‖resolvent T (lamSeq i)‖) := by
    have h1 := (hsp n).2.2.1 i hin
    change c n ≤ 1 / (2 ^ (n + 2) * max 1 ‖resolvent T ((seq (n + 1)).1 i).2‖) at h1
    rwa [hseq_agree (k := i + 1) (Nat.lt_succ_self i) (Nat.succ_le_succ hin.le)] at h1
  have hy_sum : Summable (fun n : ℕ ↦ (c n : ℂ) • e n) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_ofReal_smul _ (hc_pos n).le, he_norm n, mul_one]; exact hc_le4 n)
      (summable_inv_four_pow_add 1)).of_norm
  let y : X := ∑' n : ℕ, (c n : ℂ) • e n
  have hy_ne : y ≠ 0 := tsum_ne_zero_of_tail_lt hy_sum (by linarith [hc_pos 0] : c 0 / 4 < c 0)
    (by rw [norm_ofReal_smul _ (hc_pos 0).le, he_norm 0, mul_one]) <|
    (norm_tsum_le_geom (fun n ↦ (c (n + 1) : ℂ) • e (n + 1)) (a := (2⁻¹ : ℝ)) (c := c 0 / 8)
      (by norm_num) (by norm_num) fun n ↦ by
        rw [norm_ofReal_smul _ (hc_pos (n + 1)).le, he_norm (n + 1), mul_one]
        exact (hc_lef0 (Nat.succ_pos n)).trans_eq (by
          rw [pow_add, div_eq_mul_inv, mul_inv, ← inv_pow]; norm_num; ring)).trans_eq (by ring)
  have hy_le_s : powerIndex T y ≤ s := by
    rw [powerIndex_def]
    refine limsup_le_of_le (hT.isBoundedUnder_ratio hy_ne).2.isCoboundedUnder_le ?_
    filter_upwards [hT.eventually_log_norm_resolvent_pos, self_mem_nhdsWithin]
      with lam ⟨hR, hlogR⟩ hlam
    have hnorm_y : ‖resolvent T lam y‖ ≤ ‖resolvent T lam‖ ^ s := by
      rw [(resolvent T lam).map_tsum hy_sum]
      refine (norm_tsum_le_geom (fun n ↦ resolvent T lam ((c n : ℂ) • e n)) (a := (2⁻¹ : ℝ))
        (c := 2⁻¹ * ‖resolvent T lam‖ ^ s) (by norm_num) (by norm_num) fun n ↦ ?_).trans_eq
        (by ring)
      rw [(resolvent T lam).map_smul (c n : ℂ) (e n), norm_ofReal_smul _ (hc_pos n).le]
      by_cases hle : ‖lam‖ ≤ ρ n
      · exact (mul_le_mul ((hc_le4 n).trans (pow_le_pow_left₀ (by norm_num)
            (by norm_num : (4⁻¹ : ℝ) ≤ 2⁻¹) _)) (hρ_bd n lam hlam hle) (norm_nonneg _)
          (by positivity)).trans_eq (by rw [pow_succ']; ring)
      · have h1 : ‖resolvent T lam (e n)‖ ≤ K n := ((resolvent T lam).le_opNorm (e n)).trans
          (by rw [he_norm n, mul_one]; exact hK_bd n lam (le_of_not_ge hle))
        have hmul : c n * ‖resolvent T lam (e n)‖ ≤ (2⁻¹ : ℝ) ^ (n + 1) :=
          (mul_le_mul (hsp n).1.2.2.1 h1 (norm_nonneg _)
              ((hc_pos n).le.trans (hsp n).1.2.2.1)).trans_eq <| by
            rw [one_div, mul_inv, mul_assoc,
              inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (hK_one n)).ne', mul_one, inv_pow]
        exact (hmul.trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow hR.le hs_pos.le))).trans_eq (by rw [pow_succ']; ring)
    exact (div_le_iff₀ hlogR).mpr <| (Real.log_le_log (hT.norm_resolvent_apply_pos hlam hy_ne)
      hnorm_y).trans_eq (Real.log_rpow (zero_lt_one.trans hR) s)
  have hs_le_y : s ≤ powerIndex T y := by
    have hseq_bd (n : ℕ) : p n - 1 / ((n : ℝ) + 1) ≤
        Real.log ‖resolvent T (lamSeq n) y‖ / Real.log ‖resolvent T (lamSeq n)‖ := by
      set R := resolvent T (lamSeq n)
      rcases hsp n with ⟨⟨_, _, _, _, _, hR_e, hR_main, hlogbd⟩, _, _, hR_yn⟩
      have htail_norm : ‖R (∑' k : ℕ, (c (n + 1 + k) : ℂ) • e (n + 1 + k))‖ ≤ 1 := by
        rw [R.map_tsum (summable_nat_add_shift hy_sum (n + 1))]
        refine (norm_tsum_le_geom (fun k ↦ R ((c (n + 1 + k) : ℂ) • e (n + 1 + k)))
          (a := 2⁻¹) (c := (2⁻¹ : ℝ) ^ (n + 3)) (by norm_num) (by norm_num) fun k ↦ ?_).trans
          (by rw [show (2⁻¹ : ℝ) ^ (n + 3) / (1 - (2⁻¹ : ℝ)) = (2⁻¹ : ℝ) ^ (n + 2) by
            rw [pow_succ]; ring]; exact pow_le_one₀ (by norm_num) (by norm_num))
        rw [R.map_smul (c (n + 1 + k) : ℂ) (e (n + 1 + k)), norm_ofReal_smul _ (hc_pos _).le]
        refine (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans_eq (by rw [he_norm _, mul_one]))
          (hc_pos _).le).trans <| (mul_le_mul (hc_lei (i := n) (n := n + 1 + k) (by omega))
            (le_max_right 1 ‖R‖) (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [one_div, mul_inv, mul_assoc,
          inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖R‖)).ne', mul_one,
          show n + 1 + k + 2 = n + 3 + k by omega, pow_add, mul_inv, ← inv_pow, ← inv_pow]
      have hlam_yn : ‖R (∑ i ∈ Finset.range n, (c i : ℂ) • e i)‖ ≤ ‖R‖ ^ q n := by
        rwa [Finset.sum_congr rfl fun i hi ↦ congrArg (term i)
          (hseq_agree (k := i + 1) (Nat.lt_succ_self i)
            (Nat.succ_le_succ (Finset.mem_range.mp hi).le))] at hR_yn
      have hterm_norm : c n * ‖R‖ ^ p n ≤ ‖R ((c n : ℂ) • e n)‖ :=
        (mul_le_mul_of_nonneg_left hR_e (hc_pos n).le).trans_eq
          (by rw [R.map_smul, norm_ofReal_smul _ (hc_pos n).le])
      have htri := norm_mid_le_split (y := R y)
        (a := R (∑ i ∈ Finset.range n, (c i : ℂ) • e i)) (b := R ((c n : ℂ) • e n))
        (c := R (∑' k : ℕ, (c (n + 1 + k) : ℂ) • e (n + 1 + k)))
        (by dsimp only [y]; rw [tsum_eq_sum_add_mid_tsum hy_sum n, map_add, map_add])
      have hR1 := one_lt_of_one_le_log (norm_nonneg _) ((le_max_left _ _).trans hlogbd)
      have hdiv_low := log_div_log_ge_of_mul_rpow_le (half_pos (hc_pos n)) hR1
        (by linarith : (c n / 2) * ‖R‖ ^ p n ≤ ‖R y‖)
      have hlog_c : -(1 / ((n : ℝ) + 1)) ≤ Real.log (c n / 2) / Real.log ‖R‖ := by
        rw [neg_le, ← neg_div, div_le_div_iff₀ (Real.log_pos hR1) (by positivity), one_mul,
          mul_comm]
        exact (mul_le_mul_of_nonneg_left (neg_le_abs _)
          (by positivity : (0 : ℝ) ≤ n + 1)).trans ((le_max_right _ _).trans hlogbd)
      linarith
    have hp_tend : Tendsto p atTop (𝓝 s) := by
      have hq_shift : Tendsto (fun n : ℕ ↦ q (n + 1)) atTop (𝓝 s) := by
        simpa [q] using (htau_tend.add ((tendsto_add_atTop_iff_nat 1).mpr htau_tend)).div_const 2
      simpa [p] using (((tendsto_add_atTop_iff_nat 1).mp hq_shift).add htau_tend).div_const 2
    exact le_powerIndex_of_seq hT hy_ne (fun n ↦ (hsp n).1.2.2.2.1) (fun n ↦ (hsp n).1.2.2.2.2.1)
      (by simpa using hp_tend.sub tendsto_one_div_add_atTop_nhds_zero_nat)
      (Filter.Eventually.of_forall hseq_bd)
  rw [mem_powerSet_iff]; exact ⟨y, hy_ne, le_antisymm hy_le_s hs_le_y⟩

end RightClosed

section Nilpotent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma resolvent_of_pow_eq_zero {T : X →L[ℂ] X} {n : ℕ} (hTn : T ^ n = 0)
    {lam : ℂ} (hlam : lam ≠ 0) :
    lam ∈ resolventSet ℂ T ∧
      resolvent T lam = ∑ j ∈ Finset.range n, (lam ^ (j + 1))⁻¹ • T ^ j := by
  let R : X →L[ℂ] X := ∑ j ∈ Finset.range n, (lam ^ (j + 1))⁻¹ • T ^ j
  have h1 : (algebraMap ℂ (X →L[ℂ] X) lam - T) * R = 1 := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum, Algebra.algebraMap_eq_smul_one,
      Finset.sum_congr rfl fun j _ ↦ show (lam • (1 : X →L[ℂ] X)) *
        ((lam ^ (j + 1))⁻¹ • T ^ j) = (lam ^ j)⁻¹ • T ^ j from by rw [smul_mul_smul_comm,
          one_mul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul],
      Finset.sum_congr rfl fun j _ ↦ show T * ((lam ^ (j + 1))⁻¹ • T ^ j) =
        (lam ^ (j + 1))⁻¹ • T ^ (j + 1) from by rw [Algebra.mul_smul_comm, ← pow_succ'],
      ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j ↦ (lam ^ j)⁻¹ • T ^ j) n]
    simp [hTn]
  have hc1 : Commute (algebraMap ℂ (X →L[ℂ] X) lam) R := Algebra.commutes lam R
  have hcomm : Commute (algebraMap ℂ (X →L[ℂ] X) lam - T) R := hc1.sub_left <|
    Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right rfl j).smul_right _
  let u : (X →L[ℂ] X)ˣ := ⟨algebraMap ℂ (X →L[ℂ] X) lam - T, R, h1, hcomm.symm.eq.trans h1⟩
  refine ⟨u.isUnit, ?_⟩
  rw [spectrum.resolvent_eq u.isUnit, show u.isUnit.unit = u from Units.ext (rfl)]; rfl

/-- A nilpotent operator with $T^n = 0$ and $T^{n-1} \neq 0$ is quasinilpotent. -/
theorem isQuasinilpotentOp_of_pow_eq_zero {T : X →L[ℂ] X} {n : ℕ}
    (hTn : T ^ n = 0) (hTn1 : T ^ (n - 1) ≠ 0) : IsQuasinilpotentOp T := by
  rw [isQuasinilpotentOp_iff]; ext lam; simp only [spectrum.mem_iff, Set.mem_singleton_iff]
  refine ⟨fun hnot ↦ by_contra fun hlam ↦ hnot (resolvent_of_pow_eq_zero hTn hlam).1, ?_⟩
  rintro rfl hu; rw [map_zero, zero_sub, IsUnit.neg_iff] at hu
  obtain ⟨u, hu0⟩ := (hTn ▸ hu.pow n : IsUnit (0 : X →L[ℂ] X))
  exact hTn1 (by rw [← one_mul (T ^ (n - 1)), ← u.inv_mul, hu0, mul_zero, zero_mul])

private lemma tendsto_sum_pow_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (v : ℕ → E) :
    Tendsto (fun lam : ℂ ↦ ∑ j ∈ Finset.range k, lam ^ (k - j) • v j) (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ <| by
      simpa using (tendsto_norm_nhdsNE_zero.mono_right nhdsWithin_le_nhds).mul_const
        (∑ j ∈ Finset.range k, ‖v j‖))
  filter_upwards [(tendsto_norm_nhdsNE_zero.mono_right nhdsWithin_le_nhds).eventually_le_const
      (by norm_num : (0 : ℝ) < 1)] with lam hlam
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (norm_nonneg _) hlam
    (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj))) (norm_nonneg _)

private lemma pow_smul_sum_inv_pow {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {k : ℕ} (hk : 1 ≤ k) {lam : ℂ} (hlam : lam ≠ 0) (v : ℕ → E) :
    lam ^ k • ∑ j ∈ Finset.range k, (lam ^ (j + 1))⁻¹ • v j =
      (∑ j ∈ Finset.range (k - 1), lam ^ (k - 1 - j) • v j) + v (k - 1) := by
  rw [Finset.smul_sum, Finset.sum_congr rfl fun j hj ↦ by
    rw [smul_smul, ← pow_sub₀ lam hlam (Finset.mem_range.mp hj),
      show k - (j + 1) = k - 1 - j by omega]]
  nth_rw 1 [(Nat.sub_add_cancel hk).symm]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul]

private lemma tendsto_norm_pow_mul_of_eventually_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {k : ℕ} (v : ℕ → E)
    (heq : ∀ᶠ lam : ℂ in 𝓝[≠] 0, lam ^ k • F lam =
      (∑ j ∈ Finset.range (k - 1), lam ^ (k - 1 - j) • v j) + v (k - 1)) :
    Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ k * ‖F lam‖) (𝓝[≠] 0) (𝓝 ‖v (k - 1)‖) :=
  ((continuous_norm.tendsto _).comp <| by
    simpa using ((tendsto_sum_pow_sub_smul (k - 1) v).add_const (v (k - 1))).congr'
      (heq.mono fun _ h ↦ h.symm)).congr fun lam ↦ by simp [norm_smul, norm_pow]

private lemma tendsto_log_ratio_of_tendsto_mul_pow {f : ℂ → ℝ} {k : ℕ} {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ k * f lam) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun lam : ℂ ↦ Real.log (f lam) / Real.log (‖lam‖⁻¹)) (𝓝[≠] 0) (𝓝 (k : ℝ)) := by
  have hlog_inv : Tendsto (fun lam : ℂ ↦ Real.log (‖lam‖⁻¹)) (𝓝[≠] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  refine (show Tendsto (fun lam : ℂ ↦ (k : ℝ) + Real.log (‖lam‖ ^ k * f lam) /
      Real.log (‖lam‖⁻¹)) (𝓝[≠] 0) (𝓝 (k : ℝ)) by
    simpa using tendsto_const_nhds.add
      (((Real.continuousAt_log hc.ne').tendsto.comp ht).div_atTop hlog_inv)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_nhds hc), hlog_inv.eventually_gt_atTop 0,
    self_mem_nhdsWithin] with lam hp hlinv hlam
  have hln := norm_pos_iff.mpr hlam
  have hlog_ne : Real.log ‖lam‖ ≠ 0 := by rw [Real.log_inv] at hlinv; linarith
  rw [Real.log_mul (pow_pos hln k).ne' (pos_of_mul_pos_right hp (pow_nonneg hln.le k)).ne',
    Real.log_pow, Real.log_inv, add_div, div_neg, mul_div_cancel_right₀ _ hlog_ne]; ring

private lemma powerIndex_of_pow_eq_zero {T : X →L[ℂ] X} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hmn : m ≤ n) (hTn : T ^ n = 0) (hTn1 : T ^ (n - 1) ≠ 0) {x : X}
    (hTmx : (T ^ m) x = 0) (hTm1x : (T ^ (m - 1)) x ≠ 0) :
    powerIndex T x = (m : ℝ) / (n : ℝ) := by
  have heqT : ∀ᶠ lam : ℂ in 𝓝[≠] 0, lam ^ n • resolvent T lam =
      (∑ j ∈ Finset.range (n - 1), lam ^ (n - 1 - j) • T ^ j) + T ^ (n - 1) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦
      (resolvent_of_pow_eq_zero hTn hlam).2 ▸ pow_smul_sum_inv_pow hn hlam (fun j ↦ T ^ j)
  have heqx : ∀ᶠ lam : ℂ in 𝓝[≠] 0, lam ^ m • resolvent T lam x =
      (∑ j ∈ Finset.range (m - 1), lam ^ (m - 1 - j) • (T ^ j) x) + (T ^ (m - 1)) x :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦ by
      rw [(resolvent_of_pow_eq_zero hTn hlam).2, sum_apply, ← Nat.add_sub_of_le hmn,
        Finset.sum_range_add]
      rw [Finset.sum_eq_zero (s := Finset.range (n - m)) fun j _ ↦ by
          simp [smul_apply, add_comm m j, pow_add, mul_apply_eq_comp, hTmx],
        add_zero, Finset.sum_congr rfl fun j _ ↦ by rw [smul_apply]]
      exact pow_smul_sum_inv_pow hm hlam (fun j ↦ (T ^ j) x)
  have hratio : Tendsto (fun lam : ℂ ↦ Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖)
      (𝓝[≠] 0) (𝓝 ((m : ℝ) / (n : ℝ))) :=
    ((tendsto_log_ratio_of_tendsto_mul_pow (norm_pos_iff.mpr hTm1x)
        (tendsto_norm_pow_mul_of_eventually_smul (fun j ↦ (T ^ j) x) heqx)).div
      (tendsto_log_ratio_of_tendsto_mul_pow (norm_pos_iff.mpr hTn1)
        (tendsto_norm_pow_mul_of_eventually_smul (fun j ↦ T ^ j) heqT))
      (Nat.cast_ne_zero.mpr (by omega))).congr' <| by
        filter_upwards [(Real.tendsto_log_atTop.comp
          (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)).eventually_gt_atTop 0]
          with lam hlinv
        exact div_div_div_cancel_right₀ hlinv.ne' _ _
  rw [powerIndex_def]; exact hratio.limsup_eq

/-- Nilpotent power-set formula (`[DY3, Example 6.1]`, `L393`): if $T^n = 0$ and
$T^{n-1} \neq 0$ ($n \ge 1$), then $\Lambda(T) = \{j / n : 1 \le j \le n\}$. -/
theorem powerSet_of_pow_eq_zero {T : X →L[ℂ] X} {n : ℕ} (hn : 1 ≤ n)
    (hTn : T ^ n = 0) (hTn1 : T ^ (n - 1) ≠ 0) :
    powerSet T = {k : ℝ | ∃ j ∈ Finset.Icc 1 n, (j : ℝ) / (n : ℝ) = k} := by
  ext k; rw [mem_powerSet_iff]; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]; constructor
  · rintro ⟨x, hx, rfl⟩
    have hex : ∃ m : ℕ, (T ^ m) x = 0 := ⟨n, by rw [hTn, zero_apply]⟩
    classical
    let m := Nat.find hex; have hTmx : (T ^ m) x = 0 := Nat.find_spec hex
    have hmn := Nat.find_min' hex (by rw [hTn, zero_apply])
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
      rw [hm0, pow_zero, one_apply_eq_self] at hTmx; exact hx hTmx
    exact ⟨m, ⟨hm1, hmn⟩, (powerIndex_of_pow_eq_zero hn hm1 hmn hTn hTn1 hTmx
      (Nat.find_min hex (Nat.sub_lt hm1 one_pos))).symm⟩
  · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : X, (T ^ (n - 1)) v ≠ 0 := by
      by_contra! h0; exact hTn1 (ContinuousLinearMap.ext h0)
    let x : X := (T ^ (n - j)) v
    have hTj1x : (T ^ (j - 1)) x = (T ^ (n - 1)) v := by
      change (T ^ (j - 1) * T ^ (n - j)) v = _
      rw [← pow_add, show j - 1 + (n - j) = n - 1 by omega]
    have hTjx : (T ^ j) x = 0 := by
      change (T ^ j * T ^ (n - j)) v = 0
      rw [← pow_add, show j + (n - j) = n by omega, hTn, zero_apply]
    exact ⟨x, fun hx0 ↦ by rw [hx0, map_zero] at hTj1x; exact hv hTj1x.symm,
      powerIndex_of_pow_eq_zero hn hj1 hjn hTn hTn1 hTjx (hTj1x ▸ hv)⟩

/-- Every nilpotent quasinilpotent operator admits a positive nilpotency index $n \ge 1$ with
$\Lambda(T) = \{j / n : 1 \le j \le n\}$. -/
theorem IsQuasinilpotentOp.powerSet_of_nilpotent {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    (hnil : IsNilpotent T) :
    ∃ n : ℕ, 1 ≤ n ∧ T ^ n = 0 ∧ T ^ (n - 1) ≠ 0 ∧
      powerSet T = {k : ℝ | ∃ j ∈ Finset.Icc 1 n, (j : ℝ) / (n : ℝ) = k} := by
  have : Nontrivial X := hT.nontrivial; classical
  let n := Nat.find hnil; have hTn : T ^ n = 0 := Nat.find_spec hnil
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ by
    rw [hn0, pow_zero] at hTn; exact one_ne_zero hTn
  exact ⟨n, hn1, hTn, Nat.find_min hnil (Nat.sub_lt hn1 one_pos),
    powerSet_of_pow_eq_zero hn1 hTn (Nat.find_min hnil (Nat.sub_lt hn1 one_pos))⟩

/-- If $T$ is quasinilpotent and nilpotent, then $1 \in \Lambda(T)$. -/
theorem IsQuasinilpotentOp.one_mem_powerSet_of_nilpotent {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) (hnil : IsNilpotent T) : (1 : ℝ) ∈ powerSet T := by
  obtain ⟨n, hn1, _, _, hpow⟩ := hT.powerSet_of_nilpotent hnil; rw [hpow]
  exact ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, div_self (Nat.cast_ne_zero.mpr (by omega))⟩

end Nilpotent

section TheoremA

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Theorem `\ref{dlA}` (`L351-353`, proof `L392-535`): for every quasinilpotent operator
$T \in \mathcal{B}(X)$ on a complex Banach space, $1 \in \Lambda(T)$. -/
theorem IsQuasinilpotentOp.one_mem_powerSet {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) :
    (1 : ℝ) ∈ powerSet T := by
  by_cases hnil : IsNilpotent T
  · exact hT.one_mem_powerSet_of_nilpotent hnil
  by_contra h1
  have : Nontrivial X := hT.nontrivial
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (X := X)
  have hne_ps : (powerSet T).Nonempty :=
    ⟨powerIndex T e₀, powerIndex_mem_powerSet (norm_ne_zero_iff.mp (he₀ ▸ one_ne_zero))⟩
  have hbdd_ps : BddAbove (powerSet T) := ⟨1, fun _ hx ↦ (hT.powerSet_subset_Icc hx).2⟩
  have hsSup_lt : sSup (powerSet T) < 1 := lt_of_le_of_ne
    (csSup_le hne_ps fun _ hx ↦ (hT.powerSet_subset_Icc hx).2) fun h ↦ h1 <| h ▸
      (isRightClosed_iff _).mp hT.isRightClosed_powerSet (powerSet T) hne_ps hbdd_ps Subset.rfl
  have hM_lt : max (sSup (powerSet T)) (1 / 2) < 1 := max_lt hsSup_lt (by norm_num)
  let q : ℝ := (max (sSup (powerSet T)) (1 / 2) + 1) / 2
  have hq_lt : q < 1 := by dsimp [q]; linarith [hM_lt]
  have hidx_lt_q (x : X) (hx : x ≠ 0) : powerIndex T x < q := by
    have := (le_csSup hbdd_ps (powerIndex_mem_powerSet hx)).trans (le_max_left _ (1 / 2))
    dsimp [q]; linarith [hM_lt]
  let term (i : ℕ) (z : X × ℝ × ℂ) : X := (((4⁻¹ : ℝ) ^ (i + 1) : ℝ) : ℂ) • z.1
  let StepCell (k : ℕ) (lamk : ℂ) (z : X × ℝ × ℂ) : Prop :=
    0 < z.2.1 ∧ z.2.1 < ‖lamk‖ ∧ z.2.1 < 1 / ((k : ℝ) + 1) ∧ ‖z.2.2‖ < z.2.1 ∧
    (∀ w : ℂ, ‖w‖ = ‖z.2.2‖ → ‖resolvent T w‖ ≤ ‖resolvent T z.2.2‖) ∧
    (1 - 1 / (((k + 2).factorial : ℝ) * 4 ^ (k + 2))) * ‖resolvent T z.2.2‖ ≤
      ‖resolvent T z.2.2 z.1‖
  let StepInv (n : ℕ) (f : ℕ → X × ℝ × ℂ) : Prop :=
    (∀ j ≤ n, ‖(f j).1‖ = 1 ∧ (f j).2.2 ≠ 0) ∧
    (∀ k < n, StepCell k (f k).2.2 (f (k + 1)) ∧
      ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ (f (k + 1)).2.1 →
        ‖resolvent T w (∑ i ∈ Finset.range (k + 1), term i (f i))‖ < ‖resolvent T w‖ ^ q ∧
        ((k : ℝ) + 2) ^ (k + 2) < ‖resolvent T w‖)
  have hstep_ex (n : ℕ) (f : ℕ → X × ℝ × ℂ) (hf : StepInv n f) :
      ∃ z : X × ℝ × ℂ, StepInv (n + 1) (Function.update f (n + 1) z) := by
    let yn : X := ∑ i ∈ Finset.range (n + 1), term i (f i)
    have hyn_ne : yn ≠ 0 := norm_ne_zero_iff.mp <| by
      have h0 : ‖(((4⁻¹ : ℝ) : ℂ) • (f 0).1)‖ = 1 / 4 := by
        simpa using norm_inv_four_pow_smul 1 (hf.1 0 (Nat.zero_le n)).1
      have htail := norm_range_inv_four_tail_le (n := n) fun i hi ↦ (hf.1 (i + 1) hi).1
      have htri := norm_mid_le_split (y := yn) (a := 0) (b := (((4⁻¹ : ℝ) : ℂ) • (f 0).1))
        (c := ∑ i ∈ Finset.range n, (((4⁻¹ : ℝ) ^ (i + 2) : ℝ) : ℂ) • (f (i + 1)).1)
        (by dsimp [yn, term]; rw [zero_add, Finset.sum_range_succ', pow_one, add_comm])
      rw [norm_zero, add_zero] at htri; linarith
    obtain ⟨δ, hδ, hball⟩ := eventually_nhdsWithin_zero_ball <|
      (eventually_norm_resolvent_apply_lt_rpow hT hyn_ne (hidx_lt_q yn hyn_ne)).and
        (hT.tendsto_norm_resolvent.eventually_gt_atTop (((n : ℝ) + 2) ^ (n + 2)))
    have hlamn_pos := norm_pos_iff.mpr (hf.1 n le_rfl).2
    let rn : ℝ := min δ (min (‖(f n).2.2‖ / 2) (1 / (2 * ((n : ℝ) + 1))))
    have hrn_pos : 0 < rn := lt_min hδ (lt_min (half_pos hlamn_pos) (by positivity))
    have hrn_inv : rn < 1 / ((n : ℝ) + 1) := (min_le_right _ _).trans_lt <|
      (min_le_right _ _).trans_lt <|
        one_div_lt_one_div_of_lt (by positivity) (lt_two_mul_self (by positivity))
    obtain ⟨lam_next, hlam_next_norm, hlam_next_max⟩ :=
      exists_sphere_isMaxOn_norm_resolvent hT (half_pos hrn_pos)
    have hfac_lt : 1 - 1 / (((n + 2).factorial : ℝ) * 4 ^ (n + 2)) < 1 := by
      have := Nat.factorial_pos (n + 2); exact sub_lt_self 1 (by positivity)
    obtain ⟨e_next, he_next_norm, he_next_bd⟩ :=
      exists_unit_norm_le_opNorm (resolvent T lam_next) hfac_lt
    refine ⟨(e_next, rn, lam_next), fun j hj ↦ ?_, fun k hk ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hjlt | hjeq
      · rw [Function.update_of_ne hjlt.ne]; exact hf.1 j (Nat.lt_succ_iff.mp hjlt)
      · rw [hjeq, Function.update_self]
        exact ⟨he_next_norm, norm_ne_zero_iff.mp (hlam_next_norm ▸ half_pos hrn_pos).ne'⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        refine ⟨(hf.2 k hklt).1, fun w hw hle ↦ ?_⟩
        rw [sum_range_update_of_le term f (n + 1) (e_next, rn, lam_next)
          (Nat.succ_le_succ hklt.le)]
        exact (hf.2 k hklt).2 w hw hle
      · subst hkeq; rw [Function.update_self, Function.update_of_ne (Nat.lt_succ_self k).ne]
        refine ⟨⟨hrn_pos,
            (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hlamn_pos)),
            hrn_inv, by rw [hlam_next_norm]; exact half_lt_self hrn_pos,
            fun w hw ↦ hlam_next_max w (hw.trans hlam_next_norm), he_next_bd⟩,
          fun w hw hle ↦ ?_⟩
        rw [sum_range_update_of_le term f (k + 1) (e_next, rn, lam_next) le_rfl]
        exact hball w hw (hle.trans (min_le_left _ _))
  let seq := natUpdateSeq 1 StepInv
    ⟨fun _ ↦ (e₀, 1, 1), fun _ _ ↦ ⟨he₀, one_ne_zero⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    fun n f hf ↦ ⟨Classical.choose (hstep_ex n f hf), Classical.choose_spec (hstep_ex n f hf)⟩
  have hseq_agree {k m i : ℕ} (hik : i ≤ k) (hkm : k ≤ m) : (seq m).1 i = (seq k).1 i :=
    natUpdateSeq_agree 1 StepInv _ _ (Nat.lt_succ_of_le hik) hkm
  let e (n : ℕ) : X := ((seq n).1 n).1
  let r (n : ℕ) : ℝ := ((seq (n + 1)).1 (n + 1)).2.1
  let lam (n : ℕ) : ℂ := ((seq n).1 n).2.2
  have hsp (n : ℕ) := (seq (n + 1)).2.2 n (Nat.lt_succ_self n)
  have he_norm (n : ℕ) : ‖e n‖ = 1 := ((seq n).2.1 n le_rfl).1
  have hlam_ne (n : ℕ) : lam n ≠ 0 := ((seq n).2.1 n le_rfl).2
  have hr_ball (n : ℕ) (w : ℂ) (hw : w ≠ 0) (hle : ‖w‖ ≤ r n) :
      ‖resolvent T w (∑ i ∈ Finset.range (n + 1), (((4⁻¹ : ℝ) ^ (i + 1) : ℝ) : ℂ) • e i)‖ <
        ‖resolvent T w‖ ^ q ∧ ((n : ℝ) + 2) ^ (n + 2) < ‖resolvent T w‖ := by
    have h := (hsp n).2 w hw hle
    rwa [Finset.sum_congr rfl fun i hi ↦ congrArg (term i)
      (hseq_agree le_rfl (Nat.le_of_lt (Finset.mem_range.mp hi)))] at h
  let x (k : ℕ) : X := (((4⁻¹ : ℝ) ^ (k + 1) : ℝ) : ℂ) • e k
  have hx_sum : Summable x := ((summable_inv_four_pow_add 1).congr fun k ↦
    (norm_inv_four_pow_smul (k + 1) (he_norm k)).symm).of_norm
  let y : X := ∑' k : ℕ, x k
  have hy_ne : y ≠ 0 := tsum_ne_zero_of_tail_lt hx_sum (by norm_num : (1 / 12 : ℝ) < 1 / 4)
    (by dsimp only [x]; rw [norm_inv_four_pow_smul 1 (he_norm 0)]; norm_num) <|
    (norm_tsum_le_geom (fun k ↦ x (k + 1)) (a := (4⁻¹ : ℝ)) (c := (4⁻¹ : ℝ) ^ 2)
      (by norm_num) (by norm_num) fun k ↦ by
        rw [norm_inv_four_pow_smul (k + 2) (he_norm _), add_comm k 2, pow_add]).trans_eq
      (by norm_num)
  have hev_m : ∀ᶠ m : ℕ in atTop, 4 * ((m : ℝ) + 2) ^ (q - 1) ≤ 1 / 2 :=
    ((((tendsto_rpow_neg_atTop (sub_pos.mpr hq_lt)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).congr
      fun m ↦ by dsimp only [Function.comp_def]; rw [neg_sub]).const_mul 4).eventually
      (eventually_le_nhds (by norm_num : (4 * 0 : ℝ) < 1 / 2))
  have hm_bd : ∀ᶠ m : ℕ in atTop,
      1 - ((m + 3 : ℝ) * Real.log 4) / (((m : ℝ) + 2) * Real.log ((m : ℝ) + 2)) ≤
        Real.log ‖resolvent T (lam (m + 1)) y‖ / Real.log ‖resolvent T (lam (m + 1))‖ := by
    filter_upwards [hev_m] with m hm
    set R := resolvent T (lam (m + 1))
    obtain ⟨hRm_ym, hRm_gt⟩ := hr_ball m (lam (m + 1)) (hlam_ne (m + 1)) (hsp m).1.2.2.2.1.le
    change ‖R (∑ i ∈ Finset.range (m + 1), x i)‖ < ‖R‖ ^ q at hRm_ym
    have hR1 : 1 < ‖R‖ := lt_of_le_of_lt ((by linarith : (1 : ℝ) ≤ (m : ℝ) + 2).trans <|
      le_self_pow₀ (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2) (by omega)) hRm_gt
    have htail_norm : ‖R (∑' k : ℕ, x (m + 2 + k))‖ ≤ ‖R‖ * ((4⁻¹ : ℝ) ^ (m + 2) / 3) :=
      (norm_map_tsum_le_geom R (summable_nat_add_shift hx_sum (m + 2)) (a := (4⁻¹ : ℝ))
        (c := (4⁻¹ : ℝ) ^ (m + 3)) (by norm_num) (by norm_num) fun k ↦ by
          dsimp only [x]; rw [norm_inv_four_pow_smul (m + 2 + k + 1) (he_norm _),
            show m + 2 + k + 1 = m + 3 + k by omega, pow_add]).trans_eq
        (by rw [pow_succ]; norm_num; ring)
    have hxm_norm : ‖R‖ * (4⁻¹ : ℝ) ^ (m + 2) *
        (1 - 1 / (((m + 2).factorial : ℝ) * 4 ^ (m + 2))) ≤ ‖R (x (m + 1))‖ := by
      rw [show x (m + 1) = (((4⁻¹ : ℝ) ^ (m + 2) : ℝ) : ℂ) • e (m + 1) from rfl, R.map_smul,
        norm_ofReal_smul _ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hsp m).1.2.2.2.2.2 (by positivity)).trans_eq' (by ring)
    have htri := norm_mid_le_split (y := R y) (a := R (∑ i ∈ Finset.range (m + 1), x i))
      (b := R (x (m + 1))) (c := R (∑' k : ℕ, x (m + 2 + k)))
      (by dsimp only [y]; rw [tsum_eq_sum_add_mid_tsum hx_sum (m + 1), map_add, map_add])
    have hRq_eq : ‖R‖ ^ q = ‖R‖ * (4⁻¹ : ℝ) ^ (m + 2) * (4 ^ (m + 2) * ‖R‖ ^ (q - 1)) := by
      have h1 : (4⁻¹ : ℝ) ^ (m + 2) * 4 ^ (m + 2) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add (zero_lt_one.trans hR1), Real.rpow_one]
      exact (mul_one _).symm.trans (by rw [← h1]; ring)
    have hfac_ge : (1 : ℝ) / 2 ≤ 1 - 1 / (((m + 2).factorial : ℝ) * 4 ^ (m + 2)) - 1 / 3 := by
      have h1 : (1 : ℝ) ≤ (m + 2).factorial := by exact_mod_cast Nat.factorial_pos (m + 2)
      have h4 : (6 : ℝ) ≤ 4 ^ (m + 2) :=
        (by norm_num : (6 : ℝ) ≤ 4 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6)
        (by nlinarith : (6 : ℝ) ≤ ((m + 2).factorial : ℝ) * 4 ^ (m + 2))]
    have htail_q_le : 4 ^ (m + 2) * ‖R‖ ^ (q - 1) ≤ 1 / 4 := by
      have hrpow_le : ‖R‖ ^ (q - 1) ≤ (((m : ℝ) + 2) ^ (q - 1)) ^ (m + 2) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hRm_gt.le (sub_neg.mpr hq_lt).le).trans_eq <|
          by rw [← Real.rpow_natCast ((m : ℝ) + 2), ← Real.rpow_mul (by positivity), mul_comm,
            Real.rpow_mul (by positivity), Real.rpow_natCast]
      have hmul : 4 ^ (m + 2) * ‖R‖ ^ (q - 1) ≤ (4 * ((m : ℝ) + 2) ^ (q - 1)) ^ (m + 2) := by
        rw [mul_pow]; gcongr
      exact (hmul.trans (pow_le_pow_left₀ (by positivity) hm _)).trans <|
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ m + 2)).trans_eq
          (by norm_num)
    have hRy_low : (4⁻¹ : ℝ) ^ (m + 3) * ‖R‖ ^ (1 : ℝ) ≤ ‖R y‖ := by
      have h1 : ‖R‖ * (4⁻¹ : ℝ) ^ (m + 2) * (1 / 4) ≤ ‖R‖ * (4⁻¹ : ℝ) ^ (m + 2) *
          (1 - 1 / (((m + 2).factorial : ℝ) * 4 ^ (m + 2)) - 1 / 3 -
            4 ^ (m + 2) * ‖R‖ ^ (q - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [Real.rpow_one]
      linarith [show (4⁻¹ : ℝ) ^ (m + 3) * ‖R‖ = ‖R‖ * (4⁻¹ : ℝ) ^ (m + 2) * (1 / 4) by
          rw [pow_succ]; norm_num; ring,
        show ‖R‖ * (4⁻¹ : ℝ) ^ (m + 2) * (1 - 1 / (((m + 2).factorial : ℝ) * 4 ^ (m + 2)) -
          1 / 3 - 4 ^ (m + 2) * ‖R‖ ^ (q - 1)) = ‖R‖ * (4⁻¹ : ℝ) ^ (m + 2) *
          (1 - 1 / (((m + 2).factorial : ℝ) * 4 ^ (m + 2))) -
          ‖R‖ * ((4⁻¹ : ℝ) ^ (m + 2) / 3) - ‖R‖ ^ q by rw [hRq_eq]; ring]
    have hdiv1 := log_div_log_ge_of_mul_rpow_le (by positivity : (0 : ℝ) < (4⁻¹ : ℝ) ^ (m + 3))
      hR1 hRy_low
    rw [Real.log_pow, Real.log_inv, mul_neg, neg_div, ← sub_eq_add_neg] at hdiv1
    push_cast at hdiv1
    have hdiv2 := div_le_div_of_nonneg_left
      (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 3) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le)
      (mul_pos (by positivity : (0 : ℝ) < m + 2) (Real.log_pos (by linarith : (1 : ℝ) < m + 2)))
      (by simpa [Real.log_pow] using Real.log_le_log (by positivity) hRm_gt.le :
        ((m : ℝ) + 2) * Real.log ((m : ℝ) + 2) ≤ Real.log ‖R‖)
    linarith
  have herr_tend : Tendsto (fun m : ℕ ↦
      1 - ((m + 3 : ℝ) * Real.log 4) / (((m : ℝ) + 2) * Real.log ((m : ℝ) + 2))) atTop (𝓝 1) := by
    have hm2 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3) / ((m : ℝ) + 2)) atTop (𝓝 1) :=
      (add_zero (1 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hm2)).congr fun m ↦ by field_simp; ring
    simpa [div_mul_div_comm] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hratio.mul (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hm2)))
  have h1_le_y : 1 ≤ powerIndex T y := le_powerIndex_of_seq hT hy_ne (fun m ↦ hlam_ne (m + 1))
    (fun m ↦ (hsp m).1.2.2.2.1.trans (hsp m).1.2.2.1) herr_tend hm_bd
  linarith [hidx_lt_q y hy_ne]

end TheoremA

section Witness

/-- `ContinuousLinearMap.complexShear` is nilpotent of index $2$. -/
private lemma complexShear_pow_two_eq_zero : ContinuousLinearMap.complexShear ^ 2 = 0 :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp [sq, mul_apply_eq_comp, ContinuousLinearMap.complexShear_apply]

/-- `ContinuousLinearMap.complexShear` is a quasinilpotent bounded linear operator on
$\mathbb{C} \times \mathbb{C}$. -/
theorem isQuasinilpotentOp_complexShear : IsQuasinilpotentOp ContinuousLinearMap.complexShear :=
  isQuasinilpotentOp_of_pow_eq_zero (n := 2) complexShear_pow_two_eq_zero
    (by simpa using ContinuousLinearMap.complexShear_ne_zero)

/-- Exact power set of the nilpotent shear witness `ContinuousLinearMap.complexShear`:
$\Lambda(\mathrm{complexShear}) = \{1/2, 1\}$. -/
theorem powerSet_complexShear : powerSet ContinuousLinearMap.complexShear = {1 / 2, 1} := by
  rw [powerSet_of_pow_eq_zero (n := 2) (by norm_num) complexShear_pow_two_eq_zero
    (by simpa using ContinuousLinearMap.complexShear_ne_zero)]
  ext k; simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, ⟨hj1, hj2⟩, hj⟩ ↦ by interval_cases j <;> norm_num [← hj],
    fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨1, by decide, by norm_num⟩;
      exact ⟨2, by decide, by norm_num⟩]⟩

/-- The concrete nontrivial nilpotent witness `ContinuousLinearMap.complexShear` satisfies
$1 \in \Lambda(\mathrm{complexShear})$. -/
theorem one_mem_powerSet_complexShear : (1 : ℝ) ∈ powerSet ContinuousLinearMap.complexShear :=
  isQuasinilpotentOp_complexShear.one_mem_powerSet

/-- The power set of `ContinuousLinearMap.complexShear` is right closed. -/
theorem isRightClosed_powerSet_complexShear :
    IsRightClosed (powerSet ContinuousLinearMap.complexShear) :=
  isQuasinilpotentOp_complexShear.isRightClosed_powerSet

end Witness

end Papers.arxiv_2607_01614
