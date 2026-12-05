module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Separatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2607_02779.Basic
public import Papers.arxiv_2607_02779.Equilibria

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Phase-Plane Structure, Speed Barrier, and Saddle-Cutoff Helpers

Formalizes the foundational phase-plane properties of mass-conserving Fisher-KPP travelling waves
from Section 2.2 (Figs. 2–3) of Georgia R. Weatherley, Adrianne L. Jenner, and
Michael C. Dallaston, *Invading and receding travelling waves of the Fisher-KPP equation with a
mass-conserving, moving boundary* (`arXiv:2607.02779`).

## Main declarations

* `IsNormalizedMassConservingProfile`, `isNormalized_of_isMassConservingTW`, `eqOn_Iic_of_tw_eq`
* `hasDerivAt_hamiltonianZero_of_tw`, `exists_seq_deriv_hamiltonian_tendsto`
* `not_exists_isMassConservingTW_of_two_le`
* `eq_one_of_profile_zero`, `eq_one_of_isMassConservingTW_zero`
* `profile_range_and_deriv_of_pos`, `profile_range_and_deriv_of_neg`
* `front_lt_one_sub_sq_div_four_of_profile`, `front_lt_one_sub_sq_div_four`
* `invCutoff`, `recCutoff`, `eqOn_Iic_dampedGlobalFlow`,
  `saddleRisingDomain_eq_univ_or_exists_zero`

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2607_02779

/-! ### 1. General Properties, Speed Barrier `c ≥ 2`, Hamiltonian, and `c = 0` -/

/-- A normalized mass-conserving travelling-wave profile of speed `c` (independent of the boundary
velocity law `f`): `U` solves `U'' + c U' + U(1 - U) = 0` on `(-∞, 0]`, approaches `1` as
`z → -∞`, satisfies `U'(0) = -U(0) c`, and stays strictly positive on `(-∞, 0]`. -/
def IsNormalizedMassConservingProfile (c : ℝ) (U : ℝ → ℝ) : Prop :=
  IsTravellingWaveODE c U ∧ Tendsto U atBot (𝓝 1) ∧ deriv U 0 = -U 0 * c ∧ ∀ z ≤ 0, 0 < U z

lemma isNormalizedMassConservingProfile_def (c : ℝ) (U : ℝ → ℝ) :
    IsNormalizedMassConservingProfile c U =
      (IsTravellingWaveODE c U ∧ Tendsto U atBot (𝓝 1) ∧
        deriv U 0 = -U 0 * c ∧ ∀ z ≤ 0, 0 < U z) := by rfl

@[simp]
lemma isNormalizedMassConservingProfile_iff (c : ℝ) (U : ℝ → ℝ) :
    IsNormalizedMassConservingProfile c U ↔
      IsTravellingWaveODE c U ∧ Tendsto U atBot (𝓝 1) ∧
        deriv U 0 = -U 0 * c ∧ ∀ z ≤ 0, 0 < U z := by rfl

/-- Any mass-conserving travelling wave `U` of speed `c` (for any boundary velocity law `f`) is
a normalized mass-conserving profile of speed `c`. -/
lemma isNormalized_of_isMassConservingTW {c : ℝ} {f : ℝ → ℝ} {U : ℝ → ℝ}
    (h : IsMassConservingTW c f U) : IsNormalizedMassConservingProfile c U := by
  rw [isMassConservingTW_iff] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private lemma tw_at {c : ℝ} {U : ℝ → ℝ} (hode : IsTravellingWaveODE c U) {z : ℝ} (hz : z ≤ 0) :
    HasDerivAt U (deriv U z) z ∧
      HasDerivAt (deriv U) (-c * deriv U z - U z * (1 - U z)) z :=
  (isTravellingWaveODE_iff c U).mp hode z hz

private lemma continuousOn_of_tw {c : ℝ} {U : ℝ → ℝ} (hode : IsTravellingWaveODE c U) :
    ContinuousOn U (Iic 0) ∧ ContinuousOn (deriv U) (Iic 0) :=
  ⟨fun _ hz ↦ (tw_at hode hz).1.continuousAt.continuousWithinAt,
   fun _ hz ↦ (tw_at hode hz).2.continuousAt.continuousWithinAt⟩

/-- Local monotonicity left of a critical point with negative second derivative. -/
private lemma exists_lt_of_deriv_zero_second_neg {U : ℝ → ℝ} {a m : ℝ} (ham : a < m)
    (hcont : ContinuousOn U (Icc a m)) {d₂ : ℝ} (hd₂ : d₂ < 0)
    (hd : HasDerivAt (deriv U) d₂ m) (hdm : deriv U m = 0) : ∃ y ∈ Ico a m, U y < U m := by
  have hev := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono m fun _ (hx : _ ∈ Ioo a m) ↦ ne_of_lt hx.2)).eventually (Iio_mem_nhds hd₂)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  let y := max a (m - δ / 2)
  have hym : y < m := max_lt ham (by linarith)
  have hmono : StrictMonoOn U (Icc y m) := strictMonoOn_of_deriv_pos (convex_Icc y m)
    (hcont.mono fun _ ht ↦ ⟨(le_max_left _ _).trans ht.1, ht.2⟩) fun t ht ↦ by
      rw [interior_Icc] at ht
      have hdist : dist t m < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
        linarith [(le_max_right a (m - δ / 2)).trans_lt ht.1]
      have hsl := h hdist ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
      rw [slope_def_field, hdm, sub_zero] at hsl
      exact ((div_neg_iff.mp hsl).resolve_right fun h' ↦ (sub_neg.mpr ht.2).not_gt h'.2).1
  exact ⟨y, ⟨le_max_left _ _, hym⟩,
    hmono (left_mem_Icc.mpr hym.le) (right_mem_Icc.mpr hym.le) hym⟩

/-- Rightmost zero of a continuous function `g` on `[z₁, 0]` with `g(z₁) ≥ 0 > g(0)`. -/
private lemma exists_rightmost_zero_of_nonneg_neg {g : ℝ → ℝ} {z₁ : ℝ} (hz₁ : z₁ ≤ 0)
    (hcont : ContinuousOn g (Icc z₁ 0)) (h1 : 0 ≤ g z₁) (h0 : g 0 < 0)
    (hd : ∀ z ∈ Icc z₁ 0, HasDerivAt g (deriv g z) z) :
    ∃ z₀ ∈ Ico z₁ 0, g z₀ = 0 ∧ deriv g z₀ ≤ 0 := by
  let S := {z ∈ Icc z₁ 0 | 0 ≤ g z}
  have hS_bdd : BddAbove S := ⟨0, fun _ hz ↦ hz.1.2⟩
  let z₀ := sSup S
  have hz₀_mem : z₀ ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
      ⟨z₁, left_mem_Icc.mpr hz₁, h1⟩ hS_bdd
  have hz₀_lt : z₀ < 0 := lt_of_le_of_ne hz₀_mem.1.2 fun h ↦ not_le_of_gt h0 (h ▸ hz₀_mem.2)
  have hneg : ∀ z ∈ Ioo z₀ 0, g z < 0 := fun z hz ↦ by
    by_contra hge
    exact (le_csSup hS_bdd
      ⟨⟨hz₀_mem.1.1.trans hz.1.le, hz.2.le⟩, not_lt.mp hge⟩).not_gt hz.1
  have hne : (𝓝[Ioo z₀ 0] z₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hz₀_lt.ne]
    exact left_mem_Icc.mpr hz₀_lt.le
  have hgz₀ : g z₀ = 0 := le_antisymm
    (le_of_tendsto ((hd z₀ hz₀_mem.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo z₀ 0)))
      (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (hneg z hz).le)) hz₀_mem.2
  have hd_np : deriv g z₀ ≤ 0 := le_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp (hd z₀ hz₀_mem.1)).mono_left
      (nhdsWithin_mono z₀ fun _ (hx : _ ∈ Ioo z₀ 0) ↦ ne_of_gt hx.1))
    (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
      rw [slope_def_field, hgz₀, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hneg z hz).le (sub_pos.mpr hz.1).le)
  exact ⟨z₀, ⟨hz₀_mem.1.1, hz₀_lt⟩, hgz₀, hd_np⟩

/-- Two solutions of `IsTravellingWaveODE c` agreeing with their derivatives at `z₀ ≤ 0` agree
on all of `(-∞, 0]`. -/
lemma eqOn_Iic_of_tw_eq {c : ℝ} {U V : ℝ → ℝ} (hU : IsTravellingWaveODE c U)
    (hV : IsTravellingWaveODE c V) {z₀ : ℝ} (hz₀ : z₀ ≤ 0) (h0 : U z₀ = V z₀)
    (h1 : deriv U z₀ = deriv V z₀) : ∀ z ≤ 0, U z = V z := by
  intro z hz
  let a : ℝ := min z z₀
  have hsub : Icc a 0 ⊆ Iic 0 := fun _ ht ↦ ht.2
  obtain ⟨MU, hMU⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_of_tw hU).1.mono hsub)
  obtain ⟨MV, hMV⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_of_tw hV).1.mono hsub)
  let K : ℝ := max 1 (|c| + (1 + max MU 0 + max MV 0))
  let γ : ℝ → ℝ × ℝ := fun s ↦ (U s - V s, deriv U s - deriv V s)
  let γ' : ℝ → ℝ × ℝ := fun s ↦ (deriv U s - deriv V s,
    (-c * deriv U s - U s * (1 - U s)) - (-c * deriv V s - V s * (1 - V s)))
  have hgr := (TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := γ) (f' := γ')
    (δ := 0) (K := K) (ε := 0) (a := a) (b := 0) ⟨min_le_right z z₀, hz₀⟩
    (fun s hs ↦ ((tw_at hU hs.2).1.sub (tw_at hV hs.2).1).hasDerivWithinAt.prodMk
      ((tw_at hU hs.2).2.sub (tw_at hV hs.2).2).hasDerivWithinAt)
    (by simp [γ, h0, h1])
    (fun s hs ↦ by
      rw [add_zero, Prod.norm_def]; refine max_le ?_ ?_
      · exact (le_max_right _ _ : ‖(γ' s).1‖ ≤ ‖γ s‖).trans
          (le_mul_of_one_le_left (norm_nonneg (γ s)) (le_max_left _ _))
      · change |(-c * deriv U s - U s * (1 - U s)) - (-c * deriv V s - V s * (1 - V s))| ≤ _
        rw [show (-c * deriv U s - U s * (1 - U s)) - (-c * deriv V s - V s * (1 - V s)) =
            (-c) * (deriv U s - deriv V s) + (U s + V s - 1) * (U s - V s) by ring]
        have hfac : |U s + V s - 1| ≤ 1 + max MU 0 + max MV 0 := by
          have hU_le : |U s| ≤ max MU 0 := by
            rw [← Real.norm_eq_abs]; exact (hMU s hs).trans (le_max_left MU 0)
          have hV_le : |V s| ≤ max MV 0 := by
            rw [← Real.norm_eq_abs]; exact (hMV s hs).trans (le_max_left MV 0)
          calc |U s + V s - 1| ≤ |U s + V s| + |1| := abs_sub _ _
            _ ≤ |U s| + |V s| + 1 := by rw [abs_one]; exact add_le_add (abs_add_le _ _) le_rfl
            _ ≤ _ := by linarith
        calc |(-c) * (deriv U s - deriv V s) + (U s + V s - 1) * (U s - V s)|
            ≤ |(-c) * (deriv U s - deriv V s)| + |(U s + V s - 1) * (U s - V s)| :=
                abs_add_le _ _
          _ = |c| * |deriv U s - deriv V s| + |U s + V s - 1| * |U s - V s| := by
                rw [abs_mul, abs_neg, abs_mul]
          _ ≤ |c| * ‖γ s‖ + (1 + max MU 0 + max MV 0) * ‖γ s‖ := add_le_add
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c))
                (mul_le_mul hfac (le_max_left _ _) (abs_nonneg _) (by positivity))
          _ ≤ K * ‖γ s‖ := by
                rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    z ⟨min_le_left z z₀, hz⟩).trans
      (TauCeti.gronwallBound_zero_le_mul_exp (zero_le_one.trans (le_max_left _ _)) le_rfl)
  simp only [zero_mul] at hgr
  exact sub_eq_zero.mp (congrArg Prod.fst (norm_le_zero_iff.mp hgr))

/-- Along any solution `U` of `IsTravellingWaveODE c U`, the Hamiltonian satisfies
`d/dz H(U(z), U'(z)) = -c * U'(z)²` for every `z ≤ 0`. -/
theorem hasDerivAt_hamiltonianZero_of_tw {c : ℝ} {U : ℝ → ℝ} (hode : IsTravellingWaveODE c U)
    {z : ℝ} (hz : z ≤ 0) :
    HasDerivAt (fun s ↦ hamiltonianZero (U s) (deriv U s)) (-c * deriv U z ^ 2) z := by
  obtain ⟨hU, hW⟩ := tw_at hode hz
  exact (((((hW.pow 2).div_const 2).add ((hU.pow 2).div_const 2)).sub
    ((hU.pow 3).div_const 3)).congr_deriv (by ring)).congr_of_eventuallyEq
      (.of_forall fun s ↦ hamiltonianZero_def (U s) (deriv U s))

/-- Mean-value sequence along `z → -∞`: `ξ n ≤ 0`, `ξ n → -∞`, `U'(ξ n) → 0`, `H → 1 / 6`. -/
lemma exists_seq_deriv_hamiltonian_tendsto {c : ℝ} {U : ℝ → ℝ}
    (hode : IsTravellingWaveODE c U) (hlim : Tendsto U atBot (𝓝 1)) :
    ∃ ξ : ℕ → ℝ, (∀ n, ξ n ≤ 0) ∧ Tendsto ξ atTop atBot ∧
      Tendsto (fun n ↦ deriv U (ξ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hamiltonianZero (U (ξ n)) (deriv U (ξ n))) atTop (𝓝 (1 / 6)) := by
  have hstep : ∀ n : ℕ, ∃ x ∈ Ioo (-((n : ℝ) + 1)) (-(n : ℝ)),
      deriv U x = U (-(n : ℝ)) - U (-((n : ℝ) + 1)) := fun n ↦ by
    have hsub : Icc (-((n : ℝ) + 1)) (-(n : ℝ)) ⊆ Iic (0 : ℝ) := fun _ ht ↦
      ht.2.trans (neg_nonpos.mpr (Nat.cast_nonneg n))
    obtain ⟨x, hx, hsl⟩ := exists_deriv_eq_slope U (by linarith : -((n : ℝ) + 1) < -(n : ℝ))
      ((continuousOn_of_tw hode).1.mono hsub)
      (fun t ht ↦
        (tw_at hode (hsub (Ioo_subset_Icc_self ht))).1.differentiableAt.differentiableWithinAt)
    exact ⟨x, hx, by simpa [show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring] using hsl⟩
  choose ξ hξ_mem hξ_eq using hstep
  have hξ_bot := tendsto_atBot_mono (fun n ↦ (hξ_mem n).2.le)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hd_lim : Tendsto (fun n ↦ deriv U (ξ n)) atTop (𝓝 0) := by
    have h1 := hlim.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h2 := hlim.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    simpa using (h1.sub h2).congr fun n ↦ (hξ_eq n).symm
  have hH_lim :
      Tendsto (fun n ↦ hamiltonianZero (U (ξ n)) (deriv U (ξ n))) atTop (𝓝 (1 / 6)) := by
    have hU_seq := hlim.comp hξ_bot
    have hraw := (((hd_lim.pow 2).div_const 2).add ((hU_seq.pow 2).div_const 2)).sub
      ((hU_seq.pow 3).div_const 3)
    rw [show (0 : ℝ) ^ 2 / 2 + 1 ^ 2 / 2 - 1 ^ 3 / 3 = 1 / 6 by norm_num] at hraw
    exact hraw.congr fun n ↦ (hamiltonianZero_def (U (ξ n)) (deriv U (ξ n))).symm
  exact ⟨ξ, fun n ↦ (hξ_mem n).2.le.trans (neg_nonpos.mpr (Nat.cast_nonneg n)),
    hξ_bot, hd_lim, hH_lim⟩

/-- Linear-barrier lemma for `g(z) = U'(z) + α U(z)` on `(-∞, 0]`. -/
private lemma exists_barrier_crossing {c α : ℝ} {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) (hα : 0 < α)
    (hg0 : deriv U 0 + α * U 0 < 0) :
    ∃ z₀ < 0, deriv U z₀ + α * U z₀ = 0 ∧ U z₀ * (U z₀ + (c - α) * α - 1) ≤ 0 := by
  obtain ⟨hode, hlim, _, hpos⟩ := hU
  let g : ℝ → ℝ := fun z ↦ deriv U z + α * U z
  have hpos_ex : ∃ z₁ < 0, 0 < g z₁ := by
    by_contra hnot; push Not at hnot
    have hnonpos : ∀ z ≤ 0, g z ≤ 0 := fun z hz ↦
      (eq_or_lt_of_le hz).elim (fun h ↦ h ▸ hg0.le) (hnot z)
    have hanti : AntitoneOn (fun z ↦ Real.exp (α * z) * U z) (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (((continuous_const.mul continuous_id).rexp.continuousOn).mul (continuousOn_of_tw hode).1)
        (fun z hz ↦ by
          have he : HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (Real.exp (α * z) * α) z := by
            simpa [Function.comp_def] using
              (((hasDerivAt_id z).const_mul α).congr_deriv (by ring)).exp
          exact ((he.mul (tw_at hode (interior_subset hz)).1).congr_deriv
            (by dsimp [g]; ring)).hasDerivWithinAt)
        (fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos
          (Real.exp_pos _).le (hnonpos z (interior_subset hz)))
    have htop : Tendsto (fun z ↦ U 0 * Real.exp (-α * z)) atBot atTop :=
      (Real.tendsto_exp_atTop.comp ((tendsto_neg_atBot_atTop.atTop_mul_const hα).congr
        fun z ↦ by ring)).const_mul_atTop (hpos 0 le_rfl)
    obtain ⟨z, hz_le, hz_lt, hz_gt⟩ := ((eventually_le_atBot (0 : ℝ)).and
      ((hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
        (htop.eventually (Ioi_mem_atTop (2 : ℝ))))).exists
    have hineq := hanti hz_le le_rfl hz_le
    simp only [mul_zero, Real.exp_zero, one_mul] at hineq
    have h1 := mul_le_mul_of_nonneg_right hineq (Real.exp_pos (-α * z)).le
    rw [mul_right_comm, ← Real.exp_add, show α * z + -α * z = 0 by ring,
      Real.exp_zero, one_mul] at h1
    linarith
  obtain ⟨z₁, hz₁_neg, hgz₁⟩ := hpos_ex
  have hg_d : ∀ z ≤ 0, HasDerivAt g ((-c * deriv U z - U z * (1 - U z)) + α * deriv U z) z :=
    fun z hz ↦ (tw_at hode hz).2.add ((tw_at hode hz).1.const_mul α)
  have hg_cont : ContinuousOn g (Icc z₁ 0) :=
    fun z hz ↦ (hg_d z hz.2).continuousAt.continuousWithinAt
  obtain ⟨z₀, hz₀_mem, hgz₀, hdg₀⟩ := exists_rightmost_zero_of_nonneg_neg (g := g) hz₁_neg.le
    hg_cont hgz₁.le hg0 (fun z hz ↦ by rw [(hg_d z hz.2).deriv]; exact hg_d z hz.2)
  rw [(hg_d z₀ hz₀_mem.2.le).deriv] at hdg₀
  refine ⟨z₀, hz₀_mem.2, hgz₀, ?_⟩
  rw [show deriv U z₀ = -α * U z₀ by dsimp [g] at hgz₀; linarith] at hdg₀
  linarith

/-- **Speed barrier `c < 2`** (Section 2.2, Fig. 3): no strictly positive mass-conserving
travelling wave exists for any wave speed `c ≥ 2` and any boundary velocity law `f`. -/
theorem not_exists_isMassConservingTW_of_two_le {c : ℝ} (hc : 2 ≤ c) (f : ℝ → ℝ) :
    ¬ ∃ U, IsMassConservingTW c f U := by
  rintro ⟨U, hU⟩
  have hN := isNormalized_of_isMassConservingTW hU
  obtain ⟨z₀, hz₀_neg, _, hle⟩ := exists_barrier_crossing hN one_pos
    (by rw [hN.2.2.1]; nlinarith [hN.2.2.2 0 le_rfl])
  nlinarith [hN.2.2.2 z₀ hz₀_neg.le]

/-- Classification of `c = 0` normalized profiles: `U ≡ 1` on `(-∞, 0]`. -/
lemma eq_one_of_profile_zero {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile 0 U) : ∀ z ≤ 0, U z = 1 := by
  obtain ⟨hode, hlim, hflux, hpos⟩ := hU
  have hH_const :
      ∀ z ≤ 0, hamiltonianZero (U z) (deriv U z) = hamiltonianZero (U 0) (deriv U 0) :=
    fun z hz ↦ le_antisymm
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (fun _ hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode hs).continuousAt.continuousWithinAt)
        (fun _ hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode (interior_subset hs)).hasDerivWithinAt)
        (fun _ _ ↦ by norm_num) hz le_rfl hz)
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun _ hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode hs).continuousAt.continuousWithinAt)
        (fun _ hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode (interior_subset hs)).hasDerivWithinAt)
        (fun _ _ ↦ by norm_num) hz le_rfl hz)
  obtain ⟨ξ, hξ_le, _, _, hH_lim⟩ := exists_seq_deriv_hamiltonian_tendsto hode hlim
  have hH0 : hamiltonianZero (U 0) (deriv U 0) = 1 / 6 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hH_const (ξ n) (hξ_le n)).symm) hH_lim
  have hd0 : deriv U 0 = 0 := by rw [hflux]; ring
  rw [hamiltonianZero_def, hd0] at hH0
  have hU0 : U 0 = 1 := (mul_eq_zero.mp (show (U 0 - 1) ^ 2 * (2 * U 0 + 1) = 0 by linarith)).elim
    (fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp h)) (fun h ↦ by linarith [hpos 0 le_rfl])
  have h1_ode : IsTravellingWaveODE 0 (fun _ ↦ 1) :=
    ((isMassConservingTW_iff 0 (fun _ ↦ 0) (fun _ ↦ 1)).mp (isMassConservingTW_const_one rfl)).1
  exact eqOn_Iic_of_tw_eq hode h1_ode le_rfl hU0 (hd0.trans (deriv_const (0 : ℝ) (1 : ℝ)).symm)

/-- **Classification at `c = 0`**: every strictly positive mass-conserving travelling wave with
zero speed is identically `U(z) = 1` on `(-∞, 0]`. -/
theorem eq_one_of_isMassConservingTW_zero {f : ℝ → ℝ} {U : ℝ → ℝ}
    (hU : IsMassConservingTW 0 f U) : ∀ z ≤ 0, U z = 1 :=
  eq_one_of_profile_zero (isNormalized_of_isMassConservingTW hU)

private lemma not_eq_one_and_deriv_zero {c : ℝ} {U : ℝ → ℝ} (hode : IsTravellingWaveODE c U)
    (hd0_ne : deriv U 0 ≠ 0) {z : ℝ} (hz : z ≤ 0) (hUz : U z = 1) (hdz : deriv U z = 0) :
    False := by
  have h1_ode : IsTravellingWaveODE c (fun _ ↦ 1) :=
    (isTravellingWaveODE_iff c _).mpr fun s _ ↦ by
      rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ deriv_const x 1]
      exact ⟨hasDerivAt_const s 1, by simpa using hasDerivAt_const s (0 : ℝ)⟩
  have heq := eqOn_Iic_of_tw_eq hode h1_ode hz hUz (hdz.trans (deriv_const z 1).symm)
  have hd_l : HasDerivWithinAt U 0 (Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ heq s hs) (heq 0 le_rfl)
  exact hd0_ne
    (((tw_at hode le_rfl).1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hd_l.derivWithin (uniqueDiffWithinAt_Iic 0)))

/-- Monotonicity and range of any positive-speed normalized profile (`0 < c`): `0 < U(z) < 1`
and `U'(z) < 0` for all `z ≤ 0`. -/
lemma profile_range_and_deriv_of_pos {c : ℝ} (hc : 0 < c) {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) :
    ∀ z ≤ 0, 0 < U z ∧ U z < 1 ∧ deriv U z < 0 := by
  obtain ⟨hode, hlim, hflux, hpos⟩ := hU
  have hd0 : deriv U 0 < 0 := by rw [hflux]; nlinarith [hpos 0 le_rfl]
  have hd_neg : ∀ z ≤ 0, deriv U z < 0 := by
    by_contra hnot; push Not at hnot; obtain ⟨z₁, hz₁_le, hdz₁⟩ := hnot
    obtain ⟨z₀, hz₀_mem, hdz₀, hdd_np⟩ := exists_rightmost_zero_of_nonneg_neg hz₁_le
      ((continuousOn_of_tw hode).2.mono fun _ hx ↦ hx.2) hdz₁ hd0
      (fun z hz ↦ by rw [(tw_at hode hz.2).2.deriv]; exact (tw_at hode hz.2).2)
    rw [(tw_at hode hz₀_mem.2.le).2.deriv, hdz₀, mul_zero, zero_sub] at hdd_np
    have hUz₀_lt1 : U z₀ < 1 := lt_of_le_of_ne (by nlinarith [hpos z₀ hz₀_mem.2.le])
      fun heq ↦ not_eq_one_and_deriv_zero hode hd0.ne hz₀_mem.2.le heq hdz₀
    obtain ⟨zL, hzL_le, hzL_gt⟩ := ((eventually_le_atBot z₀).and
      (hlim.eventually (Ioi_mem_nhds hUz₀_lt1))).exists
    have hL_lt : zL < z₀ := lt_of_le_of_ne hzL_le fun h ↦ by rw [h] at hzL_gt; linarith
    have hcont : ContinuousOn U (Icc zL z₀) :=
      (continuousOn_of_tw hode).1.mono fun _ ht ↦ ht.2.trans hz₀_mem.2.le
    obtain ⟨y, hy_mem, hUy_lt⟩ := exists_lt_of_deriv_zero_second_neg hL_lt hcont
      (by rw [hdz₀]; nlinarith [hpos z₀ hz₀_mem.2.le]) (tw_at hode hz₀_mem.2.le).2 hdz₀
    obtain ⟨m, hm_mem, hm_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨y, Ico_subset_Icc_self hy_mem⟩ hcont
    have hUm_lt : U m < U z₀ := (hm_min (Ico_subset_Icc_self hy_mem)).trans_lt hUy_lt
    have hzm_gt : zL < m := lt_of_le_of_ne hm_mem.1 fun h ↦ by linarith [h ▸ hUm_lt]
    have hzm_lt : m < z₀ := lt_of_le_of_ne hm_mem.2 fun h ↦ by linarith [h ▸ hUm_lt]
    have hdm : deriv U m = 0 :=
      (hm_min.isLocalMin (Icc_mem_nhds hzm_gt hzm_lt)).hasDerivAt_eq_zero
        (tw_at hode (hm_mem.2.trans hz₀_mem.2.le)).1
    have hcont_neg : ContinuousOn (fun t ↦ U (-t)) (Icc (-z₀) (-m)) :=
      hcont.comp continuous_neg.continuousOn
        fun _ ht ↦ ⟨by linarith [ht.2, hzm_gt], by linarith [ht.1]⟩
    have hd2_neg : HasDerivAt (deriv fun t ↦ U (-t))
        (-c * deriv U m - U m * (1 - U m)) (-m) := by
      have heq : deriv (fun t ↦ U (-t)) =ᶠ[𝓝 (-m)] fun t ↦ -deriv U (-t) :=
        .of_forall fun t ↦ deriv_comp_neg U t
      have hm_le : m ≤ 0 := hm_mem.2.trans hz₀_mem.2.le
      have htw : HasDerivAt (deriv U) (-c * deriv U m - U m * (1 - U m)) (-(-m)) := by
        simpa only [neg_neg] using (tw_at hode hm_le).2
      have hneg := (htw.comp (-m) (hasDerivAt_neg (-m))).neg
      exact (hneg.congr_deriv (by ring)).congr_of_eventuallyEq heq
    obtain ⟨w, hw_mem, hUw_lt⟩ := exists_lt_of_deriv_zero_second_neg
      (U := fun t ↦ U (-t)) (a := -z₀) (m := -m) (by linarith) hcont_neg
      (by rw [hdm]; nlinarith [hpos m (hm_mem.2.trans hz₀_mem.2.le), hUm_lt.trans hUz₀_lt1])
      hd2_neg (by rw [deriv_comp_neg, neg_neg, hdm, neg_zero])
    have hle : U m ≤ U (-w) := hm_min ⟨by linarith [hw_mem.2], by linarith [hw_mem.1]⟩
    simp only [neg_neg] at hUw_lt
    linarith
  have hanti := strictAntiOn_of_deriv_neg (convex_Iic 0) (continuousOn_of_tw hode).1
    fun s hs ↦ hd_neg s (interior_subset hs)
  intro z hz
  have hle1 : U (z - 1) ≤ 1 := ge_of_tendsto hlim ((eventually_le_atBot (z - 1)).mono fun s hs ↦
    hanti.antitoneOn (show s ≤ 0 by linarith) (show z - 1 ≤ 0 by linarith) hs)
  exact ⟨hpos z hz, by linarith [hanti (show z - 1 ≤ 0 by linarith) hz (by linarith)], hd_neg z hz⟩

/-- Monotonicity and range of any negative-speed normalized profile (`c < 0`): `1 < U(z)`
and `0 < U'(z)` for all `z ≤ 0`. -/
lemma profile_range_and_deriv_of_neg {c : ℝ} (hc : c < 0) {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) :
    ∀ z ≤ 0, 1 < U z ∧ 0 < deriv U z := by
  obtain ⟨hode, hlim, hflux, hpos⟩ := hU
  have hd0 : 0 < deriv U 0 := by rw [hflux]; nlinarith [hpos 0 le_rfl]
  have hd_pos : ∀ z ≤ 0, 0 < deriv U z := by
    by_contra hnot; push Not at hnot; obtain ⟨z₁, hz₁_le, hdz₁⟩ := hnot
    have hd_neg_d : ∀ z ≤ 0, HasDerivAt (-deriv U)
        (-(-c * deriv U z - U z * (1 - U z))) z := fun z hz ↦ (tw_at hode hz).2.neg
    obtain ⟨z₀, hz₀_mem, hdz₀', hdd_np⟩ := exists_rightmost_zero_of_nonneg_neg hz₁_le
      ((continuousOn_of_tw hode).2.neg.mono fun _ hx ↦ hx.2) (neg_nonneg.mpr hdz₁)
      (neg_lt_zero.mpr hd0) (fun z hz ↦ by rw [(hd_neg_d z hz.2).deriv]; exact hd_neg_d z hz.2)
    have hdz₀ : deriv U z₀ = 0 := neg_eq_zero.mp hdz₀'
    rw [(hd_neg_d z₀ hz₀_mem.2.le).deriv, hdz₀, mul_zero, zero_sub, neg_neg] at hdd_np
    have hUz₀_gt1 : 1 < U z₀ := lt_of_le_of_ne (by nlinarith [hpos z₀ hz₀_mem.2.le])
      fun heq ↦ not_eq_one_and_deriv_zero hode hd0.ne' hz₀_mem.2.le heq.symm hdz₀
    obtain ⟨zL, hzL_le, hzL_lt⟩ := ((eventually_le_atBot z₀).and
      (hlim.eventually (Iio_mem_nhds hUz₀_gt1))).exists
    have hcont : ContinuousOn U (Icc zL z₀) :=
      (continuousOn_of_tw hode).1.mono fun _ ht ↦ ht.2.trans hz₀_mem.2.le
    obtain ⟨m, hm_mem, hm_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨z₀, right_mem_Icc.mpr hzL_le⟩ hcont
    have hUm_ge : U z₀ ≤ U m := hm_max (right_mem_Icc.mpr hzL_le)
    have hzm_gt : zL < m := lt_of_le_of_ne hm_mem.1 fun h ↦ by linarith [h ▸ hUm_ge]
    have hdm : deriv U m = 0 := (eq_or_lt_of_le hm_mem.2).elim (fun h ↦ h ▸ hdz₀) fun hlt ↦
      (hm_max.isLocalMax (Icc_mem_nhds hzm_gt hlt)).hasDerivAt_eq_zero
        (tw_at hode (hm_mem.2.trans hz₀_mem.2.le)).1
    have hd_negU : HasDerivAt (deriv (fun s ↦ -U s)) (-(-c * deriv U m - U m * (1 - U m))) m :=
      (tw_at hode (hm_mem.2.trans hz₀_mem.2.le)).2.neg.congr_of_eventuallyEq
        (.of_forall fun _ ↦ deriv.neg)
    obtain ⟨w, hw_mem, hUw_lt⟩ := exists_lt_of_deriv_zero_second_neg hzm_gt
      (hcont.neg.mono fun _ ht ↦ ⟨ht.1, ht.2.trans hm_mem.2⟩)
      (by rw [hdm]; nlinarith [hUz₀_gt1.trans_le hUm_ge]) hd_negU
      (by rw [deriv.neg, hdm, neg_zero])
    have hle : U w ≤ U m := hm_max ⟨hw_mem.1, hw_mem.2.le.trans hm_mem.2⟩
    simp only [Pi.neg_apply] at hUw_lt
    linarith
  have hmono := strictMonoOn_of_deriv_pos (convex_Iic 0) (continuousOn_of_tw hode).1
    fun s hs ↦ hd_pos s (interior_subset hs)
  intro z hz
  have hge1 : 1 ≤ U (z - 1) := le_of_tendsto hlim ((eventually_le_atBot (z - 1)).mono fun s hs ↦
    hmono.monotoneOn (show s ≤ 0 by linarith) (show z - 1 ≤ 0 by linarith) hs)
  exact ⟨by linarith [hmono (show z - 1 ≤ 0 by linarith) hz (by linarith)], hd_pos z hz⟩

/-- Explicit barrier upper bound for any positive-speed normalized profile:
`U 0 < 1 - c ^ 2 / 4`. -/
lemma front_lt_one_sub_sq_div_four_of_profile {c : ℝ} (hc0 : 0 < c) {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) : U 0 < 1 - c ^ 2 / 4 := by
  obtain ⟨z₀, hz₀_neg, _, hle⟩ := exists_barrier_crossing hU (half_pos hc0)
    (by rw [hU.2.2.1]; nlinarith [hU.2.2.2 0 le_rfl])
  have hanti : StrictAntiOn U (Iic 0) := strictAntiOn_of_deriv_neg (convex_Iic 0)
    (continuousOn_of_tw hU.1).1
    fun s hs ↦ (profile_range_and_deriv_of_pos hc0 hU s (interior_subset hs)).2.2
  exact (hanti hz₀_neg.le le_rfl hz₀_neg).trans_le (by nlinarith [hU.2.2.2 z₀ hz₀_neg.le])

/-- Explicit barrier bound for `c > 0` and any mass-conserving travelling wave:
`U 0 < 1 - c ^ 2 / 4`. -/
theorem front_lt_one_sub_sq_div_four {c : ℝ} (hc0 : 0 < c) {f : ℝ → ℝ}
    {U : ℝ → ℝ} (hU : IsMassConservingTW c f U) : U 0 < 1 - c ^ 2 / 4 :=
  front_lt_one_sub_sq_div_four_of_profile hc0 (isNormalized_of_isMassConservingTW hU)

/-! ### 2. Cutoffs and Hyperbolic Saddle Separatrix Helpers -/

/-- Shared `C¹` derivative formula for a function that is `-x` on `(-∞, 0)`, `a x² - x` on
`[0, M]`, and linear with matching value/slope on `(M, ∞)`. -/
private lemma hasDerivAt_piecewiseQuad {a M : ℝ} (hM : 0 < M) (x : ℝ) :
    HasDerivAt (fun t ↦ if t < 0 then -t else if t ≤ M then a * t ^ 2 - t
        else a * M ^ 2 - M + (2 * a * M - 1) * (t - M))
      (2 * a * (projIcc (0 : ℝ) M hM.le x : ℝ) - 1) x := by
  let f : ℝ → ℝ := fun t ↦ if t < 0 then -t else if t ≤ M then a * t ^ 2 - t
    else a * M ^ 2 - M + (2 * a * M - 1) * (t - M)
  have hfIcc : ∀ t ∈ Icc (0 : ℝ) M, f t = a * t ^ 2 - t := fun _ ht ↦ by
    simp [f, not_lt.mpr ht.1, ht.2]
  have h0 : ∀ y, HasDerivAt (fun t : ℝ ↦ -t) (-1) y := fun y ↦ (hasDerivAt_id y).neg
  have h1 : ∀ y, HasDerivAt (fun t : ℝ ↦ a * t ^ 2 - t) (2 * a * y - 1) y := fun y ↦
    (((hasDerivAt_pow 2 y).const_mul a).sub (hasDerivAt_id y)).congr_deriv (by ring)
  have h2 : ∀ y, HasDerivAt (fun t : ℝ ↦ a * M ^ 2 - M + (2 * a * M - 1) * (t - M))
      (2 * a * M - 1) y := fun y ↦
    ((((hasDerivAt_id y).sub_const M).const_mul (2 * a * M - 1)).const_add _).congr_deriv (by ring)
  change HasDerivAt f _ x
  by_cases hlt0 : x < 0
  · rw [show (projIcc (0 : ℝ) M hM.le x : ℝ) = 0 from
      congrArg Subtype.val (projIcc_of_le_left hM.le hlt0.le)]
    exact ((h0 x).congr_deriv (by ring)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt0) fun _ (ht : _ < 0) ↦ by simp [f, ht])
  · by_cases hgtM : M < x
    · rw [show (projIcc (0 : ℝ) M hM.le x : ℝ) = M from
        congrArg Subtype.val (projIcc_of_right_le hM.le hgtM.le)]
      exact (h2 x).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgtM) fun t (ht : M < t) ↦ by
          simp [f, show ¬ t < 0 by linarith, not_le.mpr ht])
    · have hx : x ∈ Icc (0 : ℝ) M := ⟨not_lt.mp hlt0, not_lt.mp hgtM⟩
      rw [show (projIcc (0 : ℝ) M hM.le x : ℝ) = x from
        congrArg Subtype.val (projIcc_of_mem hM.le hx)]
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · have hL : HasDerivWithinAt f (2 * a * 0 - 1) (Iic 0) 0 :=
          ((h0 0).congr_deriv (by ring)).hasDerivWithinAt.congr
            (fun t ht ↦ (eq_or_lt_of_le ht).elim
              (fun h ↦ by simp [h, f, hM.le]) (fun h ↦ by simp [f, h]))
            (by simp [f, hM.le])
        have hR : HasDerivWithinAt f (2 * a * 0 - 1) (Ici 0) 0 :=
          ((h1 0).hasDerivWithinAt.congr hfIcc
            (hfIcc 0 (left_mem_Icc.mpr hM.le))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hM)
        simpa [Iic_union_Ici] using hL.union hR
      · rcases eq_or_lt_of_le hx.2 with hEq | hltM
        · subst hEq
          have hL : HasDerivWithinAt f (2 * a * x - 1) (Iic x) x :=
            ((h1 x).hasDerivWithinAt.congr hfIcc
              (hfIcc x (right_mem_Icc.mpr hM.le))).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hM)
          have hR : HasDerivWithinAt f (2 * a * x - 1) (Ici x) x :=
            (h2 x).hasDerivWithinAt.congr (fun t (ht : x ≤ t) ↦ (eq_or_lt_of_le ht).elim
              (fun h ↦ by rw [← h, hfIcc x (right_mem_Icc.mpr hM.le)]; ring)
              (fun h ↦ by simp [f, show ¬ t < 0 by linarith, not_le.mpr h]))
              (by rw [hfIcc x (right_mem_Icc.mpr hM.le)]; ring)
          simpa [Iic_union_Ici] using hL.union hR
        · exact (h1 x).congr_of_eventuallyEq (eventually_of_mem (Icc_mem_nhds hpos hltM) hfIcc)

/-- Globally Lipschitz `C¹` cutoff of `v ↦ v (v - 1)` on `[0, 1]` used to construct the unstable
saddle branch for invading waves (`0 < c < 2`). -/
noncomputable def invCutoff (v : ℝ) : ℝ :=
  if v < 0 then -v else if v ≤ 1 then 1 * v ^ 2 - v
  else 1 * 1 ^ 2 - 1 + (2 * 1 * 1 - 1) * (v - 1)

lemma invCutoff_def : invCutoff = fun v ↦
    if v < 0 then -v else if v ≤ 1 then 1 * v ^ 2 - v
    else 1 * 1 ^ 2 - 1 + (2 * 1 * 1 - 1) * (v - 1) := by rfl

@[simp]
lemma invCutoff_zero : invCutoff 0 = 0 := by
  simp [invCutoff]

@[simp]
lemma invCutoff_one : invCutoff 1 = 0 := by
  simp [invCutoff]

/-- On `[0, 1]`, `invCutoff v = v * (v - 1)`. -/
lemma invCutoff_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    invCutoff v = v * (v - 1) := by
  simp [invCutoff, not_lt.mpr hv.1, hv.2]; ring

/-- Explicit derivative of `invCutoff` everywhere on `ℝ`. -/
lemma hasDerivAt_invCutoff (v : ℝ) :
    HasDerivAt invCutoff (2 * (projIcc (0 : ℝ) 1 zero_le_one v : ℝ) - 1) v :=
  (hasDerivAt_piecewiseQuad (a := 1) zero_lt_one v).congr_deriv (by ring)

/-- `invCutoff` is continuously differentiable (`C¹`) on `ℝ`. -/
lemma contDiff_invCutoff : ContDiff ℝ 1 invCutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_invCutoff v).differentiableAt, ?_⟩
  rw [show deriv invCutoff = fun v ↦ 2 * (projIcc (0 : ℝ) 1 zero_le_one v : ℝ) - 1 from
    funext fun v ↦ (hasDerivAt_invCutoff v).deriv]
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)).sub continuous_const

/-- `invCutoff` is globally `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_invCutoff : LipschitzWith 1 invCutoff := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun v ↦ (hasDerivAt_invCutoff v).differentiableAt) fun v ↦ ?_
  change ‖deriv invCutoff v‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_invCutoff v).deriv, Real.norm_eq_abs, abs_le]
  have hm := (projIcc (0 : ℝ) 1 zero_le_one v).2
  constructor <;> linarith [hm.1, hm.2]

/-- Globally Lipschitz `C¹` cutoff of `w ↦ -w (1 + w)` on `[0, M]` used to construct the unstable
saddle branch for receding waves (`c < 0`). -/
noncomputable def recCutoff (M w : ℝ) : ℝ :=
  if w < 0 then -w else if w ≤ M then (-1) * w ^ 2 - w
  else (-1) * M ^ 2 - M + (2 * (-1) * M - 1) * (w - M)

lemma recCutoff_def (M : ℝ) : recCutoff M = fun w ↦
    if w < 0 then -w else if w ≤ M then (-1) * w ^ 2 - w
    else (-1) * M ^ 2 - M + (2 * (-1) * M - 1) * (w - M) := by rfl

/-- `recCutoff M 0 = 0` for every `M ≥ 0`. -/
lemma recCutoff_zero {M : ℝ} (hM : 0 ≤ M) : recCutoff M 0 = 0 := by
  simp [recCutoff, hM]

/-- On `[0, M]`, `recCutoff M w = -w * (1 + w)`. -/
lemma recCutoff_of_mem_Icc {M w : ℝ} (hw : w ∈ Icc (0 : ℝ) M) :
    recCutoff M w = -w * (1 + w) := by
  simp [recCutoff, not_lt.mpr hw.1, hw.2]; ring

/-- For `M > 0` and `w > 0`, `recCutoff M w < 0`. -/
lemma recCutoff_neg_of_pos {M w : ℝ} (hM : 0 < M) (hw : 0 < w) : recCutoff M w < 0 := by
  by_cases hle : w ≤ M
  · rw [recCutoff_of_mem_Icc ⟨hw.le, hle⟩]; nlinarith
  · simp only [recCutoff, show ¬ w < 0 by linarith, ↓reduceIte, hle]
    nlinarith [not_le.mp hle]

/-- Explicit derivative of `recCutoff M` everywhere on `ℝ` for `M > 0`. -/
lemma hasDerivAt_recCutoff {M : ℝ} (hM : 0 < M) (w : ℝ) :
    HasDerivAt (recCutoff M) (-(1 + 2 * (projIcc (0 : ℝ) M hM.le w : ℝ))) w :=
  (hasDerivAt_piecewiseQuad (a := -1) hM w).congr_deriv (by ring)

/-- `recCutoff M` is continuously differentiable (`C¹`) on `ℝ` for `M > 0`. -/
lemma contDiff_recCutoff {M : ℝ} (hM : 0 < M) : ContDiff ℝ 1 (recCutoff M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun w ↦ (hasDerivAt_recCutoff hM w).differentiableAt, ?_⟩
  rw [show deriv (recCutoff M) = fun w ↦ -(1 + 2 * (projIcc (0 : ℝ) M hM.le w : ℝ)) from
    funext fun w ↦ (hasDerivAt_recCutoff hM w).deriv]
  exact (continuous_const.add
    (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc))).neg

/-- `recCutoff M` is globally `(1 + 2 M)`-Lipschitz on `ℝ` for `M > 0`. -/
lemma lipschitzWith_recCutoff {M : ℝ} (hM : 0 < M) :
    LipschitzWith ⟨1 + 2 * M, by linarith⟩ (recCutoff M) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun w ↦ (hasDerivAt_recCutoff hM w).differentiableAt) fun w ↦ ?_
  change ‖deriv (recCutoff M) w‖ ≤ 1 + 2 * M
  rw [(hasDerivAt_recCutoff hM w).deriv, Real.norm_eq_abs, abs_neg]
  have hm := (projIcc (0 : ℝ) M hM.le w).2
  rw [abs_of_pos (by linarith [hm.1])]; linarith [hm.2]

/-- Any planar solution `y` of `ODE.dampedPlanarField f c` on `(-∞, 0]` coincides on `(-∞, 0]`
with `ODE.dampedGlobalFlow f hLip c (y 0)`. -/
lemma eqOn_Iic_dampedGlobalFlow {f : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f) (c : ℝ)
    {y : ℝ → ℝ × ℝ} (hy : ∀ s ≤ 0, HasDerivAt y (ODE.dampedPlanarField f c (y s)) s) :
    ∀ s ≤ 0, y s = ODE.dampedGlobalFlow f hLip c (y 0) s := by
  intro s hs
  set γ := ODE.dampedGlobalFlow f hLip c (y 0)
  have hL := ODE.lipschitzWith_dampedPlanarField hLip c
  have hgr := (TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0) (ε := 0)
    (right_mem_Icc.mpr hs)
    (fun t ht ↦ ((hy t ht.2).sub
      (ODE.hasDerivAt_dampedGlobalFlow f hLip c (y 0) t)).hasDerivWithinAt)
    (by simp)
    (fun t _ ↦ show ‖ODE.dampedPlanarField f c (y t) - ODE.dampedPlanarField f c (γ t)‖ ≤
        ((max 1 (‖c‖₊ + K) : ℝ≥0) : ℝ) * ‖y t - γ t‖ + 0 by
      rw [add_zero]; simpa [dist_eq_norm] using hL.dist_le_mul (y t) (γ t))
    s (left_mem_Icc.mpr hs)).trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity) le_rfl)
  simp only [zero_mul] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- If `ODE.saddleRisingDomain u ≠ univ` for an unstable saddle branch `u`, then at
`sMax = sSup (ODE.saddleRisingDomain u)` we have `Iio sMax ⊆ saddleRisingDomain u`, `0 < u sMax`,
`deriv u sMax = 0`, and `0 ≤ f (u sMax)`. -/
lemma saddleRisingDomain_eq_univ_or_exists_zero {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : ODE.IsUnstableSaddleBranch f c u) :
    ODE.saddleRisingDomain u = univ ∨
      ∃ sMax : ℝ, Iio sMax ⊆ ODE.saddleRisingDomain u ∧
        0 < u sMax ∧ deriv u sMax = 0 ∧ 0 ≤ f (u sMax) := by
  by_cases huniv : ODE.saddleRisingDomain u = univ
  · exact Or.inl huniv
  · right; obtain ⟨s₀, hs₀⟩ := hu.exists_pos_tail
    have hdom_bdd : BddAbove (ODE.saddleRisingDomain u) := by
      obtain ⟨r, hr⟩ : (ODE.saddleRisingDomain u)ᶜ.Nonempty := by
        by_contra h
        exact huniv (compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp h))
      exact ⟨r, fun s hs ↦ by
        by_contra hgt
        exact hr (ODE.saddleRisingDomain_lower hs (not_le.mp hgt).le)⟩
    let sMax := sSup (ODE.saddleRisingDomain u)
    have hIio : Iio sMax ⊆ ODE.saddleRisingDomain u := fun t ht ↦ by
      obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ ht
      exact ODE.saddleRisingDomain_lower hr htr.le
    have hnot_mem : sMax ∉ ODE.saddleRisingDomain u := fun hmem ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
        (ODE.isOpen_saddleRisingDomain hu.sol.continuous hu.sol.continuous_deriv) sMax hmem
      linarith [le_csSup hdom_bdd (hball (a := sMax + δ / 2) (by
        rw [Metric.mem_ball, Real.dist_eq]
        simp [abs_of_pos (half_pos hδ)]; linarith))]
    have hu_pos : 0 < u sMax := by
      have ht := hIio (sub_one_lt sMax)
      exact ((ODE.mem_saddleRisingDomain_iff.mp ht) _ le_rfl).1.trans_le (ge_of_tendsto
        (hu.sol.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio sMax)))
        (eventually_of_mem (Ioo_mem_nhdsLT (sub_one_lt sMax)) fun t hm ↦
          (ODE.strictMonoOn_saddleRisingDomain hu.sol.differentiable ht (hIio hm.2) hm.1).le))
    have hdu_zero : deriv u sMax = 0 := by
      refine le_antisymm ?_ (ge_of_tendsto
        (hu.sol.continuous_deriv.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio sMax)))
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          ((ODE.mem_saddleRisingDomain_iff.mp (hIio ht)) t le_rfl).2.le))
      by_contra hpos
      refine hnot_mem (ODE.mem_saddleRisingDomain_iff.mpr fun t ht ↦ (eq_or_lt_of_le ht).elim
        (fun h ↦ h ▸ ⟨hu_pos, not_le.mp hpos⟩)
        (fun h ↦ (ODE.mem_saddleRisingDomain_iff.mp (hIio h)) t le_rfl))
    have hdd_np : -c * deriv u sMax - f (u sMax) ≤ 0 := le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp (hu.sol.hasDerivAt_deriv sMax)).mono_left
        (nhdsWithin_mono sMax fun _ (hx : _ ∈ Iio sMax) ↦ ne_of_lt hx))
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [slope_def_field, hdu_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos
          ((ODE.mem_saddleRisingDomain_iff.mp (hIio ht)) t le_rfl).2.le (sub_neg.mpr ht).le)
    rw [hdu_zero, mul_zero, zero_sub] at hdd_np
    exact ⟨sMax, hIio, hu_pos, hdu_zero, by linarith⟩

end Papers.arxiv_2607_02779
