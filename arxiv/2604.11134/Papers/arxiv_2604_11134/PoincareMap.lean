module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_11134.DeterministicODE

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polar Poincaré Return Map and Contraction on the Trapping Annulus

Polar Poincaré return map contraction on the trapping annulus $\mathcal{A} = \{3 \le m^2 + n^2
\le 6\}$ via polar reparameterization and Grönwall's inequality in Jean-Christophe Mourrat and
Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field Langevin descent-ascent flow*
(`arXiv:2604.11134`, `wasserstein_gda.tex`, Section 2).

## Main declarations

- `poincareReturnTime`, `poincareReturnRadius`, `poincareReturnInvSq`: first-return time,
  radial Poincaré map, and inverse-squared return map on the positive horizontal axis in
  $\mathcal{A}$.
- `poincareReturnTime_spec`, `poincareReturnTime_pos`, `poincareReturnTime_unique`,
  `detTrajectory_poincareReturnTime`, `poincareReturnRadius_mem_Icc`: well-definedness,
  uniqueness, and annulus invariance of the first return.
- `poincareContractionFactor`, `poincareContractionFactor_lt_one`,
  `poincareReturnInvSq_mapsTo`, `poincareReturnInvSq_contractingWith`: strict contraction of
  $v \mapsto r_{\mathrm{ret}}(v^{-1/2})^{-2}$ on $[1/6, 1/3]$ for all $\alpha \ge 1$.

## Source correspondence

- Polar Poincaré return map contraction supporting Proposition 2.1 (`\label{p.limitcycle}`,
  `\label{e.limitcycle.period}`) in Section 2 of
  `wasserstein_gda.tex`.

-/

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2604_11134

public section

/-! ### Elementary annulus and planar-point helpers -/

private lemma pos_of_mem_Icc_sqrt {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) : 0 < r :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr.1

private lemma sq_bounds_of_mem_Icc_sqrt {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    3 ≤ r ^ 2 ∧ r ^ 2 ≤ 6 :=
  ⟨(Real.sq_sqrt (by norm_num)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg 3) hr.1 2),
    (pow_le_pow_left₀ (pos_of_mem_Icc_sqrt hr).le hr.2 2).trans_eq (Real.sq_sqrt (by norm_num))⟩

private lemma mem_Icc_sqrt_of_sq_bounds {r : ℝ} (hr_nn : 0 ≤ r)
    (hlo : 3 ≤ r ^ 2) (hhi : r ^ 2 ≤ 6) :
    r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) :=
  ⟨(Real.sqrt_sq hr_nn) ▸ Real.sqrt_le_sqrt hlo,
   (Real.sqrt_sq hr_nn) ▸ Real.sqrt_le_sqrt hhi⟩

private lemma planarPt_mem_annulus_of_mem_Icc {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    planarPt r 0 ∈ annulus := by
  rw [mem_annulus_iff, norm_sq_planarPt, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  exact sq_bounds_of_mem_Icc_sqrt hr

private lemma planarPt_ne_zero_of_pos {r : ℝ} (hr : 0 < r) : planarPt r 0 ≠ 0 := by
  intro h; have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at h0; linarith

private lemma planarPt_ne_zero_of_mem_Icc {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) : planarPt r 0 ≠ 0 :=
  planarPt_ne_zero_of_pos (pos_of_mem_Icc_sqrt hr)

private lemma ne_zero_of_mem_annulus {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ annulus) :
    p ≠ 0 := by
  rintro rfl; rw [mem_annulus_iff, norm_zero] at hp; norm_num at hp

private lemma norm_planarPt_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖planarPt r 0‖ = r := by
  have hsq : ‖planarPt r 0‖ ^ 2 = r ^ 2 := by simp [norm_sq_planarPt]
  nlinarith [norm_nonneg (planarPt r 0)]

private lemma detAngle_planarPt_zero {α r : ℝ} (hr : 0 < r) :
    detAngle α (planarPt r 0) 0 = 0 := by
  rw [detAngle_zero]
  simp only [planarPt_apply_zero, planarPt_apply_one, Complex.ofReal_zero, zero_mul, add_zero]
  exact Complex.arg_ofReal_of_nonneg hr.le

private lemma strictMonoOn_detAngle_of_mem_annulus {α : ℝ} (hα : 1 ≤ α)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ annulus) :
    StrictMonoOn (detAngle α p₀) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  have hsub := (detAngle_sub_bounds_of_mem_annulus (α := α) hp₀ ht₁ hlt.le).1
  have hpos : 0 < (α - 1 / 2) * (t₂ - t₁) := mul_pos (by linarith) (sub_pos.mpr hlt)
  linarith

/-! ### Polar Poincaré return time and return radius on the trapping annulus -/

private lemma existsUnique_poincareReturnTime {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    ∃! τ : ℝ, 0 ≤ τ ∧ detAngle α (planarPt r₀ 0) τ = 2 * Real.pi ∧
      4 * Real.pi / (2 * α + 1) ≤ τ ∧ τ ≤ 4 * Real.pi / (2 * α - 1) := by
  have hr₀_pos := pos_of_mem_Icc_sqrt hr₀
  have hp₀ := planarPt_mem_annulus_of_mem_Icc hr₀
  have hp₀_ne := planarPt_ne_zero_of_pos hr₀_pos
  set tLo : ℝ := 4 * Real.pi / (2 * α + 1)
  set tHi : ℝ := 4 * Real.pi / (2 * α - 1)
  have htLo_pos : 0 < tLo := div_pos (by positivity) (by linarith)
  have htLo_le_tHi : tLo ≤ tHi :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have h0 : detAngle α (planarPt r₀ 0) 0 = 0 := detAngle_planarPt_zero hr₀_pos
  have hlo_val : detAngle α (planarPt r₀ 0) tLo ≤ 2 * Real.pi := by
    have hb := (detAngle_sub_bounds_of_mem_annulus (α := α) hp₀ le_rfl htLo_pos.le).2
    rw [h0, sub_zero] at hb
    have hid : (α + 1 / 2) * tLo = 2 * Real.pi := by
      dsimp [tLo]; rw [mul_div_assoc', div_eq_iff (show 2 * α + 1 ≠ 0 by linarith)]; ring
    linarith
  have hhi_val : 2 * Real.pi ≤ detAngle α (planarPt r₀ 0) tHi := by
    have hb := (detAngle_sub_bounds_of_mem_annulus (α := α) hp₀ le_rfl
      (htLo_pos.trans_le htLo_le_tHi).le).1
    rw [h0, sub_zero] at hb
    have hid : (α - 1 / 2) * tHi = 2 * Real.pi := by
      dsimp [tHi]; rw [mul_div_assoc', div_eq_iff (show 2 * α - 1 ≠ 0 by linarith)]; ring
    linarith
  have hcont : ContinuousOn (detAngle α (planarPt r₀ 0)) (Set.Icc tLo tHi) :=
    (continuousOn_detAngle hp₀_ne).mono fun _ hs ↦ htLo_pos.le.trans hs.1
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc htLo_le_tHi hcont ⟨hlo_val, hhi_val⟩
  refine ⟨τ, ⟨htLo_pos.le.trans hτ_mem.1, hτ_eq, hτ_mem.1, hτ_mem.2⟩, ?_⟩
  rintro τ' ⟨hτ'_nn, hτ'_eq, _, _⟩
  exact (strictMonoOn_detAngle_of_mem_annulus hα hp₀).injOn
    hτ'_nn (htLo_pos.le.trans hτ_mem.1) (hτ'_eq.trans hτ_eq.symm)

/-- First-return time $\tau(r_0) > 0$ for the deterministic trajectory starting at $(r_0, 0)$ to
reach polar angle $2\pi$. -/
noncomputable def poincareReturnTime (α r₀ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ detAngle α (planarPt r₀ 0) t = 2 * Real.pi}

/-- Radial distance $r_{\mathrm{ret}}(r_0) = \|\gamma_{(r_0,0)}(\tau(r_0))\|$ at the first return
to the positive horizontal axis. -/
noncomputable def poincareReturnRadius (α r₀ : ℝ) : ℝ :=
  ‖detTrajectory α (planarPt r₀ 0) (poincareReturnTime α r₀)‖

/-- Bounds and angular specification for the first-return time `poincareReturnTime α r₀`. -/
theorem poincareReturnTime_spec {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    0 ≤ poincareReturnTime α r₀ ∧
      detAngle α (planarPt r₀ 0) (poincareReturnTime α r₀) = 2 * Real.pi ∧
      4 * Real.pi / (2 * α + 1) ≤ poincareReturnTime α r₀ ∧
      poincareReturnTime α r₀ ≤ 4 * Real.pi / (2 * α - 1) := by
  obtain ⟨τ, ⟨hτ_nn, hτ_eq, hτ_lo, hτ_hi⟩, huniq⟩ := existsUnique_poincareReturnTime hα hr₀
  have heq : poincareReturnTime α r₀ = τ := le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hτ_nn, hτ_eq⟩)
    (le_csInf ⟨τ, hτ_nn, hτ_eq⟩ fun t ⟨ht_nn, ht_eq⟩ ↦ by
      have hb := detAngle_sub_bounds_of_mem_annulus (α := α)
        (planarPt_mem_annulus_of_mem_Icc hr₀) le_rfl ht_nn
      rw [detAngle_planarPt_zero (pos_of_mem_Icc_sqrt hr₀), ht_eq, sub_zero] at hb
      exact (huniq t ⟨ht_nn, ht_eq,
        (div_le_iff₀ (by linarith)).mpr (by linarith [hb.2]),
        (le_div_iff₀ (by linarith)).mpr (by linarith [hb.1])⟩).ge)
  rw [heq]; exact ⟨hτ_nn, hτ_eq, hτ_lo, hτ_hi⟩

/-- Strict positivity of the first-return time `poincareReturnTime α r₀`. -/
theorem poincareReturnTime_pos {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    0 < poincareReturnTime α r₀ :=
  (div_pos (by positivity) (by linarith)).trans_le (poincareReturnTime_spec hα hr₀).2.2.1

/-- Uniqueness of the first-return time achieving polar angle `2π` for `t ≥ 0`. -/
theorem poincareReturnTime_unique {α r₀ t : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (ht_nn : 0 ≤ t) (ht_eq : detAngle α (planarPt r₀ 0) t = 2 * Real.pi) :
    t = poincareReturnTime α r₀ := by
  have hspec := poincareReturnTime_spec hα hr₀
  exact (strictMonoOn_detAngle_of_mem_annulus hα (planarPt_mem_annulus_of_mem_Icc hr₀)).injOn
    ht_nn hspec.1 (ht_eq.trans hspec.2.1.symm)

/-- At `poincareReturnTime α r₀`, the trajectory returns to the positive horizontal axis at
radius `poincareReturnRadius α r₀`. -/
theorem detTrajectory_poincareReturnTime {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    detTrajectory α (planarPt r₀ 0) (poincareReturnTime α r₀) =
      planarPt (poincareReturnRadius α r₀) 0 := by
  have hspec := poincareReturnTime_spec hα hr₀
  rw [detTrajectory_eq_polar (planarPt_ne_zero_of_mem_Icc hr₀) hspec.1, hspec.2.1,
    Real.cos_two_pi, Real.sin_two_pi, mul_one, mul_zero]; rfl

/-- The Poincaré return radius preserves the annulus interval `[√3, √6]`. -/
theorem poincareReturnRadius_mem_Icc {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    poincareReturnRadius α r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) := by
  have hmem := detTrajectory_mem_annulus_of_mem α (planarPt_mem_annulus_of_mem_Icc hr₀)
    (poincareReturnTime_spec hα hr₀).1
  rw [mem_annulus_iff] at hmem
  exact mem_Icc_sqrt_of_sq_bounds (norm_nonneg _) hmem.1 hmem.2

/-! ### Angular parameterization and contraction of the Poincaré return map -/

private noncomputable def invAngleTime (α r₀ θ : ℝ) : ℝ :=
  sInf {t ∈ Set.Icc 0 (poincareReturnTime α r₀) | detAngle α (planarPt r₀ 0) t = θ}

private noncomputable def radialSqOfAngle (α r₀ θ : ℝ) : ℝ :=
  ‖detTrajectory α (planarPt r₀ 0) (invAngleTime α r₀ θ)‖ ^ 2

private lemma invAngleTime_spec {α r₀ θ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    invAngleTime α r₀ θ ∈ Set.Icc 0 (poincareReturnTime α r₀) ∧
      detAngle α (planarPt r₀ 0) (invAngleTime α r₀ θ) = θ := by
  have hr₀_pos := pos_of_mem_Icc_sqrt hr₀
  have hp₀ := planarPt_mem_annulus_of_mem_Icc hr₀
  have hret := poincareReturnTime_spec hα hr₀
  have hcont : ContinuousOn (detAngle α (planarPt r₀ 0)) (Set.Icc 0 (poincareReturnTime α r₀)) :=
    (continuousOn_detAngle (planarPt_ne_zero_of_pos hr₀_pos)).mono Set.Icc_subset_Ici_self
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hret.1 hcont
    ⟨(detAngle_planarPt_zero hr₀_pos) ▸ hθ.1, hret.2.1.symm ▸ hθ.2⟩
  have heq : invAngleTime α r₀ θ = t := le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨ht_mem, ht_eq⟩)
    (le_csInf ⟨t, ht_mem, ht_eq⟩ fun s ⟨hs_mem, hs_eq⟩ ↦
      ((strictMonoOn_detAngle_of_mem_annulus hα hp₀).injOn
        hs_mem.1 ht_mem.1 (hs_eq.trans ht_eq.symm)).ge)
  rw [heq]; exact ⟨ht_mem, ht_eq⟩

private lemma invAngleTime_zero {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) : invAngleTime α r₀ 0 = 0 := by
  have hs := invAngleTime_spec hα hr₀ ⟨le_rfl, by positivity⟩
  exact (strictMonoOn_detAngle_of_mem_annulus hα (planarPt_mem_annulus_of_mem_Icc hr₀)).injOn
    hs.1.1 le_rfl (hs.2.trans (detAngle_planarPt_zero (pos_of_mem_Icc_sqrt hr₀)).symm)

private lemma invAngleTime_two_pi {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    invAngleTime α r₀ (2 * Real.pi) = poincareReturnTime α r₀ := by
  have hs := invAngleTime_spec hα hr₀ ⟨by positivity, le_rfl⟩
  exact poincareReturnTime_unique hα hr₀ hs.1.1 hs.2

private lemma invAngleTime_mem_Ioo {α r₀ θ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    invAngleTime α r₀ θ ∈ Set.Ioo 0 (poincareReturnTime α r₀) := by
  have hs := invAngleTime_spec hα hr₀ ⟨hθ.1.le, hθ.2.le⟩
  refine ⟨lt_of_le_of_ne hs.1.1 fun h0 ↦ ?_, lt_of_le_of_ne hs.1.2 fun hT ↦ ?_⟩
  · have := hs.2; rw [← h0, detAngle_planarPt_zero (pos_of_mem_Icc_sqrt hr₀)] at this
    linarith [hθ.1]
  · have := hs.2; rw [hT, (poincareReturnTime_spec hα hr₀).2.1] at this; linarith [hθ.2]

private lemma invAngleTime_continuousOn {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    ContinuousOn (invAngleTime α r₀) (Set.Icc 0 (2 * Real.pi)) := by
  rw [Metric.continuousOn_iff]; intro θ hθ ε hε
  have hmono := strictMonoOn_detAngle_of_mem_annulus hα (planarPt_mem_annulus_of_mem_Icc hr₀)
  have hs := invAngleTime_spec hα hr₀ hθ
  set T := poincareReturnTime α r₀; have hT_pos : 0 < T := poincareReturnTime_pos hα hr₀
  let t₁ := max 0 (invAngleTime α r₀ θ - ε / 2)
  let t₂ := min T (invAngleTime α r₀ θ + ε / 2)
  let δ₁ := if 0 < invAngleTime α r₀ θ then θ - detAngle α (planarPt r₀ 0) t₁ else 1
  let δ₂ := if invAngleTime α r₀ θ < T then detAngle α (planarPt r₀ 0) t₂ - θ else 1
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hpos
    · linarith [hs.2, hmono (le_max_left 0 _) hs.1.1 (max_lt hpos (sub_lt_self _ (half_pos hε)))]
    · norm_num
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hltT
    · linarith [hs.2, hmono hs.1.1 (le_min hT_pos.le (by linarith [hs.1.1, hε]))
        (lt_min hltT (lt_add_of_pos_right _ (half_pos hε)))]
    · norm_num
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun θ' hθ' hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist; have hs' := invAngleTime_spec hα hr₀ hθ'
  have hlow : invAngleTime α r₀ θ - ε < invAngleTime α r₀ θ' := by
    by_cases hpos : 0 < invAngleTime α r₀ θ
    · have hδ₁_eq : δ₁ = θ - detAngle α (planarPt r₀ 0) t₁ :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos)
      have hlt_ang : detAngle α (planarPt r₀ 0) t₁ <
          detAngle α (planarPt r₀ 0) (invAngleTime α r₀ θ') := by
        rw [hs'.2]; linarith [hdist.1, min_le_left δ₁ δ₂]
      have ht₁_lt : t₁ < invAngleTime α r₀ θ' := by
        by_contra hnot; linarith [hmono.monotoneOn hs'.1.1 (le_max_left 0 _) (not_lt.mp hnot)]
      linarith [le_max_right (0 : ℝ) (invAngleTime α r₀ θ - ε / 2)]
    · push Not at hpos; have := le_antisymm hpos hs.1.1; linarith [hs'.1.1]
  have hhigh : invAngleTime α r₀ θ' < invAngleTime α r₀ θ + ε := by
    by_cases hltT : invAngleTime α r₀ θ < T
    · have hδ₂_eq : δ₂ = detAngle α (planarPt r₀ 0) t₂ - θ :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hltT)
      have hlt_ang : detAngle α (planarPt r₀ 0) (invAngleTime α r₀ θ') <
          detAngle α (planarPt r₀ 0) t₂ := by
        rw [hs'.2]; linarith [hdist.2, min_le_right δ₁ δ₂]
      have ht₂_gt : invAngleTime α r₀ θ' < t₂ := by
        by_contra hnot
        linarith [hmono.monotoneOn (le_min hT_pos.le (by linarith [hs.1.1, hε])) hs'.1.1
          (not_lt.mp hnot)]
      linarith [min_le_right T (invAngleTime α r₀ θ + ε / 2)]
    · push Not at hltT; have := le_antisymm hs.1.2 hltT; linarith [hs'.1.2]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma invAngleTime_hasDerivAt {α r₀ θ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (invAngleTime α r₀)
      (α + radialSqOfAngle α r₀ θ / 12 * Real.sin (4 * θ))⁻¹ θ := by
  have hp₀ := planarPt_mem_annulus_of_mem_Icc hr₀
  have hp₀_ne := planarPt_ne_zero_of_mem_Icc hr₀
  have ht_oo := invAngleTime_mem_Ioo hα hr₀ hθ
  have hs := invAngleTime_spec hα hr₀ ⟨hθ.1.le, hθ.2.le⟩
  have hcont_at : ContinuousAt (invAngleTime α r₀) θ :=
    (invAngleTime_continuousOn hα hr₀ θ ⟨hθ.1.le, hθ.2.le⟩).continuousAt
      (Icc_mem_nhds hθ.1 hθ.2)
  have hd_ang : HasDerivAt (detAngle α (planarPt r₀ 0))
      (α + radialSqOfAngle α r₀ θ / 12 * Real.sin (4 * θ)) (invAngleTime α r₀ θ) := by
    convert hasDerivAt_detAngle (α := α) hp₀_ne ht_oo.1 using 1
    rw [← (hasDerivAt_detAngle (α := α) hp₀_ne ht_oo.1).deriv,
      detAngle_deriv_eq_sin_four hp₀_ne ht_oo.1, hs.2]; rfl
  have hvel_pos : 0 < α + radialSqOfAngle α r₀ θ / 12 * Real.sin (4 * θ) := by
    have hb := (detAngle_deriv_bounds_of_mem_annulus (α := α) hp₀ ht_oo.1).1
    rw [detAngle_deriv_eq_sin_four hp₀_ne ht_oo.1, hs.2] at hb
    change α - 1 / 2 ≤ α + radialSqOfAngle α r₀ θ / 12 * Real.sin (4 * θ) at hb; linarith
  have hleft : ∀ᶠ y in 𝓝 θ, detAngle α (planarPt r₀ 0) (invAngleTime α r₀ y) = y := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy
    exact (invAngleTime_spec hα hr₀ ⟨hy.1.le, hy.2.le⟩).2
  exact hd_ang.of_local_left_inverse hcont_at hvel_pos.ne' hleft

private lemma radialSqOfAngle_continuousOn {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    ContinuousOn (radialSqOfAngle α r₀) (Set.Icc 0 (2 * Real.pi)) :=
  ((continuousOn_detTrajectory α (planarPt r₀ 0)).comp (invAngleTime_continuousOn hα hr₀)
    fun _ hθ ↦ (invAngleTime_spec hα hr₀ hθ).1.1).norm.pow 2

private lemma radialSqOfAngle_mem_Icc {α r₀ θ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    radialSqOfAngle α r₀ θ ∈ Set.Icc 3 6 := by
  have hmem := detTrajectory_mem_annulus_of_mem α (planarPt_mem_annulus_of_mem_Icc hr₀)
    (invAngleTime_spec hα hr₀ hθ).1.1
  rwa [mem_annulus_iff] at hmem

private lemma radialSqOfAngle_zero {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    radialSqOfAngle α r₀ 0 = r₀ ^ 2 := by
  dsimp [radialSqOfAngle]
  rw [invAngleTime_zero hα hr₀, detTrajectory_zero, norm_sq_planarPt, zero_pow (by norm_num),
    add_zero]

private lemma radialSqOfAngle_two_pi {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    radialSqOfAngle α r₀ (2 * Real.pi) = poincareReturnRadius α r₀ ^ 2 := by
  dsimp [radialSqOfAngle, poincareReturnRadius]; rw [invAngleTime_two_pi hα hr₀]

private lemma radialSqOfAngle_hasDerivAt {α r₀ θ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (radialSqOfAngle α r₀)
      ((2 * radialSqOfAngle α r₀ θ -
          2 / 3 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) * radialSqOfAngle α r₀ θ ^ 2) /
        (α + radialSqOfAngle α r₀ θ / 12 * Real.sin (4 * θ))) θ := by
  have hp₀_ne := planarPt_ne_zero_of_mem_Icc hr₀
  have ht_oo := invAngleTime_mem_Ioo hα hr₀ hθ
  have hs := invAngleTime_spec hα hr₀ ⟨hθ.1.le, hθ.2.le⟩
  set t := invAngleTime α r₀ θ; set γ := detTrajectory α (planarPt r₀ 0)
  have hd_r2 : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2)
      (2 * ‖γ t‖ ^ 2 - 2 / 3 * (γ t 0 ^ 4 + γ t 1 ^ 4)) t :=
    hasDerivAt_norm_sq_det_of_pos (isForwardDetTrajectory_detTrajectory α (planarPt r₀ 0)) ht_oo.1
  have hpol := detTrajectory_eq_polar (α := α) hp₀_ne ht_oo.1.le
  have hm : γ t 0 = ‖γ t‖ * Real.cos θ := by
    simpa [t, γ, hs.2] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpol
  have hn : γ t 1 = ‖γ t‖ * Real.sin θ := by
    simpa [t, γ, hs.2] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpol
  refine (hd_r2.comp θ (invAngleTime_hasDerivAt hα hr₀ hθ)).congr_deriv ?_
  dsimp [radialSqOfAngle, t, γ]; rw [hm, hn, div_eq_mul_inv]; ring

private lemma invRadialSqOfAngle_hasDerivAt {α r₀ θ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (fun φ ↦ (radialSqOfAngle α r₀ φ)⁻¹)
      ((2 / 3 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) - 2 / radialSqOfAngle α r₀ θ) /
        (α + radialSqOfAngle α r₀ θ / 12 * Real.sin (4 * θ))) θ := by
  have hu := radialSqOfAngle_mem_Icc hα hr₀ ⟨hθ.1.le, hθ.2.le⟩
  have hu_ne : radialSqOfAngle α r₀ θ ≠ 0 := by linarith [hu.1]
  refine ((radialSqOfAngle_hasDerivAt hα hr₀ hθ).inv hu_ne).congr_deriv ?_
  field_simp [hu_ne]; ring

private noncomputable def poincareContractionKernel (α θ u₁ u₂ : ℝ) : ℝ :=
  (2 * α + (Real.sin (4 * θ) / 12) *
      (2 * (u₁ + u₂) - (2 / 3) * (Real.cos θ ^ 4 + Real.sin θ ^ 4) * u₁ * u₂)) /
    ((α + u₁ / 12 * Real.sin (4 * θ)) * (α + u₂ / 12 * Real.sin (4 * θ)))

private lemma invRadialSq_rhs_sub {α θ u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hd₁ : α + u₁ / 12 * Real.sin (4 * θ) ≠ 0)
    (hd₂ : α + u₂ / 12 * Real.sin (4 * θ) ≠ 0) :
    ((2 / 3 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) - 2 / u₂) /
        (α + u₂ / 12 * Real.sin (4 * θ))) -
      ((2 / 3 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) - 2 / u₁) /
        (α + u₁ / 12 * Real.sin (4 * θ))) =
      -poincareContractionKernel α θ u₁ u₂ * (u₂⁻¹ - u₁⁻¹) := by
  set s := Real.sin (4 * θ) / 12
  have h1 : u₁ / 12 * Real.sin (4 * θ) = s * u₁ := by dsimp [s]; ring
  have h2 : u₂ / 12 * Real.sin (4 * θ) = s * u₂ := by dsimp [s]; ring
  have hd₁s : α + s * u₁ ≠ 0 := h1 ▸ hd₁
  have hd₂s : α + s * u₂ ≠ 0 := h2 ▸ hd₂
  have hd₂s' : α + u₂ * s ≠ 0 := by rwa [mul_comm]
  dsimp [poincareContractionKernel]
  rw [h1, h2]
  field_simp [hu₁, hu₂, hd₁s, hd₂s']
  dsimp [s]
  ring

private lemma poincareContractionKernel_bounds {α θ u₁ u₂ : ℝ} (hα : 1 ≤ α)
    (hu₁ : u₁ ∈ Set.Icc 3 6) (hu₂ : u₂ ∈ Set.Icc 3 6) :
    (2 * α - 1) / (α + 1 / 2) ^ 2 ≤ poincareContractionKernel α θ u₁ u₂ ∧
      poincareContractionKernel α θ u₁ u₂ ≤ (2 * α + 1) / (α - 1 / 2) ^ 2 := by
  set c : ℝ := Real.cos θ ^ 4 + Real.sin θ ^ 4
  set s : ℝ := Real.sin (4 * θ) / 12
  have hc_ge : 1 / 2 ≤ c := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hsq : 0 ≤ (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 := sq_nonneg _; dsimp [c]; nlinarith
  have hc_le : c ≤ 1 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have h1 := sq_nonneg (Real.cos θ); have h2 := sq_nonneg (Real.sin θ); dsimp [c]; nlinarith
  have hs_abs : |s| ≤ 1 / 12 := by
    dsimp [s]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith [Real.abs_sin_le_one (4 * θ)]
  rcases abs_le.mp hs_abs with ⟨hs_lo, hs_hi⟩
  have hu12_nn : 0 ≤ u₁ * u₂ := by nlinarith [hu₁.1, hu₂.1]
  set Q : ℝ := 2 * (u₁ + u₂) - (2 / 3) * c * u₁ * u₂
  have hQ_lo : 0 ≤ Q := by
    have h1 : (2 / 3) * c * (u₁ * u₂) ≤ (2 / 3) * 1 * (u₁ * u₂) :=
      mul_le_mul_of_nonneg_right (by linarith) hu12_nn
    have hprod : (u₁ - 3) * (u₂ - 3) ≤ 3 * 3 :=
      mul_le_mul (by linarith [hu₁.2]) (by linarith [hu₂.2]) (by linarith [hu₂.1]) (by norm_num)
    dsimp [Q]; linarith
  have hQ_hi : Q ≤ 12 := by
    have h1 : (1 / 3) * (u₁ * u₂) ≤ (2 / 3) * c * (u₁ * u₂) :=
      mul_le_mul_of_nonneg_right (by linarith) hu12_nn
    have h2 : 0 ≤ (6 - u₁) * (6 - u₂) := mul_nonneg (by linarith [hu₁.2]) (by linarith [hu₂.2])
    dsimp [Q]; linarith
  have hsQ_lo : -1 ≤ s * Q := by nlinarith
  have hsQ_hi : s * Q ≤ 1 := by nlinarith
  have hd1_eq : u₁ / 12 * Real.sin (4 * θ) = s * u₁ := by dsimp [s]; ring
  have hd2_eq : u₂ / 12 * Real.sin (4 * θ) = s * u₂ := by dsimp [s]; ring
  have hd1_lo : α - 1 / 2 ≤ α + u₁ / 12 * Real.sin (4 * θ) := by
    rw [hd1_eq]; nlinarith [hu₁.1, hu₁.2]
  have hd2_lo : α - 1 / 2 ≤ α + u₂ / 12 * Real.sin (4 * θ) := by
    rw [hd2_eq]; nlinarith [hu₂.1, hu₂.2]
  have hd1_hi : α + u₁ / 12 * Real.sin (4 * θ) ≤ α + 1 / 2 := by
    rw [hd1_eq]; nlinarith [hu₁.1, hu₁.2]
  have hd2_hi : α + u₂ / 12 * Real.sin (4 * θ) ≤ α + 1 / 2 := by
    rw [hd2_eq]; nlinarith [hu₂.1, hu₂.2]
  have hd1_pos : 0 < α + u₁ / 12 * Real.sin (4 * θ) := by linarith
  have hd2_pos : 0 < α + u₂ / 12 * Real.sin (4 * θ) := by linarith
  dsimp [poincareContractionKernel]
  change (2 * α - 1) / (α + 1 / 2) ^ 2 ≤ (2 * α + s * Q) / _ ∧
    (2 * α + s * Q) / _ ≤ (2 * α + 1) / (α - 1 / 2) ^ 2
  refine ⟨div_le_div₀ (by linarith) (by linarith) (mul_pos hd1_pos hd2_pos) ?_,
    div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos (by linarith)) ?_⟩
  · rw [sq]; exact mul_le_mul hd1_hi hd2_hi hd2_pos.le (by linarith)
  · rw [sq]; exact mul_le_mul hd1_lo hd2_lo (by linarith) hd1_pos.le

/-- Inverse squared return radius $v \mapsto r_{\mathrm{ret}}(v^{-1/2})^{-2}$ on $[1/6, 1/3]$. -/
noncomputable def poincareReturnInvSq (α v : ℝ) : ℝ :=
  1 / poincareReturnRadius α (1 / Real.sqrt v) ^ 2

lemma poincareReturnInvSq_def (α v : ℝ) :
    poincareReturnInvSq α v = 1 / poincareReturnRadius α (1 / Real.sqrt v) ^ 2 := by
  unfold poincareReturnInvSq; rfl

/-- Exponential contraction factor $\exp\bigl(-2\pi (2\alpha - 1) / (\alpha + 1/2)^2\bigr) < 1$
for the return map `poincareReturnInvSq α` when $\alpha \ge 1$. -/
noncomputable def poincareContractionFactor (α : ℝ) : ℝ≥0 :=
  ⟨Real.exp (-((2 * α - 1) / (α + 1 / 2) ^ 2) * (2 * Real.pi)), (Real.exp_pos _).le⟩

/-- The contraction constant `poincareContractionFactor α` is strictly less than `1` for `α ≥ 1`. -/
theorem poincareContractionFactor_lt_one {α : ℝ} (hα : 1 ≤ α) :
    poincareContractionFactor α < 1 := by
  change Real.exp (-((2 * α - 1) / (α + 1 / 2) ^ 2) * (2 * Real.pi)) < (1 : ℝ)
  rw [Real.exp_lt_one_iff]
  have hfrac : 0 < (2 * α - 1) / (α + 1 / 2) ^ 2 := div_pos (by linarith) (by positivity)
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

/-- Reciprocal square root maps `[1/6, 1/3]` into `[√3, √6]`. -/
lemma inv_sqrt_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (1 / 6 : ℝ) (1 / 3)) :
    1 / Real.sqrt v ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) := by
  have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  have hsq : (1 / Real.sqrt v) ^ 2 = v⁻¹ := by rw [one_div, inv_pow, Real.sq_sqrt hv_pos.le]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt v), hsq]
    exact Real.sqrt_le_sqrt (by rw [le_inv_comm₀ (by norm_num) hv_pos]; linarith [hv.2])
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt v), hsq]
    exact Real.sqrt_le_sqrt (by rw [inv_le_comm₀ hv_pos (by norm_num)]; linarith [hv.1])

/-- `poincareReturnInvSq α` maps `[1/6, 1/3]` into itself for all `α ≥ 1`. -/
theorem poincareReturnInvSq_mapsTo {α : ℝ} (hα : 1 ≤ α) :
    Set.MapsTo (poincareReturnInvSq α) (Set.Icc (1 / 6 : ℝ) (1 / 3))
      (Set.Icc (1 / 6 : ℝ) (1 / 3)) := by
  intro v hv
  have hr := poincareReturnRadius_mem_Icc hα (inv_sqrt_mem_Icc hv)
  have hr_pos := pos_of_mem_Icc_sqrt hr
  obtain ⟨hsq_lo, hsq_hi⟩ := sq_bounds_of_mem_Icc_sqrt hr
  dsimp [poincareReturnInvSq]
  refine ⟨?_, ?_⟩
  · rw [one_div (poincareReturnRadius α (1 / Real.sqrt v) ^ 2), one_div (6 : ℝ),
      inv_le_inv₀ (by norm_num) (sq_pos_of_pos hr_pos)]; exact hsq_hi
  · rw [one_div (poincareReturnRadius α (1 / Real.sqrt v) ^ 2), one_div (3 : ℝ),
      inv_le_inv₀ (sq_pos_of_pos hr_pos) (by norm_num)]; exact hsq_lo

private lemma poincareReturnInvSq_mono_sub {α v₁ v₂ : ℝ} (hα : 1 ≤ α)
    (hv₁ : v₁ ∈ Set.Icc (1 / 6 : ℝ) (1 / 3))
    (hv₂ : v₂ ∈ Set.Icc (1 / 6 : ℝ) (1 / 3))
    (hv₁₂ : v₁ ≤ v₂) :
    0 ≤ poincareReturnInvSq α v₂ - poincareReturnInvSq α v₁ ∧
      poincareReturnInvSq α v₂ - poincareReturnInvSq α v₁ ≤
        poincareContractionFactor α * (v₂ - v₁) := by
  set r₁ := 1 / Real.sqrt v₁; set r₂ := 1 / Real.sqrt v₂
  have hr₁ := inv_sqrt_mem_Icc hv₁; have hr₂ := inv_sqrt_mem_Icc hv₂
  set w₁ : ℝ → ℝ := fun θ ↦ (radialSqOfAngle α r₁ θ)⁻¹
  set w₂ : ℝ → ℝ := fun θ ↦ (radialSqOfAngle α r₂ θ)⁻¹
  have hw₁_cont : ContinuousOn w₁ (Set.Icc 0 (2 * Real.pi)) :=
    (radialSqOfAngle_continuousOn hα hr₁).inv₀ fun _ hθ ↦ by
      linarith [(radialSqOfAngle_mem_Icc hα hr₁ hθ).1]
  have hw₂_cont : ContinuousOn w₂ (Set.Icc 0 (2 * Real.pi)) :=
    (radialSqOfAngle_continuousOn hα hr₂).inv₀ fun _ hθ ↦ by
      linarith [(radialSqOfAngle_mem_Icc hα hr₂ hθ).1]
  have hw₁_0 : w₁ 0 = v₁ := by
    have hv₁_pos : 0 < v₁ := lt_of_lt_of_le (by norm_num) hv₁.1
    dsimp [w₁, r₁]
    rw [radialSqOfAngle_zero hα hr₁, one_div, inv_pow, Real.sq_sqrt hv₁_pos.le, inv_inv]
  have hw₂_0 : w₂ 0 = v₂ := by
    have hv₂_pos : 0 < v₂ := lt_of_lt_of_le (by norm_num) hv₂.1
    dsimp [w₂, r₂]
    rw [radialSqOfAngle_zero hα hr₂, one_div, inv_pow, Real.sq_sqrt hv₂_pos.le, inv_inv]
  have hw₁_2pi : w₁ (2 * Real.pi) = poincareReturnInvSq α v₁ := by
    dsimp [w₁, poincareReturnInvSq]
    rw [radialSqOfAngle_two_pi hα hr₁, one_div (poincareReturnRadius α r₁ ^ 2)]
  have hw₂_2pi : w₂ (2 * Real.pi) = poincareReturnInvSq α v₂ := by
    dsimp [w₂, poincareReturnInvSq]
    rw [radialSqOfAngle_two_pi hα hr₂, one_div (poincareReturnRadius α r₂ ^ 2)]
  have hdiff_deriv : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi),
      HasDerivAt (fun φ ↦ w₂ φ - w₁ φ)
        (-poincareContractionKernel α θ (radialSqOfAngle α r₁ θ) (radialSqOfAngle α r₂ θ) *
          (w₂ θ - w₁ θ)) θ := by
    intro θ hθ; have hθ_cc : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1.le, hθ.2.le⟩
    have hu₁ := radialSqOfAngle_mem_Icc hα hr₁ hθ_cc
    have hu₂ := radialSqOfAngle_mem_Icc hα hr₂ hθ_cc
    rcases abs_le.mp (Real.abs_sin_le_one (4 * θ)) with ⟨_, _⟩
    have hd₁ : α + radialSqOfAngle α r₁ θ / 12 * Real.sin (4 * θ) ≠ 0 := by nlinarith [hu₁.1, hu₁.2]
    have hd₂ : α + radialSqOfAngle α r₂ θ / 12 * Real.sin (4 * θ) ≠ 0 := by nlinarith [hu₂.1, hu₂.2]
    exact ((invRadialSqOfAngle_hasDerivAt hα hr₂ hθ).sub
      (invRadialSqOfAngle_hasDerivAt hα hr₁ hθ)).congr_deriv
      (invRadialSq_rhs_sub (by linarith [hu₁.1]) (by linarith [hu₂.1]) hd₁ hd₂)
  rcases eq_or_lt_of_le hv₁₂ with rfl | hv_lt
  · simp
  · have hw0_pos : 0 < w₂ 0 - w₁ 0 := by linarith [hw₁_0, hw₂_0]
    have hcont_diff : ContinuousOn (fun φ ↦ w₂ φ - w₁ φ) (Set.Icc 0 (2 * Real.pi)) :=
      hw₂_cont.sub hw₁_cont
    have hnhds0 : Set.Icc (0 : ℝ) (2 * Real.pi) ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (by positivity)))
        fun _ h ↦ ⟨h.1.le, h.2.le⟩
    have hcw0 : ContinuousWithinAt (fun φ ↦ w₂ φ - w₁ φ) (Set.Ioi 0) 0 :=
      (hcont_diff 0 ⟨le_rfl, by positivity⟩).mono_of_mem_nhdsWithin hnhds0
    obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hcw0.eventually (Ioi_mem_nhds hw0_pos)))
    set m : ℝ := min δ₀ Real.pi; have hm_pos : 0 < m := lt_min hδ₀_pos Real.pi_pos
    set lam : ℝ := (2 * α - 1) / (α + 1 / 2) ^ 2
    set M_K : ℝ := (2 * α + 1) / (α - 1 / 2) ^ 2
    have hsub_bounds : ∀ δ ∈ Set.Ioo (0 : ℝ) m,
        0 ≤ w₂ (2 * Real.pi - δ) - w₁ (2 * Real.pi - δ) ∧
          w₂ (2 * Real.pi - δ) - w₁ (2 * Real.pi - δ) ≤
            (w₂ δ - w₁ δ) * Real.exp (-(lam * (2 * Real.pi - δ - δ))) := by
      intro δ hδ
      have hδ_lt_pi : δ < Real.pi := hδ.2.trans_le (min_le_right _ _)
      have hab : δ ≤ 2 * Real.pi - δ := by linarith
      have hsub_oo : Set.Icc δ (2 * Real.pi - δ) ⊆ Set.Ioo 0 (2 * Real.pi) := fun φ hφ ↦
        ⟨hδ.1.trans_le hφ.1, lt_of_le_of_lt hφ.2 (by linarith [hδ.1])⟩
      have hsub_cc : Set.Icc δ (2 * Real.pi - δ) ⊆ Set.Icc 0 (2 * Real.pi) := fun φ hφ ↦
        ⟨(hsub_oo hφ).1.le, (hsub_oo hφ).2.le⟩
      have hδ_pos_val : 0 < w₂ δ - w₁ δ := by
        refine hδ₀_prop ?_ hδ.1
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ.2.trans_le (min_le_left _ _)
      have hnonneg_sub : ∀ φ ∈ Set.Icc δ (2 * Real.pi - δ), 0 ≤ w₂ φ - w₁ φ := by
        by_contra hnot; push Not at hnot
        let S_bad : Set ℝ := Set.Icc δ (2 * Real.pi - δ) ∩ (fun φ ↦ w₁ φ - w₂ φ) ⁻¹' Set.Ici 0
        have hS_closed : IsClosed S_bad :=
          ((hw₁_cont.sub hw₂_cont).mono hsub_cc).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici
        obtain ⟨φ₀, hφ₀_lt, hφ₀_neg⟩ := hnot
        let tstar := sInf S_bad
        have htstar_mem : tstar ∈ S_bad :=
          hS_closed.csInf_mem ⟨φ₀, hφ₀_lt, by simp only [Set.mem_preimage, Set.mem_Ici]; linarith⟩
            ⟨δ, fun _ h ↦ h.1.1⟩
        have htstar_ge : δ ≤ tstar := htstar_mem.1.1
        have htstar_le : tstar ≤ 2 * Real.pi - δ := htstar_mem.1.2
        have htstar_val : 0 ≤ w₁ tstar - w₂ tstar := htstar_mem.2
        have htstar_gt : δ < tstar := lt_of_le_of_ne htstar_ge fun h ↦ by
          rw [← h] at htstar_val; linarith
        have hsub_star : Set.Icc δ tstar ⊆ Set.Icc δ (2 * Real.pi - δ) :=
          Set.Icc_subset_Icc_right htstar_le
        have hV_le_zero : ∀ φ ∈ Set.Ico δ tstar, w₁ φ - w₂ φ ≤ 0 := fun φ hφ ↦ by
          by_contra hpos_v
          have hmem_sbad : φ ∈ S_bad :=
            ⟨hsub_star ⟨hφ.1, hφ.2.le⟩, by simp only [Set.mem_preimage, Set.mem_Ici]; linarith⟩
          exact (not_le_of_gt hφ.2) (csInf_le ⟨δ, fun _ h ↦ h.1.1⟩ hmem_sbad)
        have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
          (V := fun φ ↦ w₁ φ - w₂ φ)
          (V' := fun φ ↦ poincareContractionKernel α φ (radialSqOfAngle α r₁ φ)
            (radialSqOfAngle α r₂ φ) * (w₂ φ - w₁ φ))
          (a := δ) (b := tstar) (lam := M_K)
          ((hw₁_cont.sub hw₂_cont).mono (hsub_star.trans hsub_cc))
          (fun φ hφ ↦ by
            have hφ_oo := hsub_oo (hsub_star ⟨hφ.1, hφ.2.le⟩)
            have hφ_cc : φ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hφ_oo.1.le, hφ_oo.2.le⟩
            have hu₁ := radialSqOfAngle_mem_Icc hα hr₁ hφ_cc
            have hu₂ := radialSqOfAngle_mem_Icc hα hr₂ hφ_cc
            rcases abs_le.mp (Real.abs_sin_le_one (4 * φ)) with ⟨_, _⟩
            have hd₁ : α + radialSqOfAngle α r₁ φ / 12 * Real.sin (4 * φ) ≠ 0 := by
              nlinarith [hu₁.1, hu₁.2]
            have hd₂ : α + radialSqOfAngle α r₂ φ / 12 * Real.sin (4 * φ) ≠ 0 := by
              nlinarith [hu₂.1, hu₂.2]
            have hsd := (invRadialSqOfAngle_hasDerivAt hα hr₁ hφ_oo).sub
              (invRadialSqOfAngle_hasDerivAt hα hr₂ hφ_oo)
            refine (hsd.hasDerivWithinAt.mono (Set.Ici_subset_Ici.mpr hφ.1)).congr_deriv ?_
            rw [invRadialSq_rhs_sub (by linarith [hu₂.1]) (by linarith [hu₁.1]) hd₂ hd₁]
            set s := Real.sin (4 * φ) / 12
            have h1 : radialSqOfAngle α r₁ φ / 12 * Real.sin (4 * φ) =
                s * radialSqOfAngle α r₁ φ := by dsimp [s]; ring
            have h2 : radialSqOfAngle α r₂ φ / 12 * Real.sin (4 * φ) =
                s * radialSqOfAngle α r₂ φ := by dsimp [s]; ring
            have hd₁s : α + s * radialSqOfAngle α r₁ φ ≠ 0 := h1 ▸ hd₁
            have hd₂s : α + s * radialSqOfAngle α r₂ φ ≠ 0 := h2 ▸ hd₂
            dsimp [poincareContractionKernel]; rw [h1, h2]; field_simp [hd₁s, hd₂s]; ring)
          (fun φ hφ ↦ by
            have hφ_cc := hsub_cc (hsub_star ⟨hφ.1, hφ.2.le⟩)
            have hub := (poincareContractionKernel_bounds (θ := φ) hα
              (radialSqOfAngle_mem_Icc hα hr₁ hφ_cc) (radialSqOfAngle_mem_Icc hα hr₂ hφ_cc)).2
            have hv_le := hV_le_zero φ hφ; nlinarith)
          ⟨htstar_gt.le, le_rfl⟩
        have : (w₁ δ - w₂ δ) * Real.exp (-(M_K * (tstar - δ))) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
        linarith
      refine ⟨hnonneg_sub (2 * Real.pi - δ) ⟨hab, le_rfl⟩, ?_⟩
      exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
        (V := fun φ ↦ w₂ φ - w₁ φ)
        (V' := fun φ ↦ -poincareContractionKernel α φ (radialSqOfAngle α r₁ φ)
          (radialSqOfAngle α r₂ φ) * (w₂ φ - w₁ φ))
        (a := δ) (b := 2 * Real.pi - δ) (lam := lam)
        (hcont_diff.mono hsub_cc)
        (fun φ hφ ↦ (hdiff_deriv φ (hsub_oo ⟨hφ.1, hφ.2.le⟩)).hasDerivWithinAt.mono
          (Set.Ici_subset_Ici.mpr hφ.1))
        (fun φ hφ ↦ by
          have hφ_cc := hsub_cc ⟨hφ.1, hφ.2.le⟩
          have hlb := (poincareContractionKernel_bounds (θ := φ) hα
            (radialSqOfAngle_mem_Icc hα hr₁ hφ_cc) (radialSqOfAngle_mem_Icc hα hr₂ hφ_cc)).1
          have hnn := hnonneg_sub φ ⟨hφ.1, hφ.2.le⟩; nlinarith)
        ⟨hab, le_rfl⟩
    have hev_ioo : Set.Ioo (0 : ℝ) m ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hm_pos)
    have ht_left : Tendsto (fun δ ↦ w₂ (2 * Real.pi - δ) - w₁ (2 * Real.pi - δ))
        (𝓝[>] (0 : ℝ)) (𝓝 (w₂ (2 * Real.pi) - w₁ (2 * Real.pi))) := by
      have hsub_t : Tendsto (fun δ : ℝ ↦ 2 * Real.pi - δ) (𝓝[>] (0 : ℝ))
          (𝓝[<] (2 * Real.pi)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds :
            Tendsto (fun δ : ℝ ↦ 2 * Real.pi - δ) (𝓝[>] 0) (𝓝 (2 * Real.pi - 0))), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        rw [Set.mem_Iio]; linarith [Set.mem_Ioi.mp hδ]
      have hnhds_r : Set.Icc (0 : ℝ) (2 * Real.pi) ∈ 𝓝[<] (2 * Real.pi) :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Iio (2 * Real.pi))
          (Ioi_mem_nhds (by positivity)))
          fun _ h ↦ ⟨h.2.le, h.1.le⟩
      exact ((hcont_diff (2 * Real.pi) ⟨by positivity, le_rfl⟩).mono_of_mem_nhdsWithin
        hnhds_r).tendsto.comp hsub_t
    have ht_right : Tendsto
        (fun δ ↦ (w₂ δ - w₁ δ) * Real.exp (-(lam * (2 * Real.pi - δ - δ))))
        (𝓝[>] (0 : ℝ)) (𝓝 ((w₂ 0 - w₁ 0) * Real.exp (-(lam * (2 * Real.pi - 0 - 0))))) :=
      hcw0.tendsto.mul ((Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul
          ((tendsto_const_nhds.sub tendsto_id).sub tendsto_id))).neg).mono_left
        nhdsWithin_le_nhds)
    have hlow_lim := ge_of_tendsto ht_left
      (Filter.eventually_of_mem hev_ioo fun δ hδ ↦ (hsub_bounds δ hδ).1)
    have hhigh_lim := le_of_tendsto_of_tendsto ht_left ht_right
      (Filter.eventually_of_mem hev_ioo fun δ hδ ↦ (hsub_bounds δ hδ).2)
    rw [hw₁_2pi, hw₂_2pi] at hlow_lim hhigh_lim
    rw [hw₁_0, hw₂_0] at hhigh_lim
    refine ⟨hlow_lim, hhigh_lim.trans_eq ?_⟩
    rw [mul_comm (v₂ - v₁)]
    refine congrArg (· * (v₂ - v₁)) ?_
    dsimp [poincareContractionFactor, lam]; congr 1; ring

/-- The inverse-squared Poincaré return map `poincareReturnInvSq α` is a strict contraction on
`[1/6, 1/3]` for all `α ≥ 1`. -/
theorem poincareReturnInvSq_contractingWith {α : ℝ} (hα : 1 ≤ α) :
    ContractingWith (poincareContractionFactor α)
      ((poincareReturnInvSq_mapsTo hα).restrict (poincareReturnInvSq α)
        (Set.Icc (1 / 6 : ℝ) (1 / 3)) (Set.Icc (1 / 6 : ℝ) (1 / 3))) := by
  refine ⟨poincareContractionFactor_lt_one hα, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
  change |poincareReturnInvSq α v₁ - poincareReturnInvSq α v₂| ≤
    (poincareContractionFactor α : ℝ) * |v₁ - v₂|
  rcases le_total v₁ v₂ with hv₁₂ | hv₂₁
  · obtain ⟨hlo, hhi⟩ := poincareReturnInvSq_mono_sub hα hv₁ hv₂ hv₁₂
    rw [abs_sub_comm, abs_of_nonneg hlo, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv₁₂)]
    exact hhi
  · obtain ⟨hlo, hhi⟩ := poincareReturnInvSq_mono_sub hα hv₂ hv₁ hv₂₁
    rw [abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr hv₂₁)]; exact hhi


end

end Papers.arxiv_2604_11134
