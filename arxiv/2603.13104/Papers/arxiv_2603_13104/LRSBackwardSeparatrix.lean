module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.LRSBackwardSubQuarter

import PaperLib.Analysis.ODE.TwoSidedLimit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sub-Quarter (`v ∈ (0, 1 / 4)`) Large-`N₁` Blowup and Separatrix Orbit Uniqueness

Sub-quarter finite-time backward blowup for large initial `N₁₀`, separatrix asymptotic behavior
(`(Σ₊, N₁) → (1 / (4 v), 0)`, `N₂, N₃ → +∞`, `α(γ) = ∅`, and strict backward monotonicity of
`Σ₊`) for trajectories avoiding both basins, and orbit uniqueness of the separatrix via the
`(Σ₊, N₁²)` phase-plane equation under standard Lean axioms
(`main.tex`).

## Main declarations

* `lrs1Set5_backward_subQuarter_blowup_of_large_w`
* `lrs1Set5_backward_subQuarter_separatrix_of_not_mem`
* `separatrix_orbit_unique_of_tendsto`

## Source correspondence

* `main.tex`: `\label{LRS1IXdef}`,
  `\label{lem:LRS3d}` (repaired sub-quarter separatrix).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

section SubQuarterSeparatrix

private lemma exp_ge_of_hasDerivAt_ge_mul_Ico' {u u' : ℝ → ℝ} {I : Set ℝ} {a c : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hd : ∀ s ∈ I, HasDerivAt u (u' s) s)
    (hge : ∀ s ∈ I, a ≤ s → c * u s ≤ u' s) :
    ∀ s ∈ I, a ≤ s → u a * Real.exp (c * (s - a)) ≤ u s := by
  have h := exp_le_of_hasDerivAt_le_mul_Ico (u := fun s ↦ -u s) (u' := fun s ↦ -u' s) (c := c)
    ha hI_ord (fun s hs ↦ (hd s hs).neg) (fun s hs has ↦ by linarith [hge s hs has])
  exact fun s hs has ↦ by linarith [h s hs has]

private lemma separatrix_u_deriv_identity {v M u w : ℝ} (h4vM : 4 * v * M = 1) :
    (u ^ 2 - 1) * (4 * v * u - 1) + 3 * w ^ 2 =
      3 * (u ^ 2 + w ^ 2 - 1 - (M ^ 2 - 1)) +
        (M - u) * (3 * M + 4 * v + u * (3 - 4 * v * u)) := by
  have hid : 4 * v * u - 1 = -4 * v * (M - u) := by linarith
  calc (u ^ 2 - 1) * (4 * v * u - 1) + 3 * w ^ 2
      = (u ^ 2 - 1) * (-4 * v * (M - u)) + 3 * w ^ 2 := by rw [hid]
    _ = 3 * (u ^ 2 + w ^ 2 - 1 - (M ^ 2 - 1)) +
          (M - u) * (3 * (M + u) - 4 * v * (u ^ 2 - 1)) := by ring
    _ = 3 * (u ^ 2 + w ^ 2 - 1 - (M ^ 2 - 1)) +
          (M - u) * (3 * M + 4 * v + u * (3 - 4 * v * u)) := by ring

private lemma separatrix_u_deriv_pos {v u w : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    (hu0 : 0 ≤ u) (huM : u < 1 / (4 * v))
    (hU : (1 / (4 * v)) ^ 2 - 1 ≤ u ^ 2 + w ^ 2 - 1) :
    3 * (1 / (4 * v)) * (1 / (4 * v) - u) ≤ (u ^ 2 - 1) * (4 * v * u - 1) + 3 * w ^ 2 ∧
      0 < (u ^ 2 - 1) * (4 * v * u - 1) + 3 * w ^ 2 := by
  set M : ℝ := 1 / (4 * v)
  have h4vM : 4 * v * M = 1 := mul_one_div_cancel (by linarith [hv.1])
  have hM_gt1 : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  have h4vu_lt : 4 * v * u < 1 := by
    calc 4 * v * u < 4 * v * M := mul_lt_mul_of_pos_left huM (by linarith [hv.1])
      _ = 1 := h4vM
  have hfac : 3 * M ≤ 3 * M + 4 * v + u * (3 - 4 * v * u) := by
    have h3 : 0 ≤ u * (3 - 4 * v * u) := mul_nonneg hu0 (by linarith)
    linarith [hv.1]
  have hmul : 3 * M * (M - u) ≤ (M - u) * (3 * M + 4 * v + u * (3 - 4 * v * u)) := by
    calc 3 * M * (M - u) = (M - u) * (3 * M) := by ring
      _ ≤ (M - u) * (3 * M + 4 * v + u * (3 - 4 * v * u)) :=
          mul_le_mul_of_nonneg_left hfac (by linarith)
  have hid := separatrix_u_deriv_identity (u := u) (w := w) h4vM
  have hpos : 0 < 3 * M * (M - u) := mul_pos (by linarith [hM_gt1]) (by linarith)
  exact ⟨by linarith, lt_of_lt_of_le hpos (by linarith)⟩

private lemma neg_w_rate_ge {v M u : ℝ} (hv : 0 < v) (huM : u ≤ M) (hM : 0 ≤ M) :
    -4 * M ≤ 4 * (v * u - 1) * u := by
  rcases le_or_gt u 0 with hu0 | hu0
  · have hvu : v * u - 1 ≤ 0 := by nlinarith
    have hnn : 0 ≤ 4 * (v * u - 1) * u := mul_nonneg_of_nonpos_of_nonpos (by linarith) hu0
    linarith
  · have hvu : -1 ≤ v * u - 1 := by nlinarith
    have hmul : (-4 : ℝ) * u ≤ 4 * (v * u - 1) * u := by nlinarith
    linarith

private lemma neg_u_poly_lower_bound {v M u : ℝ} (hv : 0 < v) (h4vM : 4 * v * M = 1)
    (h1 : -1 ≤ u) (huM : u ≤ M) (hM1 : 1 < M) :
    -M ^ 2 ≤ (u ^ 2 - 1) * (4 * v * u - 1) := by
  have h4vu0 : 4 * v * u - 1 ≤ 0 := by
    have hle : 4 * v * u ≤ 4 * v * M := mul_le_mul_of_nonneg_left huM (by linarith)
    linarith
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1u : u ^ 2 - 1 ≤ 0 := by nlinarith
    have hnn : 0 ≤ (u ^ 2 - 1) * (4 * v * u - 1) := mul_nonneg_of_nonpos_of_nonpos h1u h4vu0
    linarith [sq_nonneg M]
  · have h1u : 0 ≤ u ^ 2 - 1 := by nlinarith
    have hsq : u ^ 2 - 1 ≤ M ^ 2 := by nlinarith
    have h4vu1 : -1 ≤ 4 * v * u - 1 := by nlinarith
    nlinarith

/-- **Sub-quarter finite-time backward blowup for large `N₁`**: for `v ∈ (0, 1 / 4)` and
`u₀ ∈ [-1, 1 / (4 v))`, there exists `W > lrs1MinN1 u₀` such that every maximal `LRS1Set5` solution
starting at `lrs1Point u₀ w₀` with `w₀ ≥ W` blows up at a finite backward time `T_min < t₀` with
`(Σ₊, N₁, N₂, N₃) → (+∞, +∞, +∞, +∞)` as `t → T_min⁺`. -/
theorem lrs1Set5_backward_subQuarter_blowup_of_large_w {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) :
    ∃ W > lrs1MinN1 u₀, ∀ w₀ ≥ W, ∀ t₀ : ℝ,
      ∃ (T_min : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
        T_min < t₀ ∧ γ t₀ = lrs1Point u₀ w₀ ∧ IsSolution5On v γ (Ioi T_min) ∧
        (∀ t ∈ Ioi T_min, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
        Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop ∧
        (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
          δ t₀ = lrs1Point u₀ w₀ → IsODE5On v δ I' → I' ⊆ Ioi T_min ∧ EqOn δ γ I') := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let M : ℝ := 1 / (4 * v)
  have h4vM : 4 * v * M = 1 := mul_one_div_cancel (by linarith [hv.1])
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  let W : ℝ := max (lrs1MinN1 u₀ + 1) (Real.exp (4 * M) * (M + 2))
  have hW_gt : lrs1MinN1 u₀ < W := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨W, hW_gt, fun w₀ hw₀ t₀ ↦ ?_⟩
  have hy₀ : lrs1Point u₀ w₀ ∈ LRS1Set5 := lrs1Point_mem (lt_of_lt_of_le hW_gt hw₀)
  obtain ⟨I, γ, _, hI_ord, hIci, hγ0, hγ_sol, hγ_prop, hI_form, hescape, huniq⟩ :=
    existsUnique_maximal_lrs1Set5 hv01 t₀ hy₀
  have hmaxM : max 1 M = M := max_eq_right h1_lt_M.le
  have hreachM : ∃ t₁ ∈ I, t₁ ≤ t₀ ∧ M ≤ γ t₁ 0 := by
    by_contra hnot
    push Not at hnot
    let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
    have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
      ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
    have h0_mem : (0 : ℝ) ∈ I_s := ⟨le_rfl, by simpa using hIci le_rfl⟩
    let u : ℝ → ℝ := fun s ↦ γ (t₀ - s) 0
    let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
    let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
    let u' : ℝ → ℝ := fun s ↦ (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2
    let w' : ℝ → ℝ := fun s ↦ 4 * (v * u s - 1) * u s * w s
    let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * u s + 1) * u s * z s
    have hd_s : ∀ s ∈ I_s, HasDerivAt u (u' s) s ∧ HasDerivAt w (w' s) s ∧
        HasDerivAt z (z' s) s := fun s hs ↦ by
      obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
      obtain ⟨hd0, hd2, hd3, -⟩ := rev_coords_hasDerivAt hmem hd
      exact ⟨hd0, hd2, hd3⟩
    have hu_ge_m1 : ∀ s ∈ I_s, -1 ≤ u s := fun s hs ↦
      barrier_ge_of_hasDerivAt_pos_at_eq h0_mem hI_s_ord (fun τ hτ ↦ (hd_s τ hτ).1)
        (by rw [show u 0 = u₀ by dsimp [u]; rw [sub_zero, hγ0, lrs1Point_zero]]; exact hu₀.1)
        (fun τ hτ _ hseq ↦ by
          have hw_pos := (hγ_prop _ hτ.2).1.2.2.1
          dsimp [u']; rw [hseq]; nlinarith [sq_pos_of_pos hw_pos]) s hs hs.1
    have hu_lt_M : ∀ s ∈ I_s, u s < M := fun s hs ↦ by
      simpa [u] using hnot (t₀ - s) hs.2 (by linarith [hs.1])
    have h1_mem : (1 : ℝ) ∈ I_s := by
      rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
      · exact ⟨zero_le_one, by simp [hU]⟩
      · let S_max : ℝ := t₀ - T_min
        have hI_s_eq : I_s = Ico 0 S_max := by
          ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
        by_contra h1_not
        have hS_le1 : S_max ≤ 1 := by
          by_contra hgt; push Not at hgt; exact h1_not (hI_s_eq ▸ ⟨zero_le_one, hgt⟩)
        have hw_bdd : ∀ s ∈ I_s, w s ≤ w 0 * Real.exp (5 * S_max) := fun s hs ↦ by
          have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := 5) h0_mem hI_s_ord
            (fun τ hτ ↦ (hd_s τ hτ).2.1) (fun τ hτ _ ↦ by
              have hu1 := hu_ge_m1 τ hτ
              have huM := hu_lt_M τ hτ
              have hw_pos := (hγ_prop _ hτ.2).1.2.2.1
              have hrate : 4 * (v * u τ - 1) * u τ ≤ 5 := by
                rcases le_or_gt (u τ) 0 with h0 | h0
                · have hvu : -5 / 4 ≤ v * u τ - 1 := by nlinarith [hv.1, hv.2]
                  have hvu0 : v * u τ - 1 ≤ 0 := by nlinarith [hv.1]
                  nlinarith
                · have hvu_le : v * u τ ≤ v * M := mul_le_mul_of_nonneg_left huM.le hv.1.le
                  have hvu : v * u τ - 1 ≤ 0 := by linarith
                  have hneg : 4 * (v * u τ - 1) * u τ ≤ 0 :=
                    mul_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
                  linarith
              exact (mul_le_mul_of_nonneg_right hrate hw_pos.le).trans_eq (by ring)) s hs hs.1
          have hS : s - 0 ≤ S_max := by linarith [(hI_s_eq ▸ hs).2]
          have hexp : Real.exp (5 * (s - 0)) ≤ Real.exp (5 * S_max) :=
            Real.exp_le_exp.mpr (by linarith)
          exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ h0_mem.2).1.2.2.1.le)
        let cz : ℝ := 3 * M
        have hcz_nn : 0 ≤ cz := by dsimp [cz]; linarith
        have hz_bdd : ∀ s ∈ I_s, z s ≤ z 0 * Real.exp (cz * S_max) := fun s hs ↦ by
          have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cz) h0_mem hI_s_ord
            (fun τ hτ ↦ (hd_s τ hτ).2.2) (fun τ hτ _ ↦ by
              have hu1 := hu_ge_m1 τ hτ
              have huM := hu_lt_M τ hτ
              have hz_pos := (hγ_prop _ hτ.2).1.2.2.2.2
              have hrate : 2 * (2 * v * u τ + 1) * u τ ≤ cz := by
                rcases le_or_gt (u τ) 0 with h0 | h0
                · have h2v : 0 ≤ 2 * v * u τ + 1 := by nlinarith [hv.1, hv.2]
                  have hneg : 2 * (2 * v * u τ + 1) * u τ ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
                  linarith
                · have h2vu_le : 2 * v * u τ ≤ 2 * v * M :=
                    mul_le_mul_of_nonneg_left huM.le (by linarith [hv.1])
                  have h2v : 2 * v * u τ + 1 ≤ 3 / 2 := by linarith
                  dsimp [cz]; nlinarith
              exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)) s hs hs.1
          have hS : s - 0 ≤ S_max := by linarith [(hI_s_eq ▸ hs).2]
          have hexp : Real.exp (cz * (s - 0)) ≤ Real.exp (cz * S_max) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hcz_nn)
          exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ h0_mem.2).1.2.2.2.2.le)
        have hneU : I ≠ univ := fun hU ↦ absurd (hU ▸ mem_univ T_min) (by rw [hI_eq]; simp)
        refine false_of_bdd_coords_on_finite_backward (M₀ := M)
          (M₂ := w 0 * Real.exp (5 * S_max)) (M₃ := z 0 * Real.exp (cz * S_max))
          (hI_s_eq ▸ h0_mem) (hescape hneU T_min hT_lt hI_eq)
          (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
          fun s hs ↦ ?_
        have hs' : s ∈ I_s := hI_s_eq ▸ hs
        have hw_pos := (hγ_prop _ hs'.2).1.2.2.1
        have hz_pos := (hγ_prop _ hs'.2).1.2.2.2.2
        exact ⟨abs_le.mpr ⟨by linarith [hu_ge_m1 s hs'], (hu_lt_M s hs').le⟩,
          (abs_of_pos hw_pos).trans_le (hw_bdd s hs'),
          (abs_of_pos hz_pos).trans_le (hz_bdd s hs')⟩
    have hsub1 : Icc 0 1 ⊆ I_s := hI_s_ord.out h0_mem h1_mem
    have hw_lb : ∀ s ∈ Icc 0 1, M + 2 ≤ w s := fun s hs ↦ by
      have hge := exp_ge_of_hasDerivAt_ge_mul_Ico' (u := w) (u' := w') (I := Icc 0 1) (a := 0)
        (c := -4 * M) ⟨le_rfl, zero_le_one⟩ ordConnected_Icc
        (fun τ hτ ↦ (hd_s τ (hsub1 hτ)).2.1)
        (fun τ hτ _ ↦ by
          have hτI := hsub1 hτ
          have hw_pos := (hγ_prop _ hτI.2).1.2.2.1
          have hrate := neg_w_rate_ge hv.1 (hu_lt_M τ hτI).le (zero_le_one.trans h1_lt_M.le)
          exact (mul_le_mul_of_nonneg_right hrate hw_pos.le).trans_eq (by ring)) s hs hs.1
      have hw0_ge : Real.exp (4 * M) * (M + 2) ≤ w 0 := by
        have : w 0 = w₀ := by dsimp [w]; rw [sub_zero, hγ0, lrs1Point_two]
        exact this.symm ▸ (le_max_right _ _).trans hw₀
      have hexp_ge : Real.exp (-4 * M) ≤ Real.exp (-4 * M * (s - 0)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2, h1_lt_M])
      have hprod : M + 2 ≤ w 0 * Real.exp (-4 * M) := by
        have := mul_le_mul_of_nonneg_right hw0_ge (Real.exp_pos (-4 * M)).le
        rwa [mul_comm (Real.exp (4 * M)), mul_assoc, ← Real.exp_add,
          show 4 * M + -4 * M = 0 by ring, Real.exp_zero, mul_one] at this
      have hw0_nn := (hγ_prop _ h0_mem.2).1.2.2.1.le
      calc M + 2 ≤ w 0 * Real.exp (-4 * M) := hprod
        _ ≤ w 0 * Real.exp (-4 * M * (s - 0)) := mul_le_mul_of_nonneg_left hexp_ge hw0_nn
        _ ≤ w s := hge
    have hlin : MonotoneOn (fun s ↦ u s - (M + 2) * s) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun s hs ↦ ((hd_s s (hsub1 hs)).1.sub
          ((hasDerivAt_id' s).const_mul (M + 2))).continuousAt.continuousWithinAt)
        (f' := fun s ↦ u' s - (M + 2))
        (fun s hs ↦ ((hd_s s (hsub1 (interior_subset hs))).1.sub
          ((hasDerivAt_id' s).const_mul (M + 2))).hasDerivWithinAt.congr_deriv (by ring))
        fun s hs ↦ ?_
      have hs_cc := interior_subset hs
      have hsI := hsub1 hs_cc
      have hpoly := neg_u_poly_lower_bound hv.1 h4vM (hu_ge_m1 s hsI) (hu_lt_M s hsI).le h1_lt_M
      have hw_ge := hw_lb s hs_cc
      have hw_sq : (M + 2) ^ 2 ≤ w s ^ 2 := by nlinarith [h1_lt_M]
      dsimp [u']; nlinarith [h1_lt_M]
    have hle := hlin ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hu0_ge := hu_ge_m1 0 h0_mem
    have hu1_lt := hu_lt_M 1 h1_mem
    linarith
  obtain ⟨t₁, ht₁I, ht₁_le, hgeM⟩ := hreachM
  obtain ⟨T_min, hT_lt, hI_eq, -, -, hu_top, hw_top, hz_top, hw4_top⟩ :=
    lrs1Set5_backward_rightCone_blowup hv01 hI_ord ht₁_le ht₁I hI_form hγ_prop hescape
      (hmaxM.symm ▸ hgeM)
  exact ⟨T_min, γ, hT_lt, hγ0, hI_eq ▸ hγ_sol, hI_eq ▸ hγ_prop, hu_top, hw_top, hz_top,
    hw4_top, fun I' δ hI' ht₀ hδ0 hδ ↦ by simpa [hI_eq] using huniq I' δ hI' ht₀ hδ0 hδ⟩

/-- **Sub-quarter separatrix convergence and strict monotonicity**: if `v ∈ (0, 1 / 4)` and a
maximal `LRS1Set5` solution `γ` starting at `t₀` with `-1 ≤ γ t₀ 0 < 1 / (4 v)` never enters
the open `Q₁`-basin `{0 < Σ₊ < 1 / (4 v) ∧ U < (1 / (4 v))² - 1}` nor the right cone
`{1 / (4 v) < Σ₊}` on `I ∩ Iic t₀`, then `I = univ`, `γ t 0` is strictly antitone on `Iic t₀`
and converges to `1 / (4 v)` as `t → -∞`, `γ t 2 → 0`, `γ t 3, γ t 4 → +∞`, and `α(γ) = ∅`. -/
theorem lrs1Set5_backward_subQuarter_separatrix_of_not_mem {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {t₀ : ℝ} {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (ht₀I : t₀ ∈ I)
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (hu₀_ge : -1 ≤ γ t₀ 0) (hu₀_lt : γ t₀ 0 < 1 / (4 * v))
    (hnot_A : ∀ t ∈ I, t ≤ t₀ →
      ¬ (0 < γ t 0 ∧ γ t 0 < 1 / (4 * v) ∧ lrsInvariant (γ t) < (1 / (4 * v)) ^ 2 - 1))
    (hnot_B : ∀ t ∈ I, t ≤ t₀ → ¬ (1 / (4 * v) < γ t 0)) :
    I = univ ∧ StrictAntiOn (fun t ↦ γ t 0) (Iic t₀) ∧
      Tendsto (fun t ↦ γ t 0) atBot (𝓝 (1 / (4 * v))) ∧
      Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ γ t 3) atBot atTop ∧
      Tendsto (fun t ↦ γ t 4) atBot atTop ∧
      ODE.alphaLimitSet γ = ∅ := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let M : ℝ := 1 / (4 * v)
  have h4vM : 4 * v * M = 1 := mul_one_div_cancel (by linarith [hv.1])
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  let Ustar : ℝ := M ^ 2 - 1
  let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
  have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
    ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
  have h0_mem : (0 : ℝ) ∈ I_s := ⟨le_rfl, by simpa using ht₀I⟩
  let u : ℝ → ℝ := fun s ↦ γ (t₀ - s) 0
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let U : ℝ → ℝ := fun s ↦ lrsInvariant (γ (t₀ - s))
  let u' : ℝ → ℝ := fun s ↦ (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * u s - 1) * u s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * u s + 1) * u s * z s
  let U' : ℝ → ℝ := fun s ↦ 2 * u s * (4 * v * u s - 1) * U s
  have hd_s : ∀ s ∈ I_s, HasDerivAt u (u' s) s ∧ HasDerivAt w (w' s) s ∧
      HasDerivAt z (z' s) s ∧ HasDerivAt U (U' s) s := fun s hs ↦ by
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
    exact rev_coords_hasDerivAt hmem hd
  have hu_ge_m1 : ∀ s ∈ I_s, -1 ≤ u s := fun s hs ↦
    barrier_ge_of_hasDerivAt_pos_at_eq h0_mem hI_s_ord (fun τ hτ ↦ (hd_s τ hτ).1)
      (by simpa [u] using hu₀_ge)
      (fun τ hτ _ hseq ↦ by
        have hw_pos := (hγ_prop _ hτ.2).1.2.2.1
        dsimp [u']; rw [hseq]; nlinarith [sq_pos_of_pos hw_pos]) s hs hs.1
  have hu_le_M : ∀ s ∈ I_s, u s ≤ M := fun s hs ↦
    not_lt.mp (hnot_B (t₀ - s) hs.2 (by linarith [hs.1]))
  have hu_lt_M : ∀ s ∈ I_s, u s < M := fun s hs ↦ by
    refine lt_of_le_of_ne (hu_le_M s hs) fun hseq ↦ ?_
    have hhas_gt : ∃ s_right > s, s_right ∈ I_s := by
      rcases hI_form with hU | ⟨T_min, _, hI_eq⟩
      · exact ⟨s + 1, by linarith, by linarith [hs.1], by simp [hU]⟩
      · have hmem_gt : t₀ - s ∈ Ioi T_min := hI_eq ▸ hs.2
        have hs_lt : s < t₀ - T_min := by linarith [mem_Ioi.mp hmem_gt]
        exact ⟨(s + (t₀ - T_min)) / 2, by linarith, by linarith [hs.1],
          by rw [hI_eq, mem_Ioi]; linarith⟩
    obtain ⟨s_right, hs_gt, hs_right_mem⟩ := hhas_gt
    have hw_pos := (hγ_prop _ hs.2).1.2.2.1
    have hu'_pos : 0 < u' s := by
      have : 4 * v * u s - 1 = 0 := by rw [hseq]; exact h4vM.symm ▸ sub_self 1
      dsimp [u']; rw [this, mul_zero, zero_add]; exact mul_pos (by norm_num) (sq_pos_of_pos hw_pos)
    have hslope : Tendsto (slope u s) (𝓝[>] s) (𝓝 (u' s)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hd_s s hs).1).mono_left
        (nhdsWithin_mono s fun _ (hr : s < _) ↦ ne_of_gt hr)
    obtain ⟨τ, hτ_pos, hτ_Ioo⟩ :=
      ((hslope.eventually (Ioi_mem_nhds hu'_pos)).and (Ioo_mem_nhdsGT hs_gt)).exists
    have hτ_mem : τ ∈ I_s := hI_s_ord.out hs hs_right_mem ⟨hτ_Ioo.1.le, hτ_Ioo.2.le⟩
    have huτ_gt : M < u τ := by
      rw [slope_def_field] at hτ_pos
      have := mul_pos hτ_pos (sub_pos.mpr hτ_Ioo.1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hτ_Ioo.1))] at this
      linarith [hu_le_M τ hτ_mem]
    exact absurd huτ_gt (not_lt.mpr (hu_le_M τ hτ_mem))
  have hU_ge_of_pos : ∀ s ∈ I_s, 0 < u s → Ustar ≤ U s := fun s hs hu_pos ↦ by
    by_contra hlt
    push Not at hlt
    exact hnot_A (t₀ - s) hs.2 (by linarith [hs.1]) ⟨hu_pos, hu_lt_M s hs, hlt⟩
  have hu'_pos_all : ∀ s ∈ I_s, 0 < u' s := fun s hs ↦ by
    have hmem := (hγ_prop _ hs.2).1
    have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 hmem
    rcases le_or_gt (u s) 0 with h0 | h0
    · have hid : u' s = 4 * (1 - u s ^ 2) * (1 - v * u s) + 3 * U s := by
        dsimp [u', U]; rw [lrsInvariant_apply]; ring
      have h1u : 0 ≤ 1 - u s ^ 2 := by have := hu_ge_m1 s hs; nlinarith
      have hvu : 0 ≤ 1 - v * u s := by nlinarith [hv.1]
      rw [hid]; nlinarith [mul_nonneg h1u hvu]
    · have hU_ge := hU_ge_of_pos s hs h0
      dsimp [U] at hU_ge; rw [lrsInvariant_apply] at hU_ge
      exact (separatrix_u_deriv_pos hv h0.le (hu_lt_M s hs) hU_ge).2
  have hI_eq_univ : I = univ := by
    by_contra hneU
    rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
    · exact hneU hU
    · let S_max : ℝ := t₀ - T_min
      have hI_s_eq : I_s = Ico 0 S_max := by
        ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      let α : ℝ := 2 + 8 * v
      have hα_pos : 0 < α := by dsimp [α]; linarith [hv.1]
      have hU_bdd : ∀ s ∈ I_s, U s ≤ U 0 * Real.exp (α * S_max) := fun s hs ↦ by
        have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := α) h0_mem hI_s_ord
          (fun τ hτ ↦ (hd_s τ hτ).2.2.2) (fun τ hτ _ ↦ by
            have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ hτ.2).1
            have hrate : 2 * u τ * (4 * v * u τ - 1) ≤ α := by
              rcases le_or_gt (u τ) 0 with h0 | h0
              · have hu1 := hu_ge_m1 τ hτ
                have hsq : u τ ^ 2 ≤ 1 := by nlinarith
                have hvu2 : 8 * v * u τ ^ 2 ≤ 8 * v := by nlinarith [hv.1]
                dsimp [α]; nlinarith
              · have h4vu_le : 4 * v * u τ ≤ 4 * v * M :=
                  mul_le_mul_of_nonneg_left (hu_lt_M τ hτ).le (by linarith [hv.1])
                have h4vu : 4 * v * u τ - 1 ≤ 0 := by linarith
                have hneg : 2 * u τ * (4 * v * u τ - 1) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by linarith) h4vu
                linarith [hα_pos]
            exact (mul_le_mul_of_nonneg_right hrate hU_pos.le).trans_eq (by ring)) s hs hs.1
        have hS : s - 0 ≤ S_max := by linarith [(hI_s_eq ▸ hs).2]
        have hexp : Real.exp (α * (s - 0)) ≤ Real.exp (α * S_max) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hα_pos.le)
        exact hle.trans (mul_le_mul_of_nonneg_left hexp
          (lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ h0_mem.2).1).le)
      let cz : ℝ := 3 * M
      have hcz_nn : 0 ≤ cz := by dsimp [cz]; linarith
      have hz_bdd : ∀ s ∈ I_s, z s ≤ z 0 * Real.exp (cz * S_max) := fun s hs ↦ by
        have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cz) h0_mem hI_s_ord
          (fun τ hτ ↦ (hd_s τ hτ).2.2.1) (fun τ hτ _ ↦ by
            have hz_pos := (hγ_prop _ hτ.2).1.2.2.2.2
            have hrate : 2 * (2 * v * u τ + 1) * u τ ≤ cz := by
              rcases le_or_gt (u τ) 0 with h0 | h0
              · have hu1 := hu_ge_m1 τ hτ
                have h2v : 0 ≤ 2 * v * u τ + 1 := by nlinarith [hv.1, hv.2]
                have hneg : 2 * (2 * v * u τ + 1) * u τ ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
                linarith
              · have h2vu_le : 2 * v * u τ ≤ 2 * v * M :=
                  mul_le_mul_of_nonneg_left (hu_lt_M τ hτ).le (by linarith [hv.1])
                have h2v : 2 * v * u τ + 1 ≤ 3 / 2 := by linarith
                dsimp [cz]; nlinarith
            exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)) s hs hs.1
        have hS : s - 0 ≤ S_max := by linarith [(hI_s_eq ▸ hs).2]
        have hexp : Real.exp (cz * (s - 0)) ≤ Real.exp (cz * S_max) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hcz_nn)
        exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ h0_mem.2).1.2.2.2.2.le)
      let M₂ : ℝ := Real.sqrt (1 + U 0 * Real.exp (α * S_max))
      refine false_of_bdd_coords_on_finite_backward (M₀ := M) (M₂ := M₂) (M₃ := z 0 *
        Real.exp (cz * S_max)) (hI_s_eq ▸ h0_mem) (hescape hneU T_min hT_lt hI_eq)
        (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
        fun s hs ↦ ?_
      have hs' : s ∈ I_s := hI_s_eq ▸ hs
      have hw_pos := (hγ_prop _ hs'.2).1.2.2.1
      have hz_pos := (hγ_prop _ hs'.2).1.2.2.2.2
      have hw_le : w s ≤ M₂ := by
        have hU_eq : U s = u s ^ 2 + w s ^ 2 - 1 := lrsInvariant_apply _
        have hw_sq : w s ^ 2 ≤ 1 + U 0 * Real.exp (α * S_max) := by
          nlinarith [hU_bdd s hs', sq_nonneg (u s)]
        dsimp [w]; rw [← Real.sqrt_sq hw_pos.le]
        exact Real.sqrt_le_sqrt hw_sq
      exact ⟨abs_le.mpr ⟨by linarith [hu_ge_m1 s hs'], (hu_lt_M s hs').le⟩,
        (abs_of_pos hw_pos).trans_le hw_le,
        (abs_of_pos hz_pos).trans_le (hz_bdd s hs')⟩
  have hI_s_eq : I_s = Ici 0 := by ext s; simp [I_s, hI_eq_univ]
  have hs_mem : ∀ s ≥ 0, s ∈ I_s := fun s hs ↦ hI_s_eq ▸ hs
  have hu_strict : StrictMonoOn u (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s hs ↦ (hd_s s (hs_mem s hs)).1.continuousAt.continuousWithinAt) fun s hs ↦ ?_
    have hsg : 0 ≤ s := interior_subset hs
    rw [(hd_s s (hs_mem s hsg)).1.deriv]
    exact hu'_pos_all s (hs_mem s hsg)
  have hu_anti_t : StrictAntiOn (fun t ↦ γ t 0) (Iic t₀) := fun a ha b hb hab ↦ by
    have hle : t₀ - b < t₀ - a := by linarith
    have hlt := hu_strict (mem_Ici.mpr (sub_nonneg.mpr hb)) (mem_Ici.mpr (sub_nonneg.mpr ha)) hle
    dsimp [u] at hlt
    rwa [sub_sub_cancel, sub_sub_cancel] at hlt
  let f_ext : ℝ → ℝ := fun s ↦ u (max 0 s)
  have hf_mono : Monotone f_ext := fun a b hab ↦
    hu_strict.monotoneOn (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)
  have hf_bdd : BddAbove (range f_ext) := ⟨M, by
    rintro _ ⟨s, rfl⟩; exact (hu_lt_M _ (hs_mem _ (le_max_left 0 s))).le⟩
  let L : ℝ := ⨆ s : ℝ, f_ext s
  have hL_leM : L ≤ M := ciSup_le fun s ↦ (hu_lt_M _ (hs_mem _ (le_max_left 0 s))).le
  have hu_lim_s : Tendsto u atTop (𝓝 L) :=
    (tendsto_atTop_ciSup hf_mono hf_bdd).congr'
      (eventually_atTop.mpr ⟨0, fun s hs ↦ by simp [f_ext, max_eq_right hs]⟩)
  have hL_pos : 0 < L := by
    by_contra hL_le0
    push Not at hL_le0
    have hu_le0 : ∀ s ≥ 0, u s ≤ 0 := fun s hs ↦ by
      have hle : u s ≤ L := by
        simpa [f_ext, max_eq_right hs] using le_ciSup hf_bdd s
      linarith
    have hU_mono : MonotoneOn U (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s hs ↦ (hd_s s (hs_mem s hs)).2.2.2.continuousAt.continuousWithinAt)
        (f' := U') (fun s hs ↦ (hd_s s (hs_mem s (interior_subset hs))).2.2.2.hasDerivWithinAt)
        fun s hs ↦ ?_
      have hsg : 0 ≤ s := interior_subset hs
      have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ (hs_mem s hsg).2).1
      have h4vu : 4 * v * u s - 1 ≤ 0 := by nlinarith [hv.1, hu_le0 s hsg]
      dsimp [U']
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hu_le0 s hsg]) h4vu)
        hU_pos.le
    let c₀ : ℝ := 3 * U 0
    have hc₀_pos : 0 < c₀ :=
      mul_pos (by norm_num) (lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ h0_mem.2).1)
    have hlin : MonotoneOn (fun s ↦ u s - c₀ * s) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s hs ↦ ((hd_s s (hs_mem s hs)).1.sub
          ((hasDerivAt_id' s).const_mul c₀)).continuousAt.continuousWithinAt)
        (f' := fun s ↦ u' s - c₀)
        (fun s hs ↦ ((hd_s s (hs_mem s (interior_subset hs))).1.sub
          ((hasDerivAt_id' s).const_mul c₀)).hasDerivWithinAt.congr_deriv (by ring))
        fun s hs ↦ ?_
      have hsg : 0 ≤ s := interior_subset hs
      have hsI := hs_mem s hsg
      have hid : u' s = 4 * (1 - u s ^ 2) * (1 - v * u s) + 3 * U s := by
        dsimp [u', U]; rw [lrsInvariant_apply]; ring
      have h1u : 0 ≤ 1 - u s ^ 2 := by have := hu_ge_m1 s hsI; have := hu_le0 s hsg; nlinarith
      have hvu : 0 ≤ 1 - v * u s := by nlinarith [hv.1, hu_le0 s hsg]
      have hU_ge := hU_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hsg hsg
      rw [hid]; dsimp [c₀]; linarith [mul_nonneg h1u hvu]
    let s_bad : ℝ := max 0 ((-u 0 + 1) / c₀)
    have hsb_nn : 0 ≤ s_bad := le_max_left _ _
    have hle := hlin (b := s_bad) (le_rfl : (0 : ℝ) ∈ Ici 0) hsb_nn hsb_nn
    have hge : -u 0 + 1 ≤ c₀ * s_bad := by
      rw [mul_comm c₀, ← div_le_iff₀ hc₀_pos]; exact le_max_right _ _
    have h0 := hu_le0 s_bad hsb_nn
    linarith
  have hL_eq : L = M := by
    refine le_antisymm hL_leM (not_lt.mp fun hL_lt ↦ ?_)
    obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp
      (hu_lim_s.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    let s₁ : ℝ := max 0 S₁
    let κ : ℝ := 3 * M * (M - L)
    have hκ_pos : 0 < κ := mul_pos (by linarith) (by linarith)
    have hlin : MonotoneOn (fun s ↦ u s - κ * s) (Ici s₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s₁)
        (fun s hs ↦ ((hd_s s (hs_mem s ((le_max_left 0 S₁).trans hs))).1.sub
          ((hasDerivAt_id' s).const_mul κ)).continuousAt.continuousWithinAt)
        (f' := fun s ↦ u' s - κ)
        (fun s hs ↦ ((hd_s s (hs_mem s ((le_max_left 0 S₁).trans
          (interior_subset hs)))).1.sub
          ((hasDerivAt_id' s).const_mul κ)).hasDerivWithinAt.congr_deriv (by ring))
        fun s hs ↦ ?_
      have hsg : s₁ ≤ s := interior_subset hs
      have hsI := hs_mem s ((le_max_left 0 S₁).trans hsg)
      have hu_pos : 0 < u s := lt_trans (half_pos hL_pos)
        (mem_Ioi.mp (hS₁ s ((le_max_right 0 S₁).trans hsg)))
      have hu_leL : u s ≤ L := by
        simpa [f_ext, max_eq_right ((le_max_left 0 S₁).trans hsg)] using le_ciSup hf_bdd s
      have hU_ge := hU_ge_of_pos s hsI hu_pos
      dsimp [U] at hU_ge; rw [lrsInvariant_apply] at hU_ge
      have hderiv_lb := (separatrix_u_deriv_pos hv hu_pos.le (hu_lt_M s hsI) hU_ge).1
      have hκ_le : κ ≤ 3 * M * (M - u s) := by dsimp [κ]; nlinarith
      dsimp [u']; linarith
    let s_bad : ℝ := s₁ + max 0 ((M - u s₁ + 1) / κ)
    have hmax0 : 0 ≤ max 0 ((M - u s₁ + 1) / κ) := le_max_left _ _
    have hle := hlin (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_add_of_nonneg_right hmax0))
      (le_add_of_nonneg_right hmax0)
    have hκ_ge : M - u s₁ + 1 ≤ κ * (s_bad - s₁) := by
      rw [mul_comm κ, ← div_le_iff₀ hκ_pos]; simp only [s_bad, add_sub_cancel_left, le_max_right]
    have hu_bad := hu_lt_M s_bad (hs_mem s_bad (by linarith [le_max_left (0 : ℝ) S₁, hmax0]))
    linarith
  have hu_bot : Tendsto (fun t ↦ γ t 0) atBot (𝓝 M) := by
    have hshift : Tendsto (fun t : ℝ ↦ t₀ - t) atBot atTop :=
      (tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds).congr fun t ↦ by ring
    exact ((hL_eq ▸ hu_lim_s).comp hshift).congr fun t ↦ by simp [u]
  have hM_lt : M < 1 / v := by
    dsimp [M]; rw [div_lt_div_iff₀ (by linarith [hv.1]) hv.1]; linarith [hv.1]
  have hM_mem : M ∈ Ico 1 (1 / v) := ⟨h1_lt_M.le, hM_lt⟩
  obtain ⟨hw_bot, hz_bot, hw4_bot, hα_empty⟩ :=
    lrs1Set5_backward_w_z_of_tendsto (t₀ := t₀) hv01 hM_mem
      (fun t _ ↦ hγ_prop t (by simp [hI_eq_univ])) hu_bot
  exact ⟨hI_eq_univ, hu_anti_t, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩

private lemma sep_tail_monotone_coords {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ_prop : ∀ t : ℝ, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hlim : Tendsto (fun t ↦ γ t 0) atBot (𝓝 (1 / (4 * v)))) :
    ∃ S₀ ≥ (0 : ℝ), ∀ s ≥ S₀,
      1 < γ (-s) 0 ∧ γ (-s) 0 < 1 / (4 * v) ∧
      (1 / (4 * v)) ^ 2 - 1 ≤ lrsInvariant (γ (-s)) ∧
      0 < (γ (-s) 0 ^ 2 - 1) * (4 * v * γ (-s) 0 - 1) + 3 * γ (-s) 2 ^ 2 := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let M : ℝ := 1 / (4 * v)
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  have hM_lt : M < 1 / v := by
    dsimp [M]; rw [div_lt_div_iff₀ (by linarith [hv.1]) hv.1]; linarith [hv.1]
  have hM_mem : M ∈ Ico 1 (1 / v) := ⟨h1_lt_M.le, hM_lt⟩
  obtain ⟨hw_bot, -, -, -⟩ :=
    lrs1Set5_backward_w_z_of_tendsto (t₀ := 0) hv01 hM_mem (fun t _ ↦ hγ_prop t) hlim
  let u : ℝ → ℝ := fun s ↦ γ (-s) 0
  let w : ℝ → ℝ := fun s ↦ γ (-s) 2
  let U : ℝ → ℝ := fun s ↦ lrsInvariant (γ (-s))
  have hd_s : ∀ s : ℝ, HasDerivAt u ((u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2) s ∧
      HasDerivAt w (4 * (v * u s - 1) * u s * w s) s ∧
      HasDerivAt U (2 * u s * (4 * v * u s - 1) * U s) s := fun s ↦ by
    obtain ⟨hmem, hd⟩ := hγ_prop (-s)
    obtain ⟨hd0, hd2, -, hdU⟩ := rev_coords_hasDerivAt (t₀ := 0) (s := s)
      (by simpa using hmem) (by simpa using hd)
    exact ⟨by simpa [u, w] using hd0, by simpa [u, w] using hd2, by simpa [u, U] using hdU⟩
  have hu_top : Tendsto u atTop (𝓝 M) := (hlim.comp tendsto_neg_atTop_atBot).congr fun _ ↦ rfl
  have hw_top : Tendsto w atTop (𝓝 0) := (hw_bot.comp tendsto_neg_atTop_atBot).congr fun _ ↦ rfl
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hu_top.eventually (Ioi_mem_nhds h1_lt_M))
  let S₁ : ℝ := max 0 S₀
  have hu_ltM : ∀ s ≥ S₁, u s < M := fun s hs ↦ by
    by_contra hge
    push Not at hge
    have hmaxM : max 1 M = M := max_eq_right h1_lt_M.le
    obtain ⟨T_min, -, hI_eq, -⟩ := lrs1Set5_backward_rightCone_blowup (t₀ := 0) (t₁ := -s) hv01
      ordConnected_univ (by linarith [le_max_left (0 : ℝ) S₀]) (mem_univ _) (Or.inl rfl)
      (fun t _ ↦ hγ_prop t) (fun hU ↦ absurd rfl hU) (hmaxM.symm ▸ hge)
    exact absurd (hI_eq ▸ mem_univ T_min) (by simp)
  have hU_anti : AntitoneOn U (Ici S₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici S₁)
      (fun s _ ↦ (hd_s s).2.2.continuousAt.continuousWithinAt)
      (f' := fun s ↦ 2 * u s * (4 * v * u s - 1) * U s)
      (fun s _ ↦ (hd_s s).2.2.hasDerivWithinAt) fun s hs ↦ ?_
    have hsg : S₁ ≤ s := interior_subset hs
    have hu1 : 1 < u s := hS₀ s ((le_max_right 0 S₀).trans hsg)
    have huM : u s < M := hu_ltM s hsg
    have h4vu_le : 4 * v * u s ≤ 4 * v * M :=
      mul_le_mul_of_nonneg_left huM.le (by linarith [hv.1])
    have h4vM : 4 * v * M = 1 := mul_one_div_cancel (by linarith [hv.1])
    have h4vu : 4 * v * u s - 1 ≤ 0 := by linarith
    have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop (-s)).1
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) h4vu)
      hU_pos.le
  have hU_lim : Tendsto U atTop (𝓝 (M ^ 2 - 1)) := by
    have h1 := ((hu_top.pow 2).add (hw_top.pow 2)).sub_const 1
    rw [show M ^ 2 + 0 ^ 2 - 1 = M ^ 2 - 1 by ring] at h1
    exact h1.congr' (Eventually.of_forall fun s ↦ by dsimp [U, u, w]; rw [lrsInvariant_apply])
  have hU_ge : ∀ s ≥ S₁, M ^ 2 - 1 ≤ U s := fun s hs ↦
    le_of_tendsto hU_lim (eventually_atTop.mpr ⟨s, fun τ hτ ↦ hU_anti hs (hs.trans hτ) hτ⟩)
  refine ⟨S₁, le_max_left 0 S₀, fun s hs ↦ ?_⟩
  have hu1 : 1 < u s := hS₀ s ((le_max_right 0 S₀).trans hs)
  have huM : u s < M := hu_ltM s hs
  have hU_s := hU_ge s hs
  have hU_s' := hU_s
  dsimp [U] at hU_s'; rw [lrsInvariant_apply] at hU_s'
  have hupos := (separatrix_u_deriv_pos hv (by linarith) huM hU_s').2
  exact ⟨hu1, huM, hU_s, hupos⟩

private lemma sep_inv_continuous_hasDerivAt {u u' : ℝ → ℝ} {S₀ M : ℝ}
    (hu_cont : Continuous u) (hu_der : ∀ s ≥ S₀, HasDerivAt u (u' s) s)
    (hu_pos : ∀ s ≥ S₀, 0 < u' s) (hu_lt : ∀ s ≥ S₀, u s < M)
    (hu_lim : Tendsto u atTop (𝓝 M)) :
    ∃ s_inv : ℝ → ℝ,
      (∀ x ∈ Ico (u S₀) M, S₀ ≤ s_inv x ∧ u (s_inv x) = x) ∧
      (∀ s ≥ S₀, s_inv (u s) = s) ∧
      (∀ x ∈ Ioo (u S₀) M, S₀ < s_inv x ∧ ContinuousAt s_inv x ∧
        HasDerivAt s_inv (u' (s_inv x))⁻¹ x) := by
  have hu_strict : StrictMonoOn u (Ici S₀) :=
    strictMonoOn_of_deriv_pos (convex_Ici S₀) (fun s _ ↦ hu_cont.continuousWithinAt)
      fun s hs ↦ by rw [(hu_der s (interior_subset hs)).deriv]; exact hu_pos s (interior_subset hs)
  have himg : ∀ x ∈ Ico (u S₀) M, ∃ s ≥ S₀, u s = x := fun x hx ↦ by
    obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (hu_lim.eventually (Ioi_mem_nhds hx.2))
    let S₂ : ℝ := max S₀ S₁
    have hlt := mem_Ioi.mp (hS₁ S₂ (le_max_right _ _))
    obtain ⟨s, hs_Icc, hux⟩ := intermediate_value_Icc (le_max_left S₀ S₁) hu_cont.continuousOn
      ⟨hx.1, hlt.le⟩
    exact ⟨s, hs_Icc.1, hux⟩
  classical
  let s_inv : ℝ → ℝ := fun x ↦
    if hx : x ∈ Ico (u S₀) M then Classical.choose (himg x hx) else S₀
  have hs_spec : ∀ x ∈ Ico (u S₀) M, S₀ ≤ s_inv x ∧ u (s_inv x) = x := fun x hx ↦ by
    dsimp [s_inv]; split_ifs; exact Classical.choose_spec (himg x hx)
  have hs_left : ∀ s ≥ S₀, s_inv (u s) = s := fun s hs ↦ by
    have hmem : u s ∈ Ico (u S₀) M := ⟨hu_strict.monotoneOn le_rfl hs hs, hu_lt s hs⟩
    have hspec := hs_spec (u s) hmem
    exact hu_strict.injOn hspec.1 hs hspec.2
  have hs_cont_der : ∀ x ∈ Ioo (u S₀) M, S₀ < s_inv x ∧ ContinuousAt s_inv x ∧
      HasDerivAt s_inv (u' (s_inv x))⁻¹ x := by
    intro x hx
    have hspec := hs_spec x ⟨hx.1.le, hx.2⟩
    have hs_gt : S₀ < s_inv x := lt_of_le_of_ne hspec.1 fun h ↦ by
      have : u (s_inv x) = u S₀ := by rw [← h]
      linarith [hspec.2, hx.1]
    have hcont : ContinuousAt s_inv x := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let δs : ℝ := min (ε / 2) ((s_inv x - S₀) / 2)
      have hδs_pos : 0 < δs := lt_min (half_pos hε) (half_pos (sub_pos.mpr hs_gt))
      have ha_mem : s_inv x - δs ∈ Ici S₀ := by
        change S₀ ≤ s_inv x - δs; linarith [min_le_right (ε / 2) ((s_inv x - S₀) / 2)]
      have hb_mem : s_inv x + δs ∈ Ici S₀ := by change S₀ ≤ s_inv x + δs; linarith [hspec.1]
      have hx₁ : u (s_inv x - δs) < x := by
        simpa [hspec.2] using hu_strict ha_mem hspec.1 (by linarith)
      have hx₂ : x < u (s_inv x + δs) := by
        simpa [hspec.2] using hu_strict hspec.1 hb_mem (by linarith)
      have hsub_nhds : Ioo (max (u S₀) (u (s_inv x - δs))) (min M (u (s_inv x + δs))) ∈ 𝓝 x :=
        IsOpen.mem_nhds isOpen_Ioo ⟨max_lt hx.1 hx₁, lt_min hx.2 hx₂⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hsub_nhds
      refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
      have hy_Ioo := hδ_sub hy
      have hy_Ico : y ∈ Ico (u S₀) M :=
        ⟨(le_max_left _ _).trans hy_Ioo.1.le, hy_Ioo.2.trans_le (min_le_left _ _)⟩
      have hsy := hs_spec y hy_Ico
      have h_low : s_inv x - δs < s_inv y := by
        by_contra hle; push Not at hle
        have := hu_strict.monotoneOn hsy.1 ha_mem hle
        linarith [hsy.2, lt_of_le_of_lt (le_max_right _ _) hy_Ioo.1]
      have h_hi : s_inv y < s_inv x + δs := by
        by_contra hle; push Not at hle
        have := hu_strict.monotoneOn hb_mem hsy.1 hle
        linarith [hsy.2, lt_of_lt_of_le hy_Ioo.2 (min_le_right _ _)]
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left (ε / 2) ((s_inv x - S₀) / 2)],
        by linarith [min_le_left (ε / 2) ((s_inv x - S₀) / 2)]⟩
    have hfg : ∀ᶠ y in 𝓝 x, u (s_inv y) = y := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
      exact (hs_spec y ⟨hy.1.le, hy.2⟩).2
    have hder := (hu_der (s_inv x) hspec.1).of_local_left_inverse hcont
      (hu_pos (s_inv x) hspec.1).ne' hfg
    exact ⟨hs_gt, hcont, hder⟩
  exact ⟨s_inv, hs_spec, hs_left, hs_cont_der⟩

private lemma sep_phase_Y_hasDerivAt {v S₀ a : ℝ} {u w s_inv : ℝ → ℝ}
    (hu_lt_a : u S₀ < a)
    (hs_spec : ∀ x ∈ Ico (u S₀) (1 / (4 * v)), S₀ ≤ s_inv x ∧ u (s_inv x) = x)
    (hs_cd : ∀ x ∈ Ioo (u S₀) (1 / (4 * v)),
      S₀ < s_inv x ∧ ContinuousAt s_inv x ∧
        HasDerivAt s_inv (((u (s_inv x) ^ 2 - 1) * (4 * v * u (s_inv x) - 1) +
          3 * w (s_inv x) ^ 2))⁻¹ x)
    (hw_der : ∀ s : ℝ, HasDerivAt w (4 * (v * u s - 1) * u s * w s) s)
    (hu'_pos : ∀ s ≥ S₀, 0 < (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2) :
    ∀ x ∈ Ico a (1 / (4 * v)),
      HasDerivAt (fun y ↦ w (s_inv y) ^ 2)
        (8 * (v * x - 1) * x * (w (s_inv x) ^ 2) /
          ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * (w (s_inv x) ^ 2))) x := by
  intro x hx
  have hx_Ioo : x ∈ Ioo (u S₀) (1 / (4 * v)) := ⟨hu_lt_a.trans_le hx.1, hx.2⟩
  have hspec := hs_spec x ⟨hx_Ioo.1.le, hx_Ioo.2⟩
  obtain ⟨-, -, hs_d⟩ := hs_cd x hx_Ioo
  have hcomp := ((hw_der (s_inv x)).scomp x hs_d).pow 2
  refine hcomp.congr_deriv ?_
  have hp := hu'_pos (s_inv x) hspec.1
  dsimp only [Function.comp_def]
  rw [hspec.2] at hp ⊢
  field_simp [hp.ne']; ring

/-- **Uniqueness of the sub-quarter separatrix orbit**: for `v ∈ (0, 1 / 4)`, any two global
`LRS1Set5` solutions `γ₁, γ₂` with `γᵢ t 0 → 1 / (4 v)` as `t → -∞` are time-translates of the
same orbit (`∃ c : ℝ, ∀ t : ℝ, γ₂ t = γ₁ (t + c)`). -/
theorem separatrix_orbit_unique_of_tendsto {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ₁_prop : ∀ t : ℝ, γ₁ t ∈ LRS1Set5 ∧ HasDerivAt γ₁ (bianchi5VF v (γ₁ t)) t)
    (hγ₂_prop : ∀ t : ℝ, γ₂ t ∈ LRS1Set5 ∧ HasDerivAt γ₂ (bianchi5VF v (γ₂ t)) t)
    (hlim₁ : Tendsto (fun t ↦ γ₁ t 0) atBot (𝓝 (1 / (4 * v))))
    (hlim₂ : Tendsto (fun t ↦ γ₂ t 0) atBot (𝓝 (1 / (4 * v)))) :
    ∃ c : ℝ, ∀ t : ℝ, γ₂ t = γ₁ (t + c) := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let M : ℝ := 1 / (4 * v)
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  obtain ⟨S₁, _, htail₁⟩ := sep_tail_monotone_coords hv hγ₁_prop hlim₁
  obtain ⟨S₂, _, htail₂⟩ := sep_tail_monotone_coords hv hγ₂_prop hlim₂
  let S₀ : ℝ := max S₁ S₂
  let u₁ : ℝ → ℝ := fun s ↦ γ₁ (-s) 0
  let w₁ : ℝ → ℝ := fun s ↦ γ₁ (-s) 2
  let u₂ : ℝ → ℝ := fun s ↦ γ₂ (-s) 0
  let w₂ : ℝ → ℝ := fun s ↦ γ₂ (-s) 2
  let u'₁ : ℝ → ℝ := fun s ↦ (u₁ s ^ 2 - 1) * (4 * v * u₁ s - 1) + 3 * w₁ s ^ 2
  let w'₁ : ℝ → ℝ := fun s ↦ 4 * (v * u₁ s - 1) * u₁ s * w₁ s
  let u'₂ : ℝ → ℝ := fun s ↦ (u₂ s ^ 2 - 1) * (4 * v * u₂ s - 1) + 3 * w₂ s ^ 2
  let w'₂ : ℝ → ℝ := fun s ↦ 4 * (v * u₂ s - 1) * u₂ s * w₂ s
  have hd₁ : ∀ s : ℝ, HasDerivAt u₁ (u'₁ s) s ∧ HasDerivAt w₁ (w'₁ s) s := fun s ↦ by
    obtain ⟨hmem, hd⟩ := hγ₁_prop (-s)
    obtain ⟨hd0, hd2, -⟩ := rev_coords_hasDerivAt (t₀ := 0) (s := s)
      (by simpa using hmem) (by simpa using hd)
    exact ⟨by simpa [u₁, u'₁, w₁] using hd0, by simpa [u₁, w₁, w'₁] using hd2⟩
  have hd₂ : ∀ s : ℝ, HasDerivAt u₂ (u'₂ s) s ∧ HasDerivAt w₂ (w'₂ s) s := fun s ↦ by
    obtain ⟨hmem, hd⟩ := hγ₂_prop (-s)
    obtain ⟨hd0, hd2, -⟩ := rev_coords_hasDerivAt (t₀ := 0) (s := s)
      (by simpa using hmem) (by simpa using hd)
    exact ⟨by simpa [u₂, u'₂, w₂] using hd0, by simpa [u₂, w₂, w'₂] using hd2⟩
  have hu₁_cont : Continuous u₁ := continuous_iff_continuousAt.mpr fun s ↦ (hd₁ s).1.continuousAt
  have hu₂_cont : Continuous u₂ := continuous_iff_continuousAt.mpr fun s ↦ (hd₂ s).1.continuousAt
  have hu₁_lim : Tendsto u₁ atTop (𝓝 M) := (hlim₁.comp tendsto_neg_atTop_atBot).congr fun _ ↦ rfl
  have hu₂_lim : Tendsto u₂ atTop (𝓝 M) := (hlim₂.comp tendsto_neg_atTop_atBot).congr fun _ ↦ rfl
  obtain ⟨s₁, hs₁_spec, hs₁_left, hs₁_cd⟩ := sep_inv_continuous_hasDerivAt hu₁_cont
    (fun s _ ↦ (hd₁ s).1) (fun s hs ↦ (htail₁ s ((le_max_left S₁ S₂).trans hs)).2.2.2)
    (fun s hs ↦ (htail₁ s ((le_max_left S₁ S₂).trans hs)).2.1) hu₁_lim
  obtain ⟨s₂, hs₂_spec, hs₂_left, hs₂_cd⟩ := sep_inv_continuous_hasDerivAt hu₂_cont
    (fun s _ ↦ (hd₂ s).1) (fun s hs ↦ (htail₂ s ((le_max_right S₁ S₂).trans hs)).2.2.2)
    (fun s hs ↦ (htail₂ s ((le_max_right S₁ S₂).trans hs)).2.1) hu₂_lim
  let a : ℝ := (max (u₁ S₀) (u₂ S₀) + M) / 2
  have hu₁_lt_a : u₁ S₀ < a := by
    have h1 := (htail₁ S₀ (le_max_left S₁ S₂)).2.1
    have h2 := (htail₂ S₀ (le_max_right S₁ S₂)).2.1
    dsimp [a]; linarith [le_max_left (u₁ S₀) (u₂ S₀), max_lt h1 h2]
  have hu₂_lt_a : u₂ S₀ < a := by
    have h1 := (htail₁ S₀ (le_max_left S₁ S₂)).2.1
    have h2 := (htail₂ S₀ (le_max_right S₁ S₂)).2.1
    dsimp [a]; linarith [le_max_right (u₁ S₀) (u₂ S₀), max_lt h1 h2]
  have ha_lt_M : a < M := by
    have h1 := (htail₁ S₀ (le_max_left S₁ S₂)).2.1
    have h2 := (htail₂ S₀ (le_max_right S₁ S₂)).2.1
    dsimp [a]; linarith [max_lt h1 h2]
  have h1_lt_a : 1 < a := lt_trans (htail₁ S₀ (le_max_left S₁ S₂)).1 hu₁_lt_a
  let Y₁ : ℝ → ℝ := fun x ↦ w₁ (s₁ x) ^ 2
  let Y₂ : ℝ → ℝ := fun x ↦ w₂ (s₂ x) ^ 2
  have hY₁_der : ∀ x ∈ Ico a M, HasDerivAt Y₁
      (8 * (v * x - 1) * x * Y₁ x / ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Y₁ x)) x :=
    sep_phase_Y_hasDerivAt hu₁_lt_a hs₁_spec hs₁_cd (fun s ↦ (hd₁ s).2)
      (fun s hs ↦ (htail₁ s ((le_max_left S₁ S₂).trans hs)).2.2.2)
  have hY₂_der : ∀ x ∈ Ico a M, HasDerivAt Y₂
      (8 * (v * x - 1) * x * Y₂ x / ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Y₂ x)) x :=
    sep_phase_Y_hasDerivAt hu₂_lt_a hs₂_spec hs₂_cd (fun s ↦ (hd₂ s).2)
      (fun s hs ↦ (htail₂ s ((le_max_right S₁ S₂).trans hs)).2.2.2)
  have hY_eq_a : Y₁ a = Y₂ a := by
    by_contra hne
    suffices hbad : ∀ (g₂ : ℝ → EuclideanSpace ℝ (Fin 5)),
        (∀ t : ℝ, g₂ t ∈ LRS1Set5 ∧ HasDerivAt g₂ (bianchi5VF v (g₂ t)) t) →
        Tendsto (fun t ↦ g₂ t 0) atBot (𝓝 M) →
        ∀ (Z₁ Z₂ : ℝ → ℝ),
          (∀ x ∈ Ico a M, HasDerivAt Z₁
            (8 * (v * x - 1) * x * Z₁ x / ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₁ x)) x) →
          (∀ x ∈ Ico a M, HasDerivAt Z₂
            (8 * (v * x - 1) * x * Z₂ x / ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₂ x)) x) →
          (∀ x ∈ Ico a M, 0 ≤ Z₁ x ∧ 0 < (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₁ x) →
          (∀ x ∈ Ico a M, 0 ≤ Z₂ x ∧ 0 < (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₂ x) →
          (∀ s ≥ S₀, g₂ (-s) 0 ∈ Ico a M → Z₂ (g₂ (-s) 0) = g₂ (-s) 2 ^ 2) →
          Z₁ a < Z₂ a → False by
      have hZ1_prop : ∀ x ∈ Ico a M, 0 ≤ Y₁ x ∧ 0 < (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Y₁ x :=
        fun x hx ↦ by
          have hx_Ioo : x ∈ Ioo (u₁ S₀) M := ⟨hu₁_lt_a.trans_le hx.1, hx.2⟩
          have hspec := hs₁_spec x ⟨hx_Ioo.1.le, hx_Ioo.2⟩
          have hp := (htail₁ (s₁ x) ((le_max_left S₁ S₂).trans hspec.1)).2.2.2
          change 0 < (u₁ (s₁ x) ^ 2 - 1) * (4 * v * u₁ (s₁ x) - 1) + 3 * Y₁ x at hp
          rw [hspec.2] at hp
          exact ⟨sq_nonneg _, hp⟩
      have hZ2_prop : ∀ x ∈ Ico a M, 0 ≤ Y₂ x ∧ 0 < (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Y₂ x :=
        fun x hx ↦ by
          have hx_Ioo : x ∈ Ioo (u₂ S₀) M := ⟨hu₂_lt_a.trans_le hx.1, hx.2⟩
          have hspec := hs₂_spec x ⟨hx_Ioo.1.le, hx_Ioo.2⟩
          have hp := (htail₂ (s₂ x) ((le_max_right S₁ S₂).trans hspec.1)).2.2.2
          change 0 < (u₂ (s₂ x) ^ 2 - 1) * (4 * v * u₂ (s₂ x) - 1) + 3 * Y₂ x at hp
          rw [hspec.2] at hp
          exact ⟨sq_nonneg _, hp⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hbad γ₂ hγ₂_prop hlim₂ Y₁ Y₂ hY₁_der hY₂_der hZ1_prop hZ2_prop
          (fun s hs _ ↦ by dsimp [Y₂]; rw [hs₂_left s hs]) hlt
      · exact hbad γ₁ hγ₁_prop hlim₁ Y₂ Y₁ hY₂_der hY₁_der hZ2_prop hZ1_prop
          (fun s hs _ ↦ by dsimp [Y₁]; rw [hs₁_left s hs]) hgt
    intro g₂ hg₂_prop hg₂_lim Z₁ Z₂ hZ₁ hZ₂ hZ1p hZ2p hZ2_eq hlt
    let k : ℝ → ℝ := fun x ↦ 8 * (v * x - 1) * x * ((x ^ 2 - 1) * (4 * v * x - 1)) /
      (((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₂ x) *
        ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₁ x))
    have hk_cont : ContinuousOn k (Ico a M) := by
      have hZ1_c : ContinuousOn Z₁ (Ico a M) := fun x hx ↦
        (hZ₁ x hx).continuousAt.continuousWithinAt
      have hZ2_c : ContinuousOn Z₂ (Ico a M) := fun x hx ↦
        (hZ₂ x hx).continuousAt.continuousWithinAt
      have hnum : ContinuousOn (fun x : ℝ ↦
          8 * (v * x - 1) * x * ((x ^ 2 - 1) * (4 * v * x - 1))) (Ico a M) :=
        (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).const_mul 8 |>.mul
          continuousOn_id).mul
            (((continuousOn_id.pow 2).sub continuousOn_const).mul
              ((continuousOn_const.mul continuousOn_id).sub continuousOn_const))
      have hden1 : ContinuousOn (fun x : ℝ ↦
          (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₂ x) (Ico a M) :=
        (((continuousOn_id.pow 2).sub continuousOn_const).mul
          ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)).add
            (hZ2_c.const_mul 3)
      have hden2 : ContinuousOn (fun x : ℝ ↦
          (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₁ x) (Ico a M) :=
        (((continuousOn_id.pow 2).sub continuousOn_const).mul
          ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)).add
            (hZ1_c.const_mul 3)
      exact hnum.div (hden1.mul hden2) fun x hx ↦ mul_ne_zero (hZ2p x hx).2.ne' (hZ1p x hx).2.ne'
    have hdiff_der : ∀ x ∈ Ico a M,
        HasDerivWithinAt (fun y ↦ Z₂ y - Z₁ y) (k x * (Z₂ x - Z₁ x)) (Ico a M) x := by
      intro x hx
      refine ((hZ₂ x hx).sub (hZ₁ x hx)).hasDerivWithinAt.congr_deriv ?_
      have hd1 : (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₁ x ≠ 0 := (hZ1p x hx).2.ne'
      have hd2 : (x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₂ x ≠ 0 := (hZ2p x hx).2.ne'
      have hd12 : ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₂ x) *
          ((x ^ 2 - 1) * (4 * v * x - 1) + 3 * Z₁ x) ≠ 0 := mul_ne_zero hd2 hd1
      dsimp [k]
      rw [div_sub_div _ _ hd2 hd1, div_mul_eq_mul_div, div_left_inj₀ hd12]
      ring
    have hpos_diff : ∀ x ∈ Ico a M, 0 < Z₂ x - Z₁ x :=
      pos_of_hasDerivWithinAt_mul (convex_Ico a M) ⟨le_rfl, ha_lt_M⟩ hk_cont hdiff_der
        (sub_pos.mpr hlt)
    have hk_pos : ∀ x ∈ Ico a M, 0 < k x := fun x hx ↦ by
      have hx1 : 1 < x := h1_lt_a.trans_le hx.1
      have h4vx_lt : 4 * v * x < 4 * v * M :=
        mul_lt_mul_of_pos_left hx.2 (by linarith [hv.1] : 0 < 4 * v)
      have h4vM : 4 * v * M = 1 := mul_one_div_cancel (by linarith [hv.1])
      have h4vx : 4 * v * x - 1 < 0 := by linarith
      have hvx : v * x - 1 < 0 := by nlinarith [hv.1, hx1]
      have h1 : 8 * (v * x - 1) * x < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hvx) (by linarith)
      have h2 : (x ^ 2 - 1) * (4 * v * x - 1) < 0 := mul_neg_of_pos_of_neg (by nlinarith) h4vx
      exact div_pos (mul_pos_of_neg_of_neg h1 h2) (mul_pos (hZ2p x hx).2 (hZ1p x hx).2)
    have hmono : MonotoneOn (fun y ↦ Z₂ y - Z₁ y) (Ico a M) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico a M)
        (fun x hx ↦ ((hZ₂ x hx).sub (hZ₁ x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdiff_der x (interior_subset hx)).mono interior_subset)
        fun x hx ↦ mul_nonneg (hk_pos x (interior_subset hx)).le
          (hpos_diff x (interior_subset hx)).le
    let δ₀ : ℝ := Z₂ a - Z₁ a
    have hδ₀_pos : 0 < δ₀ := sub_pos.mpr hlt
    have hM_lt : M < 1 / v := by
      dsimp [M]; rw [div_lt_div_iff₀ (by linarith [hv.1]) hv.1]; linarith [hv.1]
    obtain ⟨hw2_bot, -, -, -⟩ :=
      lrs1Set5_backward_w_z_of_tendsto (t₀ := 0) hv01 ⟨h1_lt_M.le, hM_lt⟩
        (fun t _ ↦ hg₂_prop t) hg₂_lim
    have hg2_u_top : Tendsto (fun s ↦ g₂ (-s) 0) atTop (𝓝 M) :=
      hg₂_lim.comp tendsto_neg_atTop_atBot
    have hg2_w_top : Tendsto (fun s ↦ g₂ (-s) 2 ^ 2) atTop (𝓝 0) := by
      simpa using (hw2_bot.comp tendsto_neg_atTop_atBot).pow 2
    obtain ⟨S₂', -, htail_g2⟩ := sep_tail_monotone_coords hv hg₂_prop hg₂_lim
    obtain ⟨s, ⟨⟨ha_lt, hw_lt⟩, hs_ge⟩⟩ :=
      (((hg2_u_top.eventually (Ioi_mem_nhds ha_lt_M)).and
        (hg2_w_top.eventually (Iio_mem_nhds hδ₀_pos))).and
        (eventually_ge_atTop (max S₀ S₂'))).exists
    have hg_mem : g₂ (-s) 0 ∈ Ico a M :=
      ⟨ha_lt.le, (htail_g2 s ((le_max_right S₀ S₂').trans hs_ge)).2.1⟩
    have hZ2_eq_s : Z₂ (g₂ (-s) 0) = g₂ (-s) 2 ^ 2 :=
      hZ2_eq s ((le_max_left S₀ S₂').trans hs_ge) hg_mem
    have hZ1_nn : 0 ≤ Z₁ (g₂ (-s) 0) := (hZ1p (g₂ (-s) 0) hg_mem).1
    have hmono_s : δ₀ ≤ Z₂ (g₂ (-s) 0) - Z₁ (g₂ (-s) 0) :=
      hmono ⟨le_rfl, ha_lt_M⟩ hg_mem ha_lt.le
    linarith
  have hxa₁ : a ∈ Ico (u₁ S₀) M := ⟨hu₁_lt_a.le, ha_lt_M⟩
  have hxa₂ : a ∈ Ico (u₂ S₀) M := ⟨hu₂_lt_a.le, ha_lt_M⟩
  have hs₁_a := hs₁_spec a hxa₁
  have hs₂_a := hs₂_spec a hxa₂
  have hw_eq : w₁ (s₁ a) = w₂ (s₂ a) := by
    have hmem₁ := (hγ₁_prop (-(s₁ a))).1.2.2.1
    have hmem₂ := (hγ₂_prop (-(s₂ a))).1.2.2.1
    have hsq : w₁ (s₁ a) ^ 2 = w₂ (s₂ a) ^ 2 := hY_eq_a
    nlinarith
  have hpt_eq : γ₂ (-(s₂ a)) = γ₁ (-(s₁ a)) := lrs1Set5_eq_of_coords_eq
    (hγ₂_prop (-(s₂ a))).1 (hγ₁_prop (-(s₁ a))).1
    (by change u₂ (s₂ a) = u₁ (s₁ a); rw [hs₂_a.2, hs₁_a.2])
    (by change w₂ (s₂ a) = w₁ (s₁ a); exact hw_eq.symm)
  let c : ℝ := s₂ a - s₁ a
  refine ⟨c, fun t ↦ ?_⟩
  let δ : ℝ → EuclideanSpace ℝ (Fin 5) := fun τ ↦ γ₁ (τ + c)
  have hδ0 : δ (-(s₂ a)) = γ₂ (-(s₂ a)) := by
    dsimp [δ, c]
    rw [show -(s₂ a) + (s₂ a - s₁ a) = -(s₁ a) by ring, hpt_eq]
  have hδ_ode : IsODE5On v δ univ := fun τ _ ↦ by
    have had : HasDerivAt (fun r : ℝ ↦ r + c) 1 τ :=
      ((hasDerivAt_id' τ).add_const c).congr_deriv (by ring)
    exact (((hγ₁_prop (τ + c)).2.scomp τ had).congr_deriv (by rw [one_smul])).hasDerivWithinAt
  obtain ⟨I_u, γ_u, _, _, _, _, _, _, _, _, huniq⟩ :=
    existsUnique_maximal_lrs1Set5 hv01 (-(s₂ a)) (hγ₂_prop (-(s₂ a))).1
  have hu₁ := (huniq univ δ convex_univ (mem_univ _) hδ0 hδ_ode).2 (mem_univ t)
  have hu₂ := (huniq univ γ₂ convex_univ (mem_univ _) rfl
    (fun τ _ ↦ (hγ₂_prop τ).2.hasDerivWithinAt)).2 (mem_univ t)
  exact hu₂.trans hu₁.symm

end SubQuarterSeparatrix

end Papers.arxiv_2603_13104
