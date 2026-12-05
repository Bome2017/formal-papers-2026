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

public import Papers.arxiv_2603_13104.GlobalExistence
public import PaperLib.Analysis.ODE.TwoSidedLimit

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Locally Rotationally Symmetric (`LRS₁`) Dynamics in Hořava Gravity

Formalization of the decoupled skew-product system `(2.22a–c)` on `LRS1Set5`, the exact
invariant `U = Σ₊² + N₁² - 1 = 4 N₁ N₂`, global forward existence, and the complete `(i)–(iii)`
forward classification (`lem:LRS3d` forward) for `v ∈ (0, 1)` under standard Lean axioms
(`main.tex`). Backward `LRS₁` dynamics and errata disproofs
reside in `Papers.arxiv_2603_13104.LRSBackwardClassification` and
`Papers.arxiv_2603_13104.Errata`.

## Main declarations

* **Invariant & equations**: `lrsInvariant`, `lrsInvariant_def`, `lrsInvariant_apply`,
  `lrsInvariant_eq_of_mem_lrs1Set5`, `lrsInvariant_pos_of_mem_lrs1Set5`,
  `existsUnique_globalForward_lrs1Set5`.
* **Forward classification**: `lrs1Set5_forward_sigmaPlus_n1_tendsto`,
  `lrs1Set5_forward_subcritical`, `lrs1Set5_forward_critical`,
  `lrs1Set5_forward_supercritical`.

## Source correspondence

* `main.tex`: `\label{LRS1IXdef}`,
  `\label{lem:LRS3d}` (forward `(i)–(iii)`).

## Formalization Notes

None for the forward statements (`LRSInvariant`). Four mathematical discrepancies in the backward
statements of `\label{lem:LRS3d}` (`main.tex:1378–1379`) are analyzed and disproved in
`Papers.arxiv_2603_13104.LRSBackwardClassification` and `Papers.arxiv_2603_13104.Errata`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

/-! ### 1. Exact `LRS₁` Invariant, Derivative Identities, and Barrier Lemmas -/

section InvariantAndBarriers

/-- Exact `LRS₁` invariant `U = Σ₊² + N₁² - 1` (`= 4 N₁ N₂ > 0` on `LRS1Set5`). -/
noncomputable def lrsInvariant (y : EuclideanSpace ℝ (Fin 5)) : ℝ := y 0 ^ 2 + y 2 ^ 2 - 1

/-- Unapplied definition of `lrsInvariant`. -/
theorem lrsInvariant_def :
    lrsInvariant = fun y : EuclideanSpace ℝ (Fin 5) ↦ y 0 ^ 2 + y 2 ^ 2 - 1 := by rfl

/-- Evaluation formula for `lrsInvariant`. -/
@[simp, grind =] theorem lrsInvariant_apply (y : EuclideanSpace ℝ (Fin 5)) :
    lrsInvariant y = y 0 ^ 2 + y 2 ^ 2 - 1 := by rfl

/-- On `LRS1Set5`, the constraint reads `Σ₊² + N₁² - 1 = 4 N₁ N₂`. -/
theorem lrsInvariant_eq_of_mem_lrs1Set5 {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ LRS1Set5) :
    lrsInvariant y = 4 * y 2 * y 3 := by
  rcases mem_lrs1Set5_iff.mp hy with ⟨hcon, h1, _, h34, _⟩
  rw [constraint5_def, sigmaSq5_def, omegaK5_def, h1, h34] at hcon
  rw [lrsInvariant_apply, h34]
  linarith

/-- On `LRS1Set5`, `lrsInvariant y > 0`. -/
theorem lrsInvariant_pos_of_mem_lrs1Set5 {y : EuclideanSpace ℝ (Fin 5)} (hy : y ∈ LRS1Set5) :
    0 < lrsInvariant y := by
  rw [lrsInvariant_eq_of_mem_lrs1Set5 hy]
  exact mul_pos (mul_pos (by norm_num) hy.2.2.1) hy.2.2.2.2

/-- Exact `Σ₊` right-hand side on `LRS1Set5`: `(1 - Σ₊²) * (4 v Σ₊ - 1) - 3 N₁²`. -/
theorem bianchi5VF_zero_eq_of_mem_lrs1Set5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRS1Set5) :
    bianchi5VF v y 0 = (1 - y 0 ^ 2) * (4 * v * y 0 - 1) - 3 * y 2 ^ 2 := by
  have hinv := lrsInvariant_eq_of_mem_lrs1Set5 hy
  rw [lrsInvariant_apply] at hinv
  rw [bianchi5VF_apply_zero_of_mem_lrs1Set5 hy]
  linarith

/-- Alternate `Σ₊` form on `LRS1Set5`: `4 * (1 - Σ₊²) * (v Σ₊ - 1) - 3 * U`. -/
theorem bianchi5VF_zero_eq_invariant_of_mem_lrs1Set5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRS1Set5) :
    bianchi5VF v y 0 = 4 * (1 - y 0 ^ 2) * (v * y 0 - 1) - 3 * lrsInvariant y := by
  rw [bianchi5VF_zero_eq_of_mem_lrs1Set5 hy, lrsInvariant_apply]; ring

/-- Coordinate and invariant derivatives along any trajectory on `LRS1Set5`. -/
theorem hasDerivWithinAt_lrs1Set5_coords {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t)
    (hy : γ t ∈ LRS1Set5) :
    HasDerivWithinAt (fun τ ↦ γ τ 0)
      ((1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) - 3 * γ t 2 ^ 2) I t ∧
    HasDerivWithinAt (fun τ ↦ γ τ 2) (-4 * (v * γ t 0 - 1) * γ t 0 * γ t 2) I t ∧
    HasDerivWithinAt (fun τ ↦ γ τ 3) (-2 * (2 * v * γ t 0 + 1) * γ t 0 * γ t 3) I t ∧
    HasDerivWithinAt (fun τ ↦ lrsInvariant (γ τ))
      (2 * γ t 0 * (1 - 4 * v * γ t 0) * lrsInvariant (γ t)) I t := by
  have hcoord := hasDerivWithinAt_euclidean_iff.mp ht
  have h0 : HasDerivWithinAt (fun τ ↦ γ τ 0)
      ((1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) - 3 * γ t 2 ^ 2) I t :=
    (hcoord 0).congr_deriv (bianchi5VF_zero_eq_of_mem_lrs1Set5 hy)
  have h2 : HasDerivWithinAt (fun τ ↦ γ τ 2) (-4 * (v * γ t 0 - 1) * γ t 0 * γ t 2) I t :=
    (hcoord 2).congr_deriv (by rw [bianchi5VF_apply_two_of_mem_lrs1Set5 hy]; ring)
  have h3 : HasDerivWithinAt (fun τ ↦ γ τ 3) (-2 * (2 * v * γ t 0 + 1) * γ t 0 * γ t 3) I t :=
    (hcoord 3).congr_deriv (by rw [bianchi5VF_apply_three_of_mem_lrs1Set5 hy]; ring)
  have hU : HasDerivWithinAt (fun τ ↦ lrsInvariant (γ τ))
      (2 * γ t 0 * (1 - 4 * v * γ t 0) * lrsInvariant (γ t)) I t := by
    have hp := (((h0.pow 2).add (h2.pow 2)).sub_const 1)
    refine hp.congr (fun τ _ ↦ (lrsInvariant_apply (γ τ)).symm)
      (lrsInvariant_apply (γ t)).symm |>.congr_deriv ?_
    rw [lrsInvariant_apply]; ring
  exact ⟨h0, h2, h3, hU⟩

private lemma barrier_le_of_deriv_neg_at_eq {f : ℝ → ℝ} {I : Set ℝ} {a B : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hf_cont : ContinuousOn f I) (hfa : f a ≤ B)
    (hd : ∀ s ∈ I, a ≤ s → f s = B → ∃ d < 0, HasDerivWithinAt f d (Ici s) s) :
    ∀ t ∈ I, a ≤ t → f t ≤ B := by
  intro t ht hat
  by_contra hgt
  push Not at hgt
  have hsub : Icc a t ⊆ I := hI_ord.out ha ht
  let S : Set ℝ := {s ∈ Icc a t | f s ≤ B}
  have hS_closed : IsClosed S :=
    (hf_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun _ h ↦ h.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S :=
    hS_closed.csSup_mem ⟨a, ⟨le_rfl, hat⟩, hfa⟩ hS_bdd
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne htstar_mem.1.2 (fun h ↦ by linarith [h ▸ htstar_mem.2])
  have hf_eq : f tstar = B := by
    refine le_antisymm htstar_mem.2 (not_lt.mp fun hlt ↦ ?_)
    have hcont_r : Tendsto f (𝓝[>] tstar) (𝓝 (f tstar)) :=
      ((hf_cont.mono hsub) tstar htstar_mem.1).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT htstar_lt)
          fun s hs ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2.le⟩))
    obtain ⟨s, hs_lt, hs_Ioo⟩ :=
      ((hcont_r.eventually (Iio_mem_nhds hlt)).and (Ioo_mem_nhdsGT htstar_lt)).exists
    have hs_mem : s ∈ Icc a t := ⟨htstar_mem.1.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩
    have := le_csSup hS_bdd ⟨hs_mem, hs_lt.le⟩
    linarith [hs_Ioo.1]
  obtain ⟨d, hd_neg, hder⟩ := hd tstar (hsub htstar_mem.1) htstar_mem.1.1 hf_eq
  have hslope : Tendsto (slope f tstar) (𝓝[>] tstar) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left
      (nhdsWithin_mono tstar fun _ (hr : tstar < _) ↦ ⟨le_of_lt hr, ne_of_gt hr⟩)
  obtain ⟨s, hs_neg, hs_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hd_neg)).and (Ioo_mem_nhdsGT htstar_lt)).exists
  have hfs_lt : f s < B := by
    rw [slope_def_field] at hs_neg
    have := mul_neg_of_neg_of_pos hs_neg (sub_pos.mpr hs_Ioo.1)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hs_Ioo.1))] at this
    linarith
  have := le_csSup hS_bdd
    ⟨⟨htstar_mem.1.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩, hfs_lt.le⟩
  linarith [hs_Ioo.1]

private lemma barrier_ge_of_deriv_pos_at_eq {f : ℝ → ℝ} {I : Set ℝ} {a B : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hf_cont : ContinuousOn f I) (hfa : B ≤ f a)
    (hd : ∀ s ∈ I, a ≤ s → f s = B → ∃ d > 0, HasDerivWithinAt f d (Ici s) s) :
    ∀ t ∈ I, a ≤ t → B ≤ f t := by
  have h := barrier_le_of_deriv_neg_at_eq (f := fun s ↦ -f s) ha hI_ord hf_cont.neg
    (neg_le_neg hfa) fun s hs has hfeq ↦ by
      obtain ⟨d, hd_pos, hder⟩ := hd s hs has (by linarith)
      exact ⟨-d, neg_lt_zero.mpr hd_pos, hder.neg⟩
  exact fun t ht hat ↦ neg_le_neg_iff.mp (h t ht hat)

private lemma barrier_gt_of_deriv_pos_at_eq {f : ℝ → ℝ} {I : Set ℝ} {a B : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hf_cont : ContinuousOn f I) (hfa : B < f a)
    (hd_pos : ∀ s ∈ I, a < s → f s = B → ∃ d > 0, HasDerivAt f d s) :
    ∀ t ∈ I, a ≤ t → B < f t := by
  have hge : ∀ t ∈ I, a ≤ t → B ≤ f t :=
    barrier_ge_of_deriv_pos_at_eq ha hI_ord hf_cont hfa.le fun s hs has hfeq ↦ by
      have has' : a < s := lt_of_le_of_ne has fun h ↦ by linarith [h ▸ hfa]
      obtain ⟨d, hd, hda⟩ := hd_pos s hs has' hfeq
      exact ⟨d, hd, hda.hasDerivWithinAt⟩
  intro t ht hat
  rcases (hge t ht hat).lt_or_eq with hlt | hfeq
  · exact hlt
  · exfalso
    have hat' : a < t := lt_of_le_of_ne hat fun h ↦ by linarith [h ▸ hfa]
    obtain ⟨d, hd, hda⟩ := hd_pos t ht hat' hfeq.symm
    have hslope : Tendsto (slope f t) (𝓝[<] t) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope.mp hda).mono_left
        (nhdsWithin_mono t fun _ (hr : _ < t) ↦ ne_of_lt hr)
    obtain ⟨s, hs_pos, hs_Ioo⟩ :=
      ((hslope.eventually (Ioi_mem_nhds hd)).and (Ioo_mem_nhdsLT hat')).exists
    have hfs_lt : f s < B := by
      rw [slope_def_field] at hs_pos
      have := mul_neg_of_pos_of_neg hs_pos (sub_neg.mpr hs_Ioo.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_lt hs_Ioo.2))] at this
      linarith
    have hfs_ge := hge s (hI_ord.out ha ht ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩) hs_Ioo.1.le
    linarith

private lemma exp_le_of_deriv_le_mul {u u' : ℝ → ℝ} {a c : ℝ}
    (hcont : ContinuousOn u (Ici a))
    (hd : ∀ s ∈ Ici a, HasDerivWithinAt u (u' s) (Ici a) s)
    (hle : ∀ s ∈ Ici a, u' s ≤ c * u s) :
    ∀ t ∈ Ici a, u t ≤ u a * Real.exp (c * (t - a)) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-c * (s - a))
  have hg_anti : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (hcont.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
      (f' := fun s ↦ (u' s - c * u s) * Real.exp (-c * (s - a)))
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hs' : s ∈ Ici a := interior_subset hs
      have he : HasDerivAt (fun r ↦ Real.exp (-c * (r - a)))
          (Real.exp (-c * (s - a)) * (-c)) s :=
        (((hasDerivAt_id' s).sub_const a).const_mul (-c)).exp.congr_deriv (by ring)
      exact (((hd s hs').mono interior_subset).mul he.hasDerivWithinAt).congr_deriv
        (show u' s * Real.exp (-c * (s - a)) + u s * (Real.exp (-c * (s - a)) * (-c)) =
          (u' s - c * u s) * Real.exp (-c * (s - a)) by ring)
    · have hs' : s ∈ Ici a := interior_subset hs
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s hs')) (Real.exp_pos _).le
  have hga := hg_anti (le_rfl : a ∈ Ici a) ht ht
  dsimp [g] at hga
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hga
  have hexp : Real.exp (-c * (t - a)) * Real.exp (c * (t - a)) = 1 := by
    rw [← Real.exp_add]; simp
  calc u t = u t * (Real.exp (-c * (t - a)) * Real.exp (c * (t - a))) := by rw [hexp, mul_one]
    _ = g t * Real.exp (c * (t - a)) := by dsimp [g]; ring
    _ ≤ u a * Real.exp (c * (t - a)) := mul_le_mul_of_nonneg_right hga (Real.exp_pos _).le

private lemma exp_ge_of_deriv_ge_mul {u u' : ℝ → ℝ} {a c : ℝ}
    (hcont : ContinuousOn u (Ici a))
    (hd : ∀ s ∈ Ici a, HasDerivWithinAt u (u' s) (Ici a) s)
    (hge : ∀ s ∈ Ici a, c * u s ≤ u' s) :
    ∀ t ∈ Ici a, u a * Real.exp (c * (t - a)) ≤ u t := by
  have h := exp_le_of_deriv_le_mul (u := fun s ↦ -u s) (u' := fun s ↦ -u' s)
    hcont.neg (fun s hs ↦ (hd s hs).neg) (fun s hs ↦ by linarith [hge s hs])
  intro t ht
  linarith [h t ht]

private lemma exp_le_of_deriv_le_mul_Ico {u u' : ℝ → ℝ} {a T c : ℝ}
    (hcont : ContinuousOn u (Ico a T))
    (hd : ∀ s ∈ Ico a T, HasDerivWithinAt u (u' s) (Ico a T) s)
    (hle : ∀ s ∈ Ico a T, u' s ≤ c * u s) :
    ∀ t ∈ Ico a T, u t ≤ u a * Real.exp (c * (t - a)) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-c * (s - a))
  have hg_anti : AntitoneOn g (Icc a t) := by
    have hsub : Icc a t ⊆ Ico a T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t)
      ((hcont.mono hsub).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
      (f' := fun s ↦ (u' s - c * u s) * Real.exp (-c * (s - a)))
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hs' : s ∈ Ico a T := hsub (interior_subset hs)
      have he : HasDerivAt (fun r ↦ Real.exp (-c * (r - a)))
          (Real.exp (-c * (s - a)) * (-c)) s :=
        (((hasDerivAt_id' s).sub_const a).const_mul (-c)).exp.congr_deriv (by ring)
      exact (((hd s hs').mono (interior_subset.trans hsub)).mul he.hasDerivWithinAt).congr_deriv
        (show u' s * Real.exp (-c * (s - a)) + u s * (Real.exp (-c * (s - a)) * (-c)) =
          (u' s - c * u s) * Real.exp (-c * (s - a)) by ring)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s (hsub (interior_subset hs))))
        (Real.exp_pos _).le
  have hga := hg_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp [g] at hga
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hga
  have hexp : Real.exp (-c * (t - a)) * Real.exp (c * (t - a)) = 1 := by
    rw [← Real.exp_add]; simp
  calc u t = u t * (Real.exp (-c * (t - a)) * Real.exp (c * (t - a))) := by rw [hexp, mul_one]
    _ = g t * Real.exp (c * (t - a)) := by dsimp [g]; ring
    _ ≤ u a * Real.exp (c * (t - a)) := mul_le_mul_of_nonneg_right hga (Real.exp_pos _).le

private lemma tendsto_of_abs_deriv_le_exp {g g' : ℝ → ℝ} {a K α : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (hcont : ContinuousOn g (Ici a))
    (hd : ∀ s ∈ Ici a, HasDerivWithinAt g (g' s) (Ici a) s)
    (hbdd : ∀ s ∈ Ici a, |g' s| ≤ K * Real.exp (-α * (s - a))) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  let C : ℝ := K / α
  have hC : 0 ≤ C := div_nonneg hK hα.le
  let up : ℝ → ℝ := fun s ↦ g s + C * Real.exp (-α * (s - a))
  let um : ℝ → ℝ := fun s ↦ g s - C * Real.exp (-α * (s - a))
  have he : ∀ s : ℝ, HasDerivAt (fun r ↦ C * Real.exp (-α * (r - a)))
      (-K * Real.exp (-α * (s - a))) s := fun s ↦ by
    have h1 := (((hasDerivAt_id' s).sub_const a).const_mul (-α)).exp.const_mul C
    refine h1.congr_deriv ?_
    dsimp [C]; field_simp [hα.ne']
  have hup_anti : AntitoneOn up (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (hcont.add (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
      (fun s hs ↦ ((hd s (interior_subset hs)).mono interior_subset).add
        (he s).hasDerivWithinAt) fun s hs ↦ ?_
    have := (abs_le.mp (hbdd s (interior_subset hs))).2
    linarith
  have hum_mono : MonotoneOn um (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (hcont.sub (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
      (fun s hs ↦ ((hd s (interior_subset hs)).mono interior_subset).sub
        (he s).hasDerivWithinAt) fun s hs ↦ ?_
    have := (abs_le.mp (hbdd s (interior_subset hs))).1
    linarith
  let upExt : ℝ → ℝ := fun s ↦ up (max a s)
  have hup_anti' : Antitone upExt := fun s t hst ↦
    hup_anti (le_max_left a s) (le_max_left a t) (max_le_max_left a hst)
  have hup_bdd : BddBelow (range upExt) := ⟨um a, by
    rintro _ ⟨s, rfl⟩
    have hm : a ≤ max a s := le_max_left a s
    have h1 : um a ≤ um (max a s) := hum_mono (le_rfl : a ∈ Ici a) hm hm
    have h2 : um (max a s) ≤ up (max a s) := by
      dsimp [um, up]; linarith [mul_nonneg hC (Real.exp_pos (-α * (max a s - a))).le]
    exact h1.trans h2⟩
  let L : ℝ := ⨅ s : ℝ, upExt s
  have hup_lim : Tendsto up atTop (𝓝 L) :=
    (tendsto_atTop_ciInf hup_anti' hup_bdd).congr'
      (eventually_atTop.mpr ⟨a, fun s hs ↦ by simp [upExt, max_eq_right hs]⟩)
  have hexp_lim : Tendsto (fun s ↦ C * Real.exp (-α * (s - a))) atTop (𝓝 0) := by
    have harg : Tendsto (fun s ↦ -α * (s - a)) atTop atBot := by
      rw [show (fun s : ℝ ↦ -α * (s - a)) = fun s ↦ -(α * s) + α * a by ext s; ring]
      exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)).atBot_add
        tendsto_const_nhds
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C
  refine ⟨L, ?_⟩
  simpa [up] using hup_lim.sub hexp_lim

private lemma lower_bound_of_log_deriv_ge_neg_exp {U U' : ℝ → ℝ} {a M α : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (hU_pos : ∀ s ∈ Ici a, 0 < U s)
    (hcont : ContinuousOn U (Ici a))
    (hd : ∀ s ∈ Ici a, HasDerivWithinAt U (U' s) (Ici a) s)
    (hge : ∀ s ∈ Ici a, -M * Real.exp (-α * (s - a)) * U s ≤ U' s) :
    ∀ s ∈ Ici a, U a * Real.exp (-M / α) ≤ U s := by
  let h : ℝ → ℝ := fun s ↦ Real.log (U s) - (M / α) * Real.exp (-α * (s - a))
  have hh_mono : MonotoneOn h (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      ((hcont.log fun s hs ↦ (hU_pos s hs).ne').sub (continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
      (f' := fun s ↦ U' s / U s - -M * Real.exp (-α * (s - a)))
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hs' : s ∈ Ici a := interior_subset hs
      have hlog := ((hd s hs').mono interior_subset).log (hU_pos s hs').ne'
      have hexp : HasDerivWithinAt (fun r ↦ (M / α) * Real.exp (-α * (r - a)))
          (-M * Real.exp (-α * (s - a))) (interior (Ici a)) s := by
        have h1 := (((hasDerivAt_id' s).sub_const a).const_mul (-α)).exp.const_mul (M / α)
        refine h1.hasDerivWithinAt.congr_deriv ?_
        field_simp [hα.ne']
      exact hlog.sub hexp
    · have hs' : s ∈ Ici a := interior_subset hs
      have := (div_le_div_iff_of_pos_right (hU_pos s hs')).mpr (hge s hs')
      rw [show -M * Real.exp (-α * (s - a)) * U s / U s = -M * Real.exp (-α * (s - a)) by
        field_simp [(hU_pos s hs').ne']] at this
      linarith
  intro s hs
  have hle := hh_mono (le_rfl : a ∈ Ici a) hs hs
  dsimp [h] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hlog_le : Real.log (U a) - M / α ≤ Real.log (U s) := by
    linarith [mul_nonneg (div_nonneg hM hα.le) (Real.exp_pos (-α * (s - a))).le]
  rw [← Real.exp_log (hU_pos a le_rfl), ← Real.exp_log (hU_pos s hs),
    ← Real.exp_add, show Real.log (U a) + -M / α = Real.log (U a) - M / α by ring]
  exact Real.exp_le_exp.mpr hlog_le

/-- **Global forward existence and uniqueness on `LRS1Set5`**: for `v ∈ (0, 1)` and any
`y₀ ∈ LRS1Set5`, there exists a unique forward solution `γ` on `[t₀, ∞)` staying in `LRS1Set5`. -/
theorem existsUnique_globalForward_lrs1Set5 {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      γ t₀ = y₀ ∧ IsSolution5On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 5), δ t₀ = y₀ →
        IsODE5On v δ (Ici t₀) → EqOn δ γ (Ici t₀) := by
  obtain ⟨γ, hγ0, hγ_sol, hγ_prop, huniq⟩ := existsUnique_globalForward_bianchi5 hv t₀
    (Or.inr (bianchiIXPos5_subset_bianchiIX5 (lrs1Set5_subset_bianchiIXPos5 hy₀)))
  have hmem := mem_lrs1Set5_of_isSolution5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀) hγ_sol
    (hγ0.symm ▸ hy₀)
  exact ⟨γ, hγ0, hγ_sol, fun t ht ↦ ⟨hmem t ht, (hγ_prop t ht).2.1⟩, huniq⟩

end InvariantAndBarriers

/-! ### 2. Forward Dynamics on `LRS₁` (`lem:LRS3d` forward `(i)–(iii)`) -/

section ForwardDynamics

private lemma forward_sigmaPlus_le_of_le_one {v : ℝ} (hv : v ∈ Ioo 0 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici 0))
    (hy₀ : γ 0 ∈ LRS1Set5) {B t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hB : max (-1) (1 / (4 * v)) ≤ B ∨ B = -1 ∨ B = 1) (hxB : γ t₁ 0 ≤ B) :
    ∀ t ≥ t₁, γ t 0 ≤ B := by
  have hmem := mem_lrs1Set5_of_isSolution5On (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0) hγ hy₀
  have hcont := (continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt) 0
  have hstep : ∀ s ∈ Ici (0 : ℝ), t₁ ≤ s → γ s 0 = B →
      ∃ d < 0, HasDerivWithinAt (fun τ ↦ γ τ 0) d (Ici s) s := fun s hs _ hseq ↦ by
    have hd0 := (hasDerivWithinAt_lrs1Set5_coords (hγ s hs).1 (hmem s hs)).1
    have hy2 : 0 < γ s 2 ^ 2 := sq_pos_of_pos (hmem s hs).2.2.1
    have hneg : (1 - γ s 0 ^ 2) * (4 * v * γ s 0 - 1) - 3 * γ s 2 ^ 2 < 0 := by
      rcases hB with hmax | rfl | rfl
      · have hB1 : 1 ≤ B ∨ B ^ 2 ≤ 1 := by
          rcases le_or_gt 1 B with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (by nlinarith [le_trans (le_max_left _ _) hmax])
        have h4v : 0 ≤ 4 * v * B - 1 := by
          have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hmax)
            (by linarith [hv.1] : 0 ≤ 4 * v)
          rw [mul_one_div_cancel (by linarith [hv.1])] at this; linarith
        rcases hB1 with h1 | hsq
        · rw [hseq]
          have : 1 - B ^ 2 ≤ 0 := by nlinarith
          nlinarith [mul_nonpos_of_nonpos_of_nonneg this h4v]
        · rw [← bianchi5VF_zero_eq_of_mem_lrs1Set5 (hmem s hs),
            bianchi5VF_zero_eq_invariant_of_mem_lrs1Set5 (hmem s hs), hseq]
          have hU := lrsInvariant_pos_of_mem_lrs1Set5 (hmem s hs)
          have hB_le : B ≤ 1 := by nlinarith
          have h1m : 0 ≤ 1 - B ^ 2 := by nlinarith
          have hvB : v * B - 1 ≤ 0 := by nlinarith [hv.1, hv.2, hB_le]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos h1m hvB, hU]
      · rw [hseq]; norm_num; linarith
      · rw [hseq]; norm_num; linarith
    exact ⟨_, hneg, hd0.mono (Ici_subset_Ici.mpr hs)⟩
  exact fun t ht ↦ barrier_le_of_deriv_neg_at_eq ht₁ ordConnected_Ici hcont hxB hstep t
    (ht₁.trans ht) ht

private lemma forward_eventually_lt_one {v : ℝ} (hv : v ∈ Ioo 0 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici 0))
    (hy₀ : γ 0 ∈ LRS1Set5) :
    ∃ t₁ ≥ (0 : ℝ), γ t₁ 0 < 1 ∧ ∀ t ≥ t₁, γ t 0 ≤ 1 := by
  have hmem := mem_lrs1Set5_of_isSolution5On (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0) hγ hy₀
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  let c₁ : ℝ := max 1 (1 / (4 * v))
  have hc1_ge1 : 1 ≤ c₁ := le_max_left _ _
  have hc1_ge4v : 1 / (4 * v) ≤ c₁ := le_max_right _ _
  have hc1_lt_inv : c₁ < 1 / v := max_lt (one_lt_one_div hv.1 hv.2)
    (div_lt_div_of_pos_left one_pos hv.1 (by linarith [hv.1]))
  have hex_ltc1 : ∃ t₀ ≥ (0 : ℝ), γ t₀ 0 < c₁ := by
    by_contra hnot
    push Not at hnot
    have hanti : AntitoneOn (fun t ↦ γ t 0) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (hc 0)
        (fun t ht ↦ ((hasDerivWithinAt_lrs1Set5_coords (hγ t (interior_subset ht)).1
          (hmem t (interior_subset ht))).1).mono interior_subset) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := mem_Ici.mp (interior_subset ht)
      have htc := hnot t ht0
      have ht1 : 1 ≤ γ t 0 := hc1_ge1.trans htc
      have h4v : 0 ≤ 4 * v * γ t 0 - 1 := by
        have := mul_le_mul_of_nonneg_left (hc1_ge4v.trans htc) (by linarith [hv.1] : 0 ≤ 4 * v)
        rw [mul_one_div_cancel (by linarith [hv.1])] at this; linarith
      nlinarith [sq_nonneg (γ t 2), show 1 - γ t 0 ^ 2 ≤ 0 by nlinarith]
    let f : ℝ → ℝ := fun t ↦ γ (max 0 t) 0
    have hf_anti : Antitone f := fun s t hst ↦
      hanti (le_max_left 0 s) (le_max_left 0 t) (max_le_max_left 0 hst)
    have hf_bdd : BddBelow (range f) := ⟨c₁, by rintro _ ⟨t, rfl⟩; exact hnot _ (le_max_left 0 t)⟩
    let L : ℝ := ⨅ t : ℝ, f t
    have hL_ge : c₁ ≤ L := le_ciInf fun t ↦ hnot _ (le_max_left 0 t)
    have hlimL : Tendsto (fun t ↦ γ t 0) atTop (𝓝 L) :=
      (tendsto_atTop_ciInf hf_anti hf_bdd).congr'
        (eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [f, max_eq_right ht]⟩)
    rcases hL_ge.lt_or_eq with hL_gt | hL_eq
    · let κ : ℝ := (L ^ 2 - 1) * (4 * v * L - 1)
      have hL1 : 1 < L := hc1_ge1.trans_lt hL_gt
      have hL4v : 1 < 4 * v * L := by
        have := mul_lt_mul_of_pos_left (hc1_ge4v.trans_lt hL_gt) (by linarith [hv.1] : 0 < 4 * v)
        rwa [mul_one_div_cancel (by linarith [hv.1])] at this
      have hκ_pos : 0 < κ := mul_pos (by nlinarith) (by linarith)
      have hlin_anti : AntitoneOn (fun t ↦ γ t 0 + κ * t) (Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          ((hc 0).add (continuous_const.mul continuous_id).continuousOn)
          (f' := fun t ↦ (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) - 3 * γ t 2 ^ 2 + κ)
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact (((hasDerivWithinAt_lrs1Set5_coords (hγ t (interior_subset ht)).1
            (hmem t (interior_subset ht))).1.mono interior_subset).add
            ((hasDerivAt_id t).const_mul κ).hasDerivWithinAt).congr_deriv (by ring)
        · have ht_ge : L ≤ γ t 0 := by
            simpa [f, max_eq_right (mem_Ici.mp (interior_subset ht))] using ciInf_le hf_bdd t
          have h1 : 1 - γ t 0 ^ 2 ≤ 1 - L ^ 2 := by nlinarith
          have h2 : 0 < 4 * v * L - 1 := by linarith
          have h3 : 4 * v * L - 1 ≤ 4 * v * γ t 0 - 1 := by nlinarith [hv.1]
          have hprod : (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) ≤ -κ := by
            have := mul_le_mul (by linarith : L ^ 2 - 1 ≤ γ t 0 ^ 2 - 1) h3
              h2.le (by nlinarith)
            dsimp [κ]; linarith
          linarith [sq_nonneg (γ t 2)]
      let t_bad : ℝ := max 0 ((γ 0 0 - c₁ + 1) / κ)
      have hle := hlin_anti (b := t_bad) (le_rfl : (0 : ℝ) ∈ Ici 0)
        (le_max_left 0 _) (le_max_left 0 _)
      have hκ_ge : γ 0 0 - c₁ + 1 ≤ κ * t_bad := by
        rw [mul_comm κ, ← div_le_iff₀ hκ_pos]; exact le_max_right 0 _
      linarith [hnot t_bad (le_max_left 0 _)]
    · let mid : ℝ := (c₁ + 1 / v) / 2
      have hmid_lt : L < mid := by dsimp [mid]; linarith
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlimL.eventually (Iio_mem_nhds hmid_lt))
      let T := max 0 T₁
      have hy_mono : MonotoneOn (fun t ↦ γ t 2) (Ici T) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
          ((hc 2).mono (Ici_subset_Ici.mpr (le_max_left 0 T₁)))
          (f' := fun t ↦ -4 * (v * γ t 0 - 1) * γ t 0 * γ t 2)
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact ((hasDerivWithinAt_lrs1Set5_coords (hγ t ((le_max_left 0 T₁).trans
            (mem_Ici.mp (interior_subset ht)))).1 (hmem t ((le_max_left 0 T₁).trans
            (mem_Ici.mp (interior_subset ht))))).2.1).mono (interior_subset.trans
            (Ici_subset_Ici.mpr (le_max_left 0 T₁)))
        · have ht_mem :=
            mem_Iio.mp (hT₁ t ((le_max_right 0 T₁).trans (mem_Ici.mp (interior_subset ht))))
          have ht_ge1 : 1 ≤ γ t 0 := hc1_ge1.trans (hnot t ((le_max_left 0 T₁).trans
            (mem_Ici.mp (interior_subset ht))))
          have hvm : v * γ t 0 < 1 := by
            have := mul_lt_mul_of_pos_left ht_mem hv.1
            have : v * mid = (v * c₁ + 1) / 2 := by dsimp [mid]; field_simp [hv.1.ne']
            have hvc : v * c₁ < 1 := by
              have := mul_lt_mul_of_pos_left hc1_lt_inv hv.1
              rwa [mul_one_div_cancel hv.1.ne'] at this
            linarith
          have hy_pos : 0 < γ t 2 := (hmem t ((le_max_left 0 T₁).trans
            (mem_Ici.mp (interior_subset ht)))).2.2.1
          have hpos1 : 0 ≤ -4 * (v * γ t 0 - 1) := by linarith
          exact mul_nonneg (mul_nonneg hpos1 (by linarith)) hy_pos.le
      let κ₂ : ℝ := 3 * γ T 2 ^ 2
      have hκ₂_pos : 0 < κ₂ :=
        mul_pos (by norm_num) (sq_pos_of_pos (hmem T (le_max_left 0 T₁)).2.2.1)
      have hlin_anti : AntitoneOn (fun t ↦ γ t 0 + κ₂ * t) (Ici T) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
          (((hc 0).add (continuous_const.mul continuous_id).continuousOn).mono
            (Ici_subset_Ici.mpr (le_max_left 0 T₁)))
          (f' := fun t ↦ (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) - 3 * γ t 2 ^ 2 + κ₂)
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact ((((hasDerivWithinAt_lrs1Set5_coords (hγ t ((le_max_left 0 T₁).trans
            (mem_Ici.mp (interior_subset ht)))).1 (hmem t ((le_max_left 0 T₁).trans
            (mem_Ici.mp (interior_subset ht))))).1).mono (interior_subset.trans
            (Ici_subset_Ici.mpr (le_max_left 0 T₁)))).add
            ((hasDerivAt_id t).const_mul κ₂).hasDerivWithinAt).congr_deriv (by ring)
        · have ht0 : 0 ≤ t := (le_max_left 0 T₁).trans (mem_Ici.mp (interior_subset ht))
          have htc := hnot t ht0
          have ht1 : 1 ≤ γ t 0 := hc1_ge1.trans htc
          have h4v : 0 ≤ 4 * v * γ t 0 - 1 := by
            have := mul_le_mul_of_nonneg_left (hc1_ge4v.trans htc)
              (by linarith [hv.1] : 0 ≤ 4 * v)
            rw [mul_one_div_cancel (by linarith [hv.1])] at this; linarith
          have hprod : (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by nlinarith) h4v
          have hy_ge : γ T 2 ≤ γ t 2 := hy_mono (le_rfl : T ∈ Ici T) (interior_subset ht)
            (mem_Ici.mp (interior_subset ht))
          have hsq_ge : κ₂ ≤ 3 * γ t 2 ^ 2 := by
            dsimp [κ₂]; nlinarith [(hmem T (le_max_left 0 T₁)).2.2.1]
          linarith
      let t_bad : ℝ := max T (T + (γ T 0 - c₁ + 1) / κ₂)
      have hle := hlin_anti (b := t_bad) (le_rfl : T ∈ Ici T)
        (le_max_left T _) (le_max_left T _)
      have hκ₂_ge : γ T 0 - c₁ + 1 ≤ κ₂ * (t_bad - T) := by
        rw [mul_comm κ₂, ← div_le_iff₀ hκ₂_pos]
        linarith [le_max_right T (T + (γ T 0 - c₁ + 1) / κ₂)]
      linarith [hnot t_bad ((le_max_left 0 T₁).trans (le_max_left T _))]
  obtain ⟨t₀, ht₀, hlt_c1⟩ := hex_ltc1
  by_cases hc1_eq : c₁ = 1
  · refine ⟨t₀, ht₀, hc1_eq ▸ hlt_c1, forward_sigmaPlus_le_of_le_one hv hγ hy₀ ht₀
      (Or.inr (Or.inr rfl)) (hc1_eq ▸ hlt_c1.le)⟩
  · have hv_lt : v < 1 / 4 := by
      by_contra hge
      push Not at hge
      have h4v_le : 1 / (4 * v) ≤ 1 := (div_le_one (by linarith [hv.1])).mpr (by linarith)
      exact hc1_eq (max_eq_left h4v_le)
    have h4v_gt1 : 1 < 1 / (4 * v) := one_lt_one_div (by linarith [hv.1]) (by linarith)
    have hc1_eq4v : c₁ = 1 / (4 * v) := max_eq_right h4v_gt1.le
    have hle_4v : ∀ t ≥ t₀, γ t 0 ≤ 1 / (4 * v) :=
      forward_sigmaPlus_le_of_le_one hv hγ hy₀ ht₀
        (Or.inl (max_le (by linarith) le_rfl)) (hc1_eq4v ▸ hlt_c1.le)
    have hex_lt1 : ∃ t₁ ≥ t₀, γ t₁ 0 < 1 := by
      by_contra hnot
      push Not at hnot
      have hy_exp : ∀ t ∈ Ici t₀, γ t₀ 2 * Real.exp (3 * (t - t₀)) ≤ γ t 2 := by
        refine exp_ge_of_deriv_ge_mul ((hc 2).mono (Ici_subset_Ici.mpr ht₀))
          (fun t ht ↦ ((hasDerivWithinAt_lrs1Set5_coords (hγ t (ht₀.trans ht)).1
            (hmem t (ht₀.trans ht))).2.1).mono (Ici_subset_Ici.mpr ht₀)) fun t ht ↦ ?_
        have h1 : 1 ≤ γ t 0 := hnot t ht
        have h4 : γ t 0 ≤ 1 / (4 * v) := hle_4v t ht
        have hvx : v * γ t 0 ≤ 1 / 4 := by
          have := mul_le_mul_of_nonneg_left h4 hv.1.le
          rwa [show v * (1 / (4 * v)) = 1 / 4 by field_simp [hv.1.ne']] at this
        have hy_pos : 0 < γ t 2 := (hmem t (ht₀.trans ht)).2.2.1
        have h_coef : 3 ≤ -4 * (v * γ t 0 - 1) * γ t 0 := by nlinarith
        exact (mul_le_mul_of_nonneg_right h_coef hy_pos.le).trans_eq (by ring)
      let B : ℝ := (1 / (4 * v)) ^ 2 + 1
      have hB_pos : 0 < B := by positivity
      have hy0_pos : 0 < γ t₀ 2 := (hmem t₀ ht₀).2.2.1
      let T₂ : ℝ := max t₀ (t₀ + B / (3 * γ t₀ 2 ^ 2))
      have hT₂_ge : t₀ ≤ T₂ := le_max_left _ _
      have hlin_anti : AntitoneOn (fun t ↦ γ t 0 + t) (Ici T₂) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₂)
          (((hc 0).add continuousOn_id).mono (Ici_subset_Ici.mpr (ht₀.trans hT₂_ge)))
          (f' := fun t ↦ (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) - 3 * γ t 2 ^ 2 + 1)
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact (((hasDerivWithinAt_lrs1Set5_coords (hγ t (ht₀.trans (hT₂_ge.trans
            (mem_Ici.mp (interior_subset ht))))).1 (hmem t (ht₀.trans (hT₂_ge.trans
            (mem_Ici.mp (interior_subset ht)))))).1).mono (interior_subset.trans
            (Ici_subset_Ici.mpr (ht₀.trans hT₂_ge)))).add (hasDerivAt_id t).hasDerivWithinAt
        · have ht_ge : t₀ ≤ t := hT₂_ge.trans (mem_Ici.mp (interior_subset ht))
          have h1 : 1 ≤ γ t 0 := hnot t ht_ge
          have h4 : γ t 0 ≤ 1 / (4 * v) := hle_4v t ht_ge
          have hsq : γ t 0 ^ 2 - 1 ≤ (1 / (4 * v)) ^ 2 := by nlinarith
          have h4v : 0 ≤ 1 - 4 * v * γ t 0 := by
            have := mul_le_mul_of_nonneg_left h4 (by linarith [hv.1] : 0 ≤ 4 * v)
            rw [mul_one_div_cancel (by linarith [hv.1])] at this; linarith
          have hprod : (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) ≤ (1 / (4 * v)) ^ 2 := by
            rw [show (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) =
              (γ t 0 ^ 2 - 1) * (1 - 4 * v * γ t 0) by ring]
            exact (mul_le_mul hsq (by nlinarith [hv.1, h1]) h4v (by positivity)).trans_eq
              (mul_one _)
          have hy_ge : γ t₀ 2 * Real.exp (3 * (t - t₀)) ≤ γ t 2 := hy_exp t ht_ge
          have h1exp : 1 ≤ Real.exp (3 * (t - t₀)) := Real.one_le_exp (by linarith)
          have hy_ge' : γ t₀ 2 ^ 2 * Real.exp (3 * (t - t₀)) ≤ γ t 2 ^ 2 := by
            have hpow := pow_le_pow_left₀ (by positivity) hy_ge 2
            rw [mul_pow] at hpow
            nlinarith [sq_nonneg (γ t₀ 2)]
          have h3_ge : 3 * γ t₀ 2 ^ 2 * (1 + 3 * (T₂ - t₀)) ≤ 3 * γ t 2 ^ 2 := by
            have h3T : 1 + 3 * (T₂ - t₀) ≤ Real.exp (3 * (t - t₀)) :=
              (by linarith [mem_Ici.mp (interior_subset ht)] :
                1 + 3 * (T₂ - t₀) ≤ 1 + 3 * (t - t₀)).trans
                (by linarith [Real.add_one_le_exp (3 * (t - t₀))])
            nlinarith [sq_nonneg (γ t₀ 2)]
          have hB_le : B ≤ 3 * γ t₀ 2 ^ 2 * (3 * (T₂ - t₀)) := by
            have hdiv : B / (3 * γ t₀ 2 ^ 2) ≤ T₂ - t₀ := by
              linarith [le_max_right t₀ (t₀ + B / (3 * γ t₀ 2 ^ 2))]
            have := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 3 * γ t₀ 2 ^ 2)
            rw [mul_div_cancel₀ _ (by positivity)] at this
            nlinarith [sq_nonneg (γ t₀ 2), hT₂_ge]
          linarith [sq_nonneg (γ t₀ 2)]
      let t_bad : ℝ := max T₂ (T₂ + (γ T₂ 0))
      have hle := hlin_anti (b := t_bad) (le_rfl : T₂ ∈ Ici T₂)
        (le_max_left T₂ _) (le_max_left T₂ _)
      have h_ge : γ T₂ 0 ≤ t_bad - T₂ := by linarith [le_max_right T₂ (T₂ + γ T₂ 0)]
      linarith [hnot t_bad (hT₂_ge.trans (le_max_left T₂ _))]
    obtain ⟨t₁, ht₁, hlt1⟩ := hex_lt1
    exact ⟨t₁, ht₀.trans ht₁, hlt1,
      forward_sigmaPlus_le_of_le_one hv hγ hy₀ (ht₀.trans ht₁) (Or.inr (Or.inr rfl)) hlt1.le⟩

private lemma forward_sigmaPlus_n1_rates_zero {v : ℝ} (hv : v ∈ Ioo 0 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici 0))
    (hy₀ : γ 0 ∈ LRS1Set5) :
    Tendsto (fun t ↦ γ t 0) atTop (𝓝 (-1)) ∧
    Tendsto (fun t ↦ γ t 2) atTop (𝓝 0) ∧
    (v = 1 / 2 → ∃ T ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ t ≥ T, |γ t 0 + 1| ≤ C * Real.exp (-6 * (t - T))) := by
  have hmem := mem_lrs1Set5_of_isSolution5On (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0) hγ hy₀
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  obtain ⟨t₁, ht₁, hlt1, hle1⟩ := forward_eventually_lt_one hv hγ hy₀
  by_cases hneg1 : ∃ t₂ ≥ t₁, γ t₂ 0 ≤ -1
  · obtain ⟨t₂, ht₂, hle_neg1⟩ := hneg1
    have ht₂0 : 0 ≤ t₂ := ht₁.trans ht₂
    have hle_all : ∀ t ≥ t₂, γ t 0 ≤ -1 :=
      forward_sigmaPlus_le_of_le_one hv hγ hy₀ ht₂0 (Or.inr (Or.inl rfl)) hle_neg1
    let α : ℝ := 2 * (1 + 4 * v)
    have hα_pos : 0 < α := by dsimp [α]; linarith [hv.1]
    have hU_cont : ContinuousOn (fun t ↦ lrsInvariant (γ t)) (Ici t₂) := by
      have : ContinuousOn (fun t ↦ γ t 0 ^ 2 + γ t 2 ^ 2 - 1) (Ici 0) :=
        ((hc 0).pow 2).add ((hc 2).pow 2) |>.sub (continuousOn_const (c := (1 : ℝ)))
      exact (this.mono (Ici_subset_Ici.mpr ht₂0)).congr fun t _ ↦ lrsInvariant_apply (γ t)
    have hU_le : ∀ t ∈ Ici t₂, lrsInvariant (γ t) ≤
        lrsInvariant (γ t₂) * Real.exp (-α * (t - t₂)) := by
      refine exp_le_of_deriv_le_mul hU_cont
        (u' := fun t ↦ 2 * γ t 0 * (1 - 4 * v * γ t 0) * lrsInvariant (γ t))
        (fun t ht ↦ ?_) fun t ht ↦ ?_
      · exact ((hasDerivWithinAt_lrs1Set5_coords (hγ t (ht₂0.trans ht)).1
          (hmem t (ht₂0.trans ht))).2.2.2).mono (Ici_subset_Ici.mpr ht₂0)
      · have hxt := hle_all t ht
        have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hmem t (ht₂0.trans ht))
        have hrate : 2 * γ t 0 * (1 - 4 * v * γ t 0) ≤ -α := by
          have hid : 2 * γ t 0 * (1 - 4 * v * γ t 0) + α =
              2 * (γ t 0 + 1) * (1 - 4 * v * (γ t 0 - 1)) := by
            dsimp [α]; ring
          have hprod : 2 * (γ t 0 + 1) * (1 - 4 * v * (γ t 0 - 1)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith [hv.1])
          linarith
        exact mul_le_mul_of_nonneg_right hrate hU_pos.le
    have hexp_lim :
        Tendsto (fun t ↦ lrsInvariant (γ t₂) * Real.exp (-α * (t - t₂))) atTop (𝓝 0) := by
      have harg : Tendsto (fun t ↦ -α * (t - t₂)) atTop atBot := by
        rw [show (fun t : ℝ ↦ -α * (t - t₂)) = fun t ↦ -(α * t) + α * t₂ by ext t; ring]
        exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα_pos)).atBot_add
          tendsto_const_nhds
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (lrsInvariant (γ t₂))
    have hU_lim : Tendsto (fun t ↦ lrsInvariant (γ t)) atTop (𝓝 0) :=
      squeeze_zero' (eventually_atTop.mpr ⟨t₂, fun t ht ↦
        (lrsInvariant_pos_of_mem_lrs1Set5 (hmem t (ht₂0.trans ht))).le⟩)
        (eventually_atTop.mpr ⟨t₂, hU_le⟩) hexp_lim
    have hx_lim : Tendsto (fun t ↦ γ t 0) atTop (𝓝 (-1)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_atTop.mpr ⟨t₂, fun t ht ↦ ?_⟩) (by simpa using hU_lim.div_const 2)
      have hxt := hle_all t ht
      rw [Real.norm_eq_abs, show γ t 0 - (-1) = -(-1 - γ t 0) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      have hsq : 2 * (-1 - γ t 0) ≤ γ t 0 ^ 2 - 1 := by nlinarith
      have hU_eq : lrsInvariant (γ t) = γ t 0 ^ 2 - 1 + γ t 2 ^ 2 := by
        rw [lrsInvariant_apply]; ring
      linarith [sq_nonneg (γ t 2)]
    have hy_lim : Tendsto (fun t ↦ γ t 2) atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hmem t ht).2.2.1.le⟩)
        (eventually_atTop.mpr ⟨t₂, fun t ht ↦ ?_⟩)
        (by simpa using (Real.continuous_sqrt.tendsto 0).comp hU_lim)
      have hxt := hle_all t ht
      rw [← Real.sqrt_sq (hmem t (ht₂0.trans ht)).2.2.1.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    refine ⟨hx_lim, hy_lim, fun hv_half ↦ ⟨t₂, ht₂0, lrsInvariant (γ t₂) / 2,
      div_nonneg (lrsInvariant_pos_of_mem_lrs1Set5 (hmem t₂ ht₂0)).le zero_le_two, fun t ht ↦ ?_⟩⟩
    have hxt := hle_all t ht
    rw [show γ t 0 + 1 = -(-1 - γ t 0) by ring, abs_neg, abs_of_nonneg (by linarith)]
    have hsq : 2 * (-1 - γ t 0) ≤ lrsInvariant (γ t) := by
      rw [lrsInvariant_apply]; nlinarith [sq_nonneg (γ t 2)]
    have hU' := hU_le t ht
    have hα_eq : α = 6 := by dsimp [α]; rw [hv_half]; norm_num
    rw [hα_eq] at hU'
    linarith
  · push Not at hneg1
    have hanti : AntitoneOn (fun t ↦ γ t 0) (Ici t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁)
        ((hc 0).mono (Ici_subset_Ici.mpr ht₁))
        (f' := fun t ↦ (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) - 3 * γ t 2 ^ 2)
        (fun t ht ↦ ?_) fun t ht ↦ ?_
      · exact ((hasDerivWithinAt_lrs1Set5_coords (hγ t (ht₁.trans (mem_Ici.mp
            (interior_subset ht)))).1 (hmem t (ht₁.trans
            (mem_Ici.mp (interior_subset ht))))).1).mono
          (interior_subset.trans (Ici_subset_Ici.mpr ht₁))
      · have ht0 := ht₁.trans (mem_Ici.mp (interior_subset ht))
        rw [← bianchi5VF_zero_eq_of_mem_lrs1Set5 (hmem t ht0),
          bianchi5VF_zero_eq_invariant_of_mem_lrs1Set5 (hmem t ht0)]
        have hgt := hneg1 t (interior_subset ht)
        have hle := hle1 t (interior_subset ht)
        have hU := lrsInvariant_pos_of_mem_lrs1Set5 (hmem t ht0)
        have h1m : 0 ≤ 1 - γ t 0 ^ 2 := by
          rw [show 1 - γ t 0 ^ 2 = (1 - γ t 0) * (1 + γ t 0) by ring]
          exact mul_nonneg (by linarith) (by linarith)
        have hvx : v * γ t 0 - 1 ≤ 0 := by
          have hvt : v * (γ t 0 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.1.le (by linarith)
          linarith [hv.2]
        have hmul := mul_nonpos_of_nonneg_of_nonpos h1m hvx
        linarith
    let f : ℝ → ℝ := fun t ↦ γ (max t₁ t) 0
    have hf_anti : Antitone f := fun s t hst ↦
      hanti (le_max_left t₁ s) (le_max_left t₁ t) (max_le_max_left t₁ hst)
    have hf_bdd : BddBelow (range f) := ⟨-1, by
      rintro _ ⟨t, rfl⟩; exact (hneg1 _ (le_max_left t₁ t)).le⟩
    let L : ℝ := ⨅ t : ℝ, f t
    have hL_ge : -1 ≤ L := le_ciInf fun t ↦ (hneg1 _ (le_max_left t₁ t)).le
    have hL_le : L ≤ γ t₁ 0 := by simpa [f] using ciInf_le hf_bdd t₁
    have hlimL : Tendsto (fun t ↦ γ t 0) atTop (𝓝 L) :=
      (tendsto_atTop_ciInf hf_anti hf_bdd).congr'
        (eventually_atTop.mpr ⟨t₁, fun t ht ↦ by simp [f, max_eq_right ht]⟩)
    have hL_eq : L = -1 := by
      refine le_antisymm (not_lt.mp fun hgt ↦ ?_) hL_ge
      let c : ℝ := min (1 - L ^ 2) (1 - γ t₁ 0 ^ 2)
      have hc_pos : 0 < c := lt_min (by nlinarith) (by nlinarith [(hneg1 t₁ le_rfl)])
      let κ : ℝ := 4 * (1 - v) * c
      have hκ_pos : 0 < κ := mul_pos (mul_pos (by norm_num) (by linarith [hv.2])) hc_pos
      have hlin_anti : AntitoneOn (fun t ↦ γ t 0 + κ * t) (Ici t₁) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁)
          (((hc 0).add (continuous_const.mul continuous_id).continuousOn).mono
            (Ici_subset_Ici.mpr ht₁))
          (f' := fun t ↦ (1 - γ t 0 ^ 2) * (4 * v * γ t 0 - 1) - 3 * γ t 2 ^ 2 + κ)
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact ((((hasDerivWithinAt_lrs1Set5_coords (hγ t (ht₁.trans (mem_Ici.mp
            (interior_subset ht)))).1 (hmem t (ht₁.trans
            (mem_Ici.mp (interior_subset ht))))).1).mono
            (interior_subset.trans (Ici_subset_Ici.mpr ht₁))).add
            ((hasDerivAt_id t).const_mul κ).hasDerivWithinAt).congr_deriv (by ring)
        · have ht_ge : t₁ ≤ t := mem_Ici.mp (interior_subset ht)
          have ht0 : 0 ≤ t := ht₁.trans ht_ge
          rw [← bianchi5VF_zero_eq_of_mem_lrs1Set5 (hmem t ht0),
            bianchi5VF_zero_eq_invariant_of_mem_lrs1Set5 (hmem t ht0)]
          have hL_le_x : L ≤ γ t 0 := by
            simpa [f, max_eq_right ht_ge] using ciInf_le hf_bdd t
          have hx_le : γ t 0 ≤ γ t₁ 0 := hanti (le_rfl : t₁ ∈ Ici t₁) ht_ge ht_ge
          have h1mx : c ≤ 1 - γ t 0 ^ 2 := by
            have : γ t 0 ^ 2 ≤ max (L ^ 2) (γ t₁ 0 ^ 2) := by
              rcases le_total 0 (γ t 0) with h0 | h0
              · exact (pow_le_pow_left₀ h0 hx_le 2).trans (le_max_right _ _)
              · exact (show γ t 0 ^ 2 ≤ L ^ 2 by nlinarith).trans (le_max_left _ _)
            rcases le_max_iff.mp this with h | h <;> linarith [min_le_left (1 - L ^ 2)
              (1 - γ t₁ 0 ^ 2), min_le_right (1 - L ^ 2) (1 - γ t₁ 0 ^ 2)]
          have hvx : v * γ t 0 - 1 ≤ -(1 - v) := by nlinarith [hle1 t ht_ge, hv.1]
          have hU := lrsInvariant_pos_of_mem_lrs1Set5 (hmem t ht0)
          have hmul : (1 - γ t 0 ^ 2) * (v * γ t 0 - 1) ≤ -(1 - v) * c := by
            have h1 : (1 - γ t 0 ^ 2) * (v * γ t 0 - 1) ≤ c * (v * γ t 0 - 1) :=
              mul_le_mul_of_nonpos_right h1mx (by linarith [hv.2])
            have h2 : c * (v * γ t 0 - 1) ≤ c * -(1 - v) :=
              mul_le_mul_of_nonneg_left hvx hc_pos.le
            linarith
          dsimp [κ]; linarith
      let t_bad : ℝ := max t₁ (t₁ + (γ t₁ 0 + 2) / κ)
      have hle := hlin_anti (b := t_bad) (le_rfl : t₁ ∈ Ici t₁)
        (le_max_left t₁ _) (le_max_left t₁ _)
      have hκ_ge : γ t₁ 0 + 2 ≤ κ * (t_bad - t₁) := by
        rw [mul_comm κ, ← div_le_iff₀ hκ_pos]; linarith [le_max_right t₁ (t₁ + (γ t₁ 0 + 2) / κ)]
      linarith [hneg1 t_bad (le_max_left t₁ _)]
    have hx_lim : Tendsto (fun t ↦ γ t 0) atTop (𝓝 (-1)) := hL_eq ▸ hlimL
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (hx_lim.eventually (Iio_mem_nhds (show (-1 : ℝ) < -3 / 4 by norm_num)))
    let t₃ : ℝ := max t₁ T₂
    have ht₃1 : t₁ ≤ t₃ := le_max_left _ _
    have ht₃0 : 0 ≤ t₃ := ht₁.trans ht₃1
    have hy_le : ∀ t ∈ Ici t₃, γ t 2 ≤ γ t₃ 2 * Real.exp (-3 * (t - t₃)) := by
      refine exp_le_of_deriv_le_mul ((hc 2).mono (Ici_subset_Ici.mpr ht₃0))
        (fun t ht ↦ ((hasDerivWithinAt_lrs1Set5_coords (hγ t (ht₃0.trans ht)).1
          (hmem t (ht₃0.trans ht))).2.1).mono (Ici_subset_Ici.mpr ht₃0)) fun t ht ↦ ?_
      have hx_gt := hneg1 t (ht₃1.trans ht)
      have hx_lt := mem_Iio.mp (hT₂ t ((le_max_right t₁ T₂).trans ht))
      have hy_pos := (hmem t (ht₃0.trans ht)).2.2.1
      have hvx : v * γ t 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hv.1.le (hx_lt.trans (by norm_num)).le
      have hrate : -4 * (v * γ t 0 - 1) * γ t 0 ≤ -3 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hrate hy_pos.le).trans_eq (by ring)
    have hy_lim : Tendsto (fun t ↦ γ t 2) atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun t ↦ γ t₃ 2 * Real.exp (-3 * (t - t₃))) atTop (𝓝 0) := by
        have harg : Tendsto (fun t ↦ -3 * (t - t₃)) atTop atBot := by
          rw [show (fun t : ℝ ↦ -3 * (t - t₃)) = fun t ↦ -(3 * t) + 3 * t₃ by ext t; ring]
          exact (tendsto_neg_atTop_atBot.comp
            (tendsto_id.const_mul_atTop (by norm_num))).atBot_add tendsto_const_nhds
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (γ t₃ 2)
      exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hmem t ht).2.2.1.le⟩)
        (eventually_atTop.mpr ⟨t₃, hy_le⟩) hexp_lim
    refine ⟨hx_lim, hy_lim, fun hv_half ↦ ?_⟩
    have hy_half_le : ∀ t ∈ Ici t₃, γ t 2 ≤ γ t₃ 2 * Real.exp (-4 * (t - t₃)) := by
      refine exp_le_of_deriv_le_mul ((hc 2).mono (Ici_subset_Ici.mpr ht₃0))
        (fun t ht ↦ ((hasDerivWithinAt_lrs1Set5_coords (hγ t (ht₃0.trans ht)).1
          (hmem t (ht₃0.trans ht))).2.1).mono (Ici_subset_Ici.mpr ht₃0)) fun t ht ↦ ?_
      have hx_gt := hneg1 t (ht₃1.trans ht)
      have hx_lt := mem_Iio.mp (hT₂ t ((le_max_right t₁ T₂).trans ht))
      have hy_pos := (hmem t (ht₃0.trans ht)).2.2.1
      rw [hv_half]
      have hrate : -4 * ((1 / 2 : ℝ) * γ t 0 - 1) * γ t 0 ≤ -4 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hrate hy_pos.le).trans_eq (by ring)
    refine ⟨t₃, ht₃0, γ t₃ 2 ^ 2, sq_nonneg _, fun t ht ↦ ?_⟩
    have hx_gt := hneg1 t (ht₃1.trans ht)
    have hx_lt := mem_Iio.mp (hT₂ t ((le_max_right t₁ T₂).trans ht))
    have hU := lrsInvariant_pos_of_mem_lrs1Set5 (hmem t (ht₃0.trans ht))
    rw [lrsInvariant_apply] at hU
    rw [abs_of_pos (by linarith)]
    have h1x : γ t 0 + 1 ≤ 1 - γ t 0 ^ 2 := by nlinarith
    have h1x_lt : 1 - γ t 0 ^ 2 < γ t 2 ^ 2 := by linarith
    have hsq : γ t 2 ^ 2 ≤ γ t₃ 2 ^ 2 * Real.exp (-8 * (t - t₃)) := by
      have hp := pow_le_pow_left₀ (hmem t (ht₃0.trans ht)).2.2.1.le (hy_half_le t ht) 2
      rw [mul_pow, ← Real.exp_nat_mul] at hp
      simpa only [show (2 : ℕ) * (-4 * (t - t₃)) = -8 * (t - t₃) by push_cast; ring] using hp
    have hexp86 : Real.exp (-8 * (t - t₃)) ≤ Real.exp (-6 * (t - t₃)) :=
      Real.exp_le_exp.mpr (by linarith [show 0 ≤ t - t₃ from sub_nonneg.mpr ht])
    nlinarith [sq_nonneg (γ t₃ 2)]

/-- Universal `(Σ₊, N₁) → (-1, 0)` forward convergence on `LRS1Set5` for every `v ∈ (0, 1)`. -/
theorem lrs1Set5_forward_sigmaPlus_n1_tendsto {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hy₀ : γ t₀ ∈ LRS1Set5) :
    Tendsto (fun t ↦ γ t 0) atTop (𝓝 (-1)) ∧ Tendsto (fun t ↦ γ t 2) atTop (𝓝 0) := by
  let γs : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ γ (t₀ + s)
  have hγs : IsSolution5On v γs (Ici 0) := fun s hs ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ t₀ + u) (Ici 0) (Ici t₀) :=
      fun u hu ↦ le_add_of_nonneg_right hu
    have h1 := (hγ (t₀ + s) (hmaps hs)).1.scomp s
      (((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt) hmaps
    exact ⟨h1.congr_deriv (one_smul _ _), (hγ (t₀ + s) (hmaps hs)).2⟩
  obtain ⟨h0, h2, -⟩ := forward_sigmaPlus_n1_rates_zero hv hγs (by simpa [γs] using hy₀)
  have hshift : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  refine ⟨(h0.comp hshift).congr (fun t ↦ by simp [γs]),
    (h2.comp hshift).congr (fun t ↦ by simp [γs])⟩

/-- **Subcritical forward dynamics (`lem:LRS3d` `(i)`, `v ∈ (0, 1 / 2)`)**: every `LRS1Set5`
solution converges in `(Σ₊, N₁)` to `(-1, 0)` while `N₂ = N₃ → +∞` and `ω(γ) = ∅`. -/
theorem lrs1Set5_forward_subcritical {v : ℝ} (hv : v ∈ Ioo 0 (1 / 2)) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hy₀ : γ t₀ ∈ LRS1Set5) :
    Tendsto (fun t ↦ γ t 0) atTop (𝓝 (-1)) ∧
    Tendsto (fun t ↦ γ t 2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ γ t 3) atTop atTop ∧
    Tendsto (fun t ↦ γ t 4) atTop atTop ∧
    ODE.omegaLimitSet γ = ∅ := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  obtain ⟨hx_lim, hy_lim⟩ := lrs1Set5_forward_sigmaPlus_n1_tendsto hv01 hγ hy₀
  have hmem := mem_lrs1Set5_of_isSolution5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀) hγ hy₀
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  have hrate_lim : Tendsto (fun t ↦ -2 * (2 * v * γ t 0 + 1) * γ t 0) atTop
      (𝓝 (2 * (1 - 2 * v))) := by
    have := ((hx_lim.const_mul (2 * v)).add_const 1).const_mul (-2) |>.mul hx_lim
    refine this.congr' (Eventually.of_forall fun t ↦ by ring) |>.trans_eq ?_
    ring
  let α : ℝ := 1 - 2 * v
  have hα_pos : 0 < α := by dsimp [α]; linarith [hv.2]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hrate_lim.eventually (Ioi_mem_nhds (show α < 2 * (1 - 2 * v) by dsimp [α]; linarith)))
  let T := max t₀ T₁
  have hTt₀ : t₀ ≤ T := le_max_left _ _
  have hz_ge : ∀ t ∈ Ici T, γ T 3 * Real.exp (α * (t - T)) ≤ γ t 3 := by
    refine exp_ge_of_deriv_ge_mul ((hc 3).mono (Ici_subset_Ici.mpr hTt₀))
      (fun t ht ↦ ((hasDerivWithinAt_lrs1Set5_coords (hγ t (hTt₀.trans ht)).1
        (hmem t (hTt₀.trans ht))).2.2.1).mono (Ici_subset_Ici.mpr hTt₀)) fun t ht ↦ ?_
    have hrt := mem_Iio.mp (hT₁ t ((le_max_right t₀ T₁).trans ht))
    have hz_pos := (hmem t (hTt₀.trans ht)).2.2.2.2
    exact mul_le_mul_of_nonneg_right hrt.le hz_pos.le
  have hz_top : Tendsto (fun t ↦ γ t 3) atTop atTop := by
    have harg : Tendsto (fun t ↦ α * (t - T)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hα_pos
    have hexp_top : Tendsto (fun t ↦ γ T 3 * Real.exp (α * (t - T))) atTop atTop :=
      (Real.tendsto_exp_atTop.comp harg).const_mul_atTop (hmem T hTt₀).2.2.2.2
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨T, hz_ge⟩) hexp_top
  have hw_top : Tendsto (fun t ↦ γ t 4) atTop atTop :=
    hz_top.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hmem t ht).2.2.2.1⟩)
  have hω_empty : ODE.omegaLimitSet γ = ∅ := by
    ext p
    simp only [ODE.mem_omegaLimitSet_iff, mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨s, -, hs_top, hs_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge t₀).mp hp
    have hp3 : Tendsto (fun k ↦ γ (s k) 3) atTop (𝓝 (p 3)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) 3).tendsto p).comp hs_lim
    exact not_tendsto_nhds_of_tendsto_atTop (hz_top.comp hs_top) (p 3) hp3
  exact ⟨hx_lim, hy_lim, hz_top, hw_top, hω_empty⟩

/-- **Critical forward dynamics (`lem:LRS3d` `(ii)`, `v = 1 / 2`)**: every `LRS1Set5`
solution converges to a point `(-1, 0, 0, c, c) ∈ LRSMinus5` with `c > 0`. -/
theorem lrs1Set5_forward_critical {t₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On (1 / 2) γ (Ici t₀)) (hy₀ : γ t₀ ∈ LRS1Set5) :
    ∃ c > 0,
      let p : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1, 0, 0, c, c]
      p ∈ LRSMinus5 ∧ Tendsto γ atTop (𝓝 p) ∧ ODE.omegaLimitSet γ = {p} := by
  let γs : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ γ (t₀ + s)
  have hγs : IsSolution5On (1 / 2) γs (Ici 0) := fun s hs ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ t₀ + u) (Ici 0) (Ici t₀) :=
      fun u hu ↦ le_add_of_nonneg_right hu
    have h1 := (hγ (t₀ + s) (hmaps hs)).1.scomp s
      (((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt) hmaps
    exact ⟨h1.congr_deriv (one_smul _ _), (hγ (t₀ + s) (hmaps hs)).2⟩
  have hy₀s : γs 0 ∈ LRS1Set5 := by simpa [γs] using hy₀
  have hv_half : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hx_lim, hy_lim, hrate_ex⟩ := forward_sigmaPlus_n1_rates_zero hv_half hγs hy₀s
  obtain ⟨T, hT, C, hC, hrate⟩ := hrate_ex rfl
  have hmem := mem_lrs1Set5_of_isSolution5On (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0) hγs hy₀s
  have hc := continuousOn_euclidean_iff.mp fun s hs ↦ (hγs s hs).1.continuousWithinAt
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hx_lim.eventually (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0)))
  let T₂ := max T T₁
  have hT₂0 : 0 ≤ T₂ := hT.trans (le_max_left _ _)
  have hlog_ex : ∃ L : ℝ, Tendsto (fun s ↦ Real.log (γs s 3)) atTop (𝓝 L) := by
    refine tendsto_of_abs_deriv_le_exp (a := T₂) (K := 4 * C) (α := 6) (by norm_num)
      (by positivity) (((hc 3).mono (Ici_subset_Ici.mpr hT₂0)).log
        fun s hs ↦ (hmem s (hT₂0.trans hs)).2.2.2.2.ne')
      (g' := fun s ↦ -2 * γs s 0 * (γs s 0 + 1)) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hd3 := (hasDerivWithinAt_lrs1Set5_coords (hγs s (hT₂0.trans hs)).1
        (hmem s (hT₂0.trans hs))).2.2.1
      have hz_ne : γs s 3 ≠ 0 := (hmem s (hT₂0.trans hs)).2.2.2.2.ne'
      have hlog := (hd3.mono (Ici_subset_Ici.mpr hT₂0)).log hz_ne
      refine hlog.congr_deriv ?_
      field_simp [hz_ne]
    · have hx_bd := mem_Ioo.mp (hT₁ s ((le_max_right T T₁).trans hs))
      have hx_abs : |γs s 0| ≤ 2 := abs_le.mpr ⟨hx_bd.1.le, by linarith⟩
      have hrt := hrate s ((le_max_left T T₁).trans hs)
      have hexp_le : Real.exp (-6 * (s - T)) ≤ Real.exp (-6 * (s - T₂)) :=
        Real.exp_le_exp.mpr (by linarith [le_max_left T T₁])
      calc |-2 * γs s 0 * (γs s 0 + 1)|
          = 2 * |γs s 0| * |γs s 0 + 1| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two]
        _ ≤ 2 * 2 * (C * Real.exp (-6 * (s - T))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_abs zero_le_two) hrt (abs_nonneg _)
              (by norm_num)
        _ ≤ 4 * C * Real.exp (-6 * (s - T₂)) := by
            rw [show (2 : ℝ) * 2 * (C * Real.exp (-6 * (s - T))) =
              4 * C * Real.exp (-6 * (s - T)) by ring]
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  obtain ⟨L, hL⟩ := hlog_ex
  let c : ℝ := Real.exp L
  have hc_pos : 0 < c := Real.exp_pos L
  have hz_lim_s : Tendsto (fun s ↦ γs s 3) atTop (𝓝 c) :=
    ((Real.continuous_exp.tendsto L).comp hL).congr' (eventually_atTop.mpr ⟨0, fun s hs ↦
      Real.exp_log (hmem s hs).2.2.2.2⟩)
  have hshift : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hx_lim' : Tendsto (fun t ↦ γ t 0) atTop (𝓝 (-1)) :=
    (hx_lim.comp hshift).congr (fun t ↦ by simp [γs])
  have hy_lim' : Tendsto (fun t ↦ γ t 2) atTop (𝓝 0) :=
    (hy_lim.comp hshift).congr (fun t ↦ by simp [γs])
  have hz_lim' : Tendsto (fun t ↦ γ t 3) atTop (𝓝 c) :=
    (hz_lim_s.comp hshift).congr (fun t ↦ by simp [γs])
  have hmem_t := mem_lrs1Set5_of_isSolution5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀) hγ hy₀
  let p : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1, 0, 0, c, c]
  have hp_mem : p ∈ LRSMinus5 :=
    mem_lrsMinus5_iff.mpr ⟨rfl, rfl, rfl, rfl, hc_pos.ne'⟩
  have hp_lim : Tendsto γ atTop (𝓝 p) := by
    have hcomp : γ = fun t ↦ WithLp.toLp 2 (fun i ↦ γ t i) := funext fun _ ↦ rfl
    have hpeq : p = WithLp.toLp 2 (fun i ↦ p i) := rfl
    rw [hcomp, hpeq]
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr ?_)
    intro i
    fin_cases i
    · simpa [p] using hx_lim'
    · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hmem_t t ht).2.1.symm⟩)
    · simpa [p] using hy_lim'
    · simpa [p] using hz_lim'
    · exact hz_lim'.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hmem_t t ht).2.2.2.1⟩)
  exact ⟨c, hc_pos, hp_mem, hp_lim, ODE.omegaLimitSet_eq_singleton_of_tendsto hp_lim⟩

/-- **Supercritical forward dynamics (`lem:LRS3d` `(iii)`, `v ∈ (1 / 2, 1)`)**: every
`LRS1Set5` solution converges to `taubPoint1 = (-1, 0, 0, 0, 0)`. -/
theorem lrs1Set5_forward_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hy₀ : γ t₀ ∈ LRS1Set5) :
    Tendsto γ atTop (𝓝 taubPoint1) ∧ ODE.omegaLimitSet γ = {taubPoint1} := by
  have hv01 : v ∈ Ioo 0 1 := ⟨by linarith [hv.1], hv.2⟩
  obtain ⟨hx_lim, hy_lim⟩ := lrs1Set5_forward_sigmaPlus_n1_tendsto hv01 hγ hy₀
  have hmem := mem_lrs1Set5_of_isSolution5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀) hγ hy₀
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  have hrate_lim : Tendsto (fun t ↦ -2 * (2 * v * γ t 0 + 1) * γ t 0) atTop
      (𝓝 (2 * (1 - 2 * v))) := by
    have := ((hx_lim.const_mul (2 * v)).add_const 1).const_mul (-2) |>.mul hx_lim
    refine this.congr' (Eventually.of_forall fun t ↦ by ring) |>.trans_eq ?_
    ring
  let α : ℝ := 2 * v - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith [hv.1]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hrate_lim.eventually (Iio_mem_nhds (show 2 * (1 - 2 * v) < -α by dsimp [α]; linarith)))
  let T := max t₀ T₁
  have hTt₀ : t₀ ≤ T := le_max_left _ _
  have hz_le : ∀ t ∈ Ici T, γ t 3 ≤ γ T 3 * Real.exp (-α * (t - T)) := by
    refine exp_le_of_deriv_le_mul ((hc 3).mono (Ici_subset_Ici.mpr hTt₀))
      (fun t ht ↦ ((hasDerivWithinAt_lrs1Set5_coords (hγ t (hTt₀.trans ht)).1
        (hmem t (hTt₀.trans ht))).2.2.1).mono (Ici_subset_Ici.mpr hTt₀)) fun t ht ↦ ?_
    have hrt := mem_Iio.mp (hT₁ t ((le_max_right t₀ T₁).trans ht))
    have hz_pos := (hmem t (hTt₀.trans ht)).2.2.2.2
    exact mul_le_mul_of_nonneg_right hrt.le hz_pos.le
  have hz_lim : Tendsto (fun t ↦ γ t 3) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t ↦ γ T 3 * Real.exp (-α * (t - T))) atTop (𝓝 0) := by
      have harg : Tendsto (fun t ↦ -α * (t - T)) atTop atBot := by
        rw [show (fun t : ℝ ↦ -α * (t - T)) = fun t ↦ -(α * t) + α * T by ext t; ring]
        exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα_pos)).atBot_add
          tendsto_const_nhds
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (γ T 3)
    exact squeeze_zero' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hmem t ht).2.2.2.2.le⟩)
      (eventually_atTop.mpr ⟨T, hz_le⟩) hexp_lim
  have hlim : Tendsto γ atTop (𝓝 taubPoint1) := by
    have hcomp : γ = fun t ↦ WithLp.toLp 2 (fun i ↦ γ t i) := funext fun _ ↦ rfl
    have hpeq : taubPoint1 = WithLp.toLp 2 (fun i ↦ taubPoint1 i) := rfl
    rw [hcomp, hpeq]
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr ?_)
    intro i
    fin_cases i
    · simpa [taubPoint1_apply] using hx_lim
    · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hmem t ht).2.1.symm⟩)
    · simpa [taubPoint1_apply] using hy_lim
    · simpa [taubPoint1_apply] using hz_lim
    · exact hz_lim.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hmem t ht).2.2.2.1⟩)
  exact ⟨hlim, ODE.omegaLimitSet_eq_singleton_of_tendsto hlim⟩

end ForwardDynamics

end Papers.arxiv_2603_13104
