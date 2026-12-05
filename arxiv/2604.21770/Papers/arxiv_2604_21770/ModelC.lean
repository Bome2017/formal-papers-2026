module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.FieldEquations

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dynamical Analysis of Model C (`Q = ξ H ρ_f`)

Formalizes Section 3.2.1 and Table 2 (Model C) of Halder et al. (`arXiv:2604.21770v2`) for the
regularized planar system `vfC w α ξ`:

* **Critical-point definitions**: `ptC3 α = (1, 3 / (3 + α))` (`C₃`) and the auxiliary
  equilibrium curve `ptCcurve w α x` arising at `ξ = 3 * (1 + w)` (outside `ξ < 0`).
* **Invariant manifolds, trapping, and boundary exit**: positive invariance of the manifolds
  `x = 1`, `z = 0`, and `z = 1`; positive invariance and global existence/uniqueness on
  `physicalDomain` for `ξ ≤ 0` (`isGlobalForwardODESol_vfC`); local exit for `ξ > 0` and
  `z₀ < 1` (`local_exit_vfC_of_pos`), plus explicit global non-invariance for `w = 0, ξ > 0`.
* **Equilibrium completeness**: for `0 < α, 0 ≤ w, ξ < 0`, the only equilibria of `vfC w α ξ` in
  `physicalDomain` are `C₀(0, 1)`, `C₁(1, 0)`, `C₂(1, 1)`, and `C₃(1, 3 / (3 + α))`.
* **Linearization and point-by-point stability**: exact Jacobian `jacC` (`hasFDerivAt_vfC`),
  eigenvalues and cosmological parameters for `C₀`–`C₃`, and Hurwitz asymptotic stability of
  `C₃` when `ξ < 3 * (1 + w)` (so `C₃` is unconditionally stable on Model C's admissible region
  `α > 0, ξ < 0, w ≥ 0`).
* **Table 2 caption misprint**: records that Appendix Table 2's caption prints `Q = μ H ρ_f` in
  place of `Q = ξ H ρ_f`, while confirming that Table 2's `"Stable"` entry for `C₃` is
  unconditionally sound on Model C's admissible region `α > 0, ξ < 0, w ≥ 0`.
* **No accelerating scaling attractor**: for `0 < α, 0 ≤ w` and arbitrary `ξ : ℝ`, no interior
  point `p ∈ Ioo 0 1 ×ˢ Ioo 0 1` is locally asymptotically stable for `vfC w α ξ`.

## Main declarations

* `ptC3`, `ptCcurve`, `jacC`, `hasFDerivAt_vfC`
* `isPositivelyInvariant_vfC_fst_one`, `isPositivelyInvariant_vfC_snd_zero`,
  `isPositivelyInvariant_vfC_snd_one`, `isGlobalForwardODESol_vfC`, `local_exit_vfC_of_pos`,
  `not_isPositivelyInvariant_vfC_of_pos_of_w_zero`
* `vfC_eq_zero_iff_mem_interior`, `vfC_eq_zero_iff_mem_physicalDomain`
* `not_isLyapunovStableIn_vfC_zero_one`, `not_tendsto_decelerationParam_ptC0`,
  `not_isLyapunovStableIn_vfC_one_zero`, `decelerationParam_ptC1`,
  `not_isLyapunovStableIn_vfC_one_one`, `tendsto_decelerationParam_ptC2`,
  `decelerationParam_ptC3`, `isLocallyAsymptoticallyStable_vfC_ptC3`,
  `isLyapunovStableIn_vfC_ptC3`, `isLocallyAsymptoticallyStable_vfC_ptC3_of_nonpos`
* `not_locallyAttractingIn_physicalDomain_vfC_ptCcurve`,
  `not_isLocallyAsymptoticallyStable_vfC_ptCcurve`, `no_scaling_attractor_vfC`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.2.1 (lines 666–716), Sec. 4 (lines 1007–1015, 1096–1106), and Appendix Table 2
  (`\label{tab:model2-positive-w}`, lines 1357–1376, 1403–1407).

## Formalization notes

- Appendix Table 2 caption (line 1403) misprints Model C as `$Q = \mu H \rho_f$` instead of
  `$Q = \xi H \rho_f$`.
  (Note: Model C explicitly defines its admissible parameter region as `α > 0, ξ < 0` at lines
  681–685, with `w ≥ 0`; on this region `ξ < 3 * (1 + w)` holds automatically, so Table 2's
  `"Stable"` entry for `C₃` at line 1375 is unconditionally sound.)
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 1. Critical Points and Equilibrium Curve -/

/-- Critical point `C₃ = (1, 3 / (3 + α))` of Model C. -/
noncomputable def ptC3 (α : ℝ) : ℝ × ℝ := (1, 3 / (3 + α))

/-- Definitional equality for `ptC3`. -/
theorem ptC3_def (α : ℝ) : ptC3 α = (1, 3 / (3 + α)) := by rfl

@[simp, grind =] theorem ptC3_apply (α : ℝ) : ptC3 α = (1, 3 / (3 + α)) := by rfl

/-- For `0 < α`, the `z`-coordinate of `C₃` lies in `(0, 1)`. -/
theorem ptC3_snd_mem_Ioo {α : ℝ} (hα : 0 < α) : (ptC3 α).2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [ptC3_apply, mem_Ioo]
  refine ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For `0 < α`, `C₃` lies in `physicalDomain`. -/
theorem ptC3_mem_physicalDomain {α : ℝ} (hα : 0 < α) : ptC3 α ∈ physicalDomain :=
  mem_physicalDomain_iff.mpr
    ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self (ptC3_snd_mem_Ioo hα)⟩

/-- Coexistence equilibrium curve
`(x, 3 (1 + w (1 - x)) / (3 (1 + w (1 - x)) + α x))` of Model C when `ξ = 3 * (1 + w)`. -/
noncomputable def ptCcurve (w α x : ℝ) : ℝ × ℝ :=
  (x, 3 * (1 + w * (1 - x)) / (3 * (1 + w * (1 - x)) + α * x))

/-- Definitional equality for `ptCcurve`. -/
theorem ptCcurve_def (w α x : ℝ) :
    ptCcurve w α x = (x, 3 * (1 + w * (1 - x)) / (3 * (1 + w * (1 - x)) + α * x)) := by rfl

@[simp, grind =] theorem ptCcurve_apply (w α x : ℝ) :
    ptCcurve w α x = (x, 3 * (1 + w * (1 - x)) / (3 * (1 + w * (1 - x)) + α * x)) := by rfl

/-- At `x = 1`, `ptCcurve w α 1` coincides with `C₃ = ptC3 α`. -/
theorem ptCcurve_one (w α : ℝ) : ptCcurve w α 1 = ptC3 α := by
  simp [ptCcurve_apply, ptC3_apply]

/-- At `x = 0`, `ptCcurve w α 0` coincides with `C₀ = (0, 1)` whenever `1 + w ≠ 0`. -/
theorem ptCcurve_zero {w : ℝ} (α : ℝ) (hw : 1 + w ≠ 0) : ptCcurve w α 0 = (0, 1) := by
  simp only [ptCcurve_apply, sub_zero, mul_one, mul_zero, add_zero]
  rw [div_self (mul_ne_zero (by norm_num) hw)]

private lemma ptCcurve_den_pos {w α x : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < 3 * (1 + w * (1 - x)) + α * x := by
  have h1 : 0 ≤ w * (1 - x) := mul_nonneg hw (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ α * x := mul_nonneg hα.le hx.1
  linarith

/-- For `0 < α`, `0 ≤ w`, and `x ∈ [0, 1]`, `ptCcurve w α x ∈ physicalDomain`. -/
theorem ptCcurve_mem_physicalDomain {w α x : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hx : x ∈ Icc (0 : ℝ) 1) : ptCcurve w α x ∈ physicalDomain := by
  have hnum : 0 < 3 * (1 + w * (1 - x)) := by
    have : 0 ≤ w * (1 - x) := mul_nonneg hw (sub_nonneg.mpr hx.2)
    linarith
  have hden : 0 < 3 * (1 + w * (1 - x)) + α * x := ptCcurve_den_pos hα hw hx
  have hαx : 0 ≤ α * x := mul_nonneg hα.le hx.1
  exact mem_physicalDomain_iff.mpr ⟨hx,
    (div_pos hnum hden).le, (div_le_one hden).mpr (by linarith)⟩

/-- For `0 < α`, `0 ≤ w`, and `x ∈ (0, 1)`, `ptCcurve w α x` lies in `Ioo 0 1 ×ˢ Ioo 0 1`. -/
theorem ptCcurve_mem_interior {w α x : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hx : x ∈ Ioo (0 : ℝ) 1) : ptCcurve w α x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hnum : 0 < 3 * (1 + w * (1 - x)) := by
    have : 0 ≤ w * (1 - x) := mul_nonneg hw (sub_nonneg.mpr hx.2.le)
    linarith
  have hden : 0 < 3 * (1 + w * (1 - x)) + α * x :=
    ptCcurve_den_pos hα hw (Ioo_subset_Icc_self hx)
  have hαx : 0 < α * x := mul_pos hα hx.1
  exact ⟨hx, div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-! ### 2. Invariant Manifolds, Positive Invariance (`ξ ≤ 0`), and Boundary Exit (`ξ > 0`) -/

/-- `vfC` is tangent to the boundary line `x = 1`. -/
theorem vfC_fst_one (w α ξ z : ℝ) : (vfC w α ξ (1, z)).1 = 0 := by
  simp [vfC_apply]

/-- `vfC` is tangent to the boundary line `z = 0`. -/
theorem vfC_snd_zero (w α ξ x : ℝ) : (vfC w α ξ (x, 0)).2 = 0 := by
  simp [vfC_apply]

/-- `vfC` is tangent to the boundary line `z = 1`. -/
theorem vfC_snd_one (w α ξ x : ℝ) : (vfC w α ξ (x, 1)).2 = 0 := by
  simp [vfC_apply]

/-- Along `x = 0`, the horizontal drift of `vfC` equals `-ξ * (1 - z)`. -/
theorem vfC_fst_zero (w α ξ z : ℝ) : (vfC w α ξ (0, z)).1 = -ξ * (1 - z) := by
  simp [vfC_apply]

/-- For `ξ ≤ 0` and `z ≤ 1`, the boundary drift along `x = 0` points weakly inward. -/
theorem vfC_fst_zero_nonneg {ξ z : ℝ} (w α : ℝ) (hξ : ξ ≤ 0) (hz : z ≤ 1) :
    0 ≤ (vfC w α ξ (0, z)).1 := by
  rw [vfC_fst_zero]
  exact mul_nonneg (neg_nonneg.mpr hξ) (sub_nonneg.mpr hz)

/-- For `ξ < 0` and `z < 1`, the boundary drift along `x = 0` points strictly inward. -/
theorem vfC_fst_zero_pos {ξ z : ℝ} (w α : ℝ) (hξ : ξ < 0) (hz : z < 1) :
    0 < (vfC w α ξ (0, z)).1 := by
  rw [vfC_fst_zero]
  exact mul_pos (neg_pos.mpr hξ) (sub_pos.mpr hz)

private lemma zero_of_hasDerivWithinAt_mul_factor {u g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (g s * u s) (Icc 0 T) s)
    (hu0 : u 0 = 0) : ∀ t ∈ Icc 0 T, u t = 0 := fun t ht ↦ by
  have hge := nonneg_of_hasDerivWithinAt_mul_factor hg hu (le_of_eq hu0.symm) t ht
  have hle := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ -u s) hg
    (fun s hs ↦ ((hu s hs).neg).congr_deriv (by ring)) (by linarith) t ht
  linarith

private lemma isPositivelyInvariant_vfC_of_mul_factor (w α ξ : ℝ) {S : Set (ℝ × ℝ)}
    (ϕ : ℝ × ℝ → ℝ) (hϕ : ∀ q, q ∈ S ↔ ϕ q = 0) (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hderiv : ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfC w α ξ) univ (x 0) x →
      ∀ t ≥ 0, ∀ s ∈ Icc 0 t,
        HasDerivWithinAt (fun r ↦ ϕ (x r)) (g (x s) * ϕ (x s)) (Icc 0 t) s) :
    ODE.IsPositivelyInvariant (vfC w α ξ) S := by
  intro x hx hx0 t ht
  rw [hϕ]
  exact zero_of_hasDerivWithinAt_mul_factor
    (hg.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
    (hderiv x hx t ht) ((hϕ (x 0)).mp hx0) t ⟨ht, le_rfl⟩

/-- The manifold `x = 1` is positively invariant under `vfC`. -/
theorem isPositivelyInvariant_vfC_fst_one (w α ξ : ℝ) :
    ODE.IsPositivelyInvariant (vfC w α ξ) {p : ℝ × ℝ | p.1 = 1} :=
  isPositivelyInvariant_vfC_of_mul_factor w α ξ (fun q ↦ 1 - q.1)
    (fun q ↦ ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩)
    (fun q ↦ -(-ξ * (1 - q.2) + 3 * w * q.1 * (1 - q.2) + α * q.1 * q.2)) (by fun_prop)
    (fun x hx t _ s hs ↦ by
      have hxs : HasDerivWithinAt x (vfC w α ξ (x s)) (Icc 0 t) s :=
        (hx.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
      exact ((hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)).sub hd).congr_deriv (by
        simp [vfC_apply]; ring))

/-- The manifold `z = 0` is positively invariant under `vfC`. -/
theorem isPositivelyInvariant_vfC_snd_zero (w α ξ : ℝ) :
    ODE.IsPositivelyInvariant (vfC w α ξ) {p : ℝ × ℝ | p.2 = 0} :=
  isPositivelyInvariant_vfC_of_mul_factor w α ξ (fun q ↦ q.2)
    (fun _ ↦ Iff.rfl)
    (fun q ↦ (3 / 2) * (1 - q.2) * ((1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3))
    (by fun_prop)
    (fun x hx t _ s hs ↦ by
      have hxs : HasDerivWithinAt x (vfC w α ξ (x s)) (Icc 0 t) s :=
        (hx.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
      exact hd.congr_deriv (by simp [vfC_apply]; ring))

/-- The manifold `z = 1` is positively invariant under `vfC`. -/
theorem isPositivelyInvariant_vfC_snd_one (w α ξ : ℝ) :
    ODE.IsPositivelyInvariant (vfC w α ξ) {p : ℝ × ℝ | p.2 = 1} :=
  isPositivelyInvariant_vfC_of_mul_factor w α ξ (fun q ↦ 1 - q.2)
    (fun q ↦ ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩)
    (fun q ↦ -((3 / 2) * q.2 * ((1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3)))
    (by fun_prop)
    (fun x hx t _ s hs ↦ by
      have hxs : HasDerivWithinAt x (vfC w α ξ (x s)) (Icc 0 t) s :=
        (hx.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
      exact ((hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)).sub hd).congr_deriv (by
        simp [vfC_apply]; ring))

/-- For `ξ ≤ 0`, `physicalDomain` is positively invariant under `vfC w α ξ`, and every initial
state `p₀ ∈ physicalDomain` admits a unique global forward solution remaining in `physicalDomain`.
Valid even for `ξ = 0` and arbitrary `(w, α)`. -/
theorem isGlobalForwardODESol_vfC (w α : ℝ) {ξ : ℝ} (hξ : ξ ≤ 0) :
    ODE.IsPositivelyInvariant (vfC w α ξ) physicalDomain ∧
      ∀ p₀ ∈ physicalDomain, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (vfC w α ξ) physicalDomain p₀ x ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfC w α ξ) physicalDomain p₀ y →
          EqOn y x (Ici 0) := by
  refine isGlobalForwardODESol_of_physicalDomain_trap (locallyLipschitzOn_vfC w α ξ)
    fun T _ p₀ hp₀ x hx ↦ ?_
  have hp₀_mem := mem_physicalDomain_iff.mp hp₀
  have hz_mem : ∀ t ∈ Icc 0 T, (x t).2 ∈ Icc 0 1 :=
    z_mem_Icc_of_regZ (w := w) (α := α) (fun _ ↦ by rw [vfC_def]) hx
      (hx.apply_zero ▸ hp₀_mem.2)
  have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hx_le1 : ∀ t ∈ Icc 0 T, (x t).1 ≤ 1 := fun t ht ↦ by
    have hnn := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).1)
      (g := fun s ↦
        -(-ξ * (1 - (x s).2) + 3 * w * (x s).1 * (1 - (x s).2) + α * (x s).1 * (x s).2))
      ((by fun_prop : Continuous fun q : ℝ × ℝ ↦
        -(-ξ * (1 - q.2) + 3 * w * q.1 * (1 - q.2) + α * q.1 * q.2)).comp_continuousOn
          hx.continuousOn)
      (fun s hs ↦ by
        have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt hs)
        exact ((hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub hd).congr_deriv (by
          simp [vfC_apply]; ring))
      (by rw [hx.apply_zero]; linarith [hp₀_mem.1.2]) t ht
    linarith
  have hx_ge0 : ∀ t ∈ Icc 0 T, 0 ≤ (x t).1 := fun t ht ↦ by
    have hle := le_bound_of_hasDerivWithinAt_le_mul_sub (u := fun s ↦ -(x s).1)
      (u' := fun s ↦ -(vfC w α ξ (x s)).1) (B := 0) (M := 1) (K := 2 * (3 * |w| + |α|))
      zero_lt_one hx1_cont.neg
      (fun s hs ↦ by
        have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt_Ici hs)
        exact hd.neg)
      (by rw [hx.apply_zero]; linarith [hp₀_mem.1.1])
      (fun s hs hmem ↦ by
        have hz_s := hz_mem s (Ico_subset_Icc_self hs)
        have h1x_nn : 0 ≤ 1 - (x s).1 := by linarith [hx_le1 s (Ico_subset_Icc_self hs)]
        have h1x_le : 1 - (x s).1 ≤ 2 := by linarith [hmem.2]
        have h1z_nn : 0 ≤ 1 - (x s).2 := sub_nonneg.mpr hz_s.2
        have h1z_le : 1 - (x s).2 ≤ 1 := by linarith [hz_s.1]
        have hx_nn : 0 ≤ -(x s).1 := hmem.1
        have hsplit : -(vfC w α ξ (x s)).1 = (1 - (x s).1) * ξ * (1 - (x s).2) +
            (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2) * (-(x s).1) := by
          simp [vfC_apply]; ring
        have hterm1 : (1 - (x s).1) * ξ * (1 - (x s).2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1x_nn hξ) h1z_nn
        have hw_bd : w * (1 - (x s).2) ≤ |w| :=
          (mul_le_mul_of_nonneg_right (le_abs_self w) h1z_nn).trans
            (mul_le_of_le_one_right (abs_nonneg w) h1z_le)
        have hα_bd : α * (x s).2 ≤ |α| :=
          (mul_le_mul_of_nonneg_right (le_abs_self α) hz_s.1).trans
            (mul_le_of_le_one_right (abs_nonneg α) hz_s.2)
        have hcoef : (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2) ≤
            2 * (3 * |w| + |α|) := by
          have h3 : 3 * w * (1 - (x s).2) + α * (x s).2 ≤ 3 * |w| + |α| := by linarith
          calc (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2)
              ≤ (1 - (x s).1) * (3 * |w| + |α|) := mul_le_mul_of_nonneg_left h3 h1x_nn
            _ ≤ 2 * (3 * |w| + |α|) := mul_le_mul_of_nonneg_right h1x_le (by positivity)
        have hterm2 : (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2) * (-(x s).1) ≤
            2 * (3 * |w| + |α|) * (-(x s).1 - 0) := by
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_right hcoef hx_nn
        linarith) t ht
    linarith
  exact fun t ht ↦ mem_physicalDomain_iff.mpr ⟨⟨hx_ge0 t ht, hx_le1 t ht⟩, hz_mem t ht⟩

/-- Local boundary exit from `physicalDomain` at `(0, z₀)` (`z₀ < 1`) when `ξ > 0`. -/
theorem local_exit_vfC_of_pos (w α : ℝ) {ξ z₀ : ℝ} (hξ : 0 < ξ) (hz₀ : z₀ < 1) :
    ∃ T > 0, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (vfC w α ξ) univ (0, z₀) T x ∧ x T ∉ physicalDomain :=
  local_exit_of_fst_zero_neg (contDiff_vfC w α ξ) rfl
    (by rw [vfC_fst_zero]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hξ) (sub_pos.mpr hz₀))

/-- For `w = 0` and `ξ > 0`, `physicalDomain` is not positively invariant under `vfC 0 α ξ`,
witnessed by the explicit global trajectory `t ↦ (1 - Real.exp (ξ * t), 0)`. -/
theorem not_isPositivelyInvariant_vfC_of_pos_of_w_zero (α : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ¬ ODE.IsPositivelyInvariant (vfC 0 α ξ) physicalDomain := by
  intro hinv
  let x : ℝ → ℝ × ℝ := fun t ↦ (1 - Real.exp (ξ * t), 0)
  have hx_sol : ODE.IsGlobalForwardODESol (vfC 0 α ξ) univ (x 0) x := by
    rw [ODE.isGlobalForwardODESol_univ_iff]
    refine ⟨continuousOn_iff_continuous_domRestrict.mpr (by fun_prop), rfl, fun t _ ↦ ?_⟩
    have he : HasDerivAt (fun s ↦ 1 - Real.exp (ξ * s)) (-(Real.exp (ξ * t) * ξ)) t := by
      have hlin : HasDerivAt (fun s ↦ ξ * s) ξ t := by
        simpa using (hasDerivAt_id t).const_mul ξ
      exact ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
    have hp := (he.prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt (s := Ici 0)
    refine hp.congr_deriv ?_
    ext <;> simp [x, vfC_apply]
  have hx0 : x 0 ∈ physicalDomain := by
    simp only [x, mul_zero, Real.exp_zero, sub_self]
    exact mem_physicalDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have h1 := mem_physicalDomain_iff.mp (hinv x hx_sol hx0 1 zero_le_one)
  have hexp : 1 < Real.exp (ξ * 1) := by simpa using Real.one_lt_exp_iff.mpr hξ
  dsimp [x] at h1
  linarith [h1.1.1]

/-! ### 3. Equilibria and Completeness in `physicalDomain` -/

/-- `C₀(0, 1)` is an equilibrium of `vfC w α ξ` for all parameters. -/
theorem vfC_zero_one_eq_zero (w α ξ : ℝ) : vfC w α ξ (0, 1) = 0 := by
  ext <;> simp [vfC_apply]

/-- `C₁(1, 0)` is an equilibrium of `vfC w α ξ` for all parameters. -/
theorem vfC_one_zero_eq_zero (w α ξ : ℝ) : vfC w α ξ (1, 0) = 0 := by
  ext <;> simp [vfC_apply]

/-- `C₂(1, 1)` is an equilibrium of `vfC w α ξ` for all parameters. -/
theorem vfC_one_one_eq_zero (w α ξ : ℝ) : vfC w α ξ (1, 1) = 0 := by
  ext <;> simp [vfC_apply]

/-- `C₃ = ptC3 α` is an equilibrium of `vfC w α ξ` whenever `3 + α ≠ 0`. -/
theorem vfC_ptC3_eq_zero (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (ξ : ℝ) :
    vfC w α ξ (ptC3 α) = 0 := by
  ext
  · simp [ptC3_apply, vfC_apply]
  · simp only [ptC3_apply, vfC_apply, sub_self, mul_zero, add_zero, one_mul, Prod.snd_zero]
    rw [mul_eq_zero]; right; field_simp [h3α]; ring

/-- At the critical interaction parameter `ξ = 3 * (1 + w)`, every point on `ptCcurve w α x`
(with nonvanishing denominator) is an equilibrium of `vfC w α (3 * (1 + w))`. -/
theorem vfC_ptCcurve_eq_zero {w α x : ℝ} (hden : 3 * (1 + w * (1 - x)) + α * x ≠ 0) :
    vfC w α (3 * (1 + w)) (ptCcurve w α x) = 0 := by
  let A : ℝ := 3 * (1 + w * (1 - x))
  let D : ℝ := A + α * x
  have hD : D ≠ 0 := hden
  have h1z : 1 - A / D = α * x / D := by
    rw [one_sub_div hD]; dsimp [D, A]; ring
  ext <;> simp only [vfC_apply, ptCcurve_apply, Prod.fst_zero, Prod.snd_zero]
  · change (1 - x) * (-(3 * (1 + w)) * (1 - A / D) + 3 * w * x * (1 - A / D) +
      α * x * (A / D)) = 0
    rw [h1z]
    have hbr : -(3 * (1 + w)) * (α * x / D) + 3 * w * x * (α * x / D) + α * x * (A / D) = 0 := by
      dsimp [A]; field_simp [hD]; ring
    rw [hbr, mul_zero]
  · change 3 / 2 * (A / D) * (1 - A / D) *
      ((1 + w * (1 - x)) * (1 - A / D) - α * x * (A / D) / 3) = 0
    rw [h1z]
    have hbr : (1 + w * (1 - x)) * (α * x / D) - α * x * (A / D) / 3 = 0 := by
      dsimp [A]; field_simp [hD]; ring
    rw [hbr, mul_zero]

/-- Exact characterization of interior equilibria of `vfC w α ξ` in `Ioo 0 1 ×ˢ Ioo 0 1` for
arbitrary `ξ : ℝ` (`0 < α`, `0 ≤ w`). -/
theorem vfC_eq_zero_iff_mem_interior {w α ξ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    vfC w α ξ p = 0 ↔ ξ = 3 * (1 + w) ∧ p = ptCcurve w α p.1 := by
  have hx1 : p.1 ≠ 1 := hp.1.2.ne
  have hz0 : p.2 ≠ 0 := hp.2.1.ne'
  have hz1 : p.2 ≠ 1 := hp.2.2.ne
  have h1x : 1 - p.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hden : 3 * (1 + w * (1 - p.1)) + α * p.1 ≠ 0 :=
    (ptCcurve_den_pos hα hw (Ioo_subset_Icc_self hp.1)).ne'
  constructor
  · intro h0
    have hf1 : (vfC w α ξ p).1 = 0 := congrArg Prod.fst h0
    have hf2 : (vfC w α ξ p).2 = 0 := congrArg Prod.snd h0
    simp only [vfC_apply, mul_eq_zero, h1x, false_or] at hf1
    have hpre : (3 / 2 : ℝ) * p.2 * (1 - p.2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hz0) h1z
    simp only [vfC_apply, mul_eq_zero, hpre, false_or] at hf2
    have hαxz : α * p.1 * p.2 = 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by linarith
    have hξ_mul : (3 * (1 + w) - ξ) * (1 - p.2) = 0 := by linarith
    have hξ : ξ = 3 * (1 + w) := by
      rcases mul_eq_zero.mp hξ_mul with h | h
      · linarith
      · exact False.elim (h1z h)
    have hp2 : p.2 = 3 * (1 + w * (1 - p.1)) / (3 * (1 + w * (1 - p.1)) + α * p.1) := by
      refine (eq_div_iff hden).mpr ?_
      linarith
    exact ⟨hξ, Prod.ext rfl hp2⟩
  · rintro ⟨rfl, hp_eq⟩
    conv_lhs => rw [hp_eq]
    exact vfC_ptCcurve_eq_zero hden

/-- **Completeness of Model C equilibria**: for `0 < α`, `0 ≤ w`, and `ξ < 0`, the only equilibria
of `vfC w α ξ` in `physicalDomain` are `C₀(0, 1)`, `C₁(1, 0)`, `C₂(1, 1)`, and `C₃ = ptC3 α`. -/
theorem vfC_eq_zero_iff_mem_physicalDomain {w α ξ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hξ : ξ < 0)
    {p : ℝ × ℝ} (hp : p ∈ physicalDomain) :
    vfC w α ξ p = 0 ↔ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) ∨ p = ptC3 α := by
  constructor
  · intro h0
    have hp_mem := mem_physicalDomain_iff.mp hp
    have hf1 : (vfC w α ξ p).1 = 0 := congrArg Prod.fst h0
    have hf2 : (vfC w α ξ p).2 = 0 := congrArg Prod.snd h0
    simp only [vfC_apply] at hf1 hf2
    rcases mul_eq_zero.mp hf2 with hz_fac | hz_br
    · rcases mul_eq_zero.mp hz_fac with h32z | h1z
      · have hz0 : p.2 = 0 := by
          rcases mul_eq_zero.mp h32z with h | h
          · norm_num at h
          · exact h
        rw [hz0] at hf1
        simp only [sub_zero, mul_one, mul_zero, add_zero, mul_eq_zero] at hf1
        rcases hf1 with h1x | hlin
        · right; left; exact Prod.ext (by linarith) hz0
        · have : 0 ≤ 3 * w * p.1 := mul_nonneg (mul_nonneg (by norm_num) hw) hp_mem.1.1
          linarith
      · have hz1 : p.2 = 1 := by linarith
        rw [hz1] at hf1
        simp only [sub_self, mul_zero, zero_add, mul_one, mul_eq_zero] at hf1
        rcases hf1 with h1x | hαx
        · right; right; left; exact Prod.ext (by linarith) hz1
        · rcases hαx with h | hx0
          · linarith
          · left; exact Prod.ext hx0 hz1
    · by_cases hx1 : p.1 = 1
      · have hp2 : p.2 = 3 / (3 + α) := by
          rw [hx1] at hz_br
          refine (eq_div_iff (by linarith)).mpr ?_
          linarith
        right; right; right; exact Prod.ext hx1 hp2
      · have h1x : 1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
        have hlin : -ξ * (1 - p.2) + 3 * w * p.1 * (1 - p.2) + α * p.1 * p.2 = 0 :=
          (mul_eq_zero.mp hf1).resolve_left h1x
        have hαxz : α * p.1 * p.2 = 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by linarith
        have hξ_mul : (3 * (1 + w) - ξ) * (1 - p.2) = 0 := by linarith
        have hpos : 0 < 3 * (1 + w) - ξ := by linarith
        have hz1 : p.2 = 1 := by
          rcases mul_eq_zero.mp hξ_mul with h | h
          · linarith
          · linarith
        rw [hz1] at hαxz
        have hαx : α * p.1 = 0 := by linarith
        have hx0 : p.1 = 0 := (mul_eq_zero.mp hαx).resolve_left hα.ne'
        left; exact Prod.ext hx0 hz1
  · rintro (rfl | rfl | rfl | rfl)
    · exact vfC_zero_one_eq_zero w α ξ
    · exact vfC_one_zero_eq_zero w α ξ
    · exact vfC_one_one_eq_zero w α ξ
    · exact vfC_ptC3_eq_zero w (by linarith) ξ

/-! ### 4. Jacobian Matrix and Fréchet Differentiability -/

/-- Exact `2 × 2` Jacobian matrix of `vfC w α ξ` at `p : ℝ × ℝ`. -/
noncomputable def jacC (w α ξ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    ((ξ + 3 * w * (1 - 2 * p.1)) * (1 - p.2) + α * (1 - 2 * p.1) * p.2)
    ((1 - p.1) * (ξ + (α - 3 * w) * p.1))
    ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
    ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
      p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3)))

/-- Definitional equality for `jacC`. -/
theorem jacC_def (w α ξ : ℝ) (p : ℝ × ℝ) :
    jacC w α ξ p =
      mat2
        ((ξ + 3 * w * (1 - 2 * p.1)) * (1 - p.2) + α * (1 - 2 * p.1) * p.2)
        ((1 - p.1) * (ξ + (α - 3 * w) * p.1))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

@[simp, grind =] theorem jacC_apply (w α ξ : ℝ) (p : ℝ × ℝ) :
    jacC w α ξ p =
      mat2
        ((ξ + 3 * w * (1 - 2 * p.1)) * (1 - p.2) + α * (1 - 2 * p.1) * p.2)
        ((1 - p.1) * (ξ + (α - 3 * w) * p.1))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

/-- Exact Fréchet derivative of `vfC w α ξ` at any point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_vfC (w α ξ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vfC w α ξ) (ODE.prodMatrixCLM (jacC w α ξ p)) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    convert (hasFDerivAt_const (1 : ℝ) p).sub hx using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
  have hg : HasFDerivAt
      (fun q : ℝ × ℝ ↦ -ξ * (1 - q.2) + 3 * w * q.1 * (1 - q.2) + α * q.1 * q.2)
      ((3 * w * (1 - p.2) + α * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ξ + (α - 3 * w) * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := ((hasFDerivAt_const (1 : ℝ) p).sub hz).const_mul (-ξ)
    have hb := (hx.const_mul (3 * w)).mul ((hasFDerivAt_const (1 : ℝ) p).sub hz)
    have hc := (hx.const_mul α).mul hz
    convert (ha.add hb).add hc using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (vfC w α ξ q).1)
      (((ξ + 3 * w * (1 - 2 * p.1)) * (1 - p.2) + α * (1 - 2 * p.1) * p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - p.1) * (ξ + (α - 3 * w) * p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfun : (fun q : ℝ × ℝ ↦ (vfC w α ξ q).1) =
        fun q ↦ (1 - q.1) * (-ξ * (1 - q.2) + 3 * w * q.1 * (1 - q.2) + α * q.1 * q.2) := by
      ext q; simp [vfC_apply]
    rw [hfun]
    convert h1.mul hg using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (vfC w α ξ q).2)
      (((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa only [vfC_def] using hasFDerivAt_regZ w α p
  have hvf : vfC w α ξ = fun q ↦ ((vfC w α ξ q).1, (vfC w α ξ q).2) := by ext q <;> rfl
  rw [hvf]
  exact hasFDerivAt_prod_of_clm hf1 hf2

private lemma charpoly_mat2_of_triangular {a b c d : ℝ} (h : b = 0 ∨ c = 0) (μ : ℂ) :
    ((mat2 a b c d).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (a : ℂ) ∨ μ = (d : ℂ) :=
  eval_charpoly_finTwo_eq_iff_of_sum_prod
    (by rw [mat2_trace, Complex.ofReal_add])
    (by
      rw [mat2_det]
      rcases h with rfl | rfl <;> simp [Complex.ofReal_mul])
    μ

/-! ### 5. Point-by-Point Analysis (`C₀`–`C₃`) and Auxiliary Curve -/

/-- Jacobian of `vfC` at `C₀(0, 1)`. -/
theorem jacC_zero_one (w α ξ : ℝ) : jacC w α ξ (0, 1) = mat2 α ξ 0 0 := by
  simp [jacC_apply]

/-- Eigenvalues of `vfC` at `C₀(0, 1)` are `(α, 0)`. -/
theorem charpoly_vfC_zero_one (w α ξ : ℝ) (μ : ℂ) :
    ((jacC w α ξ (0, 1)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (α : ℂ) ∨ μ = 0 := by
  rw [jacC_zero_one]
  exact (charpoly_mat2_of_triangular (Or.inr rfl) μ).trans (by simp)

/-- `C₀(0, 1)` is not Lyapunov stable in `physicalDomain` when `α > 0`. -/
theorem not_isLyapunovStableIn_vfC_zero_one (w ξ : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfC w α ξ) physicalDomain (0, 1) :=
  not_isLyapunovStableIn_of_logistic_z_one hα fun x ↦
    Prod.ext (by simp [vfC_apply]; ring) (by simp [vfC_apply])

/-- `C₀(0, 1)` is not Lyapunov stable (unconstrained) when `α > 0`. -/
theorem not_isLyapunovStable_vfC_zero_one (w ξ : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStable (vfC w α ξ) (0, 1) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_physicalDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩)
    (not_isLyapunovStableIn_vfC_zero_one w ξ hα)

/-- At `C₀(0, 1)`, the deceleration parameter `q` has no finite limit along the interior
`Ioo 0 1 ×ˢ Ioo 0 1` when `α > 0` (`q` is undetermined). -/
theorem not_tendsto_decelerationParam_ptC0 {w α : ℝ} (hα : 0 < α) (L : ℝ) :
    ¬ Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 1)) (𝓝 L) :=
  not_tendsto_decelerationParam_at_zero_one hα L

/-- Jacobian of `vfC` at `C₁(1, 0)`. -/
theorem jacC_one_zero (w α ξ : ℝ) :
    jacC w α ξ (1, 0) = mat2 (ξ - 3 * w) 0 0 (3 / 2) := by
  simp [jacC_apply]; ring_nf

/-- Eigenvalues of `vfC` at `C₁(1, 0)` are `(ξ - 3 * w, 3 / 2)`. -/
theorem charpoly_vfC_one_zero (w α ξ : ℝ) (μ : ℂ) :
    ((jacC w α ξ (1, 0)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((ξ - 3 * w : ℝ) : ℂ) ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  rw [jacC_one_zero]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- At `C₁(1, 0)`, the deceleration parameter equals `1 / 2` (decelerating). -/
theorem decelerationParam_ptC1 (w α : ℝ) : decelerationParam w α 1 0 = 1 / 2 := by
  simp [decelerationParam_apply]

/-- When `ξ < 3 * w`, `C₁(1, 0)` is a hyperbolic saddle (`det < 0`). -/
theorem jacC_one_zero_det_neg {w ξ : ℝ} (α : ℝ) (h : ξ < 3 * w) :
    (jacC w α ξ (1, 0)).det < 0 := by
  rw [jacC_one_zero, mat2_det]
  linarith

/-- `C₁(1, 0)` is not Lyapunov stable in `physicalDomain` for any `(w, α, ξ)`. -/
theorem not_isLyapunovStableIn_vfC_one_zero (w α ξ : ℝ) :
    ¬ ODE.IsLyapunovStableIn (vfC w α ξ) physicalDomain (1, 0) :=
  not_isLyapunovStableIn_of_z_pos (w := w) (α := α) (contDiff_vfC w α ξ)
    (fun _ ↦ by rw [vfC_def]) ⟨zero_le_one, le_rfl⟩ (by norm_num)

/-- `C₁(1, 0)` is not Lyapunov stable (unconstrained) for any `(w, α, ξ)`. -/
theorem not_isLyapunovStable_vfC_one_zero (w α ξ : ℝ) :
    ¬ ODE.IsLyapunovStable (vfC w α ξ) (1, 0) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_physicalDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, le_rfl, zero_le_one⟩)
    (not_isLyapunovStableIn_vfC_one_zero w α ξ)

/-- Jacobian of `vfC` at `C₂(1, 1)`. -/
theorem jacC_one_one (w α ξ : ℝ) :
    jacC w α ξ (1, 1) = mat2 (-α) 0 0 (α / 2) := by
  simp [jacC_apply]; ring_nf

/-- Eigenvalues of `vfC` at `C₂(1, 1)` are `(-α, α / 2)`. -/
theorem charpoly_vfC_one_one (w α ξ : ℝ) (μ : ℂ) :
    ((jacC w α ξ (1, 1)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-α : ℝ) : ℂ) ∨ μ = ((α / 2 : ℝ) : ℂ) := by
  rw [jacC_one_one]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- For `α > 0`, `C₂(1, 1)` is a hyperbolic saddle (`det < 0`). -/
theorem jacC_one_one_det_neg (w ξ : ℝ) {α : ℝ} (hα : 0 < α) :
    (jacC w α ξ (1, 1)).det < 0 := by
  rw [jacC_one_one, mat2_det, zero_mul, sub_zero]
  nlinarith [sq_pos_of_pos hα]

/-- `C₂(1, 1)` is not Lyapunov stable in `physicalDomain` when `α > 0`. -/
theorem not_isLyapunovStableIn_vfC_one_one (w ξ : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfC w α ξ) physicalDomain (1, 1) :=
  not_isLyapunovStableIn_of_one_sub_z_pos (w := w) (α := α) (contDiff_vfC w α ξ)
    (fun _ ↦ by rw [vfC_def]) ⟨zero_le_one, le_rfl⟩ (by linarith)

/-- `C₂(1, 1)` is not Lyapunov stable (unconstrained) when `α > 0`. -/
theorem not_isLyapunovStable_vfC_one_one (w ξ : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStable (vfC w α ξ) (1, 1) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_physicalDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩)
    (not_isLyapunovStableIn_vfC_one_one w ξ hα)

/-- At `C₂(1, 1)`, `q → -∞` along `{p | p.2 < 1}` when `α > 0`. -/
theorem tendsto_decelerationParam_ptC2 {w α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] (1, 1)) atBot :=
  tendsto_decelerationParam_at_one_pos hα one_pos

/-- Jacobian of `vfC` at `C₃ = ptC3 α` whenever `3 + α ≠ 0`. -/
theorem jacC_ptC3 (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (ξ : ℝ) :
    jacC w α ξ (ptC3 α) =
      mat2 (α * (ξ - 3 * w - 3) / (3 + α)) 0
        ((3 / 2) * (3 / (3 + α)) * (1 - 3 / (3 + α)) *
          (-w * (1 - 3 / (3 + α)) - α * (3 / (3 + α)) / 3))
        (-3 * α / (2 * (3 + α))) := by
  simp only [jacC_apply, ptC3_apply]
  congr 1
  · field_simp [h3α]; ring
  · ring
  · field_simp [h3α]; ring

/-- Eigenvalues of `vfC` at `C₃ = ptC3 α` are
`(α * (ξ - 3 * w - 3) / (3 + α), -3 * α / (2 * (3 + α)))`. -/
theorem charpoly_vfC_ptC3 (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (ξ : ℝ) (μ : ℂ) :
    ((jacC w α ξ (ptC3 α)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((α * (ξ - 3 * w - 3) / (3 + α) : ℝ) : ℂ) ∨
        μ = ((-3 * α / (2 * (3 + α)) : ℝ) : ℂ) := by
  rw [jacC_ptC3 w h3α ξ]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- At `C₃ = ptC3 α` (`α > 0`), the deceleration parameter equals `-1` (de Sitter acceleration). -/
theorem decelerationParam_ptC3 (w : ℝ) {α : ℝ} (hα : 0 < α) :
    decelerationParam w α (ptC3 α).1 (ptC3 α).2 = -1 := by
  have hz := ptC3_snd_mem_Ioo hα
  exact (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp
    (by simpa [vfC_def] using congrArg Prod.snd (vfC_ptC3_eq_zero w (by linarith) 0))

/-- For `α > 0` and `ξ < 3 * (1 + w)`, `C₃ = ptC3 α` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_vfC_ptC3 {w α ξ : ℝ} (hα : 0 < α) (hξ : ξ < 3 * (1 + w)) :
    ODE.IsLocallyAsymptoticallyStable (vfC w α ξ) (ptC3 α) := by
  have h3α : 0 < 3 + α := by linarith
  have hM := jacC_ptC3 w h3α.ne' ξ
  have heig1 : α * (ξ - 3 * w - 3) / (3 + α) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (by linarith)) h3α
  have heig2 : -3 * α / (2 * (3 + α)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have htr : (jacC w α ξ (ptC3 α)).trace < 0 := by
    rw [hM, mat2_trace]; linarith
  have hdet : 0 < (jacC w α ξ (ptC3 α)).det := by
    rw [hM, mat2_det, zero_mul, sub_zero]
    exact mul_pos_of_neg_of_neg heig1 heig2
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (vfC_ptC3_eq_zero w h3α.ne' ξ) (hasFDerivAt_vfC w α ξ (ptC3 α)) htr hdet

/-- For `α > 0` and `ξ < 3 * (1 + w)`, `C₃ = ptC3 α` is Lyapunov stable in `physicalDomain`. -/
theorem isLyapunovStableIn_vfC_ptC3 {w α ξ : ℝ} (hα : 0 < α) (hξ : ξ < 3 * (1 + w)) :
    ODE.IsLyapunovStableIn (vfC w α ξ) physicalDomain (ptC3 α) :=
  isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem
    (isLocallyAsymptoticallyStable_vfC_ptC3 hα hξ) (ptC3_mem_physicalDomain hα)

/-- In the admissible region `α > 0`, `w ≥ 0`, `ξ ≤ 0`, `C₃ = ptC3 α` is locally asymptotically
stable. -/
theorem isLocallyAsymptoticallyStable_vfC_ptC3_of_nonpos {w α ξ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hξ : ξ ≤ 0) : ODE.IsLocallyAsymptoticallyStable (vfC w α ξ) (ptC3 α) :=
  isLocallyAsymptoticallyStable_vfC_ptC3 hα (by linarith)

/-- Auxiliary non-attraction result at `ξ = 3 * (1 + w)` (`α > 0`, `w ≥ 0`), used in proving
`no_scaling_attractor_vfC` for arbitrary `ξ : ℝ`: note that `ξ = 3 * (1 + w) > 0` lies outside
Model C's admissible region `ξ < 0`. No point `ptCcurve w α x₀` (`x₀ ∈ [0, 1]`) is locally
attracting in `physicalDomain`, because every neighborhood contains distinct equilibria on the
curve `ptCcurve w α`. -/
theorem not_locallyAttractingIn_physicalDomain_vfC_ptCcurve {w α x₀ : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ¬ ∃ δ > 0, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (vfC w α (3 * (1 + w))) physicalDomain (x 0) x →
      ‖x 0 - ptCcurve w α x₀‖ < δ → Tendsto x atTop (𝓝 (ptCcurve w α x₀)) := by
  rintro ⟨δ, hδ, hattr⟩
  have hden₀ : 3 * (1 + w * (1 - x₀)) + α * x₀ ≠ 0 := (ptCcurve_den_pos hα hw hx₀).ne'
  have hcont : ContinuousAt (ptCcurve w α) x₀ := by
    refine ContinuousAt.prodMk continuousAt_id ?_
    refine ContinuousAt.div (Continuous.continuousAt (by fun_prop))
      (Continuous.continuousAt (by fun_prop)) hden₀
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  let d : ℝ := min (1 / 4 : ℝ) (r / 2)
  have hd_pos : 0 < d := lt_min (by norm_num) (half_pos hr)
  have hd_le : d ≤ 1 / 4 := min_le_left _ _
  have hd_lt : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let s : ℝ := if x₀ ≤ 1 / 2 then d else -d
  have hs_ne : s ≠ 0 := by
    by_cases hx_half : x₀ ≤ 1 / 2
    · simp only [s, hx_half, ↓reduceIte]; exact hd_pos.ne'
    · simp only [s, hx_half, ↓reduceIte, neg_ne_zero]; exact hd_pos.ne'
  have hs_abs : |s| < r := by
    by_cases hx_half : x₀ ≤ 1 / 2
    · simp only [s, hx_half, ↓reduceIte, abs_of_pos hd_pos]; exact hd_lt
    · simp only [s, hx_half, ↓reduceIte, abs_neg, abs_of_pos hd_pos]; exact hd_lt
  have hx1_mem : x₀ + s ∈ Icc (0 : ℝ) 1 := by
    by_cases hx_half : x₀ ≤ 1 / 2
    · simp only [s, hx_half, ↓reduceIte, mem_Icc]; exact ⟨by linarith [hx₀.1], by linarith⟩
    · simp only [s, hx_half, ↓reduceIte, mem_Icc]; exact ⟨by linarith, by linarith [hx₀.2]⟩
  let q : ℝ × ℝ := ptCcurve w α (x₀ + s)
  have hq_mem : q ∈ physicalDomain := ptCcurve_mem_physicalDomain hα hw hx1_mem
  have hq_eq0 : vfC w α (3 * (1 + w)) q = 0 :=
    vfC_ptCcurve_eq_zero (ptCcurve_den_pos hα hw hx1_mem).ne'
  have hq_sol :
      ODE.IsGlobalForwardODESol (vfC w α (3 * (1 + w))) physicalDomain q (fun _ ↦ q) :=
    ODE.isGlobalForwardODESol_const_iff.mpr ⟨hq_mem, hq_eq0⟩
  have hq_dist : ‖q - ptCcurve w α x₀‖ < δ := by
    rw [← dist_eq_norm]
    exact hball (by simpa [Real.dist_eq] using hs_abs)
  have hlim : Tendsto (fun _ : ℝ ↦ q) atTop (𝓝 (ptCcurve w α x₀)) :=
    hattr (fun _ ↦ q) hq_sol hq_dist
  have hqp : q = ptCcurve w α x₀ := tendsto_const_nhds_iff.mp hlim
  have hfst := congrArg Prod.fst hqp
  simp only [q, ptCcurve_apply] at hfst
  exact hs_ne (by linarith)

/-- Auxiliary non-stability result at `ξ = 3 * (1 + w)` (`α > 0`, `w ≥ 0`), supporting
`no_scaling_attractor_vfC` for arbitrary `ξ : ℝ` (`ξ = 3 * (1 + w) > 0` lies outside Model C's
admissible region `ξ < 0`): no point on `ptCcurve w α x₀` (`x₀ ∈ [0, 1]`) is locally
asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStable_vfC_ptCcurve {w α x₀ : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vfC w α (3 * (1 + w))) (ptCcurve w α x₀) := by
  intro ⟨_, δ, hδ, hattr⟩
  exact not_locallyAttractingIn_physicalDomain_vfC_ptCcurve hα hw hx₀
    ⟨δ, hδ, fun x hx hinit ↦ hattr x (hx.mono_domain (subset_univ _)) hinit⟩

/-! ### 6. Absence of Accelerating Scaling Attractors -/

/-- **Main Model C non-existence theorem**: for `α > 0`, `w ≥ 0`, and **any** `ξ : ℝ`, no strict
interior point `p ∈ (0, 1) × (0, 1)` is a locally asymptotically stable attractor of `vfC w α ξ`.
Hence interactions proportional to `ρ_f` of the form `Q = ξ H ρ_f` never admit an accelerating
scaling attractor. -/
theorem no_scaling_attractor_vfC {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (ξ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vfC w α ξ) p := by
  intro hstab
  obtain ⟨rfl, hp_eq⟩ :=
    (vfC_eq_zero_iff_mem_interior hα hw hp).mp hstab.apply_eq_zero
  rw [hp_eq] at hstab
  exact not_isLocallyAsymptoticallyStable_vfC_ptCcurve hα hw (Ioo_subset_Icc_self hp.1) hstab

end Papers.arxiv_2604_21770
