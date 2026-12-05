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
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Dynamical Analysis of Model D (`Q = Γ̃ ρ_f`)

Formalizes Section 3.2.2 and Table 2 (Model D) of Halder et al. (`arXiv:2604.21770v2`) for the
regularized planar system `vfD w α γ` (`γ = Γ̃ / H₀`):

* **Critical-point definitions**: `ptD3 α = (1, 3 / (3 + α))` (`D₃`) and the interior saddle
  `ptD_int w α γ = ((1 + w) * γ / (α * (1 + w) + w * γ), 3 * (1 + w) / (3 * (1 + w) + γ))`
  entering `(0, 1) × (0, 1)` in the reversed-flow regime `0 < γ < α * (1 + w)` (outside Table 2's
  allowed region `γ < 0`, supporting Sec. 3.2.2 L772 and Sec. 4 L1168 on energy flow in either
  direction).
* **Invariant manifolds, trapping, and boundary exit**: positive invariance of `x = 1`, `z = 0`,
  and `z = 1`; positive invariance and global forward existence/uniqueness on `physicalDomain`
  for `γ ≤ 0` (`isGlobalForwardODESol_vfD`); and local boundary exit across `x = 0` when
  `γ > 0` and `z₀ > 0` (`local_exit_vfD_of_pos`).
* **Equilibrium completeness**: classification of all equilibria in `physicalDomain` for
  `0 < α, 0 ≤ w, γ < 0` (`D₀(0, 0)`, `D₁(1, 0)`, `D₂(1, 1)`, `D₃ = ptD3 α`, and `D₄(x_c, 0)`
  when `w = 0`), plus classification of all interior equilibria in `(0, 1) × (0, 1)` for arbitrary
  `γ : ℝ`.
* **Linearization and point-by-point analysis**: exact Jacobian `jacD` (`hasFDerivAt_vfD`),
  eigenvalues and cosmological parameters at `D₀`–`D₄`, Hurwitz stability of `D₃` when
  `γ < α * (1 + w)` (so `D₃` is unconditionally stable on Model D's allowed region
  `α > 0, γ < 0, w ≥ 0`), and `physicalDomain` instability of `D₀`, `D₁` (for all `w`), `D₂`, and
  `D₄`.
* **Table 2 erratum**: `D₁(1, 0)` at `w = 0` lies on the unstable critical line `D₄` with
  eigenvalues `(0, 3 / 2)` (Table 2 writes `"Saddle if w > 0"` without covering `w = 0`). By
  contrast, Table 2's `"Stable"` entry for `D₃` is unconditionally sound on Model D's allowed
  region `α > 0, γ < 0, w ≥ 0`.
* **No accelerating scaling attractor for any `γ`**: for `0 < α`, `0 ≤ w`, and any `γ : ℝ`, no
  interior state `p ∈ (0, 1) × (0, 1)` is Lyapunov stable in `physicalDomain` (nor unconstrained
  Lyapunov or locally asymptotically stable) for `vfD w α γ`.

## Main declarations

* `ptD3`, `ptD_int`, `jacD`, `hasFDerivAt_vfD`
* `isPositivelyInvariant_vfD_fst_one`, `isPositivelyInvariant_vfD_snd_zero`,
  `isPositivelyInvariant_vfD_snd_one`, `isGlobalForwardODESol_vfD`, `local_exit_vfD_of_pos`
* `vfD_eq_zero_iff_mem_interior`, `vfD_eq_zero_iff_mem_physicalDomain`
* `not_isLyapunovStableIn_vfD_ptD0`, `jacD_one_zero_w_zero`, `not_isLyapunovStableIn_vfD_ptD1`,
  `not_isLyapunovStableIn_vfD_ptD2`, `isLocallyAsymptoticallyStable_vfD_ptD3`,
  `isLyapunovStableIn_vfD_ptD3`, `isLocallyAsymptoticallyStable_vfD_ptD3_of_nonpos`,
  `not_isLyapunovStableIn_vfD_d4`
* `jacD_det_neg_of_mem_interior_eq_zero`, `jacD_ptD_int_det_neg`,
  `not_isLyapunovStable_vfD_ptD_int`, `not_isLyapunovStableIn_vfD_ptD_int`,
  `no_scaling_attractor_vfD`, `not_isLocallyAsymptoticallyStable_vfD_of_mem_interior`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.2.2 (lines 720–777), Sec. 4 (lines 1007–1015, 1096–1106), and Appendix Table 2
  (`\label{tab:model2-positive-w}`, lines 1378–1407).

## Formalization notes

- Appendix Table 2 (line 1387) lists `D₁(1, 0)` as `"Saddle if w > 0"`, leaving out `w = 0` where
  `D₁` lies on the unstable critical line `D₄` with eigenvalues `(0, 3 / 2)`
  (`jacD_one_zero_w_zero`, `not_isLyapunovStableIn_vfD_ptD1`).
  (Note: Model D explicitly defines its allowed parameter region as `α > 0, γ < 0` at lines
  738–742, with `w ≥ 0`; on this region `γ < α * (1 + w)` holds automatically, so Table 2's
  `"Stable"` entry for `D₃` at lines 1395–1396 is unconditionally sound.)
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 1. Critical Points `ptD3` and `ptD_int` -/

/-- Critical point `D₃ = (1, 3 / (3 + α))` of Model D. -/
noncomputable def ptD3 (α : ℝ) : ℝ × ℝ := (1, 3 / (3 + α))

/-- Definitional equality for `ptD3`. -/
theorem ptD3_def (α : ℝ) : ptD3 α = (1, 3 / (3 + α)) := by rfl

@[simp, grind =] theorem ptD3_apply (α : ℝ) : ptD3 α = (1, 3 / (3 + α)) := by rfl

/-- For `0 < α`, the `z`-coordinate of `D₃` lies in `(0, 1)`. -/
theorem ptD3_snd_mem_Ioo {α : ℝ} (hα : 0 < α) : (ptD3 α).2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [ptD3_apply, mem_Ioo]
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For `0 < α`, `D₃` belongs to `physicalDomain`. -/
theorem ptD3_mem_physicalDomain {α : ℝ} (hα : 0 < α) : ptD3 α ∈ physicalDomain :=
  mem_physicalDomain_iff.mpr
    ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self (ptD3_snd_mem_Ioo hα)⟩

/-- Interior coexistence equilibrium
`((1 + w) * γ / (α * (1 + w) + w * γ), 3 * (1 + w) / (3 * (1 + w) + γ))` of Model D in the
reversed-flow regime `0 < γ < α * (1 + w)` (outside Table 2's allowed region `γ < 0`,
supporting Sec. 3.2.2 L772 and Sec. 4 L1168 on energy flow in either direction). -/
noncomputable def ptD_int (w α γ : ℝ) : ℝ × ℝ :=
  ((1 + w) * γ / (α * (1 + w) + w * γ), 3 * (1 + w) / (3 * (1 + w) + γ))

/-- Definitional equality for `ptD_int`. -/
theorem ptD_int_def (w α γ : ℝ) :
    ptD_int w α γ =
      ((1 + w) * γ / (α * (1 + w) + w * γ), 3 * (1 + w) / (3 * (1 + w) + γ)) := by rfl

@[simp, grind =] theorem ptD_int_apply (w α γ : ℝ) :
    ptD_int w α γ =
      ((1 + w) * γ / (α * (1 + w) + w * γ), 3 * (1 + w) / (3 * (1 + w) + γ)) := by rfl

private lemma ptD_int_den_x_pos {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hγ : 0 ≤ γ) :
    0 < α * (1 + w) + w * γ := by
  have h1 : 0 < α * (1 + w) := mul_pos hα (by linarith)
  have h2 : 0 ≤ w * γ := mul_nonneg hw hγ
  linarith

private lemma ptD_int_den_z_pos {w γ : ℝ} (hw : 0 ≤ w) (hγ : 0 ≤ γ) :
    0 < 3 * (1 + w) + γ := by
  linarith

/-- In the reversed-flow regime `0 < γ < α * (1 + w)` (`0 < α`, `0 ≤ w`, outside Table 2's
allowed region `γ < 0`), `ptD_int w α γ` lies in `(0, 1) × (0, 1)`. -/
theorem ptD_int_mem_interior {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hγ_pos : 0 < γ)
    (hγ_lt : γ < α * (1 + w)) :
    ptD_int w α γ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hdx : 0 < α * (1 + w) + w * γ := ptD_int_den_x_pos hα hw hγ_pos.le
  have hdz : 0 < 3 * (1 + w) + γ := ptD_int_den_z_pos hw hγ_pos.le
  have hnumx : 0 < (1 + w) * γ := mul_pos (by linarith) hγ_pos
  have hnumz : 0 < 3 * (1 + w) := by linarith
  simp only [ptD_int_apply, mem_prod, mem_Ioo]
  refine ⟨⟨div_pos hnumx hdx, (div_lt_one hdx).mpr ?_⟩,
    ⟨div_pos hnumz hdz, (div_lt_one hdz).mpr (by linarith)⟩⟩
  linarith

/-- For `0 < α`, `0 ≤ w`, and `0 ≤ γ ≤ α * (1 + w)` (nonnegative reversed-flow regime),
`ptD_int w α γ ∈ physicalDomain`. -/
theorem ptD_int_mem_physicalDomain {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hγ_nn : 0 ≤ γ)
    (hγ_le : γ ≤ α * (1 + w)) : ptD_int w α γ ∈ physicalDomain := by
  have hdx : 0 < α * (1 + w) + w * γ := ptD_int_den_x_pos hα hw hγ_nn
  have hdz : 0 < 3 * (1 + w) + γ := ptD_int_den_z_pos hw hγ_nn
  have hnumx : 0 ≤ (1 + w) * γ := mul_nonneg (by linarith) hγ_nn
  have hnumz : 0 ≤ 3 * (1 + w) := by linarith
  exact mem_physicalDomain_iff.mpr
    ⟨⟨div_nonneg hnumx hdx.le, (div_le_one hdx).mpr (by linarith)⟩,
      ⟨div_nonneg hnumz hdz.le, (div_le_one hdz).mpr (by linarith)⟩⟩

/-- At the reversed-flow threshold `γ = α * (1 + w)`, `ptD_int w α γ` meets `D₃ = ptD3 α`. -/
theorem ptD_int_at_threshold {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    ptD_int w α (α * (1 + w)) = ptD3 α := by
  have hdx : α * (1 + w) + w * (α * (1 + w)) ≠ 0 :=
    (ptD_int_den_x_pos hα hw (mul_nonneg hα.le (by linarith))).ne'
  have hdz : 3 * (1 + w) + α * (1 + w) ≠ 0 :=
    (ptD_int_den_z_pos hw (mul_nonneg hα.le (by linarith))).ne'
  have h3α : 3 + α ≠ 0 := by linarith
  ext <;> simp only [ptD_int_apply, ptD3_apply]
  · field_simp [hdx]
  · field_simp [hdz, h3α]

/-! ### 2. Invariant Manifolds, Positive Invariance (`γ ≤ 0`), and Boundary Exit (`γ > 0`) -/

/-- `vfD` is tangent to the boundary line `x = 1`. -/
theorem vfD_fst_one (w α γ z : ℝ) : (vfD w α γ (1, z)).1 = 0 := by
  simp [vfD_apply]

/-- `vfD` is tangent to the boundary line `z = 0`. -/
theorem vfD_snd_zero (w α γ x : ℝ) : (vfD w α γ (x, 0)).2 = 0 := by
  simp [vfD_apply]

/-- `vfD` is tangent to the boundary line `z = 1`. -/
theorem vfD_snd_one (w α γ x : ℝ) : (vfD w α γ (x, 1)).2 = 0 := by
  simp [vfD_apply]

/-- Along `x = 0`, the horizontal drift of `vfD` equals `-γ * z`. -/
theorem vfD_fst_zero (w α γ z : ℝ) : (vfD w α γ (0, z)).1 = -γ * z := by
  simp [vfD_apply]

/-- For `γ ≤ 0` and `z ≥ 0`, the boundary drift along `x = 0` points weakly inward. -/
theorem vfD_fst_zero_nonneg {γ z : ℝ} (w α : ℝ) (hγ : γ ≤ 0) (hz : 0 ≤ z) :
    0 ≤ (vfD w α γ (0, z)).1 := by
  rw [vfD_fst_zero]
  exact mul_nonneg (neg_nonneg.mpr hγ) hz

/-- For `γ < 0` and `z > 0`, the boundary drift along `x = 0` points strictly inward. -/
theorem vfD_fst_zero_pos {γ z : ℝ} (w α : ℝ) (hγ : γ < 0) (hz : 0 < z) :
    0 < (vfD w α γ (0, z)).1 := by
  rw [vfD_fst_zero]
  exact mul_pos (neg_pos.mpr hγ) hz

private lemma zero_of_hasDerivWithinAt_mul_factor {u g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (g s * u s) (Icc 0 T) s)
    (hu0 : u 0 = 0) : ∀ t ∈ Icc 0 T, u t = 0 := fun t ht ↦ by
  have hge := nonneg_of_hasDerivWithinAt_mul_factor hg hu (le_of_eq hu0.symm) t ht
  have hle := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ -u s) hg
    (fun s hs ↦ ((hu s hs).neg).congr_deriv (by ring)) (by linarith) t ht
  linarith

private lemma isPositivelyInvariant_vfD_of_mul_factor (w α γ : ℝ) {S : Set (ℝ × ℝ)}
    (ϕ : ℝ × ℝ → ℝ) (hϕ : ∀ q, q ∈ S ↔ ϕ q = 0) (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hderiv : ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfD w α γ) univ (x 0) x →
      ∀ t ≥ 0, ∀ s ∈ Icc 0 t,
        HasDerivWithinAt (fun r ↦ ϕ (x r)) (g (x s) * ϕ (x s)) (Icc 0 t) s) :
    ODE.IsPositivelyInvariant (vfD w α γ) S := by
  intro x hx hx0 t ht
  rw [hϕ]
  exact zero_of_hasDerivWithinAt_mul_factor
    (hg.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
    (hderiv x hx t ht) ((hϕ (x 0)).mp hx0) t ⟨ht, le_rfl⟩

/-- The manifold `x = 1` is positively invariant under `vfD`. -/
theorem isPositivelyInvariant_vfD_fst_one (w α γ : ℝ) :
    ODE.IsPositivelyInvariant (vfD w α γ) {p : ℝ × ℝ | p.1 = 1} :=
  isPositivelyInvariant_vfD_of_mul_factor w α γ (fun q ↦ 1 - q.1)
    (fun q ↦ ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩)
    (fun q ↦ -(-γ * q.2 + q.1 * (3 * w * (1 - q.2) + α * q.2))) (by fun_prop)
    (fun x hx t _ s hs ↦ by
      have hxs : HasDerivWithinAt x (vfD w α γ (x s)) (Icc 0 t) s :=
        (hx.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
      exact ((hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)).sub hd).congr_deriv (by
        simp [vfD_apply]; ring))

/-- The manifold `z = 0` is positively invariant under `vfD`. -/
theorem isPositivelyInvariant_vfD_snd_zero (w α γ : ℝ) :
    ODE.IsPositivelyInvariant (vfD w α γ) {p : ℝ × ℝ | p.2 = 0} :=
  isPositivelyInvariant_vfD_of_mul_factor w α γ (fun q ↦ q.2)
    (fun _ ↦ Iff.rfl)
    (fun q ↦ (3 / 2) * (1 - q.2) * ((1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3))
    (by fun_prop)
    (fun x hx t _ s hs ↦ by
      have hxs : HasDerivWithinAt x (vfD w α γ (x s)) (Icc 0 t) s :=
        (hx.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
      exact hd.congr_deriv (by simp [vfD_apply]; ring))

/-- The manifold `z = 1` is positively invariant under `vfD`. -/
theorem isPositivelyInvariant_vfD_snd_one (w α γ : ℝ) :
    ODE.IsPositivelyInvariant (vfD w α γ) {p : ℝ × ℝ | p.2 = 1} :=
  isPositivelyInvariant_vfD_of_mul_factor w α γ (fun q ↦ 1 - q.2)
    (fun q ↦ ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩)
    (fun q ↦ -((3 / 2) * q.2 * ((1 + w * (1 - q.1)) * (1 - q.2) - α * q.1 * q.2 / 3)))
    (by fun_prop)
    (fun x hx t _ s hs ↦ by
      have hxs : HasDerivWithinAt x (vfD w α γ (x s)) (Icc 0 t) s :=
        (hx.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
      exact ((hasDerivWithinAt_const s (Icc 0 t) (1 : ℝ)).sub hd).congr_deriv (by
        simp [vfD_apply]; ring))

/-- For `γ ≤ 0`, `physicalDomain` is positively invariant under `vfD w α γ`, and every initial
state `p₀ ∈ physicalDomain` admits a unique global forward solution in `physicalDomain`. -/
theorem isGlobalForwardODESol_vfD (w α : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    ODE.IsPositivelyInvariant (vfD w α γ) physicalDomain ∧
      ∀ p₀ ∈ physicalDomain, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (vfD w α γ) physicalDomain p₀ x ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfD w α γ) physicalDomain p₀ y →
          EqOn y x (Ici 0) := by
  refine isGlobalForwardODESol_of_physicalDomain_trap (locallyLipschitzOn_vfD w α γ)
    fun T _ p₀ hp₀ x hx ↦ ?_
  have hp₀_mem := mem_physicalDomain_iff.mp hp₀
  have hz_mem : ∀ t ∈ Icc 0 T, (x t).2 ∈ Icc 0 1 :=
    z_mem_Icc_of_regZ (w := w) (α := α) (fun _ ↦ by rw [vfD_def]) hx
      (hx.apply_zero ▸ hp₀_mem.2)
  have hx1_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hx_le1 : ∀ t ∈ Icc 0 T, (x t).1 ≤ 1 := fun t ht ↦ by
    have hnn := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).1)
      (g := fun s ↦ -(-γ * (x s).2 + (x s).1 * (3 * w * (1 - (x s).2) + α * (x s).2)))
      ((by fun_prop : Continuous fun q : ℝ × ℝ ↦
        -(-γ * q.2 + q.1 * (3 * w * (1 - q.2) + α * q.2))).comp_continuousOn hx.continuousOn)
      (fun s hs ↦ by
        have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt hs)
        exact ((hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub hd).congr_deriv (by
          simp [vfD_apply]; ring))
      (by rw [hx.apply_zero]; linarith [hp₀_mem.1.2]) t ht
    linarith
  have hx_ge0 : ∀ t ∈ Icc 0 T, 0 ≤ (x t).1 := fun t ht ↦ by
    have hle := le_bound_of_hasDerivWithinAt_le_mul_sub (u := fun s ↦ -(x s).1)
      (u' := fun s ↦ -(vfD w α γ (x s)).1) (B := 0) (M := 1) (K := 2 * (3 * |w| + |α|))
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
        have hsplit : -(vfD w α γ (x s)).1 = (1 - (x s).1) * γ * (x s).2 +
            (1 - (x s).1) * (3 * w * (1 - (x s).2) + α * (x s).2) * (-(x s).1) := by
          simp [vfD_apply]; ring
        have hterm1 : (1 - (x s).1) * γ * (x s).2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1x_nn hγ) hz_s.1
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

/-- Local boundary exit from `physicalDomain` at `(0, z₀)` (`0 < z₀`) when `γ > 0`. -/
theorem local_exit_vfD_of_pos (w α : ℝ) {γ z₀ : ℝ} (hγ : 0 < γ) (hz₀ : 0 < z₀) :
    ∃ T > 0, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (vfD w α γ) univ (0, z₀) T x ∧ x T ∉ physicalDomain :=
  local_exit_of_fst_zero_neg (contDiff_vfD w α γ) rfl
    (by rw [vfD_fst_zero]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hz₀)

/-! ### 3. Equilibria and Completeness in `physicalDomain` -/

/-- `D₀(0, 0)` is an equilibrium of `vfD w α γ` for all parameters. -/
theorem vfD_zero_zero_eq_zero (w α γ : ℝ) : vfD w α γ (0, 0) = 0 := by
  ext <;> simp [vfD_apply]

/-- `D₁(1, 0)` is an equilibrium of `vfD w α γ` for all parameters. -/
theorem vfD_one_zero_eq_zero (w α γ : ℝ) : vfD w α γ (1, 0) = 0 := by
  ext <;> simp [vfD_apply]

/-- `D₂(1, 1)` is an equilibrium of `vfD w α γ` for all parameters. -/
theorem vfD_one_one_eq_zero (w α γ : ℝ) : vfD w α γ (1, 1) = 0 := by
  ext <;> simp [vfD_apply]

/-- `D₃ = ptD3 α` is an equilibrium of `vfD w α γ` whenever `3 + α ≠ 0`. -/
theorem vfD_ptD3_eq_zero (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (γ : ℝ) :
    vfD w α γ (ptD3 α) = 0 := by
  ext
  · simp [ptD3_apply, vfD_apply]
  · simp only [ptD3_apply, vfD_apply, sub_self, mul_zero, add_zero, one_mul, Prod.snd_zero]
    rw [mul_eq_zero]; right; field_simp [h3α]; ring

/-- At `w = 0`, every point `D₄(x_c, 0)` on the `z = 0` axis is an equilibrium of `vfD 0 α γ`. -/
theorem vfD_d4_eq_zero (α γ xc : ℝ) : vfD 0 α γ (xc, 0) = 0 := by
  ext <;> simp [vfD_apply]

/-- `ptD_int w α γ` is an equilibrium of `vfD w α γ` whenever its denominators are nonzero
(supporting the reversed-flow regime `0 < γ < α * (1 + w)` outside Table 2's allowed region
`γ < 0`). -/
theorem vfD_ptD_int_eq_zero {w α γ : ℝ} (hdx : α * (1 + w) + w * γ ≠ 0)
    (hdz : 3 * (1 + w) + γ ≠ 0) : vfD w α γ (ptD_int w α γ) = 0 := by
  ext <;> simp only [vfD_apply, ptD_int_apply, Prod.fst_zero, Prod.snd_zero]
  · set dx : ℝ := α * (1 + w) + w * γ
    set dz : ℝ := 3 * (1 + w) + γ
    field_simp [show dx ≠ 0 from hdx, show dz ≠ 0 from hdz]
    dsimp [dx, dz]; ring
  · rw [mul_eq_zero]; right
    set dx : ℝ := α * (1 + w) + w * γ
    set dz : ℝ := 3 * (1 + w) + γ
    field_simp [show dx ≠ 0 from hdx, show dz ≠ 0 from hdz]
    dsimp [dx, dz]; ring

private lemma vfD_interior_eq_zero_rels {w α γ : ℝ} {p : ℝ × ℝ}
    (hx1 : p.1 ≠ 1) (hz0 : p.2 ≠ 0) (hz1 : p.2 ≠ 1) (h0 : vfD w α γ p = 0) :
    (-γ * p.2 + p.1 * (3 * w * (1 - p.2) + α * p.2) = 0) ∧
      ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3 = 0) := by
  have h1x : 1 - p.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1z : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hf1 : (vfD w α γ p).1 = 0 := congrArg Prod.fst h0
  have hf2 : (vfD w α γ p).2 = 0 := congrArg Prod.snd h0
  simp only [vfD_apply] at hf1 hf2
  have hf1_fac : (1 - p.1) * (-γ * p.2 + p.1 * (3 * w * (1 - p.2) + α * p.2)) = 0 := by
    linear_combination hf1
  have hlin : -γ * p.2 + p.1 * (3 * w * (1 - p.2) + α * p.2) = 0 :=
    (mul_eq_zero.mp hf1_fac).resolve_left h1x
  have hpre : (3 / 2 : ℝ) * p.2 * (1 - p.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hz0) h1z
  have hreg : (1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3 = 0 :=
    (mul_eq_zero.mp hf2).resolve_left hpre
  exact ⟨hlin, hreg⟩

/-- Exact characterization of interior equilibria of `vfD w α γ` in `Ioo 0 1 ×ˢ Ioo 0 1` for
arbitrary `γ : ℝ` (`0 < α`, `0 ≤ w`): an interior equilibrium arises only in the reversed-flow
regime `0 < γ < α * (1 + w)` (outside Table 2's allowed region `γ < 0`, supporting Sec. 3.2.2 L772
and Sec. 4 L1168 on energy flow in either direction), where it equals `ptD_int w α γ`. -/
theorem vfD_eq_zero_iff_mem_interior {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    vfD w α γ p = 0 ↔ (0 < γ ∧ γ < α * (1 + w)) ∧ p = ptD_int w α γ := by
  have hx1 : p.1 ≠ 1 := hp.1.2.ne
  have hz0 : p.2 ≠ 0 := hp.2.1.ne'
  have hz1 : p.2 ≠ 1 := hp.2.2.ne
  constructor
  · intro h0
    obtain ⟨hlin, hreg⟩ := vfD_interior_eq_zero_rels hx1 hz0 hz1 h0
    have hαxz : α * p.1 * p.2 = 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by linarith
    have hγz : γ * p.2 = 3 * (1 + w) * (1 - p.2) := by linear_combination -hlin + hαxz
    have hpos_rhs : 0 < 3 * (1 + w) * (1 - p.2) :=
      mul_pos (by linarith) (sub_pos.mpr hp.2.2)
    have hγ_pos : 0 < γ := by
      by_contra hle; push Not at hle
      have hnp : γ * p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hp.2.1.le
      linarith
    have hdx : α * (1 + w) + w * γ ≠ 0 := (ptD_int_den_x_pos hα hw hγ_pos.le).ne'
    have hdz : 3 * (1 + w) + γ ≠ 0 := (ptD_int_den_z_pos hw hγ_pos.le).ne'
    have hz_eq : p.2 = 3 * (1 + w) / (3 * (1 + w) + γ) := by
      refine (eq_div_iff hdz).mpr ?_
      linarith
    have h1z_eq : 1 - p.2 = γ / (3 * (1 + w) + γ) := by
      rw [hz_eq]; field_simp [hdz]; ring
    have hx_mul : (α * (1 + w) + w * γ) * p.1 = (1 + w) * γ := by
      have hscaled : α * p.1 * (3 * (1 + w)) = 3 * (1 + w * (1 - p.1)) * γ := by
        have heq := hαxz
        rw [h1z_eq, hz_eq] at heq
        have heq' : (α * p.1 * (3 * (1 + w)) - 3 * (1 + w * (1 - p.1)) * γ) /
            (3 * (1 + w) + γ) = 0 := by
          linear_combination heq
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp heq').resolve_right hdz)
      linarith
    have hx_eq : p.1 = (1 + w) * γ / (α * (1 + w) + w * γ) :=
      (eq_div_iff hdx).mpr (by linarith)
    have hγ_lt : γ < α * (1 + w) := by
      have hx_lt : (1 + w) * γ / (α * (1 + w) + w * γ) < 1 := hx_eq ▸ hp.1.2
      have hlt' := (div_lt_one (ptD_int_den_x_pos hα hw hγ_pos.le)).mp hx_lt
      linarith
    exact ⟨⟨hγ_pos, hγ_lt⟩, Prod.ext hx_eq hz_eq⟩
  · rintro ⟨⟨hγ_pos, _⟩, hp_eq⟩
    rw [hp_eq]
    exact vfD_ptD_int_eq_zero (ptD_int_den_x_pos hα hw hγ_pos.le).ne'
      (ptD_int_den_z_pos hw hγ_pos.le).ne'

/-- **Completeness of Model D equilibria**: for `0 < α`, `0 ≤ w`, and `γ < 0`, the only equilibria
of `vfD w α γ` in `physicalDomain` are `D₀(0, 0)`, `D₁(1, 0)`, `D₂(1, 1)`, `D₃ = ptD3 α`, and
`(w = 0 ∧ p.2 = 0)` (`D₄`). -/
theorem vfD_eq_zero_iff_mem_physicalDomain {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hγ : γ < 0)
    {p : ℝ × ℝ} (hp : p ∈ physicalDomain) :
    vfD w α γ p = 0 ↔
      p = (0, 0) ∨ p = (1, 0) ∨ p = (1, 1) ∨ p = ptD3 α ∨ (w = 0 ∧ p.2 = 0) := by
  constructor
  · intro h0
    have hp_mem := mem_physicalDomain_iff.mp hp
    have hf1 : (vfD w α γ p).1 = 0 := congrArg Prod.fst h0
    have hf2 : (vfD w α γ p).2 = 0 := congrArg Prod.snd h0
    simp only [vfD_apply] at hf1 hf2
    by_cases hz0 : p.2 = 0
    · rw [hz0] at hf1
      rcases eq_or_lt_of_le hw with rfl | hw_pos
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hz0⟩)))
      · have hf1' : (3 * w) * (p.1 * (1 - p.1)) = 0 := by linear_combination hf1
        have hx01 : p.1 * (1 - p.1) = 0 := (mul_eq_zero.mp hf1').resolve_left (by positivity)
        rcases mul_eq_zero.mp hx01 with hx0 | hx1
        · exact Or.inl (Prod.ext hx0 hz0)
        · exact Or.inr (Or.inl (Prod.ext (by linarith) hz0))
    · by_cases hz1 : p.2 = 1
      · rw [hz1] at hf1
        have hf1' : (1 - p.1) * (-γ + α * p.1) = 0 := by linear_combination hf1
        have hpos : 0 < -γ + α * p.1 := by nlinarith [hp_mem.1.1]
        have hx1 : p.1 = 1 := by
          have := (mul_eq_zero.mp hf1').resolve_right hpos.ne'
          linarith
        exact Or.inr (Or.inr (Or.inl (Prod.ext hx1 hz1)))
      · have hz_pos : 0 < p.2 := lt_of_le_of_ne hp_mem.2.1 (Ne.symm hz0)
        have hz_lt1 : p.2 < 1 := lt_of_le_of_ne hp_mem.2.2 hz1
        have hpre : (3 / 2 : ℝ) * p.2 * (1 - p.2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hz0) (sub_ne_zero.mpr (Ne.symm hz1))
        have hreg : (1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3 = 0 :=
          (mul_eq_zero.mp hf2).resolve_left hpre
        by_cases hx1 : p.1 = 1
        · have hp2 : p.2 = 3 / (3 + α) := by
            rw [hx1] at hreg
            refine (eq_div_iff (by linarith)).mpr ?_
            linarith
          exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hx1 hp2))))
        · obtain ⟨hlin, _⟩ := vfD_interior_eq_zero_rels hx1 hz0 hz1 h0
          have hαxz : α * p.1 * p.2 = 3 * (1 + w * (1 - p.1)) * (1 - p.2) := by linarith
          have hγz : γ * p.2 = 3 * (1 + w) * (1 - p.2) := by linear_combination -hlin + hαxz
          have hneg : γ * p.2 < 0 := mul_neg_of_neg_of_pos hγ hz_pos
          have hpos : 0 < 3 * (1 + w) * (1 - p.2) := by nlinarith
          linarith
  · rintro (rfl | rfl | rfl | rfl | ⟨rfl, hp2⟩)
    · exact vfD_zero_zero_eq_zero w α γ
    · exact vfD_one_zero_eq_zero w α γ
    · exact vfD_one_one_eq_zero w α γ
    · exact vfD_ptD3_eq_zero w (by linarith) γ
    · simp [vfD_apply, hp2]

/-! ### 4. Jacobian Matrix `jacD` and Fréchet Derivative -/

/-- Exact `2 × 2` Jacobian matrix of `vfD w α γ` at `p : ℝ × ℝ`. -/
noncomputable def jacD (w α γ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    (γ * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
    ((1 - p.1) * (-γ + (α - 3 * w) * p.1))
    ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
    ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
      p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3)))

/-- Definitional equality for `jacD`. -/
theorem jacD_def (w α γ : ℝ) (p : ℝ × ℝ) :
    jacD w α γ p =
      mat2
        (γ * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
        ((1 - p.1) * (-γ + (α - 3 * w) * p.1))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

@[simp, grind =] theorem jacD_apply (w α γ : ℝ) (p : ℝ × ℝ) :
    jacD w α γ p =
      mat2
        (γ * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2))
        ((1 - p.1) * (-γ + (α - 3 * w) * p.1))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

/-- Exact Fréchet derivative of `vfD w α γ` at any point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_vfD (w α γ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vfD w α γ) (ODE.prodMatrixCLM (jacD w α γ p)) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hz : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    convert (hasFDerivAt_const (1 : ℝ) p).sub hx using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
  have hg : HasFDerivAt (fun q : ℝ × ℝ ↦ -γ * q.2 + q.1 * (3 * w * (1 - q.2) + α * q.2))
      ((3 * w * (1 - p.2) + α * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-γ + (α - 3 * w) * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha := hz.const_mul (-γ)
    have hb := hx.mul ((((hasFDerivAt_const (1 : ℝ) p).sub hz).const_mul (3 * w)).add
      (hz.const_mul α))
    convert ha.add hb using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (vfD w α γ q).1)
      ((γ * p.2 + (1 - 2 * p.1) * (3 * w * (1 - p.2) + α * p.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - p.1) * (-γ + (α - 3 * w) * p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfun : (fun q : ℝ × ℝ ↦ (vfD w α γ q).1) =
        fun q ↦ (1 - q.1) * (-γ * q.2 + q.1 * (3 * w * (1 - q.2) + α * q.2)) := by
      ext q; simp [vfD_apply]; ring
    rw [hfun]
    convert h1.mul hg using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp; ring
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (vfD w α γ q).2)
      (((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa only [vfD_def] using hasFDerivAt_regZ w α p
  have hvf : vfD w α γ = fun q ↦ ((vfD w α γ q).1, (vfD w α γ q).2) := by ext q <;> rfl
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

/-! ### 5. Point-by-Point Analysis (`D₀`–`D₄`) and Table 2 Omission -/

/-- Jacobian of `vfD` at `D₀(0, 0)`. -/
theorem jacD_zero_zero (w α γ : ℝ) :
    jacD w α γ (0, 0) = mat2 (3 * w) (-γ) 0 ((3 / 2) * (1 + w)) := by
  simp [jacD_apply]

/-- Eigenvalues of `vfD` at `D₀(0, 0)` are `(3 * w, (3 / 2) * (1 + w))`. -/
theorem charpoly_vfD_zero_zero (w α γ : ℝ) (μ : ℂ) :
    ((jacD w α γ (0, 0)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * w : ℝ) : ℂ) ∨ μ = (((3 / 2) * (1 + w) : ℝ) : ℂ) := by
  rw [jacD_zero_zero]
  exact charpoly_mat2_of_triangular (Or.inr rfl) μ

/-- At `D₀(0, 0)`, `q = (1 + 3 * w) / 2 > 0` for `w ≥ 0` (decelerating). -/
theorem decelerationParam_ptD0 (w α : ℝ) : decelerationParam w α 0 0 = (1 + 3 * w) / 2 := by
  simp [decelerationParam_apply]

/-- For `w ≥ 0`, `q > 0` at `D₀(0, 0)`. -/
theorem decelerationParam_ptD0_pos {w : ℝ} (α : ℝ) (hw : 0 ≤ w) :
    0 < decelerationParam w α 0 0 := by
  rw [decelerationParam_ptD0]; linarith

/-- When `w > 0`, `D₀(0, 0)` has strictly positive Jacobian trace and determinant (repeller). -/
theorem jacD_zero_zero_pos_of_pos (α γ : ℝ) {w : ℝ} (hw : 0 < w) :
    0 < (jacD w α γ (0, 0)).trace ∧ 0 < (jacD w α γ (0, 0)).det := by
  rw [jacD_zero_zero, mat2_trace, mat2_det, mul_zero, sub_zero]
  exact ⟨by linarith, by nlinarith⟩

/-- `D₀(0, 0)` is not Lyapunov stable in `physicalDomain` for any `w ≥ 0`. -/
theorem not_isLyapunovStableIn_vfD_ptD0 {w α γ : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStableIn (vfD w α γ) physicalDomain (0, 0) :=
  not_isLyapunovStableIn_of_z_pos (w := w) (α := α) (contDiff_vfD w α γ)
    (fun _ ↦ by rw [vfD_def]) ⟨le_rfl, zero_le_one⟩ (by linarith)

/-- `D₀(0, 0)` is not Lyapunov stable (unconstrained) for any `w ≥ 0`. -/
theorem not_isLyapunovStable_vfD_ptD0 {w α γ : ℝ} (hw : 0 ≤ w) :
    ¬ ODE.IsLyapunovStable (vfD w α γ) (0, 0) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_physicalDomain_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
    (not_isLyapunovStableIn_vfD_ptD0 hw)

/-- Jacobian of `vfD` at `D₁(1, 0)`. -/
theorem jacD_one_zero (w α γ : ℝ) : jacD w α γ (1, 0) = mat2 (-3 * w) 0 0 (3 / 2) := by
  simp [jacD_apply]; ring_nf

/-- Eigenvalues of `vfD` at `D₁(1, 0)` are `(-3 * w, 3 / 2)`. -/
theorem charpoly_vfD_one_zero (w α γ : ℝ) (μ : ℂ) :
    ((jacD w α γ (1, 0)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((-3 * w : ℝ) : ℂ) ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  rw [jacD_one_zero]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- At `D₁(1, 0)`, `q = 1 / 2` (decelerating). -/
theorem decelerationParam_ptD1 (w α : ℝ) : decelerationParam w α 1 0 = 1 / 2 := by
  simp [decelerationParam_apply]

/-- When `w > 0`, `D₁(1, 0)` is a hyperbolic saddle (`det < 0`). -/
theorem jacD_one_zero_det_neg (α γ : ℝ) {w : ℝ} (hw : 0 < w) :
    (jacD w α γ (1, 0)).det < 0 := by
  rw [jacD_one_zero, mat2_det, zero_mul, sub_zero]
  linarith

/-- **Table 2 (L1387) erratum**: at `w = 0`, `D₁(1, 0)` is non-hyperbolic (`mat2 0 0 0 (3 / 2)`
with eigenvalues `(0, 3 / 2)`), lying on the unstable critical line `D₄` (`Table 2` writes
`"Saddle if w > 0"` without covering `w = 0`). -/
theorem jacD_one_zero_w_zero (α γ : ℝ) : jacD 0 α γ (1, 0) = mat2 0 0 0 (3 / 2) := by
  rw [jacD_one_zero]; norm_num

/-- `D₁(1, 0)` is not Lyapunov stable in `physicalDomain` for any `(w, α, γ)` (including
`w = 0`). -/
theorem not_isLyapunovStableIn_vfD_ptD1 (w α γ : ℝ) :
    ¬ ODE.IsLyapunovStableIn (vfD w α γ) physicalDomain (1, 0) :=
  not_isLyapunovStableIn_of_z_pos (w := w) (α := α) (contDiff_vfD w α γ)
    (fun _ ↦ by rw [vfD_def]) ⟨zero_le_one, le_rfl⟩ (by norm_num)

/-- `D₁(1, 0)` is not Lyapunov stable (unconstrained) for any `(w, α, γ)`. -/
theorem not_isLyapunovStable_vfD_ptD1 (w α γ : ℝ) :
    ¬ ODE.IsLyapunovStable (vfD w α γ) (1, 0) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_physicalDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, le_rfl, zero_le_one⟩)
    (not_isLyapunovStableIn_vfD_ptD1 w α γ)

/-- Jacobian of `vfD` at `D₂(1, 1)`. -/
theorem jacD_one_one (w α γ : ℝ) : jacD w α γ (1, 1) = mat2 (γ - α) 0 0 (α / 2) := by
  simp [jacD_apply]; ring_nf

/-- Eigenvalues of `vfD` at `D₂(1, 1)` are `(γ - α, α / 2)`. -/
theorem charpoly_vfD_one_one (w α γ : ℝ) (μ : ℂ) :
    ((jacD w α γ (1, 1)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((γ - α : ℝ) : ℂ) ∨ μ = ((α / 2 : ℝ) : ℂ) := by
  rw [jacD_one_one]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- When `α > 0` and `γ < α`, `D₂(1, 1)` is a hyperbolic saddle (`det < 0`). -/
theorem jacD_one_one_det_neg (w : ℝ) {α γ : ℝ} (hα : 0 < α) (hγ : γ < α) :
    (jacD w α γ (1, 1)).det < 0 := by
  rw [jacD_one_one, mat2_det, zero_mul, sub_zero]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hγ) (half_pos hα)

/-- At `D₂(1, 1)`, `q → -∞` along `{p | p.2 < 1}` when `α > 0`. -/
theorem tendsto_decelerationParam_ptD2 {w α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℝ × ℝ ↦ decelerationParam w α p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 < 1}] (1, 1)) atBot :=
  tendsto_decelerationParam_at_one_pos hα one_pos

/-- `D₂(1, 1)` is not Lyapunov stable in `physicalDomain` when `α > 0`. -/
theorem not_isLyapunovStableIn_vfD_ptD2 (w γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStableIn (vfD w α γ) physicalDomain (1, 1) :=
  not_isLyapunovStableIn_of_one_sub_z_pos (w := w) (α := α) (contDiff_vfD w α γ)
    (fun _ ↦ by rw [vfD_def]) ⟨zero_le_one, le_rfl⟩ (by linarith)

/-- `D₂(1, 1)` is not Lyapunov stable (unconstrained) when `α > 0`. -/
theorem not_isLyapunovStable_vfD_ptD2 (w γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ODE.IsLyapunovStable (vfD w α γ) (1, 1) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_physicalDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩)
    (not_isLyapunovStableIn_vfD_ptD2 w γ hα)

/-- Jacobian of `vfD` at `D₃ = ptD3 α` whenever `3 + α ≠ 0`. -/
theorem jacD_ptD3 (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (γ : ℝ) :
    jacD w α γ (ptD3 α) =
      mat2 (3 * (γ - α * (1 + w)) / (3 + α)) 0
        ((3 / 2) * (3 / (3 + α)) * (1 - 3 / (3 + α)) *
          (-w * (1 - 3 / (3 + α)) - α * (3 / (3 + α)) / 3))
        (-3 * α / (2 * (3 + α))) := by
  simp only [jacD_apply, ptD3_apply]
  congr 1
  · field_simp [h3α]; ring
  · ring
  · field_simp [h3α]; ring

/-- Eigenvalues of `vfD` at `D₃ = ptD3 α` are
`(3 * (γ - α * (1 + w)) / (3 + α), -3 * α / (2 * (3 + α)))`. -/
theorem charpoly_vfD_ptD3 (w : ℝ) {α : ℝ} (h3α : 3 + α ≠ 0) (γ : ℝ) (μ : ℂ) :
    ((jacD w α γ (ptD3 α)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((3 * (γ - α * (1 + w)) / (3 + α) : ℝ) : ℂ) ∨
        μ = ((-3 * α / (2 * (3 + α)) : ℝ) : ℂ) := by
  rw [jacD_ptD3 w h3α γ]
  exact charpoly_mat2_of_triangular (Or.inl rfl) μ

/-- At `D₃ = ptD3 α` (`α > 0`), the deceleration parameter equals `-1` (de Sitter acceleration). -/
theorem decelerationParam_ptD3 (w : ℝ) {α : ℝ} (hα : 0 < α) :
    decelerationParam w α (ptD3 α).1 (ptD3 α).2 = -1 := by
  have hz := ptD3_snd_mem_Ioo hα
  exact (regZ_eq_zero_iff_decelerationParam_eq_neg_one hz.1.ne' hz.2.ne).mp
    (by simpa [vfD_def] using congrArg Prod.snd (vfD_ptD3_eq_zero w (by linarith) 0))

/-- For `α > 0` and `γ < α * (1 + w)`, `D₃ = ptD3 α` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_vfD_ptD3 {w α γ : ℝ} (hα : 0 < α) (hγ : γ < α * (1 + w)) :
    ODE.IsLocallyAsymptoticallyStable (vfD w α γ) (ptD3 α) := by
  have h3α : 0 < 3 + α := by linarith
  have hM := jacD_ptD3 w h3α.ne' γ
  have heig1 : 3 * (γ - α * (1 + w)) / (3 + α) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h3α
  have heig2 : -3 * α / (2 * (3 + α)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  have htr : (jacD w α γ (ptD3 α)).trace < 0 := by
    rw [hM, mat2_trace]; linarith
  have hdet : 0 < (jacD w α γ (ptD3 α)).det := by
    rw [hM, mat2_det, zero_mul, sub_zero]
    exact mul_pos_of_neg_of_neg heig1 heig2
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (vfD_ptD3_eq_zero w h3α.ne' γ) (hasFDerivAt_vfD w α γ (ptD3 α)) htr hdet

/-- For `α > 0` and `γ < α * (1 + w)`, `D₃ = ptD3 α` is Lyapunov stable in `physicalDomain`. -/
theorem isLyapunovStableIn_vfD_ptD3 {w α γ : ℝ} (hα : 0 < α) (hγ : γ < α * (1 + w)) :
    ODE.IsLyapunovStableIn (vfD w α γ) physicalDomain (ptD3 α) :=
  isLyapunovStableIn_of_isLocallyAsymptoticallyStable_of_mem
    (isLocallyAsymptoticallyStable_vfD_ptD3 hα hγ) (ptD3_mem_physicalDomain hα)

/-- In the admissible region `α > 0`, `w ≥ 0`, `γ ≤ 0`, `D₃ = ptD3 α` is locally asymptotically
stable. -/
theorem isLocallyAsymptoticallyStable_vfD_ptD3_of_nonpos {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hγ : γ ≤ 0) : ODE.IsLocallyAsymptoticallyStable (vfD w α γ) (ptD3 α) :=
  isLocallyAsymptoticallyStable_vfD_ptD3 hα (by nlinarith)

/-- Jacobian of `vfD` along the critical line `D₄(x_c, 0)` when `w = 0`. -/
theorem jacD_d4 (α γ xc : ℝ) :
    jacD 0 α γ (xc, 0) = mat2 0 ((1 - xc) * (-γ + α * xc)) 0 (3 / 2) := by
  simp [jacD_apply]

/-- Eigenvalues of `vfD` along `D₄(x_c, 0)` (`w = 0`) are `(0, 3 / 2)`. -/
theorem charpoly_vfD_d4 (α γ xc : ℝ) (μ : ℂ) :
    ((jacD 0 α γ (xc, 0)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 0 ∨ μ = ((3 / 2 : ℝ) : ℂ) := by
  rw [jacD_d4]
  exact (charpoly_mat2_of_triangular (Or.inr rfl) μ).trans (by simp)

/-- Along `D₄(x_c, 0)` (`w = 0`), `q = 1 / 2` (decelerating). -/
theorem decelerationParam_ptD4 (α xc : ℝ) : decelerationParam 0 α xc 0 = 1 / 2 := by
  simp [decelerationParam_apply]

/-- Every point `D₄(x_c, 0)` (`x_c ∈ [0, 1]`, `w = 0`) is unstable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfD_d4 (α γ : ℝ) {xc : ℝ} (hxc : xc ∈ Icc (0 : ℝ) 1) :
    ¬ ODE.IsLyapunovStableIn (vfD 0 α γ) physicalDomain (xc, 0) :=
  not_isLyapunovStableIn_of_z_pos (w := 0) (α := α) (contDiff_vfD 0 α γ)
    (fun _ ↦ by rw [vfD_def]) hxc (by norm_num)

/-- Every point `D₄(x_c, 0)` (`x_c ∈ [0, 1]`, `w = 0`) is unconstrainedly unstable. -/
theorem not_isLyapunovStable_vfD_d4 (α γ : ℝ) {xc : ℝ} (hxc : xc ∈ Icc (0 : ℝ) 1) :
    ¬ ODE.IsLyapunovStable (vfD 0 α γ) (xc, 0) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (mem_physicalDomain_iff.mpr ⟨hxc, le_rfl, zero_le_one⟩)
    (not_isLyapunovStableIn_vfD_d4 α γ hxc)

/-! ### 6. Interior Saddle Determinant and Absence of Accelerating Scaling Attractors -/

/-- Any interior equilibrium `p ∈ (0, 1) × (0, 1)` of `vfD w α γ` (`0 < α`, `0 ≤ w`) has
strictly negative Jacobian determinant, and is therefore a hyperbolic saddle. -/
theorem jacD_det_neg_of_mem_interior_eq_zero {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (h0 : vfD w α γ p = 0) :
    (jacD w α γ p).det < 0 := by
  have hx1 : p.1 ≠ 1 := hp.1.2.ne
  have hz0 : p.2 ≠ 0 := hp.2.1.ne'
  have hz1 : p.2 ≠ 1 := hp.2.2.ne
  have h1x_pos : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
  have h1z_pos : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
  obtain ⟨hlin0, hf2⟩ := vfD_interior_eq_zero_rels hx1 hz0 hz1 h0
  have hlin : γ * p.2 = p.1 * (3 * w * (1 - p.2) + α * p.2) := by linarith
  have ha_eq : (jacD w α γ p) 0 0 = (1 - p.1) * (3 * w * (1 - p.2) + α * p.2) := by
    simp only [jacD_apply, mat2_00]; linarith
  have hb_eq : p.2 * ((jacD w α γ p) 0 1) = -3 * w * p.1 * (1 - p.1) := by
    simp only [jacD_apply, mat2_01]; linear_combination -((1 - p.1) * hlin)
  have hc_eq : (jacD w α γ p) 1 0 =
      -(3 / 2) * p.2 * (1 - p.2) * (w * (1 - p.2) + α * p.2 / 3) := by
    simp only [jacD_apply, mat2_10]; ring
  have hd_eq : (jacD w α γ p) 1 1 =
      -(3 / 2) * p.2 * (1 - p.2) * (1 + w * (1 - p.1) + α * p.1 / 3) := by
    simp only [jacD_apply, mat2_11]; rw [hf2]; ring
  have ha_pos : 0 < (jacD w α γ p) 0 0 := by
    rw [ha_eq]
    have hbr : 0 < 3 * w * (1 - p.2) + α * p.2 := by
      have : 0 ≤ 3 * w * (1 - p.2) := mul_nonneg (mul_nonneg (by norm_num) hw) h1z_pos.le
      have : 0 < α * p.2 := mul_pos hα hp.2.1
      linarith
    exact mul_pos h1x_pos hbr
  have hb_le : (jacD w α γ p) 0 1 ≤ 0 := by
    have hnonpos : p.2 * ((jacD w α γ p) 0 1) ≤ 0 := by
      rw [hb_eq]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hw)
          hp.1.1.le) h1x_pos.le
    exact nonpos_of_mul_nonpos_right hnonpos hp.2.1
  have hc_neg : (jacD w α γ p) 1 0 < 0 := by
    rw [hc_eq]
    have h1 : 0 < (3 / 2 : ℝ) * p.2 * (1 - p.2) := mul_pos (mul_pos (by norm_num) hp.2.1) h1z_pos
    have h2 : 0 < w * (1 - p.2) + α * p.2 / 3 := by
      have : 0 ≤ w * (1 - p.2) := mul_nonneg hw h1z_pos.le
      have : 0 < α * p.2 / 3 := div_pos (mul_pos hα hp.2.1) (by norm_num)
      linarith
    nlinarith
  have hd_neg : (jacD w α γ p) 1 1 < 0 := by
    rw [hd_eq]
    have h1 : 0 < (3 / 2 : ℝ) * p.2 * (1 - p.2) := mul_pos (mul_pos (by norm_num) hp.2.1) h1z_pos
    have h2 : 0 < 1 + w * (1 - p.1) + α * p.1 / 3 := by
      have : 0 ≤ w * (1 - p.1) := mul_nonneg hw h1x_pos.le
      have : 0 < α * p.1 / 3 := div_pos (mul_pos hα hp.1.1) (by norm_num)
      linarith
    nlinarith
  rw [Matrix.det_fin_two]
  have had : (jacD w α γ p) 0 0 * (jacD w α γ p) 1 1 < 0 := mul_neg_of_pos_of_neg ha_pos hd_neg
  have hbc : 0 ≤ (jacD w α γ p) 0 1 * (jacD w α γ p) 1 0 :=
    mul_nonneg_of_nonpos_of_nonpos hb_le hc_neg.le
  linarith

/-- In the reversed-flow regime `0 < γ < α * (1 + w)` (`0 < α`, `0 ≤ w`, outside Table 2's
allowed region `γ < 0`, supporting Sec. 3.2.2 L772 and Sec. 4 L1168 on energy flow in either
direction), `ptD_int w α γ` has strictly negative Jacobian determinant (hyperbolic saddle). -/
theorem jacD_ptD_int_det_neg {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hγ_pos : 0 < γ)
    (hγ_lt : γ < α * (1 + w)) : (jacD w α γ (ptD_int w α γ)).det < 0 :=
  jacD_det_neg_of_mem_interior_eq_zero hα hw (ptD_int_mem_interior hα hw hγ_pos hγ_lt)
    (vfD_ptD_int_eq_zero (ptD_int_den_x_pos hα hw hγ_pos.le).ne'
      (ptD_int_den_z_pos hw hγ_pos.le).ne')

/-- In the reversed-flow regime `0 < γ < α * (1 + w)` (`0 < α`, `0 ≤ w`, outside Table 2's
allowed region `γ < 0`), `ptD_int w α γ` is not Lyapunov stable (unconstrained saddle
instability). -/
theorem not_isLyapunovStable_vfD_ptD_int {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hγ_pos : 0 < γ) (hγ_lt : γ < α * (1 + w)) :
    ¬ ODE.IsLyapunovStable (vfD w α γ) (ptD_int w α γ) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (vfD_ptD_int_eq_zero (ptD_int_den_x_pos hα hw hγ_pos.le).ne'
      (ptD_int_den_z_pos hw hγ_pos.le).ne')
    (contDiff_vfD w α γ).contDiffAt (hasFDerivAt_vfD w α γ (ptD_int w α γ))
    (jacD_ptD_int_det_neg hα hw hγ_pos hγ_lt)

/-- In the reversed-flow regime `0 < γ < α * (1 + w)` (`0 < α`, `0 ≤ w`, outside Table 2's
allowed region `γ < 0`), `ptD_int w α γ` is not Lyapunov stable in `physicalDomain`. -/
theorem not_isLyapunovStableIn_vfD_ptD_int {w α γ : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hγ_pos : 0 < γ) (hγ_lt : γ < α * (1 + w)) :
    ¬ ODE.IsLyapunovStableIn (vfD w α γ) physicalDomain (ptD_int w α γ) := by
  have hint := ptD_int_mem_interior hα hw hγ_pos hγ_lt
  rw [isLyapunovStableIn_physicalDomain_iff_of_interior hint.1 hint.2]
  exact not_isLyapunovStable_vfD_ptD_int hα hw hγ_pos hγ_lt

/-- **Main Model D non-existence theorem**: for `α > 0`, `w ≥ 0`, and **any** `γ : ℝ`, no strict
interior point `p ∈ (0, 1) × (0, 1)` is Lyapunov stable in `physicalDomain` for `vfD w α γ`.
Hence local interactions proportional to `ρ_f` of the form `Q = Γ̃ ρ_f` never admit an
accelerating scaling attractor. -/
theorem no_scaling_attractor_vfD {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (γ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ¬ ODE.IsLyapunovStableIn (vfD w α γ) physicalDomain p := by
  intro hstab
  rw [isLyapunovStableIn_physicalDomain_iff_of_interior hp.1 hp.2] at hstab
  have hdet := jacD_det_neg_of_mem_interior_eq_zero hα hw hp hstab.apply_eq_zero
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hstab.apply_eq_zero
    (contDiff_vfD w α γ).contDiffAt (hasFDerivAt_vfD w α γ p) hdet
    hstab

/-- Corollary of `no_scaling_attractor_vfD`: for `α > 0`, `w ≥ 0`, and **any** `γ : ℝ`, no
interior point `p ∈ (0, 1) × (0, 1)` is unconstrainedly Lyapunov stable for `vfD w α γ`. -/
theorem not_isLyapunovStable_vfD_of_mem_interior {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (γ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ¬ ODE.IsLyapunovStable (vfD w α γ) p := fun hstab ↦
  no_scaling_attractor_vfD hα hw γ hp
    ((isLyapunovStableIn_physicalDomain_iff_of_interior hp.1 hp.2).mpr hstab)

/-- Corollary of `no_scaling_attractor_vfD`: for `α > 0`, `w ≥ 0`, and **any** `γ : ℝ`, no
interior point `p ∈ (0, 1) × (0, 1)` is locally asymptotically stable for `vfD w α γ`. -/
theorem not_isLocallyAsymptoticallyStable_vfD_of_mem_interior {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (γ : ℝ) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vfD w α γ) p := fun hstab ↦
  not_isLyapunovStable_vfD_of_mem_interior hα hw γ hp hstab.isLyapunovStable

end Papers.arxiv_2604_21770
