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
# Dynamical Setup, Invariance, Equilibrium Classification, and Jacobian of Model F

Setup and phase-space classification submodule for Model F (`Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`,
`ν = Γ̄ / H₀`) from Section 3.3.2 and Table 3 (`\label{tab:model3-positive-w}`, lines
1455–1497 and 1510–1513) of Halder et al. (`arXiv:2604.21770v2`):

* Critical points `ptF0`–`ptF7`, omitted equilibrium curve `ptFcurve` (`w = 0, ν = α`), and
  Table 3 caption expressions `phiF_R`, `phiF_S`, `phiF_T`.
* Unconditional positive invariance of `x ∈ {0, 1}`, `z ∈ {0, 1}`, and `physicalDomain`
  (`isPositivelyInvariant_vfF_boundaries`, `vfF_mem_physicalDomain_of_local`), with unique global
  forward ODE existence (`isGlobalForwardODESol_vfF`).
* Complete equilibrium classification (`vfF_eq_zero_iff_mem_interior`,
  `vfF_eq_zero_iff_mem_physicalDomain`) and exact Jacobian `jacF` (`hasFDerivAt_vfF`).

## Main definitions

* `ptF0`, `ptF1`, `ptF2`, `ptF3`, `ptF4`, `ptF5`, `ptF6`, `ptF7`, `ptFcurve`
* `phiF_R`, `phiF_S`, `phiF_T`, `jacF`

## Main results

* `isPositivelyInvariant_vfF_boundaries`, `vfF_mem_physicalDomain_of_local`,
  `isGlobalForwardODESol_vfF`
* `vfF_eq_zero_iff_mem_interior`, `vfF_eq_zero_iff_mem_physicalDomain`, `hasFDerivAt_vfF`

## Source correspondence

- `Matter_Creation+interaction.tex`: Sec. 3.3.2 (lines 874–929)
  and Table 3 (lines 1455–1497, 1510–1513).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### 1. Critical Points and Caption Auxiliary Expressions -/

/-- Critical point `F₀ = (0, 0)`. -/
def ptF0 : ℝ × ℝ := (0, 0)
/-- Definitional equality for `ptF0`. -/
theorem ptF0_def : ptF0 = (0, 0) := by rfl
/-- Evaluation lemma for `ptF0`. -/
@[simp, grind =] theorem ptF0_apply : ptF0 = (0, 0) := by rfl

/-- Critical point `F₁ = (1, 0)`. -/
def ptF1 : ℝ × ℝ := (1, 0)
/-- Definitional equality for `ptF1`. -/
theorem ptF1_def : ptF1 = (1, 0) := by rfl
/-- Evaluation lemma for `ptF1`. -/
@[simp, grind =] theorem ptF1_apply : ptF1 = (1, 0) := by rfl

/-- Critical point `F₂ = (0, 1)`. -/
def ptF2 : ℝ × ℝ := (0, 1)
/-- Definitional equality for `ptF2`. -/
theorem ptF2_def : ptF2 = (0, 1) := by rfl
/-- Evaluation lemma for `ptF2`. -/
@[simp, grind =] theorem ptF2_apply : ptF2 = (0, 1) := by rfl

/-- Critical point `F₃ = (1, 1)`. -/
def ptF3 : ℝ × ℝ := (1, 1)
/-- Definitional equality for `ptF3`. -/
theorem ptF3_def : ptF3 = (1, 1) := by rfl
/-- Evaluation lemma for `ptF3`. -/
@[simp, grind =] theorem ptF3_apply : ptF3 = (1, 1) := by rfl

/-- Critical point `F₄ = (1, 3 / (3 + α))`. -/
noncomputable def ptF4 (α : ℝ) : ℝ × ℝ := (1, 3 / (3 + α))
/-- Definitional equality for `ptF4`. -/
theorem ptF4_def (α : ℝ) : ptF4 α = (1, 3 / (3 + α)) := by rfl
/-- Evaluation lemma for `ptF4`. -/
@[simp, grind =] theorem ptF4_apply (α : ℝ) : ptF4 α = (1, 3 / (3 + α)) := by rfl

/-- Interior coexistence point `F₅ = ((1 + w)(ν - α)/(ν w), 3 w / (3 w + ν - α))`. -/
noncomputable def ptF5 (w α ν : ℝ) : ℝ × ℝ :=
  ((1 + w) * (ν - α) / (ν * w), 3 * w / (3 * w + ν - α))
/-- Definitional equality for `ptF5`. -/
theorem ptF5_def (w α ν : ℝ) :
    ptF5 w α ν = ((1 + w) * (ν - α) / (ν * w), 3 * w / (3 * w + ν - α)) := by rfl
/-- Evaluation lemma for `ptF5`. -/
@[simp, grind =] theorem ptF5_apply (w α ν : ℝ) :
    ptF5 w α ν = ((1 + w) * (ν - α) / (ν * w), 3 * w / (3 * w + ν - α)) := by rfl

/-- Critical line `F₆(x_c) = (x_c, 1)` occurring when `ν = α`. -/
def ptF6 (xc : ℝ) : ℝ × ℝ := (xc, 1)
/-- Definitional equality for `ptF6`. -/
theorem ptF6_def (xc : ℝ) : ptF6 xc = (xc, 1) := by rfl
/-- Evaluation lemma for `ptF6`. -/
@[simp, grind =] theorem ptF6_apply (xc : ℝ) : ptF6 xc = (xc, 1) := by rfl

/-- Critical line `F₇(x_c) = (x_c, 0)` occurring when `w = 0`. -/
def ptF7 (xc : ℝ) : ℝ × ℝ := (xc, 0)
/-- Definitional equality for `ptF7`. -/
theorem ptF7_def (xc : ℝ) : ptF7 xc = (xc, 0) := by rfl
/-- Evaluation lemma for `ptF7`. -/
@[simp, grind =] theorem ptF7_apply (xc : ℝ) : ptF7 xc = (xc, 0) := by rfl

/-- Omitted coexistence equilibrium curve `ptFcurve α x_c = (x_c, 3 / (3 + α x_c))` at
`w = 0, ν = α`. -/
noncomputable def ptFcurve (α xc : ℝ) : ℝ × ℝ := (xc, 3 / (3 + α * xc))
/-- Definitional equality for `ptFcurve`. -/
theorem ptFcurve_def (α xc : ℝ) : ptFcurve α xc = (xc, 3 / (3 + α * xc)) := by rfl
/-- Evaluation lemma for `ptFcurve`. -/
@[simp, grind =] theorem ptFcurve_apply (α xc : ℝ) :
    ptFcurve α xc = (xc, 3 / (3 + α * xc)) := by rfl

/-- Table 3 caption denominator `R = 4 ν (3 w - α + ν)` for the `F₅` eigenvalues `Φ_{1,2}`. -/
def phiF_R (w α ν : ℝ) : ℝ := 4 * ν * (3 * w - α + ν)
/-- Definitional equality for `phiF_R`. -/
theorem phiF_R_def (w α ν : ℝ) : phiF_R w α ν = 4 * ν * (3 * w - α + ν) := by rfl
/-- Evaluation lemma for `phiF_R`. -/
@[simp, grind =] theorem phiF_R_apply (w α ν : ℝ) :
    phiF_R w α ν = 4 * ν * (3 * w - α + ν) := by rfl

/-- Table 3 caption linear coefficient `S = 3 α (1 + w)` for the `F₅` eigenvalues `Φ_{1,2}`. -/
def phiF_S (w α _ν : ℝ) : ℝ := 3 * α * (1 + w)
/-- Definitional equality for `phiF_S`. -/
theorem phiF_S_def (w α ν : ℝ) : phiF_S w α ν = 3 * α * (1 + w) := by rfl
/-- Evaluation lemma for `phiF_S`. -/
@[simp, grind =] theorem phiF_S_apply (w α ν : ℝ) :
    phiF_S w α ν = 3 * α * (1 + w) := by rfl

/-- Table 3 caption discriminant `T` for the `F₅` eigenvalues `Φ_{1,2}`. -/
def phiF_T (w α ν : ℝ) : ℝ :=
  9 * (1 + w) * ((1 + w) * α ^ 2 + 8 * (1 + w) * α * ν - 8 * ν ^ 2)
/-- Definitional equality for `phiF_T`. -/
theorem phiF_T_def (w α ν : ℝ) :
    phiF_T w α ν = 9 * (1 + w) * ((1 + w) * α ^ 2 + 8 * (1 + w) * α * ν - 8 * ν ^ 2) := by rfl
/-- Evaluation lemma for `phiF_T`. -/
@[simp, grind =] theorem phiF_T_apply (w α ν : ℝ) :
    phiF_T w α ν = 9 * (1 + w) * ((1 + w) * α ^ 2 + 8 * (1 + w) * α * ν - 8 * ν ^ 2) := by rfl

/-! ### 2. Invariant Manifolds and Global Forward ODE Existence -/

/-- The `x`-component of `vfF w α ν` vanishes along `x = 0`. -/
theorem vfF_fst_zero (w α ν z : ℝ) : (vfF w α ν (0, z)).1 = 0 := by simp [vfF_apply]

/-- The `x`-component of `vfF w α ν` vanishes along `x = 1`. -/
theorem vfF_fst_one (w α ν z : ℝ) : (vfF w α ν (1, z)).1 = 0 := by simp [vfF_apply]

/-- The `z`-component of `vfF w α ν` vanishes along `z = 0`. -/
theorem vfF_snd_zero (w α ν x : ℝ) : (vfF w α ν (x, 0)).2 = 0 := by simp [vfF_apply]

/-- The `z`-component of `vfF w α ν` vanishes along `z = 1`. -/
theorem vfF_snd_one (w α ν x : ℝ) : (vfF w α ν (x, 1)).2 = 0 := by simp [vfF_apply]

/-- The second component of `vfF w α ν` coincides with `regZ w α`. -/
theorem vfF_snd (w α ν : ℝ) (p : ℝ × ℝ) : (vfF w α ν p).2 = regZ w α p := by rw [vfF_def]

private lemma zero_of_hasDerivWithinAt_mul_factor {u g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (g s * u s) (Icc 0 T) s)
    (hu0 : u 0 = 0) : ∀ t ∈ Icc 0 T, u t = 0 := fun t ht ↦ by
  have h1 := nonneg_of_hasDerivWithinAt_mul_factor hg hu (le_of_eq hu0.symm) t ht
  have h2 := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ -u s) hg
    (fun s hs ↦ (hu s hs).neg.congr_deriv (by ring)) (by simp [hu0]) t ht
  linarith

private lemma isPositivelyInvariant_of_factor {f : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (u : ℝ × ℝ → ℝ) (u' : (ℝ × ℝ) →L[ℝ] ℝ) (g : ℝ × ℝ → ℝ)
    (hS : ∀ p, p ∈ S ↔ u p = 0) (hu : ∀ p, HasFDerivAt u u' p) (hg : Continuous g)
    (hfg : ∀ p, u' (f p) = g p * u p) : ODE.IsPositivelyInvariant f S := fun x hx hx₀ t ht ↦ by
  have hloc := hx.restrict_Icc ht
  exact (hS (x t)).mpr <| zero_of_hasDerivWithinAt_mul_factor
    (hg.comp_continuousOn hloc.continuousOn)
    (fun s hs ↦ ((hu (x s)).comp_hasDerivWithinAt s (hloc.hasDerivWithinAt hs)).congr_deriv
      (hfg (x s))) ((hS (x 0)).mp hx₀) t ⟨ht, le_rfl⟩

private lemma vfF_x_mem_Icc_of_local {w α ν : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfF w α ν) univ p₀ T x) (hx₀ : (x 0).1 ∈ Icc 0 1) :
    ∀ t ∈ Icc 0 T, (x t).1 ∈ Icc 0 1 := by
  have hx1 := continuous_fst.comp_continuousOn hx.continuousOn
  have hx2 := continuous_snd.comp_continuousOn hx.continuousOn
  have hd : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ (x r).1) ((vfF w α ν (x s)).1) (Icc 0 T) s := fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
  have hge0 := nonneg_of_hasDerivWithinAt_mul_factor
    (g := fun s ↦ (1 - (x s).1) * (-ν * (x s).2 + 3 * w * (1 - (x s).2) + α * (x s).2))
    (by fun_prop) (fun s hs ↦ (hd s hs).congr_deriv (by simp [vfF_apply]; ring)) hx₀.1
  have h1x := nonneg_of_hasDerivWithinAt_mul_factor (u := fun s ↦ 1 - (x s).1)
    (g := fun s ↦ -(x s).1 * (-ν * (x s).2 + 3 * w * (1 - (x s).2) + α * (x s).2))
    (by fun_prop)
    (fun s hs ↦ ((hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub (hd s hs)).congr_deriv
      (by simp [vfF_apply]; ring)) (sub_nonneg.mpr hx₀.2)
  exact fun t ht ↦ ⟨hge0 t ht, by linarith [h1x t ht]⟩

/-- The four boundary manifolds `x = 0`, `x = 1`, `z = 0`, and `z = 1` are positively invariant
for `vfF w α ν` across all parameter values `w, α, ν : ℝ`. -/
theorem isPositivelyInvariant_vfF_boundaries (w α ν : ℝ) :
    ODE.IsPositivelyInvariant (vfF w α ν) {p : ℝ × ℝ | p.1 = 0} ∧
    ODE.IsPositivelyInvariant (vfF w α ν) {p : ℝ × ℝ | p.1 = 1} ∧
    ODE.IsPositivelyInvariant (vfF w α ν) {p : ℝ × ℝ | p.2 = 0} ∧
    ODE.IsPositivelyInvariant (vfF w α ν) {p : ℝ × ℝ | p.2 = 1} :=
  ⟨isPositivelyInvariant_of_factor Prod.fst _
      (fun p ↦ (1 - p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2))
      (fun _ ↦ Iff.rfl) (fun p ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p))
      (by fun_prop) fun p ↦ by simp [vfF_apply]; ring,
   isPositivelyInvariant_of_factor (fun p ↦ 1 - p.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ)
      (fun p ↦ -p.1 * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2))
      (fun _ ↦ ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩)
      (fun p ↦ ((hasFDerivAt_const (1 : ℝ) p).sub
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p))).congr_fderiv (zero_sub _))
      (by fun_prop) fun p ↦ by simp [vfF_apply]; ring,
   isPositivelyInvariant_of_factor Prod.snd _
      (fun p ↦ (3 / 2) * (1 - p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3))
      (fun _ ↦ Iff.rfl) (fun p ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
      (by fun_prop) fun p ↦ by simp [vfF_apply]; ring,
   isPositivelyInvariant_of_factor (fun p ↦ 1 - p.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun p ↦ -(3 / 2) * p.2 * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3))
      (fun _ ↦ ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩)
      (fun p ↦ ((hasFDerivAt_const (1 : ℝ) p).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))).congr_fderiv (zero_sub _))
      (by fun_prop) fun p ↦ by simp [vfF_apply]; ring⟩

/-- Any local forward ODE solution of `vfF w α ν` starting in `physicalDomain` stays inside
`physicalDomain` on `[0, T]`. -/
theorem vfF_mem_physicalDomain_of_local (w α ν : ℝ) {T : ℝ}
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ physicalDomain) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (vfF w α ν) univ p₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ physicalDomain := fun t ht ↦ by
  have hx0_in := mem_physicalDomain_iff.mp (hx.apply_zero ▸ hp₀)
  exact mem_physicalDomain_iff.mpr
    ⟨vfF_x_mem_Icc_of_local hx hx0_in.1 t ht,
     z_mem_Icc_of_regZ (f := vfF w α ν) (vfF_snd w α ν) hx hx0_in.2 t ht⟩

/-- Unconditionally for all `w, α, ν : ℝ`, `physicalDomain` is positively invariant under
`vfF w α ν` and every initial state in `physicalDomain` admits a unique global forward ODE
solution inside `physicalDomain`. -/
theorem isGlobalForwardODESol_vfF (w α ν : ℝ) :
    ODE.IsPositivelyInvariant (vfF w α ν) physicalDomain ∧
      ∀ p₀ ∈ physicalDomain, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (vfF w α ν) physicalDomain p₀ x ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vfF w α ν) physicalDomain p₀ y →
          EqOn y x (Ici 0) :=
  isGlobalForwardODESol_of_physicalDomain_trap (locallyLipschitzOn_vfF w α ν)
    fun _ _ _ hp₀ _ hx ↦ vfF_mem_physicalDomain_of_local w α ν hp₀ hx

/-! ### 3. Equilibria, Omitted Equilibrium Curve, and Complete Classification -/

/-- `F₀ = (0, 0)` belongs to `physicalDomain`. -/
theorem ptF0_mem_physicalDomain : ptF0 ∈ physicalDomain := by simp [mem_physicalDomain_iff]

/-- `F₁ = (1, 0)` belongs to `physicalDomain`. -/
theorem ptF1_mem_physicalDomain : ptF1 ∈ physicalDomain := by simp [mem_physicalDomain_iff]

/-- `F₂ = (0, 1)` belongs to `physicalDomain`. -/
theorem ptF2_mem_physicalDomain : ptF2 ∈ physicalDomain := by simp [mem_physicalDomain_iff]

/-- `F₃ = (1, 1)` belongs to `physicalDomain`. -/
theorem ptF3_mem_physicalDomain : ptF3 ∈ physicalDomain := by simp [mem_physicalDomain_iff]

/-- For `α > 0`, the `z`-coordinate `3 / (3 + α)` of `F₄` lies in `(0, 1)`. -/
theorem ptF4_snd_mem_Ioo {α : ℝ} (hα : 0 < α) : (ptF4 α).2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [ptF4_apply, mem_Ioo]
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For `α > 0`, `F₄ = (1, 3 / (3 + α))` belongs to `physicalDomain`. -/
theorem ptF4_mem_physicalDomain {α : ℝ} (hα : 0 < α) : ptF4 α ∈ physicalDomain :=
  mem_physicalDomain_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self (ptF4_snd_mem_Ioo hα)⟩

/-- `F₀ = (0, 0)` is an equilibrium of `vfF w α ν`. -/
theorem vfF_ptF0 (w α ν : ℝ) : vfF w α ν ptF0 = 0 := by simp [vfF_apply, ptF0_apply]

/-- `F₁ = (1, 0)` is an equilibrium of `vfF w α ν`. -/
theorem vfF_ptF1 (w α ν : ℝ) : vfF w α ν ptF1 = 0 := by simp [vfF_apply, ptF1_apply]

/-- `F₂ = (0, 1)` is an equilibrium of `vfF w α ν`. -/
theorem vfF_ptF2 (w α ν : ℝ) : vfF w α ν ptF2 = 0 := by simp [vfF_apply, ptF2_apply]

/-- `F₃ = (1, 1)` is an equilibrium of `vfF w α ν`. -/
theorem vfF_ptF3 (w α ν : ℝ) : vfF w α ν ptF3 = 0 := by simp [vfF_apply, ptF3_apply]

/-- For `α > 0`, `F₄` is an equilibrium of `vfF w α ν`. -/
theorem vfF_ptF4 (w : ℝ) {α : ℝ} (hα : 0 < α) (ν : ℝ) : vfF w α ν (ptF4 α) = 0 := by
  ext <;> simp only [vfF_apply, ptF4_apply, Prod.fst_zero, Prod.snd_zero] <;>
    field_simp [show 3 + α ≠ 0 by linarith] <;> ring

/-- Positivity of `α`, `ν`, `ν * w`, and `3 * w + ν - α` in the interior `F₅` regime
`0 < w` and `α < ν < α (1 + w)`. -/
theorem ptF5_pos_aux {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    0 < α ∧ 0 < ν ∧ 0 < ν * w ∧ 0 < 3 * w + ν - α :=
  have hα : 0 < α := pos_of_mul_pos_left (by linarith : 0 < α * w) hw.le
  ⟨hα, by linarith, mul_pos (by linarith) hw, by linarith⟩

/-- Algebraic identities for `1 - (ptF5 w α ν).1`, `1 - (ptF5 w α ν).2`, and
`1 + w * (1 - (ptF5 w α ν).1)`. -/
theorem ptF5_one_sub_eqs {w α ν : ℝ} (hw : w ≠ 0) (hν : ν ≠ 0) (hDz : 3 * w + ν - α ≠ 0) :
    1 - (ptF5 w α ν).1 = (α * (1 + w) - ν) / (ν * w) ∧
    1 - (ptF5 w α ν).2 = (ν - α) / (3 * w + ν - α) ∧
    1 + w * (1 - (ptF5 w α ν).1) = α * (1 + w) / ν :=
  ⟨by rw [ptF5_apply, one_sub_div (mul_ne_zero hν hw)]; ring,
   by rw [ptF5_apply, one_sub_div hDz]; ring,
   by rw [ptF5_apply, one_sub_div (mul_ne_zero hν hw)]; field_simp [hw, hν]; ring⟩

/-- For `0 < w` and `α < ν < α (1 + w)`, `F₅` is an equilibrium of `vfF w α ν`. -/
theorem vfF_ptF5 {w α ν : ℝ} (hw : 0 < w) (hαν : α < ν) (hνw : ν < α * (1 + w)) :
    vfF w α ν (ptF5 w α ν) = 0 := by
  obtain ⟨_, hν, _, hDz⟩ := ptF5_pos_aux hw hαν hνw
  obtain ⟨_, h1z, h1wx⟩ := ptF5_one_sub_eqs hw.ne' hν.ne' hDz.ne'
  ext <;> simp only [vfF_apply, Prod.fst_zero, Prod.snd_zero]
  · rw [h1z, ptF5_apply]; ring
  · rw [h1wx, h1z, ptF5_apply, show α * (1 + w) / ν * ((ν - α) / (3 * w + ν - α)) -
      α * ((1 + w) * (ν - α) / (ν * w)) * (3 * w / (3 * w + ν - α)) / 3 = 0 by
      field_simp [hw.ne']; ring, mul_zero]

/-- For `α ≥ 0` and `x_c ∈ [0, 1]`, `ptFcurve α x_c` belongs to `physicalDomain`. -/
theorem ptFcurve_mem_physicalDomain {α xc : ℝ} (hα : 0 ≤ α) (hxc : xc ∈ Icc 0 1) :
    ptFcurve α xc ∈ physicalDomain := by
  have hden : 0 < 3 + α * xc := by nlinarith [hxc.1]
  rw [ptFcurve_apply, mem_physicalDomain_iff]
  exact ⟨hxc, div_nonneg (by norm_num) hden.le, (div_le_one hden).mpr (by nlinarith [hxc.1])⟩

/-- For `α > 0` and `x_c ∈ (0, 1)`, `ptFcurve α x_c` lies in `(0, 1) × (0, 1)`. -/
theorem ptFcurve_mem_interior {α xc : ℝ} (hα : 0 < α) (hxc : xc ∈ Ioo (0 : ℝ) 1) :
    ptFcurve α xc ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hden : 0 < 3 + α * xc := by nlinarith [hxc.1]
  rw [ptFcurve_apply, mem_prod, mem_Ioo, mem_Ioo]
  exact ⟨hxc, div_pos (by norm_num) hden, (div_lt_one hden).mpr (by nlinarith [hxc.1])⟩

/-- At `x_c = 0`, `ptFcurve α 0` coincides with `F₂ = (0, 1)`. -/
theorem ptFcurve_zero (α : ℝ) : ptFcurve α 0 = ptF2 := by simp [ptFcurve_apply, ptF2_apply]

/-- At `x_c = 1`, `ptFcurve α 1` coincides with `F₄ = (1, 3 / (3 + α))`. -/
theorem ptFcurve_one (α : ℝ) : ptFcurve α 1 = ptF4 α := by simp [ptFcurve_apply, ptF4_apply]

/-- **Omitted equilibrium curve (`Table 3`, lines 1455–1497)**: at `w = 0, ν = α` (when
`3 + α * x_c ≠ 0`), every point `ptFcurve α x_c = (x_c, 3 / (3 + α x_c))` is an exact equilibrium
of `vfF 0 α α`. -/
theorem ptFcurve_eq_zero_of_w_zero_eq {α xc : ℝ} (hden : 3 + α * xc ≠ 0) :
    vfF 0 α α (ptFcurve α xc) = 0 := by
  ext <;> simp only [vfF_apply, ptFcurve_apply, Prod.fst_zero, Prod.snd_zero]
  · ring
  · field_simp [hden]; ring

/-- Exact interior equilibrium classification of `vfF w α ν` on `(0, 1) × (0, 1)` for `α > 0`
and `w ≥ 0`. -/
theorem vfF_eq_zero_iff_mem_interior {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (ν : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    vfF w α ν p = 0 ↔
      (0 < w ∧ α < ν ∧ ν < α * (1 + w) ∧ p = ptF5 w α ν) ∨
      (w = 0 ∧ ν = α ∧ p = ptFcurve α p.1) := by
  have hx := hp.1; have hz := hp.2
  constructor
  · intro hvf
    have h1_full := congrArg Prod.fst hvf; have h2_full := congrArg Prod.snd hvf
    simp only [vfF_apply, Prod.fst_zero, Prod.snd_zero] at h1_full h2_full
    have h1 : -ν * p.2 + 3 * w * (1 - p.2) + α * p.2 = 0 :=
      (mul_eq_zero.mp h1_full).resolve_left (mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne'))
    have h2 : (1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3 = 0 :=
      (mul_eq_zero.mp h2_full).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hz.1.ne') (sub_ne_zero.mpr hz.2.ne'))
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · have hν : ν = α := by
        linarith [(mul_eq_zero.mp (show (ν - α) * p.2 = 0 by linarith)).resolve_right hz.1.ne']
      exact Or.inr ⟨rfl, hν, Prod.ext rfl (eq_div_of_mul_eq (by nlinarith [hx.1]) (by linarith))⟩
    · have hαν : α < ν := by
        by_contra hle; push Not at hle
        have : 0 < 3 * w * (1 - p.2) := mul_pos (mul_pos (by norm_num) hw_pos) (sub_pos.mpr hz.2)
        have : (ν - α) * p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.1.le
        linarith
      have hDz : 0 < 3 * w + ν - α := by linarith
      have hcomb : ((1 + w) * (ν - α) - ν * w * p.1) * p.2 = 0 := by
        linear_combination (1 + w * (1 - p.1)) * (-h1) + 3 * w * h2
      have h2'' : ν * w * p.1 = (1 + w) * (ν - α) := by
        linarith [(mul_eq_zero.mp hcomb).resolve_right hz.1.ne']
      have hνw_pos : 0 < ν * w := mul_pos (by linarith) hw_pos
      have hνw_lt : ν < α * (1 + w) := by
        have : (1 + w) * (ν - α) < ν * w := by rw [← h2'']; nlinarith [hx.2, hνw_pos]
        linarith
      exact Or.inl ⟨hw_pos, hαν, hνw_lt, Prod.ext (eq_div_of_mul_eq hνw_pos.ne' (by linarith))
        (eq_div_of_mul_eq hDz.ne' (by linarith))⟩
  · rintro (⟨hw_pos, hαν, hνw, rfl⟩ | ⟨hw0, hνα, hp_eq⟩)
    · exact vfF_ptF5 hw_pos hαν hνw
    · rw [hw0, hνα, hp_eq]
      exact ptFcurve_eq_zero_of_w_zero_eq (by nlinarith [hx.1] : 3 + α * p.1 ≠ 0)

/-- Complete equilibrium classification of `vfF w α ν` on `physicalDomain` for `0 < α` and
`0 ≤ w`, including the omitted curve `(w = 0 ∧ ν = α ∧ p.2 = 3 / (3 + α * p.1))`. -/
theorem vfF_eq_zero_iff_mem_physicalDomain {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (ν : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ physicalDomain) :
    vfF w α ν p = 0 ↔
      p = ptF0 ∨ p = ptF1 ∨ p = ptF2 ∨ p = ptF3 ∨ p = ptF4 α ∨
      (0 < w ∧ α < ν ∧ ν < α * (1 + w) ∧ p = ptF5 w α ν) ∨
      (ν = α ∧ p.2 = 1) ∨
      (w = 0 ∧ p.2 = 0) ∨
      (w = 0 ∧ ν = α ∧ p.2 = 3 / (3 + α * p.1)) := by
  have hp_in := mem_physicalDomain_iff.mp hp
  constructor
  · intro hvf
    have h1 := congrArg Prod.fst hvf; have h2 := congrArg Prod.snd hvf
    simp only [vfF_apply, Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hp2_0 : p.2 = 0
    · rcases eq_or_lt_of_le hw with rfl | hw_pos
      · simp [hp2_0]
      · rw [hp2_0] at h1
        have hx01 : p.1 * (1 - p.1) = 0 :=
          (mul_eq_zero.mp (show 3 * w * (p.1 * (1 - p.1)) = 0 by
            linear_combination h1)).resolve_left (mul_ne_zero (by norm_num) hw_pos.ne')
        rcases mul_eq_zero.mp hx01 with hx0 | hx1
        · exact Or.inl (Prod.ext hx0 hp2_0)
        · simp [Prod.ext_iff, show p.1 = 1 by linarith, hp2_0]
    · by_cases hp2_1 : p.2 = 1
      · by_cases hνα : ν = α
        · simp [hνα, hp2_1]
        · rw [hp2_1] at h1
          have hx01 : p.1 * (1 - p.1) = 0 :=
            (mul_eq_zero.mp (show (α - ν) * (p.1 * (1 - p.1)) = 0 by
              linear_combination h1)).resolve_left (sub_ne_zero.mpr (Ne.symm hνα))
          rcases mul_eq_zero.mp hx01 with hx0 | hx1
          · exact Or.inr (Or.inr (Or.inl (Prod.ext hx0 hp2_1)))
          · simp [Prod.ext_iff, show p.1 = 1 by linarith, hp2_1]
      · have hz_ioo : p.2 ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hp_in.2.1 (Ne.symm hp2_0), lt_of_le_of_ne hp_in.2.2 hp2_1⟩
        have hreg : (1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3 = 0 :=
          (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hz_ioo.1.ne')
            (sub_ne_zero.mpr hz_ioo.2.ne'))
        by_cases hp1_0 : p.1 = 0
        · rw [hp1_0] at hreg; linarith [mul_pos (by linarith : 0 < 1 + w) (sub_pos.mpr hz_ioo.2)]
        · by_cases hp1_1 : p.1 = 1
          · rw [hp1_1] at hreg
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hp1_1
              (eq_div_of_mul_eq (by linarith) (by linarith)))))))
          · rcases (vfF_eq_zero_iff_mem_interior hα hw ν
                ⟨⟨lt_of_le_of_ne hp_in.1.1 (Ne.symm hp1_0), lt_of_le_of_ne hp_in.1.2 hp1_1⟩,
                  hz_ioo⟩).mp hvf with h5 | ⟨hw0, hνα, hp_eq⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
            · simp [hw0, hνα, show p.2 = 3 / (3 + α * p.1) by rw [hp_eq, ptFcurve_apply]]
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨hw_pos, hαν, hνw, rfl⟩ | ⟨rfl, hp2⟩ |
        ⟨rfl, hp2⟩ | ⟨hw0, hνα, hp2⟩)
    · exact vfF_ptF0 w α ν
    · exact vfF_ptF1 w α ν
    · exact vfF_ptF2 w α ν
    · exact vfF_ptF3 w α ν
    · exact vfF_ptF4 w hα ν
    · exact vfF_ptF5 hw_pos hαν hνw
    · ext <;> simp [vfF_apply, hp2]
    · ext <;> simp [vfF_apply, hp2]
    · rw [hw0, hνα, show p = ptFcurve α p.1 from Prod.ext rfl hp2]
      exact ptFcurve_eq_zero_of_w_zero_eq (by nlinarith [hp_in.1.1] : 3 + α * p.1 ≠ 0)

/-! ### 4. Jacobian Matrix `jacF` and Fréchet Derivative -/

/-- Exact `2 × 2` Jacobian matrix of `vfF w α ν` at `p : ℝ × ℝ`. -/
noncomputable def jacF (w α ν : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2
    ((1 - 2 * p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2))
    (p.1 * (1 - p.1) * (α - ν - 3 * w))
    ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
    ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
      p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3)))

/-- Definitional equality for `jacF`. -/
theorem jacF_def (w α ν : ℝ) (p : ℝ × ℝ) :
    jacF w α ν p =
      mat2 ((1 - 2 * p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2))
        (p.1 * (1 - p.1) * (α - ν - 3 * w))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

/-- Evaluation lemma for `jacF`. -/
@[simp, grind =] theorem jacF_apply (w α ν : ℝ) (p : ℝ × ℝ) :
    jacF w α ν p =
      mat2 ((1 - 2 * p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2))
        (p.1 * (1 - p.1) * (α - ν - 3 * w))
        ((3 / 2) * p.2 * (1 - p.2) * (-w * (1 - p.2) - α * p.2 / 3))
        ((3 / 2) * ((1 - 2 * p.2) * ((1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3) +
          p.2 * (1 - p.2) * (-(1 + w * (1 - p.1)) - α * p.1 / 3))) := by rfl

/-- `vfF w α ν` has Fréchet derivative `ODE.prodMatrixCLM (jacF w α ν p)` at every point `p`. -/
theorem hasFDerivAt_vfF (w α ν : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vfF w α ν) (ODE.prodMatrixCLM (jacF w α ν p)) p := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hf1 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ q.1 * (1 - q.1) * (-ν * q.2 + 3 * w * (1 - q.2) + α * q.2))
      (((1 - 2 * p.1) * (-ν * p.2 + 3 * w * (1 - p.2) + α * p.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * (1 - p.1) * (α - ν - 3 * w)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hA := hx.mul ((hasFDerivAt_const (1 : ℝ) p).sub hx)
    have hB := ((hz.const_mul (-ν)).add (((hasFDerivAt_const (1 : ℝ) p).sub hz).const_mul
      (3 * w))).add (hz.const_mul α)
    exact (hA.mul hB).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp; ring)
  rw [show vfF w α ν = fun q : ℝ × ℝ ↦
      (q.1 * (1 - q.1) * (-ν * q.2 + 3 * w * (1 - q.2) + α * q.2), regZ w α q) by
        ext q <;> simp [vfF_apply, regZ_apply], jacF_apply]
  exact hasFDerivAt_prod_of_clm hf1 (hasFDerivAt_regZ w α p)

end Papers.arxiv_2604_21770
