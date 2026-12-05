module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2605_15512.ActiveSet
public import Papers.arxiv_2605_15512.BasicSubroutines

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Convex.Combination

/-!
# Geometric Strong Convexity, Minimal Directional Width, and Quadratic Gap Bounds

Formalization of the geometric constants and subroutine-specific quadratic error bounds from
Section 4.2 (`\label{sec:acc:MP-PFW-AFW}`, `unified.tex` lines 1362–1524) of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`):

- Minimal directional width `minDirectionalWidth` (`\label{def:mdw}`), directional supremum scaling
  `minDirectionalWidth_le_sup`, and strict positivity `minDirectionalWidth_pos` on compact
  origin-symmetric dictionaries containing a nonzero atom.
- Proper active-set family `properActiveSets` (`\mathcal{S}_x`), worst active-atom inner product
  `awayWorstVal` (`\nabla f(x)^\top s_{\mathcal{A}}(x)`), minimal LMO inner product `lmoMinVal`
  (`\nabla f(x)^\top v_{\mathcal{A}}(x)`), directional step ratio `geoGamma`
  (`\gamma_{\mathcal{A}}(y, x)`), geometric strong convexity constant `geoStrongConvexity`
  (`\mu_{\mathcal{A}}`, `\label{def:geo-strong-convexity}`), and an elementary conic-Carathéodory
  proof of `geoStrongConvexity_pos` (Lacoste-Julien and Jaggi 2015, Theorem 6).
- Quadratic gap bounds `quadratic_gap_mp`, `quadratic_gap_pairwise`, and `quadratic_gap_away`
  (`\label{lem:quadratic-gap}` parts (i)–(iii)).

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{def:geo-strong-convexity}`, `\label{def:mdw}`,
  `\label{lem:quadratic-gap}`, `\label{lem:quadratic-gap:mp}`,
  `\label{lem:quadratic-gap:pairwise}`, `\label{lem:quadratic-gap:away}`.

## Formalization notes

In `\label{def:mdw}` and `\label{lem:quadratic-gap:mp}`, `∃ a ∈ A, a ≠ 0` excludes the degenerate
`{0}` dictionary where `\mathrm{lin}(\mathcal{A}) \setminus \{0\} = \emptyset`.
-/

public section

namespace Papers.arxiv_2605_15512

open Filter Metric Set Topology
open scoped RealInnerProductSpace

section MinimalDirectionalWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Minimal directional width (`\label{def:mdw}`, `unified.tex:1401-1411`):**
`w_{\mathcal{A}} := \inf_{d ∈ \mathrm{span}(A) \setminus \{0\}} \sup_{z ∈ A} ⟪z, d⟫ / ‖d‖`. -/
noncomputable def minDirectionalWidth (A : Set E) : ℝ :=
  sInf ((fun d : E ↦ sSup ((fun z : E ↦ ⟪z, d⟫ / ‖d‖) '' A)) ''
    {d ∈ (Submodule.span ℝ A : Set E) | d ≠ 0})

/-- Defining formula for `minDirectionalWidth`. -/
theorem minDirectionalWidth_def (A : Set E) :
    minDirectionalWidth A =
      sInf ((fun d : E ↦ sSup ((fun z : E ↦ ⟪z, d⟫ / ‖d‖) '' A)) ''
        {d ∈ (Submodule.span ℝ A : Set E) | d ≠ 0}) := by
  simp [minDirectionalWidth]

/-- For a bounded nonempty dictionary `A` and any `d ∈ Submodule.span ℝ A`,
`minDirectionalWidth A * ‖d‖ ≤ sSup ((fun z ↦ ⟪z, d⟫) '' A)`. -/
theorem minDirectionalWidth_le_sup {A : Set E}
    (hAbdd : Bornology.IsBounded A) (hAne : A.Nonempty)
    {d : E} (hd : d ∈ Submodule.span ℝ A) :
    minDirectionalWidth A * ‖d‖ ≤ sSup ((fun z : E ↦ ⟪z, d⟫) '' A) := by
  by_cases hd0 : d = 0
  · subst hd0
    have himg : ((fun z : E ↦ ⟪z, (0 : E)⟫) '' A) = {(0 : ℝ)} := by
      ext r; simp only [Set.mem_image, inner_zero_right, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨a, ha⟩ := hAne; ⟨a, ha, hr.symm⟩⟩
    rw [norm_zero, mul_zero, himg, csSup_singleton]
  · obtain ⟨C, hC⟩ := hAbdd.exists_norm_le
    obtain ⟨a₀, ha₀⟩ := hAne
    have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hbdd_unit : ∀ u : E, u ≠ 0 → BddAbove ((fun z : E ↦ ⟪z, u⟫ / ‖u‖) '' A) := fun u hu ↦ by
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      refine ⟨C, fun _ ⟨z, hz, hr⟩ ↦ hr ▸ (div_le_iff₀ hu_pos).mpr ?_⟩
      exact (real_inner_le_norm z u).trans (mul_le_mul_of_nonneg_right (hC z hz) hu_pos.le)
    have hbdd_below : BddBelow ((fun u : E ↦ sSup ((fun z : E ↦ ⟪z, u⟫ / ‖u‖) '' A)) ''
        {u ∈ (Submodule.span ℝ A : Set E) | u ≠ 0}) := by
      refine ⟨-‖a₀‖, ?_⟩
      rintro _ ⟨u, ⟨_, hu_ne⟩, rfl⟩
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hlow : -‖a₀‖ ≤ ⟪a₀, u⟫ / ‖u‖ := by
        rw [le_div_iff₀ hu_pos]; linarith [abs_real_inner_le_norm a₀ u, neg_abs_le ⟪a₀, u⟫]
      exact hlow.trans (le_csSup (hbdd_unit u hu_ne) ⟨a₀, ha₀, rfl⟩)
    have hinf_le : minDirectionalWidth A ≤ sSup ((fun z : E ↦ ⟪z, d⟫ / ‖d‖) '' A) := by
      rw [minDirectionalWidth_def]; exact csInf_le hbdd_below ⟨d, ⟨hd, hd0⟩, rfl⟩
    have hbdd_d : BddAbove ((fun z : E ↦ ⟪z, d⟫) '' A) := ⟨C * ‖d‖, fun _ ⟨z, hz, hr⟩ ↦
      hr ▸ (real_inner_le_norm z d).trans (mul_le_mul_of_nonneg_right (hC z hz) hnorm_pos.le)⟩
    have hscale :
        sSup ((fun z : E ↦ ⟪z, d⟫ / ‖d‖) '' A) * ‖d‖ ≤ sSup ((fun z : E ↦ ⟪z, d⟫) '' A) := by
      rw [← le_div_iff₀ hnorm_pos]
      refine csSup_le ⟨_, a₀, ha₀, rfl⟩ fun _ ⟨z, hz, hr⟩ ↦ ?_
      exact hr ▸ div_le_div_of_nonneg_right (le_csSup hbdd_d ⟨z, hz, rfl⟩) hnorm_pos.le
    exact (mul_le_mul_of_nonneg_right hinf_le hnorm_pos.le).trans hscale

/-- **Strict positivity of minimal directional width (`\label{def:mdw}`):** in a finite-dimensional
real inner product space, every compact origin-symmetric dictionary `A` containing a nonzero atom
satisfies `0 < minDirectionalWidth A`. -/
theorem minDirectionalWidth_pos [FiniteDimensional ℝ E] {A : Set E}
    (hAcpt : IsCompact A) (hsymm : ∀ a ∈ A, -a ∈ A) (hAnz : ∃ a ∈ A, a ≠ 0) :
    0 < minDirectionalWidth A := by
  obtain ⟨a₀, ha₀, ha₀_ne⟩ := hAnz
  have hAne : A.Nonempty := ⟨a₀, ha₀⟩
  obtain ⟨C, hC⟩ := hAcpt.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg a₀).trans (hC a₀ ha₀)
  let V : Submodule ℝ E := Submodule.span ℝ A
  let S_V : Set E := Metric.sphere (0 : E) 1 ∩ (V : Set E)
  have hS_cpt : IsCompact S_V := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact (isCompact_sphere (0 : E) 1).inter_right V.isClosed_of_finiteDimensional
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
  let u₀ : E := ‖a₀‖⁻¹ • a₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₀_pos.le), inv_mul_cancel₀ ha₀_pos.ne']
  have hu₀_mem : u₀ ∈ S_V :=
    ⟨mem_sphere_zero_iff_norm.mpr hu₀_norm, V.smul_mem _ (Submodule.subset_span ha₀)⟩
  let φ : E → ℝ := fun u ↦ sSup ((fun z : E ↦ ⟪z, u⟫) '' A)
  have hbdd_φ : ∀ u : E, BddAbove ((fun z : E ↦ ⟪z, u⟫) '' A) := fun u ↦ ⟨C * ‖u‖,
    fun _ ⟨z, hz, hr⟩ ↦ hr ▸ (real_inner_le_norm z u).trans
      (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg u))⟩
  have hφ_lip : LipschitzWith (Real.toNNReal C) φ := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [Real.coe_toNNReal C hC0, Real.dist_eq, dist_eq_norm, abs_le]
    have hstep : ∀ v₁ v₂ : E, φ v₁ ≤ φ v₂ + C * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
      refine csSup_le (hAne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hsplit : ⟪z, v₁⟫ = ⟪z, v₂⟫ + ⟪z, v₁ - v₂⟫ := by rw [inner_sub_right]; ring
      linarith [le_csSup (hbdd_φ v₂) ⟨z, hz, rfl⟩, (real_inner_le_norm z (v₁ - v₂)).trans
        (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _))]
    have hrev := hstep u₂ u₁; rw [norm_sub_rev] at hrev
    exact ⟨by linarith, by linarith [hstep u₁ u₂]⟩
  have hφ_pos : ∀ u ∈ S_V, 0 < φ u := by
    rintro u ⟨hu_sph, hu_V⟩
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    by_contra hnot_pos; push Not at hnot_pos
    have hz_orth : ∀ z ∈ A, ⟪z, u⟫ = 0 := fun z hz ↦ by
      have h1 : ⟪z, u⟫ ≤ φ u := le_csSup (hbdd_φ u) ⟨z, hz, rfl⟩
      have h2 : -⟪z, u⟫ ≤ φ u := by
        simpa [inner_neg_left] using le_csSup (hbdd_φ u) ⟨-z, hsymm z hz, rfl⟩
      linarith
    have hu_orth : ⟪u, u⟫ = 0 :=
      Submodule.span_induction (p := fun y _ ↦ ⟪y, u⟫ = 0) hz_orth (inner_zero_left u)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu_V
    rw [real_inner_self_eq_norm_sq, hu_norm] at hu_orth; norm_num at hu_orth
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    hS_cpt.exists_isMinOn ⟨u₀, hu₀_mem⟩ hφ_lip.continuous.continuousOn
  rw [minDirectionalWidth_def]
  refine lt_of_lt_of_le (hφ_pos u_min hu_min_mem) (le_csInf ?_ ?_)
  · exact ⟨_, ⟨u₀, ⟨hu₀_mem.2, fun h0 ↦ by simp [h0] at hu₀_norm⟩, rfl⟩⟩
  · rintro _ ⟨d, ⟨hd_V, hd_ne⟩, rfl⟩
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let u : E := ‖d‖⁻¹ • d
    have hu_S : u ∈ S_V := ⟨mem_sphere_zero_iff_norm.mpr (by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']),
      V.smul_mem _ hd_V⟩
    have himg_eq : (fun z : E ↦ ⟪z, d⟫ / ‖d‖) '' A = (fun z : E ↦ ⟪z, u⟫) '' A := by
      ext r; simp only [u, real_inner_smul_right, div_eq_mul_inv, mul_comm ‖d‖⁻¹]
    change φ u_min ≤ sSup ((fun z : E ↦ ⟪z, d⟫ / ‖d‖) '' A)
    rw [himg_eq]; exact hu_min hu_S

end MinimalDirectionalWidth

section GeometricStrongConvexity

/-- Proper active-set family `\mathcal{S}_x` (`\label{def:geo-strong-convexity}`,
`unified.tex:1393-1398`): finite subsets `S ⊆ A` supporting a proper convex representation of
`x`. -/
def properActiveSets {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (x : E) : Set (Finset E) :=
  {S : Finset E | ∃ α : E →₀ ℝ, IsActiveSetRep A x α ∧ α.support = S}

/-- Defining formula for `properActiveSets`. -/
theorem properActiveSets_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (x : E) :
    properActiveSets A x = {S : Finset E | ∃ α : E →₀ ℝ, IsActiveSetRep A x α ∧ α.support = S} := by
  simp [properActiveSets]

@[simp]
theorem mem_properActiveSets_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {x : E} {S : Finset E} :
    S ∈ properActiveSets A x ↔ ∃ α : E →₀ ℝ, IsActiveSetRep A x α ∧ α.support = S := by
  simp [properActiveSets]

/-- Every `x ∈ convexHull ℝ A` has a nonempty family of proper active sets. -/
theorem properActiveSets_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {x : E} (hx : x ∈ convexHull ℝ A) :
    (properActiveSets A x).Nonempty :=
  let ⟨α, hα⟩ := exists_isActiveSetRep_of_mem_convexHull hx
  ⟨α.support, mem_properActiveSets_iff.mpr ⟨α, hα, rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Worst-case active-atom directional value `\nabla f(x)^\top s_{\mathcal{A}}(x)` from
`\label{def:geo-strong-convexity}` (`unified.tex:1388-1392`). -/
noncomputable def awayWorstVal (A : Set E) (gradf : E → E) (x : E) : ℝ :=
  sInf ((fun S : Finset E ↦ sSup ((fun u : E ↦ ⟪gradf x, u⟫) '' (S : Set E))) ''
    properActiveSets A x)

/-- Defining formula for `awayWorstVal`. -/
theorem awayWorstVal_def (A : Set E) (gradf : E → E) (x : E) :
    awayWorstVal A gradf x =
      sInf ((fun S : Finset E ↦ sSup ((fun u : E ↦ ⟪gradf x, u⟫) '' (S : Set E))) ''
        properActiveSets A x) := by
  simp [awayWorstVal]

/-- Minimal LMO directional value `\nabla f(x)^\top v_{\mathcal{A}}(x)` from
`\label{def:geo-strong-convexity}` (`unified.tex:1387`). -/
noncomputable def lmoMinVal (A : Set E) (gradf : E → E) (x : E) : ℝ :=
  sInf ((fun v : E ↦ ⟪gradf x, v⟫) '' A)

/-- Defining formula for `lmoMinVal`. -/
theorem lmoMinVal_def (A : Set E) (gradf : E → E) (x : E) :
    lmoMinVal A gradf x = sInf ((fun v : E ↦ ⟪gradf x, v⟫) '' A) := by
  simp [lmoMinVal]

/-- Pairwise geometric step ratio `\gamma_{\mathcal{A}}(y, x)` from
`\label{def:geo-strong-convexity}` (`unified.tex:1384-1386`). -/
noncomputable def geoGamma (A : Set E) (gradf : E → E) (y x : E) : ℝ :=
  (-⟪gradf x, y - x⟫) / (awayWorstVal A gradf x - lmoMinVal A gradf x)

/-- Defining formula for `geoGamma`. -/
theorem geoGamma_def (A : Set E) (gradf : E → E) (y x : E) :
    geoGamma A gradf y x =
      (-⟪gradf x, y - x⟫) / (awayWorstVal A gradf x - lmoMinVal A gradf x) := by
  simp [geoGamma]

/-- **Geometric strong convexity constant `\mu_{\mathcal{A}}` (`\label{def:geo-strong-convexity}`,
`unified.tex:1369-1399`).** -/
noncomputable def geoStrongConvexity (A : Set E) (f : E → ℝ) (gradf : E → E) : ℝ :=
  sInf ((fun p : E × E ↦
      2 * (f p.2 - f p.1 - ⟪gradf p.1, p.2 - p.1⟫) / (geoGamma A gradf p.2 p.1) ^ 2) ''
    {p : E × E | p.1 ∈ convexHull ℝ A ∧ p.2 ∈ convexHull ℝ A ∧ ⟪gradf p.1, p.2 - p.1⟫ < 0})

/-- Defining formula for `geoStrongConvexity`. -/
theorem geoStrongConvexity_def (A : Set E) (f : E → ℝ) (gradf : E → E) :
    geoStrongConvexity A f gradf =
      sInf ((fun p : E × E ↦
          2 * (f p.2 - f p.1 - ⟪gradf p.1, p.2 - p.1⟫) / (geoGamma A gradf p.2 p.1) ^ 2) ''
        {p : E × E | p.1 ∈ convexHull ℝ A ∧ p.2 ∈ convexHull ℝ A ∧
          ⟪gradf p.1, p.2 - p.1⟫ < 0}) := by
  simp [geoStrongConvexity]

private lemma awayWorst_lower (A : Set E) (gradf : E → E) (x : E) :
    ∀ r ∈ (fun S : Finset E ↦ sSup ((fun u : E ↦ ⟪gradf x, u⟫) '' (S : Set E))) ''
      properActiveSets A x, ⟪gradf x, x⟫ ≤ r := by
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨α, hα, rfl⟩ := mem_properActiveSets_iff.mp hS
  obtain ⟨s, hs, hmax⟩ := α.support.exists_max_image (fun u ↦ ⟪gradf x, u⟫) hα.support_nonempty
  have hnonneg := inner_amo_sub_nonneg hα (fun u hu ↦ hmax u hu)
  have hle : ⟪gradf x, x⟫ ≤ ⟪gradf x, s⟫ := by rw [inner_sub_right] at hnonneg; linarith
  exact hle.trans (le_csSup (α.support.finite_toSet.image _).bddAbove ⟨s, hs, rfl⟩)

/-- For every `x ∈ convexHull ℝ A`, `⟪gradf x, x⟫ ≤ awayWorstVal A gradf x`. -/
theorem inner_le_awayWorstVal {A : Set E} (gradf : E → E) {x : E}
    (hx : x ∈ convexHull ℝ A) :
    ⟪gradf x, x⟫ ≤ awayWorstVal A gradf x := by
  rw [awayWorstVal_def]
  exact le_csInf ((properActiveSets_nonempty hx).image _) (awayWorst_lower A gradf x)

/-- If `IsActiveSetRep A x α` and `s ∈ α.support` maximizes `⟪gradf x, ·⟫` over `α.support`, then
`awayWorstVal A gradf x ≤ ⟪gradf x, s⟫`. -/
theorem awayWorstVal_le_of_isMaxOn {A : Set E} {gradf : E → E} {x s : E} {α : E →₀ ℝ}
    (hrep : IsActiveSetRep A x α) (hs : s ∈ α.support)
    (hmax : IsMaxOn (fun u ↦ ⟪gradf x, u⟫) (α.support : Set E) s) :
    awayWorstVal A gradf x ≤ ⟪gradf x, s⟫ := by
  rw [awayWorstVal_def]
  refine (csInf_le ⟨⟪gradf x, x⟫, awayWorst_lower A gradf x⟩
    ⟨α.support, mem_properActiveSets_iff.mpr ⟨α, hrep, rfl⟩, rfl⟩).trans ?_
  exact csSup_le ⟨_, ⟨s, hs, rfl⟩⟩ fun _ ⟨u, hu, hr⟩ ↦ hr ▸ hmax hu

/-- If `v ∈ A` minimizes `⟪gradf x, ·⟫` over `A`, then `lmoMinVal A gradf x = ⟪gradf x, v⟫`. -/
theorem lmoMinVal_eq_of_isMinOn {A : Set E} {gradf : E → E} {x v : E}
    (hv : v ∈ A) (hmin : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    lmoMinVal A gradf x = ⟪gradf x, v⟫ := by
  rw [lmoMinVal_def]
  have hlow : ∀ r ∈ (fun u : E ↦ ⟪gradf x, u⟫) '' A, ⟪gradf x, v⟫ ≤ r :=
    fun _ ⟨u, hu, hr⟩ ↦ hr ▸ hmin hu
  exact le_antisymm (csInf_le ⟨⟪gradf x, v⟫, hlow⟩ ⟨v, hv, rfl⟩)
    (le_csInf ⟨_, ⟨v, hv, rfl⟩⟩ hlow)

/-- For bounded `A` and any `y ∈ convexHull ℝ A`, `lmoMinVal A gradf x ≤ ⟪gradf x, y⟫`. -/
theorem lmoMinVal_le_inner_of_mem_convexHull {A : Set E} {gradf : E → E}
    (hAbdd : Bornology.IsBounded A) (x : E) {y : E} (hy : y ∈ convexHull ℝ A) :
    lmoMinVal A gradf x ≤ ⟪gradf x, y⟫ := by
  obtain ⟨C, hC⟩ := hAbdd.exists_norm_le
  have hbdd : BddBelow ((fun v : E ↦ ⟪gradf x, v⟫) '' A) := by
    refine ⟨-(‖gradf x‖ * C), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left (hC v hv) (norm_nonneg (gradf x))
    linarith [abs_real_inner_le_norm (gradf x) v, neg_abs_le ⟪gradf x, v⟫]
  let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ (-gradf x) : E →ₗ[ℝ] ℝ)
  have hlin : ∀ v ∈ A, φ v ≤ -lmoMinVal A gradf x := fun v hv ↦ by
    change ⟪-gradf x, v⟫ ≤ -lmoMinVal A gradf x
    rw [inner_neg_left, neg_le_neg_iff, lmoMinVal_def]
    exact csInf_le hbdd ⟨v, hv, rfl⟩
  have hhull := IsLinearMap.le_of_mem_convexHull φ.isLinear hlin hy
  change ⟪-gradf x, y⟫ ≤ -lmoMinVal A gradf x at hhull
  rwa [inner_neg_left, neg_le_neg_iff] at hhull

/-- Conic Carathéodory reduction: every positive linear combination over a finite set `F` reduces
to a positive linear combination over a linearly independent subset `B ⊆ F`. -/
private lemma conic_linIndep_reduction {F : Finset E} {c : E → ℝ} (hc : ∀ g ∈ F, 0 < c g) :
    ∃ B ⊆ F, ∃ c' : E → ℝ, LinearIndependent ℝ (fun g : B ↦ (g : E)) ∧
      (∀ g ∈ B, 0 < c' g) ∧ ∑ g ∈ B, c' g • g = ∑ g ∈ F, c g • g := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F c with
  | _ n ih =>
    by_cases hli : LinearIndependent ℝ (fun g : F ↦ (g : E))
    · exact ⟨F, Finset.Subset.refl F, c, hli, hc, rfl⟩
    · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
      obtain ⟨w₀, hw₀_sum, g₀, hg₀_ne⟩ := hli
      let sgn : ℝ := if 0 < w₀ g₀ then 1 else -1
      let w : E → ℝ := fun g ↦ if hg : g ∈ F then sgn * w₀ ⟨g, hg⟩ else 0
      have hw_sum : ∑ g ∈ F, w g • g = 0 := by
        have hcoe : ∑ g : F, (sgn * w₀ g) • (g : E) = sgn • ∑ g : F, w₀ g • (g : E) := by
          simp only [mul_smul, Finset.smul_sum]
        rw [← Finset.sum_coe_sort F (fun g ↦ w g • g)]
        have hcongr : ∑ g : F, w g.1 • (g : E) = ∑ g : F, (sgn * w₀ g) • (g : E) :=
          Finset.sum_congr rfl fun g _ ↦ by
            have hwg : w g.1 = sgn * w₀ g := by simp [w, g.2]
            rw [hwg]
        exact hcongr.trans (by rw [hcoe, hw₀_sum, smul_zero])
      have hg₀_pos : 0 < w g₀.1 := by
        have hmem : g₀.1 ∈ F := g₀.2
        simp only [w, hmem, ↓reduceDIte, sgn]
        split_ifs with hp
        · linarith
        · linarith [lt_of_le_of_ne (not_lt.mp hp) hg₀_ne]
      let Fpos : Finset E := F.filter (fun g ↦ 0 < w g)
      have hFpos_ne : Fpos.Nonempty := ⟨g₀.1, Finset.mem_filter.mpr ⟨g₀.2, hg₀_pos⟩⟩
      let tStar : ℝ := (Fpos.image (fun g ↦ c g / w g)).min' (hFpos_ne.image _)
      obtain ⟨gStar, hgStar_mem, hgStar_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (Fpos.image (fun g ↦ c g / w g)) (hFpos_ne.image _))
      obtain ⟨hgStar_F, hgStar_wpos⟩ := Finset.mem_filter.mp hgStar_mem
      have htStar_eq : c gStar / w gStar = tStar := hgStar_eq
      have htStar_pos : 0 < tStar := htStar_eq ▸ div_pos (hc gStar hgStar_F) hgStar_wpos
      let c₁ : E → ℝ := fun g ↦ c g - tStar * w g
      have hc₁_nonneg : ∀ g ∈ F, 0 ≤ c₁ g := fun g hg ↦ by
        dsimp [c₁]
        by_cases hwg : 0 < w g
        · have hle : tStar ≤ c g / w g :=
            Finset.min'_le _ _ (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hwg⟩, rfl⟩)
          linarith [(le_div_iff₀ hwg).mp hle]
        · linarith [hc g hg, mul_nonpos_of_nonneg_of_nonpos htStar_pos.le (not_lt.mp hwg)]
      have hc₁_gStar : c₁ gStar = 0 := by
        dsimp [c₁]; rw [← htStar_eq, div_mul_cancel₀ _ hgStar_wpos.ne', sub_self]
      let F' : Finset E := F.filter (fun g ↦ 0 < c₁ g)
      have hF'_sub : F' ⊆ F := Finset.filter_subset _ F
      have hgStar_notMem : gStar ∉ F' := by simp [F', hc₁_gStar]
      have hcard_lt : F'.card < n :=
        hn ▸ Finset.card_lt_card ⟨hF'_sub, fun hsub ↦ hgStar_notMem (hsub hgStar_F)⟩
      have hc₁_pos : ∀ g ∈ F', 0 < c₁ g := fun g hg ↦ (Finset.mem_filter.mp hg).2
      have hsum_eq : ∑ g ∈ F', c₁ g • g = ∑ g ∈ F, c g • g := by
        have hfilter : ∑ g ∈ F', c₁ g • g = ∑ g ∈ F, c₁ g • g :=
          Finset.sum_subset hF'_sub fun g hg hnot ↦ by
            have hle : c₁ g ≤ 0 := not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hg, hp⟩)
            rw [le_antisymm hle (hc₁_nonneg g hg), zero_smul]
        rw [hfilter]
        calc ∑ g ∈ F, (c g - tStar * w g) • g
            = ∑ g ∈ F, c g • g - tStar • ∑ g ∈ F, w g • g := by
              simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
          _ = ∑ g ∈ F, c g • g := by rw [hw_sum, smul_zero, sub_zero]
      obtain ⟨B, hBF', c', hBli, hc'pos, hBsum⟩ := ih F'.card hcard_lt hc₁_pos rfl
      exact ⟨B, hBF'.trans hF'_sub, c', hBli, hc'pos, hBsum.trans hsum_eq⟩

/-- Every nonempty finite linearly independent family `B` satisfies an `ℓ₁`-to-norm lower bound
`m * ∑_{g ∈ B} |c g| ≤ ‖∑_{g ∈ B} c g • g‖` for some `m > 0`. -/
private lemma linIndep_l1_norm_bound {B : Finset E} (hBne : B.Nonempty)
    (hli : LinearIndependent ℝ (fun g : B ↦ (g : E))) :
    ∃ m > 0, ∀ c : E → ℝ, m * (∑ g ∈ B, |c g|) ≤ ‖∑ g ∈ B, c g • g‖ := by
  classical
  let S₁ : Set (B → ℝ) := (Set.pi Set.univ fun _ : B ↦ Set.Icc (-1 : ℝ) 1) ∩
    (fun w : B → ℝ ↦ ∑ g : B, |w g|) ⁻¹' {(1 : ℝ)}
  have hl1_cont : Continuous (fun w : B → ℝ ↦ ∑ g : B, |w g|) :=
    continuous_finsetSum Finset.univ fun g _ ↦ continuous_abs.comp (continuous_apply g)
  have hS₁_cpt : IsCompact S₁ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (isClosed_singleton.preimage hl1_cont)
  obtain ⟨b₀, hb₀⟩ := hBne
  let u₀ : B → ℝ := fun g ↦ if g = ⟨b₀, hb₀⟩ then 1 else 0
  have hu₀_mem : u₀ ∈ S₁ := by
    refine ⟨fun g _ ↦ ?_, ?_⟩
    · dsimp [u₀]; split_ifs <;> constructor <;> norm_num
    · have hite : ∀ g : B, |u₀ g| = if g = ⟨b₀, hb₀⟩ then 1 else 0 := fun g ↦ by
        dsimp [u₀]; split_ifs <;> norm_num
      simp [Set.mem_preimage, hite]
  let ψ : (B → ℝ) → ℝ := fun w ↦ ‖∑ g : B, w g • (g : E)‖
  have hψ_cont : Continuous ψ := continuous_norm.comp
    (continuous_finsetSum Finset.univ fun g _ ↦ (continuous_apply g).smul continuous_const)
  obtain ⟨w_min, hw_min_S, hw_min⟩ :=
    hS₁_cpt.exists_isMinOn ⟨u₀, hu₀_mem⟩ hψ_cont.continuousOn
  have hm₀_pos : 0 < ψ w_min := by
    dsimp [ψ]; rw [norm_pos_iff]; intro hzero
    have hw_zero : w_min = 0 := funext ((Fintype.linearIndependent_iff.mp hli) w_min hzero)
    have hl1_one : ∑ g : B, |w_min g| = 1 := hw_min_S.2
    simp [hw_zero] at hl1_one
  refine ⟨ψ w_min, hm₀_pos, fun c ↦ ?_⟩
  rw [← Finset.sum_coe_sort B (fun g ↦ c g • g), ← Finset.sum_coe_sort B (fun g ↦ |c g|)]
  set s : ℝ := ∑ g : B, |c g.1|
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hc0 : ∀ g : B, c g.1 = 0 := fun g ↦ abs_eq_zero.mp (le_antisymm
      ((Finset.single_le_sum (f := fun g : B ↦ |c g.1|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ g)).trans hs0.symm.le) (abs_nonneg _))
    simp [← hs0, hc0]
  · let w : B → ℝ := fun g ↦ s⁻¹ * c g.1
    have hw_mem : w ∈ S₁ := by
      refine ⟨fun g _ ↦ ?_, ?_⟩
      · have hle : |c g.1| ≤ s := Finset.single_le_sum (f := fun g : B ↦ |c g.1|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ g)
        have habs : |w g| ≤ 1 := by
          dsimp [w]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_le_iff₀ hs_pos, mul_one]; exact hle
        exact abs_le.mp habs
      · change ∑ g : B, |s⁻¹ * c g.1| = 1
        have hpull : ∑ g : B, |s⁻¹ * c g.1| = s⁻¹ * s := by
          simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), ← Finset.mul_sum]; rfl
        rw [hpull, inv_mul_cancel₀ hs_pos.ne']
    have hψ_w : ψ w = s⁻¹ * ‖∑ g : B, c g.1 • (g : E)‖ := by
      change ‖∑ g : B, (s⁻¹ * c g.1) • (g : E)‖ = s⁻¹ * ‖∑ g : B, c g.1 • (g : E)‖
      have hpull : ∑ g : B, (s⁻¹ * c g.1) • (g : E) = s⁻¹ • ∑ g : B, c g.1 • (g : E) := by
        simp only [mul_smul, Finset.smul_sum]
      rw [hpull, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    have hmul := mul_le_mul_of_nonneg_right ((hw_min hw_mem).trans_eq hψ_w) hs_pos.le
    have hrhs : s⁻¹ * ‖∑ g : B, c g.1 • (g : E)‖ * s = ‖∑ g : B, c g.1 • (g : E)‖ := by
      field_simp [hs_pos.ne']
    rwa [hrhs] at hmul

/-- Uniform directional alignment constant over the conic hull of any finite generator set `D`. -/
private lemma conic_sup_lower_bound (D : Finset E) :
    ∃ δ > 0, ∀ ⦃F : Finset E⦄, F ⊆ D → ∀ ⦃c : E → ℝ⦄, (∀ g ∈ F, 0 < c g) →
      ∀ ⦃r : E⦄, 0 < ⟪r, ∑ g ∈ F, c g • g⟫ →
        δ * (⟪r, ∑ g ∈ F, c g • g⟫ / ‖∑ g ∈ F, c g • g‖) ≤
          sSup ((fun g : E ↦ ⟪r, g⟫) '' (D : Set E)) := by
  classical
  let ℒ : Finset (Finset E) := D.powerset.filter (fun B ↦
    B.Nonempty ∧ LinearIndependent ℝ (fun g : B ↦ (g : E)))
  have hex : ∀ B : Finset E, ∃ m : ℝ, 0 < m ∧
      (B ∈ ℒ → ∀ c : E → ℝ, m * (∑ g ∈ B, |c g|) ≤ ‖∑ g ∈ B, c g • g‖) := fun B ↦ by
    by_cases hB : B ∈ ℒ
    · obtain ⟨_, hBne, hBli⟩ := Finset.mem_filter.mp hB
      obtain ⟨m, hm_pos, hm⟩ := linIndep_l1_norm_bound hBne hBli
      exact ⟨m, hm_pos, fun _ ↦ hm⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hB⟩
  let mOf : Finset E → ℝ := fun B ↦ (hex B).choose
  let δ : ℝ := if hℒ : ℒ.Nonempty then (ℒ.image mOf).min' (hℒ.image mOf) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hℒ
    · obtain ⟨B, _, hB_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hℒ.image mOf))
      exact hB_eq ▸ (hex B).choose_spec.1
    · exact zero_lt_one
  refine ⟨δ, hδ_pos, fun F hFD c hc r hr_pos ↦ ?_⟩
  set d : E := ∑ g ∈ F, c g • g
  have hd_ne : d ≠ 0 := fun hd0 ↦ by simp [d, hd0] at hr_pos
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  obtain ⟨B, hBF, c', hBli, hc'pos, hBsum⟩ := conic_linIndep_reduction hc
  have hBne : B.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hBsum; exact hd_ne hBsum.symm
  have hB_mem : B ∈ ℒ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hBF.trans hFD), hBne, hBli⟩
  have hδ_le : δ ≤ mOf B := by
    dsimp [δ]; split_ifs with hℒ
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨B, hB_mem, rfl⟩)
    · exact absurd ⟨B, hB_mem⟩ hℒ
  have hmB : mOf B * (∑ g ∈ B, c' g) ≤ ‖d‖ := by
    have habs : ∑ g ∈ B, |c' g| = ∑ g ∈ B, c' g :=
      Finset.sum_congr rfl fun g hg ↦ abs_of_pos (hc'pos g hg)
    have hd_eq : ∑ g ∈ B, c' g • g = d := hBsum
    rw [← hd_eq, ← habs]; exact (hex B).choose_spec.2 hB_mem c'
  have hsum_pos : 0 < ∑ g ∈ B, c' g := Finset.sum_pos hc'pos hBne
  have hsum_le : ∑ g ∈ B, c' g ≤ ‖d‖ / δ := by
    rw [le_div_iff₀ hδ_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hδ_le hsum_pos.le).trans hmB
  have hbdd_D : BddAbove ((fun g : E ↦ ⟪r, g⟫) '' (D : Set E)) :=
    (D.finite_toSet.image _).bddAbove
  set M : ℝ := sSup ((fun g : E ↦ ⟪r, g⟫) '' (D : Set E))
  have hr_le_sum : ⟪r, d⟫ ≤ (∑ g ∈ B, c' g) * M := by
    have hd_eq : ∑ g ∈ B, c' g • g = d := hBsum
    calc ⟪r, d⟫ = ⟪r, ∑ g ∈ B, c' g • g⟫ := by rw [hd_eq]
      _ = ∑ g ∈ B, c' g * ⟪r, g⟫ := by
          rw [inner_sum]; exact Finset.sum_congr rfl fun g _ ↦ real_inner_smul_right _ _ _
      _ ≤ ∑ g ∈ B, c' g * M := Finset.sum_le_sum fun g hg ↦ mul_le_mul_of_nonneg_left
          (le_csSup hbdd_D ⟨g, (hBF.trans hFD) hg, rfl⟩) (hc'pos g hg).le
      _ = (∑ g ∈ B, c' g) * M := (Finset.sum_mul _ _ _).symm
  have hM_pos : 0 < M := pos_of_mul_pos_right (hr_pos.trans_le hr_le_sum) hsum_pos.le
  have hr_le : ⟪r, d⟫ ≤ (‖d‖ / δ) * M :=
    hr_le_sum.trans (mul_le_mul_of_nonneg_right hsum_le hM_pos.le)
  rw [mul_div_assoc', div_le_iff₀ hd_pos]
  have hmul := mul_le_mul_of_nonneg_left hr_le hδ_pos.le
  have hcancel : δ * (‖d‖ / δ * M) = M * ‖d‖ := by field_simp [hδ_pos.ne']
  rwa [hcancel] at hmul

/-- **Strict positivity of geometric strong convexity (Lacoste-Julien and Jaggi 2015, Theorem 6;
`unified.tex:1413`):** for any finite nontrivial dictionary `A` and differentiable `μ`-strongly
convex objective `f` (`0 < μ`), `0 < geoStrongConvexity A f gradf`. -/
theorem geoStrongConvexity_pos {μ : ℝ} {f : E → ℝ} {gradf : E → E} {A : Set E}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hAfin : A.Finite) (hAnt : A.Nontrivial) :
    0 < geoStrongConvexity A f gradf := by
  classical
  let A_fin : Finset E := hAfin.toFinset
  have hAfin_ne : A_fin.Nonempty :=
    let ⟨a, ha⟩ := hAnt.nonempty; ⟨a, hAfin.mem_toFinset.mpr ha⟩
  let 𝒮 : Finset (Finset E) := A_fin.powerset.filter Finset.Nonempty
  have h𝒮_ne : 𝒮.Nonempty :=
    ⟨A_fin, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self A_fin, hAfin_ne⟩⟩
  let DOf : Finset E → Finset E := fun S ↦ (S ×ˢ A_fin).image (fun p ↦ p.2 - p.1)
  let δOf : Finset E → ℝ := fun S ↦ (conic_sup_lower_bound (DOf S)).choose
  let δ_A : ℝ := (𝒮.image δOf).min' (h𝒮_ne.image δOf)
  have hδA_pos : 0 < δ_A := by
    obtain ⟨S, _, hS_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h𝒮_ne.image δOf))
    have hδ_eq : δOf S = δ_A := hS_eq
    exact hδ_eq ▸ (conic_sup_lower_bound (DOf S)).choose_spec.1
  have hdom_ne :
      {p : E × E | p.1 ∈ convexHull ℝ A ∧ p.2 ∈ convexHull ℝ A ∧
        ⟪gradf p.1, p.2 - p.1⟫ < 0}.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := hAnt
    have ht1 := hf.add_inner_add_half_le_of_hasFDerivAt (hgrad a) b
    have ht2 := hf.add_inner_add_half_le_of_hasFDerivAt (hgrad b) a
    rw [norm_sub_rev a b] at ht2
    have hnorm_pos : 0 < (μ / 2) * ‖b - a‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)))
    rcases lt_or_ge ⟪gradf a, b - a⟫ 0 with hlt | hge
    · exact ⟨(a, b), subset_convexHull ℝ A ha, subset_convexHull ℝ A hb, hlt⟩
    · exact ⟨(b, a), subset_convexHull ℝ A hb, subset_convexHull ℝ A ha, by linarith⟩
  rw [geoStrongConvexity_def]
  refine lt_of_lt_of_le (mul_pos hμ (sq_pos_of_pos hδA_pos)) (le_csInf (hdom_ne.image _) ?_)
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hinner_neg⟩, rfl⟩
  set ζ : ℝ := -⟪gradf x, y - x⟫
  have hζ_pos : 0 < ζ := neg_pos.mpr hinner_neg
  have hyx_ne : y - x ≠ 0 := fun h0 ↦ by simp [ζ, h0] at hζ_pos
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr hyx_ne
  obtain ⟨β, hβ⟩ := exists_isActiveSetRep_of_mem_convexHull hy
  have hβ_sub : β.support ⊆ A_fin := fun v hv ↦ hAfin.mem_toFinset.mpr (hβ.support_subset hv)
  have hW_lb : δ_A * (ζ / ‖y - x‖) ≤ awayWorstVal A gradf x - lmoMinVal A gradf x := by
    rw [le_sub_iff_add_le, add_comm, awayWorstVal_def]
    refine le_csInf ((properActiveSets_nonempty hx).image _) ?_
    rintro _ ⟨S, hS_mem, rfl⟩
    obtain ⟨α, hα, rfl⟩ := mem_properActiveSets_iff.mp hS_mem
    have hα_sub : α.support ⊆ A_fin := fun s hs ↦ hAfin.mem_toFinset.mpr (hα.support_subset hs)
    have hS_in_𝒮 : α.support ∈ 𝒮 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hα_sub, hα.support_nonempty⟩
    have hδ_le : δ_A ≤ δOf α.support :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨α.support, hS_in_𝒮, rfl⟩)
    let P : Finset (E × E) := α.support ×ˢ β.support
    let F : Finset E := P.image (fun q ↦ q.2 - q.1)
    have hF_sub : F ⊆ DOf α.support :=
      Finset.image_mono _ (Finset.product_subset_product (Finset.Subset.refl _) hβ_sub)
    let c : E → ℝ := fun g ↦ ∑ q ∈ P, if q.2 - q.1 = g then α q.1 * β q.2 else 0
    have hc_pos : ∀ g ∈ F, 0 < c g := fun g hg ↦ by
      obtain ⟨q₀, hq₀P, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hq₀1, hq₀2⟩ := Finset.mem_product.mp hq₀P
      have hterm_pos : 0 < α q₀.1 * β q₀.2 :=
        mul_pos (hα.pos_of_mem_support hq₀1) (hβ.pos_of_mem_support hq₀2)
      let term : E × E → ℝ := fun q ↦ if q.2 - q.1 = q₀.2 - q₀.1 then α q.1 * β q.2 else 0
      have hle : term q₀ ≤ c (q₀.2 - q₀.1) := by
        dsimp [c]
        exact Finset.single_le_sum (f := term) (fun q _ ↦ by
          dsimp [term]; split_ifs
          · exact mul_nonneg (hα.nonneg q.1) (hβ.nonneg q.2)
          · exact le_rfl) hq₀P
      have hterm_eq : term q₀ = α q₀.1 * β q₀.2 := by simp [term]
      exact hterm_pos.trans_le (hterm_eq ▸ hle)
    have hsum_yx : ∑ g ∈ F, c g • g = y - x := by
      have hinner_s : ∀ s : E, ∑ v ∈ β.support, (α s * β v) • (v - s) = α s • y - α s • s :=
        fun s ↦ by
          calc ∑ v ∈ β.support, (α s * β v) • (v - s)
              = ∑ v ∈ β.support, (α s • (β v • v) - (α s * β v) • s) :=
                Finset.sum_congr rfl fun v _ ↦ by rw [smul_sub, mul_smul]
            _ = α s • (∑ v ∈ β.support, β v • v) - (∑ v ∈ β.support, α s * β v) • s := by
                rw [Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_smul]
            _ = α s • y - (α s * ∑ v ∈ β.support, β v) • s := by
                rw [hβ.combo_eq, ← Finset.mul_sum]
            _ = α s • y - α s • s := by rw [hβ.sum_eq_one, mul_one]
      calc ∑ g ∈ F, c g • g
          = ∑ g ∈ F, ∑ q ∈ P, (if q.2 - q.1 = g then α q.1 * β q.2 else 0) • g :=
            Finset.sum_congr rfl fun g _ ↦ Finset.sum_smul
        _ = ∑ q ∈ P, ∑ g ∈ F, (if q.2 - q.1 = g then α q.1 * β q.2 else 0) • g := Finset.sum_comm
        _ = ∑ q ∈ P, (α q.1 * β q.2) • (q.2 - q.1) := Finset.sum_congr rfl fun q hq ↦ by
            have hmem : q.2 - q.1 ∈ F := Finset.mem_image.mpr ⟨q, hq, rfl⟩
            have hite : ∀ g : E, (if q.2 - q.1 = g then α q.1 * β q.2 else 0) • g =
                if q.2 - q.1 = g then (α q.1 * β q.2) • (q.2 - q.1) else 0 := fun g ↦ by
              split_ifs with h <;> simp [h]
            simp [hite, hmem]
        _ = ∑ s ∈ α.support, ∑ v ∈ β.support, (α s * β v) • (v - s) := Finset.sum_product ..
        _ = ∑ s ∈ α.support, (α s • y - α s • s) := Finset.sum_congr rfl fun s _ ↦ hinner_s s
        _ = (∑ s ∈ α.support, α s) • y - ∑ s ∈ α.support, α s • s := by
            rw [Finset.sum_sub_distrib, Finset.sum_smul]
        _ = y - x := by rw [hα.sum_eq_one, hα.combo_eq, one_smul]
    have hr_pos : 0 < ⟪-gradf x, ∑ g ∈ F, c g • g⟫ := by rw [hsum_yx, inner_neg_left]; exact hζ_pos
    have hconic := (conic_sup_lower_bound (DOf α.support)).choose_spec.2 hF_sub hc_pos hr_pos
    rw [hsum_yx, inner_neg_left] at hconic
    have hD_ne : (DOf α.support).Nonempty := (hα.support_nonempty.product hAfin_ne).image _
    have hbdd_S : BddAbove ((fun u : E ↦ ⟪gradf x, u⟫) '' (α.support : Set E)) :=
      (α.support.finite_toSet.image _).bddAbove
    have hsup_le :
        sSup ((fun g : E ↦ ⟪-gradf x, g⟫) '' (DOf α.support : Set E)) ≤
          sSup ((fun u : E ↦ ⟪gradf x, u⟫) '' (α.support : Set E)) - lmoMinVal A gradf x := by
      refine csSup_le ((Finset.coe_nonempty.mpr hD_ne).image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨⟨s, v⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hs, hv⟩ := Finset.mem_product.mp hp_mem
      have hs_le := le_csSup hbdd_S ⟨s, hs, rfl⟩
      have hv_ge := lmoMinVal_le_inner_of_mem_convexHull (gradf := gradf) hAfin.isBounded x
        (subset_convexHull ℝ A (hAfin.mem_toFinset.mp hv))
      dsimp only; rw [inner_neg_left, inner_sub_right]; linarith
    have hstep1 : δ_A * (ζ / ‖y - x‖) ≤ δOf α.support * (ζ / ‖y - x‖) :=
      mul_le_mul_of_nonneg_right hδ_le (div_nonneg hζ_pos.le hyx_pos.le)
    linarith [hstep1.trans (hconic.trans hsup_le)]
  set W : ℝ := awayWorstVal A gradf x - lmoMinVal A gradf x
  have hW_pos : 0 < W := lt_of_lt_of_le (mul_pos hδA_pos (div_pos hζ_pos hyx_pos)) hW_lb
  have hγ_pos : 0 < geoGamma A gradf y x := div_pos hζ_pos hW_pos
  have hγ_le : geoGamma A gradf y x ≤ ‖y - x‖ / δ_A := by
    have hmul : δ_A * ζ ≤ W * ‖y - x‖ := by
      have h := mul_le_mul_of_nonneg_right hW_lb hyx_pos.le
      have hc : δ_A * (ζ / ‖y - x‖) * ‖y - x‖ = δ_A * ζ := by field_simp [hyx_pos.ne']
      linarith
    rw [geoGamma, div_le_div_iff₀ hW_pos hδA_pos]
    dsimp [ζ] at hmul; linarith
  have hγ_sq_le : (geoGamma A gradf y x) ^ 2 ≤ ‖y - x‖ ^ 2 / δ_A ^ 2 :=
    (sq_le_sq' (by linarith) hγ_le).trans_eq (div_pow _ _ 2)
  have htan := hf.add_inner_add_half_le_of_hasFDerivAt (hgrad x) y
  have hnum_ge : μ * ‖y - x‖ ^ 2 ≤ 2 * (f y - f x - ⟪gradf x, y - x⟫) := by linarith
  have hnum_nn : 0 ≤ 2 * (f y - f x - ⟪gradf x, y - x⟫) := le_trans (by positivity) hnum_ge
  calc μ * δ_A ^ 2 = (μ * ‖y - x‖ ^ 2) / (‖y - x‖ ^ 2 / δ_A ^ 2) := by
        field_simp [hyx_pos.ne', hδA_pos.ne']
    _ ≤ (2 * (f y - f x - ⟪gradf x, y - x⟫)) / (geoGamma A gradf y x) ^ 2 :=
        (div_le_div_of_nonneg_right hnum_ge (by positivity)).trans
          (div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hγ_pos) hγ_sq_le)

/-- Nonnegativity of `geoStrongConvexity A f gradf` for any `μ`-strongly convex `f` (`0 ≤ μ`). -/
theorem geoStrongConvexity_nonneg {μ : ℝ} {f : E → ℝ} {gradf : E → E} {A : Set E}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    0 ≤ geoStrongConvexity A f gradf := by
  rw [geoStrongConvexity_def]
  exact Real.sInf_nonneg fun _ ⟨⟨u, w⟩, _, hr⟩ ↦ hr ▸ div_nonneg
    (by linarith [hf.add_inner_add_half_le_of_hasFDerivAt (hgrad u) w,
      show 0 ≤ (μ / 2) * ‖w - u‖ ^ 2 by positivity])
    (sq_nonneg _)

end GeometricStrongConvexity

section QuadraticGapBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 11(i) (`\label{lem:quadratic-gap:mp}`, `unified.tex:1436-1442`):**
quadratic gap bound for the Matching Pursuit direction `d = -v` on `Submodule.span ℝ A`. -/
theorem quadratic_gap_mp [FiniteDimensional ℝ E] {μ : ℝ} {f : E → ℝ} {gradf : E → E}
    {A : Set E} {x xStar v : E}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hgrad : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hAcpt : IsCompact A) (hsymm : ∀ a ∈ A, -a ∈ A) (hAnz : ∃ a ∈ A, a ≠ 0)
    (hx : x ∈ Submodule.span ℝ A) (hxStar : xStar ∈ Submodule.span ℝ A)
    (hv : v ∈ A) (hv_min : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v) :
    f x - f xStar ≤ ⟪gradf x, -v⟫ ^ 2 / (2 * μ * minDirectionalWidth A ^ 2) := by
  let V : Submodule ℝ E := Submodule.span ℝ A
  let g_V : E := V.starProjection (gradf x)
  have hg_mem : g_V ∈ V := V.starProjection_apply_mem (gradf x)
  have horth : ∀ y ∈ V, ⟪gradf x, y⟫ = ⟪g_V, y⟫ := fun y hy ↦ by
    have hz := V.starProjection_inner_eq_zero (gradf x) y hy; rw [inner_sub_left] at hz; linarith
  have htan := hf.add_inner_add_half_le_of_hasFDerivAt (hgrad x) xStar
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, norm_neg] at htan
  have hgap1 : f x - f xStar ≤ ⟪g_V, x - xStar⟫ - (μ / 2) * ‖x - xStar‖ ^ 2 := by
    rw [← horth (x - xStar) (V.sub_mem hx hxStar)]; linarith
  have hgap2 : f x - f xStar ≤ ‖g_V‖ ^ 2 / (2 * μ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [real_inner_le_norm g_V (x - xStar), sq_nonneg (‖g_V‖ - μ * ‖x - xStar‖)]
  have hw_pos : 0 < minDirectionalWidth A := minDirectionalWidth_pos hAcpt hsymm hAnz
  have hAne : A.Nonempty := ⟨v, hv⟩
  have hw_le := minDirectionalWidth_le_sup hAcpt.isBounded hAne hg_mem
  have himg_eq : (fun z : E ↦ ⟪z, g_V⟫) '' A = (fun z : E ↦ ⟪gradf x, z⟫) '' A :=
    Set.image_congr fun z hz ↦ by
      rw [real_inner_comm, horth z (Submodule.subset_span hz)]
  rw [himg_eq] at hw_le
  obtain ⟨C, hC⟩ := hAcpt.isBounded.exists_norm_le
  have hbdd_A : BddAbove ((fun z : E ↦ ⟪gradf x, z⟫) '' A) := ⟨‖gradf x‖ * C,
    fun _ ⟨z, hz, hr⟩ ↦ hr ▸ (real_inner_le_norm (gradf x) z).trans
      (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _))⟩
  have hsup_eq : sSup ((fun z : E ↦ ⟪gradf x, z⟫) '' A) = ⟪gradf x, -v⟫ := by
    refine le_antisymm (csSup_le (hAne.image _) ?_) (le_csSup hbdd_A ⟨-v, hsymm v hv, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    have hmin_neg : ⟪gradf x, v⟫ ≤ ⟪gradf x, -z⟫ := hv_min (hsymm z hz)
    rw [inner_neg_right] at hmin_neg ⊢; linarith
  have hprod_le : minDirectionalWidth A * ‖g_V‖ ≤ ⟪gradf x, -v⟫ := hw_le.trans_eq hsup_eq
  have hprod_nn : 0 ≤ minDirectionalWidth A * ‖g_V‖ := mul_nonneg hw_pos.le (norm_nonneg _)
  have hsq_le : minDirectionalWidth A ^ 2 * ‖g_V‖ ^ 2 ≤ ⟪gradf x, -v⟫ ^ 2 :=
    (mul_pow _ _ 2).symm.trans_le (sq_le_sq' (by linarith) hprod_le)
  have hnorm_sq_le : ‖g_V‖ ^ 2 ≤ ⟪gradf x, -v⟫ ^ 2 / minDirectionalWidth A ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hw_pos)).mpr (by linarith)
  calc f x - f xStar ≤ ‖g_V‖ ^ 2 / (2 * μ) := hgap2
    _ ≤ (⟪gradf x, -v⟫ ^ 2 / minDirectionalWidth A ^ 2) / (2 * μ) :=
        div_le_div_of_nonneg_right hnorm_sq_le (by positivity)
    _ = ⟪gradf x, -v⟫ ^ 2 / (2 * μ * minDirectionalWidth A ^ 2) := by
        rw [div_div, mul_comm (minDirectionalWidth A ^ 2) (2 * μ)]

/-- Canonical pairwise gap bound (`unified.tex:1483-1487`). -/
theorem quadratic_gap_awayWorst_sub_lmoMin {μ : ℝ} {f : E → ℝ} {gradf : E → E}
    {A : Set E} {x xStar : E}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hgrad : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hAfin : A.Finite) (hx : x ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A) :
    f x - f xStar ≤
      (awayWorstVal A gradf x - lmoMinVal A gradf x) ^ 2 / (2 * geoStrongConvexity A f gradf) := by
  have hμA_nn : 0 ≤ geoStrongConvexity A f gradf := geoStrongConvexity_nonneg hf hμ.le hgrad
  by_cases hAnt : A.Nontrivial
  · have hμA_pos := geoStrongConvexity_pos hf hμ hgrad hAfin hAnt
    rcases le_or_gt (f x) (f xStar) with hle | hgt
    · exact (sub_nonpos.mpr hle).trans (by positivity)
    · have htan_x := hf.add_inner_add_half_le_of_hasFDerivAt (hgrad x) xStar
      have hinner_neg : ⟪gradf x, xStar - x⟫ < 0 := by
        linarith [show 0 ≤ (μ / 2) * ‖xStar - x‖ ^ 2 by positivity]
      set μ_A := geoStrongConvexity A f gradf
      set W := awayWorstVal A gradf x - lmoMinVal A gradf x
      set ζ := -⟪gradf x, xStar - x⟫
      have hζ_pos : 0 < ζ := neg_pos.mpr hinner_neg
      have hW_ge_ζ : ζ ≤ W := by
        dsimp [ζ, W]; rw [inner_sub_right]
        linarith [inner_le_awayWorstVal gradf hx,
          lmoMinVal_le_inner_of_mem_convexHull (gradf := gradf) hAfin.isBounded x hxStar]
      have hW_pos : 0 < W := hζ_pos.trans_le hW_ge_ζ
      have hγ_pos : 0 < geoGamma A gradf xStar x := div_pos hζ_pos hW_pos
      have hbdd_μA : BddBelow ((fun p : E × E ↦
          2 * (f p.2 - f p.1 - ⟪gradf p.1, p.2 - p.1⟫) / (geoGamma A gradf p.2 p.1) ^ 2) ''
        {p : E × E | p.1 ∈ convexHull ℝ A ∧ p.2 ∈ convexHull ℝ A ∧
          ⟪gradf p.1, p.2 - p.1⟫ < 0}) := ⟨0, fun _ ⟨⟨u, w⟩, _, hr⟩ ↦ hr ▸ div_nonneg
          (by linarith [hf.add_inner_add_half_le_of_hasFDerivAt (hgrad u) w,
            show 0 ≤ (μ / 2) * ‖w - u‖ ^ 2 by positivity]) (sq_nonneg _)⟩
      have hμA_le :
          μ_A ≤ 2 * (f xStar - f x - ⟪gradf x, xStar - x⟫) / (geoGamma A gradf xStar x) ^ 2 :=
        csInf_le hbdd_μA ⟨(x, xStar), ⟨hx, hxStar, hinner_neg⟩, rfl⟩
      have hmul1 : μ_A * (ζ / W) ^ 2 ≤ 2 * (f xStar - f x + ζ) := by
        have h := (le_div_iff₀ (sq_pos_of_pos hγ_pos)).mp hμA_le
        dsimp [geoGamma] at h; linarith
      have hmul2 : μ_A * ζ ^ 2 ≤ 2 * W ^ 2 * (f xStar - f x + ζ) := by
        rw [div_pow] at hmul1
        have h := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg W)
        have hcancel : μ_A * (ζ ^ 2 / W ^ 2) * W ^ 2 = μ_A * ζ ^ 2 := by field_simp [hW_pos.ne']
        linarith
      rw [le_div_iff₀ (by positivity)]
      have hkey : ((f x - f xStar) * (2 * μ_A)) * W ^ 2 ≤ W ^ 2 * W ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hmul2 hμA_pos.le, sq_nonneg (W ^ 2 - μ_A * ζ)]
      exact le_of_mul_le_mul_right hkey (sq_pos_of_pos hW_pos)
  · have hsub := Set.not_nontrivial_iff.mp hAnt
    obtain ⟨a, ha⟩ := convexHull_nonempty_iff.mp ⟨x, hx⟩
    have hhull_sub : convexHull ℝ A ⊆ {a} :=
      (convexHull_mono (fun z hz ↦ Set.mem_singleton_iff.mpr (hsub hz ha))).trans_eq
        (convexHull_singleton a)
    rw [Set.mem_singleton_iff.mp (hhull_sub hx), Set.mem_singleton_iff.mp (hhull_sub hxStar),
      sub_self]; positivity

/-- **Lemma 11(ii) (`\label{lem:quadratic-gap:pairwise}`, `unified.tex:1444-1450`):**
quadratic gap bound for the pairwise Frank-Wolfe direction `d = s - v`. -/
theorem quadratic_gap_pairwise {μ : ℝ} {f : E → ℝ} {gradf : E → E}
    {A : Set E} {x xStar v s : E} {α : E →₀ ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hgrad : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hAfin : A.Finite) (hx : x ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hrep : IsActiveSetRep A x α) (hv : v ∈ A) (hv_min : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v)
    (hs : s ∈ α.support) (hs_max : IsMaxOn (fun u ↦ ⟪gradf x, u⟫) (α.support : Set E) s) :
    f x - f xStar ≤ ⟪gradf x, s - v⟫ ^ 2 / (2 * geoStrongConvexity A f gradf) := by
  have hμA_nn := geoStrongConvexity_nonneg (A := A) hf hμ.le hgrad
  have hbase := quadratic_gap_awayWorst_sub_lmoMin hf hμ hgrad hAfin hx hxStar
  have hW_nn : 0 ≤ awayWorstVal A gradf x - lmoMinVal A gradf x := by
    linarith [inner_le_awayWorstVal gradf hx,
      lmoMinVal_le_inner_of_mem_convexHull (gradf := gradf) hAfin.isBounded x hx]
  have hW_le : awayWorstVal A gradf x - lmoMinVal A gradf x ≤ ⟪gradf x, s - v⟫ := by
    rw [lmoMinVal_eq_of_isMinOn hv hv_min, inner_sub_right]
    linarith [awayWorstVal_le_of_isMaxOn hrep hs hs_max]
  exact hbase.trans (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hW_le) (by positivity))

/-- **Lemma 11(iii) (`\label{lem:quadratic-gap:away}`, `unified.tex:1452-1459`):**
quadratic gap bound for the away-step Frank-Wolfe direction
`d = if ⟪gradf x, s - x⟫ ≤ ⟪gradf x, x - v⟫ then x - v else s - x`. -/
theorem quadratic_gap_away {μ : ℝ} {f : E → ℝ} {gradf : E → E}
    {A : Set E} {x xStar v s : E} {α : E →₀ ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hgrad : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hAfin : A.Finite) (hx : x ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hrep : IsActiveSetRep A x α) (hv : v ∈ A) (hv_min : IsMinOn (fun u ↦ ⟪gradf x, u⟫) A v)
    (hs : s ∈ α.support) (hs_max : IsMaxOn (fun u ↦ ⟪gradf x, u⟫) (α.support : Set E) s) :
    let d := if ⟪gradf x, s - x⟫ ≤ ⟪gradf x, x - v⟫ then x - v else s - x
    f x - f xStar ≤ 2 * ⟪gradf x, d⟫ ^ 2 / geoStrongConvexity A f gradf := by
  intro d
  have hμA_nn := geoStrongConvexity_nonneg (A := A) hf hμ.le hgrad
  have hd_inner : ⟪gradf x, d⟫ = max ⟪gradf x, s - x⟫ ⟪gradf x, x - v⟫ := by
    dsimp [d]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (not_le.mp h).le).symm
  have hsx_nn : 0 ≤ ⟪gradf x, s - x⟫ := inner_amo_sub_nonneg hrep hs_max
  have hxv_nn : 0 ≤ ⟪gradf x, x - v⟫ := lmo_inner_sub_nonneg hx hv_min
  have hsplit : ⟪gradf x, s - v⟫ = ⟪gradf x, s - x⟫ + ⟪gradf x, x - v⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have hle_2d : ⟪gradf x, s - v⟫ ≤ 2 * ⟪gradf x, d⟫ := by
    rw [hsplit, hd_inner]
    linarith [le_max_left ⟪gradf x, s - x⟫ ⟪gradf x, x - v⟫,
      le_max_right ⟪gradf x, s - x⟫ ⟪gradf x, x - v⟫]
  have hsq_le : ⟪gradf x, s - v⟫ ^ 2 ≤ 4 * ⟪gradf x, d⟫ ^ 2 :=
    (sq_le_sq' (by linarith) hle_2d).trans_eq (by ring)
  have hp := quadratic_gap_pairwise hf hμ hgrad hAfin hx hxStar hrep hv hv_min hs hs_max
  calc f x - f xStar ≤ ⟪gradf x, s - v⟫ ^ 2 / (2 * geoStrongConvexity A f gradf) := hp
    _ ≤ (4 * ⟪gradf x, d⟫ ^ 2) / (2 * geoStrongConvexity A f gradf) :=
        div_le_div_of_nonneg_right hsq_le (by positivity)
    _ = 2 * ⟪gradf x, d⟫ ^ 2 / geoStrongConvexity A f gradf := by
        by_cases h0 : geoStrongConvexity A f gradf = 0
        · simp [h0]
        · field_simp [h0]; ring

end QuadraticGapBounds

end Papers.arxiv_2605_15512
