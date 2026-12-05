module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Potthink, Jasmin Raissy, "Non-bulging
   Fatou components for transcendental skew-products", arXiv:2603.26202,
   https://arxiv.org/abs/2603.26202v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26202.Normality
public import Papers.arxiv_2603_26202.OneDimFatou

import Mathlib.Data.Nat.Nth
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Higher-Dimensional Fatou and Julia Sets, Backward Invariance, and Skew-Product Bulging

This module formalizes higher-dimensional Fatou and Julia sets for the three compactifications
$\widehat{\mathbb{C}^n}$, $\mathbf{P}_n\mathbb{C}$, and $(\widehat{\mathbb{C}})^n$, their
inclusion relations and backward invariance under entire self-maps, holomorphic skew-products on
$\mathbb{C}^2$, and bulging predicates on invariant fibers, while re-exporting the 1D Fatou and
normality preliminaries under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_26202.onePointFatouSet`,
  `Papers.arxiv_2603_26202.onePointJuliaSet`,
  `Papers.arxiv_2603_26202.projectiveFatouSet`,
  `Papers.arxiv_2603_26202.projectiveJuliaSet`,
  `Papers.arxiv_2603_26202.productSphereFatouSet`,
  `Papers.arxiv_2603_26202.productSphereJuliaSet`,
  `Papers.arxiv_2603_26202.projectiveFatouSet_subset_onePointFatouSet`,
  `Papers.arxiv_2603_26202.productSphereFatouSet_subset_onePointFatouSet`,
  `Papers.arxiv_2603_26202.preimage_onePointFatouSet_subset`,
  `Papers.arxiv_2603_26202.preimage_projectiveFatouSet_subset`,
  `Papers.arxiv_2603_26202.preimage_productSphereFatouSet_subset`: higher-dimensional Fatou and
  Julia sets, inclusion relations, and backward invariance.
- `Papers.arxiv_2603_26202.projZ`, `Papers.arxiv_2603_26202.projW`,
  `Papers.arxiv_2603_26202.skewProduct`, `Papers.arxiv_2603_26202.linearSkewProduct`,
  `Papers.arxiv_2603_26202.fiberSlice`, `Papers.arxiv_2603_26202.IsOnePointBulging`,
  `Papers.arxiv_2603_26202.IsProjectiveBulging`,
  `Papers.arxiv_2603_26202.IsProductSphereBulging`: coordinate projections, skew-products on
  $\mathbb{C}^2$, fiber slices, and bulging predicates.

## Source correspondence

Corresponds to Section 2 and the coordinate notation of
`main_wd-final.tex` (arXiv:2603.26202v1):
- Lines 208--211 (Notation): `projZ`, `projW`, `skewProduct`, `linearSkewProduct`.
- Definition 2.5 (lines 279--282): `onePointFatouSet`, `onePointJuliaSet`, `projectiveFatouSet`,
  `projectiveJuliaSet`, `productSphereFatouSet`, `productSphereJuliaSet`.
- Lemma 2.6: `preimage_onePointFatouSet_subset`,
  `preimage_projectiveFatouSet_subset`, `preimage_productSphereFatouSet_subset`.
- Lemma 2.7:
  `projectiveFatouSet_subset_onePointFatouSet`, `productSphereFatouSet_subset_onePointFatouSet`.
- Definition 2.8: `fiberSlice`, `IsOnePointBulging`,
  `IsProjectiveBulging`, `IsProductSphereBulging`, `IsProjectiveBulging.isOnePointBulging`,
  `IsProductSphereBulging.isOnePointBulging`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_26202

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

/-! ### Part 4: Higher-Dimensional Fatou and Julia Sets and Backward Invariance -/

section HigherDimFatouJulia

private lemma restrict_domain_differentiable {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)))
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hg : Differentiable ℂ g) :
    MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      (fun p : U ↦ g p.1) := by
  intro p
  have hsub : MDifferentiableAt 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      (Subtype.val : U → EuclideanSpace ℂ (Fin n)) p :=
    (contMDiff_subtype_val (n := 1) (U := U)).mdifferentiable one_ne_zero p
  exact (hg.mdifferentiable (p.1)).comp p hsub

/-- The **$\widehat{\mathbb{C}^n}$-Fatou set** $\mathcal{F}_{\widehat{\mathbb{C}^n}}(F)$ of an
entire self-map $F : \mathbb{C}^n \to \mathbb{C}^n$: points $z \in \mathbb{C}^n$ admitting an open
neighborhood $U$ on which $(F^{[k]}|_U)_{k \in \mathbb{N}}$ is $\widehat{\mathbb{C}^n}$-normal. -/
def onePointFatouSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
    z ∈ U ∧
      let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U := TopologicalSpace.Opens.instChartedSpace U
      IsOnePointNormal (EuclideanSpace ℂ (Fin n)) n
        (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1)}

/-- Definitional unfolding of `onePointFatouSet`. -/
theorem onePointFatouSet_def {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    onePointFatouSet F =
      {z | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
        z ∈ U ∧
          let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U :=
            TopologicalSpace.Opens.instChartedSpace U
          IsOnePointNormal (EuclideanSpace ℂ (Fin n)) n
            (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1)} := rfl

/-- Membership characterization for `onePointFatouSet`. -/
@[simp, grind =]
theorem mem_onePointFatouSet_iff {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ onePointFatouSet F ↔
      ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
        z ∈ U ∧
          let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U :=
            TopologicalSpace.Opens.instChartedSpace U
          IsOnePointNormal (EuclideanSpace ℂ (Fin n)) n
            (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1) := Iff.rfl

/-- The **$\widehat{\mathbb{C}^n}$-Julia set** $\mathcal{J}_{\widehat{\mathbb{C}^n}}(F) =
(\mathcal{F}_{\widehat{\mathbb{C}^n}}(F))^c$. -/
def onePointJuliaSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  (onePointFatouSet F)ᶜ

/-- Membership characterization for `onePointJuliaSet`. -/
@[simp, grind =]
theorem mem_onePointJuliaSet_iff {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ onePointJuliaSet F ↔ z ∉ onePointFatouSet F := Iff.rfl

/-- The **$\mathbf{P}_n\mathbb{C}$-Fatou set** $\mathcal{F}_{\mathbf{P}_n\mathbb{C}}(F)$ of an
entire self-map $F : \mathbb{C}^n \to \mathbb{C}^n$. -/
def projectiveFatouSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
    z ∈ U ∧
      let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U := TopologicalSpace.Opens.instChartedSpace U
      IsProjectiveNormal (EuclideanSpace ℂ (Fin n)) n
        (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1)}

/-- Definitional unfolding of `projectiveFatouSet`. -/
theorem projectiveFatouSet_def {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    projectiveFatouSet F =
      {z | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
        z ∈ U ∧
          let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U :=
            TopologicalSpace.Opens.instChartedSpace U
          IsProjectiveNormal (EuclideanSpace ℂ (Fin n)) n
            (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1)} := rfl

/-- Membership characterization for `projectiveFatouSet`. -/
@[simp, grind =]
theorem mem_projectiveFatouSet_iff {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ projectiveFatouSet F ↔
      ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
        z ∈ U ∧
          let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U :=
            TopologicalSpace.Opens.instChartedSpace U
          IsProjectiveNormal (EuclideanSpace ℂ (Fin n)) n
            (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1) := Iff.rfl

/-- The **$\mathbf{P}_n\mathbb{C}$-Julia set** $\mathcal{J}_{\mathbf{P}_n\mathbb{C}}(F) =
(\mathcal{F}_{\mathbf{P}_n\mathbb{C}}(F))^c$. -/
def projectiveJuliaSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  (projectiveFatouSet F)ᶜ

/-- Membership characterization for `projectiveJuliaSet`. -/
@[simp, grind =]
theorem mem_projectiveJuliaSet_iff {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ projectiveJuliaSet F ↔ z ∉ projectiveFatouSet F := Iff.rfl

/-- The **$(\widehat{\mathbb{C}})^n$-Fatou set** $\mathcal{F}_{(\widehat{\mathbb{C}})^n}(F)$ of an
entire self-map $F : \mathbb{C}^n \to \mathbb{C}^n$. -/
def productSphereFatouSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
    z ∈ U ∧
      let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U := TopologicalSpace.Opens.instChartedSpace U
      IsProductSphereNormal (EuclideanSpace ℂ (Fin n)) n
        (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1)}

/-- Definitional unfolding of `productSphereFatouSet`. -/
theorem productSphereFatouSet_def {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    productSphereFatouSet F =
      {z | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
        z ∈ U ∧
          let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U :=
            TopologicalSpace.Opens.instChartedSpace U
          IsProductSphereNormal (EuclideanSpace ℂ (Fin n)) n
            (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1)} := rfl

/-- Membership characterization for `productSphereFatouSet`. -/
@[simp, grind =]
theorem mem_productSphereFatouSet_iff {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ productSphereFatouSet F ↔
      ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))),
        z ∈ U ∧
          let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U :=
            TopologicalSpace.Opens.instChartedSpace U
          IsProductSphereNormal (EuclideanSpace ℂ (Fin n)) n
            (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1) := Iff.rfl

/-- The **$(\widehat{\mathbb{C}})^n$-Julia set** $\mathcal{J}_{(\widehat{\mathbb{C}})^n}(F) =
(\mathcal{F}_{(\widehat{\mathbb{C}})^n}(F))^c$. -/
def productSphereJuliaSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  (productSphereFatouSet F)ᶜ

/-- Membership characterization for `productSphereJuliaSet`. -/
@[simp, grind =]
theorem mem_productSphereJuliaSet_iff {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ productSphereJuliaSet F ↔ z ∉ productSphereFatouSet F := Iff.rfl

/-- `onePointFatouSet F` is open in $\mathbb{C}^n$. -/
theorem isOpen_onePointFatouSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsOpen (onePointFatouSet F) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U, hzU, hnorm⟩ := hz
  exact ⟨U, fun w hw ↦ ⟨U, hw, hnorm⟩, U.isOpen, hzU⟩

/-- `onePointJuliaSet F` is closed in $\mathbb{C}^n$. -/
theorem isClosed_onePointJuliaSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsClosed (onePointJuliaSet F) :=
  (isOpen_onePointFatouSet F).isClosed_compl

/-- `projectiveFatouSet F` is open in $\mathbb{C}^n$. -/
theorem isOpen_projectiveFatouSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsOpen (projectiveFatouSet F) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U, hzU, hnorm⟩ := hz
  exact ⟨U, fun w hw ↦ ⟨U, hw, hnorm⟩, U.isOpen, hzU⟩

/-- `projectiveJuliaSet F` is closed in $\mathbb{C}^n$. -/
theorem isClosed_projectiveJuliaSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsClosed (projectiveJuliaSet F) :=
  (isOpen_projectiveFatouSet F).isClosed_compl

/-- `productSphereFatouSet F` is open in $\mathbb{C}^n$. -/
theorem isOpen_productSphereFatouSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsOpen (productSphereFatouSet F) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U, hzU, hnorm⟩ := hz
  exact ⟨U, fun w hw ↦ ⟨U, hw, hnorm⟩, U.isOpen, hzU⟩

/-- `productSphereJuliaSet F` is closed in $\mathbb{C}^n$. -/
theorem isClosed_productSphereJuliaSet {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsClosed (productSphereJuliaSet F) :=
  (isOpen_productSphereFatouSet F).isClosed_compl

/-- **$\mathbf{P}_n\mathbb{C}$-Fatou set is contained in $\widehat{\mathbb{C}^n}$-Fatou set**:
$\mathcal{F}_{\mathbf{P}_n\mathbb{C}}(F) \subseteq \mathcal{F}_{\widehat{\mathbb{C}^n}}(F)$
for any holomorphic self-map $F : \mathbb{C}^n \to \mathbb{C}^n$. -/
theorem projectiveFatouSet_subset_onePointFatouSet {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    projectiveFatouSet F ⊆ onePointFatouSet F := by
  intro z hz
  obtain ⟨U_open, hzU, hnorm⟩ := hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U_open.isOpen z hzU
  let B_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)) := ⟨ball z r, isOpen_ball⟩
  have hBU : B_open ≤ U_open := hball
  let incl : B_open → U_open := TopologicalSpace.Opens.inclusion hBU
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  have hincl_diff : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      𝓘(ℂ, EuclideanSpace ℂ (Fin n)) incl :=
    (contMDiff_inclusion hBU).mdifferentiable one_ne_zero
  have : PreconnectedSpace B_open :=
    Subtype.preconnectedSpace (convex_ball z r).isPreconnected
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) B_open :=
    TopologicalSpace.Opens.instChartedSpace B_open
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U_open :=
    TopologicalSpace.Opens.instChartedSpace U_open
  have hB_proj : IsProjectiveNormal (EuclideanSpace ℂ (Fin n)) n
      (Set.range fun k : ℕ ↦ fun p : B_open ↦ F^[k] p.1) := by
    intro g hg
    choose idx hidx using hg
    let gU : ℕ → U_open → EuclideanSpace ℂ (Fin n) := fun k p ↦ F^[idx k] p.1
    obtain ⟨φ, Φ, hφ, hΦ, hconv⟩ := hnorm gU fun k ↦ ⟨idx k, rfl⟩
    refine ⟨φ, Φ ∘ incl, hφ, fun p ↦ (hΦ (incl p)).comp p (hincl_diff p), ?_⟩
    have hcomp := hconv.comp_continuous hincl_cont
    have heq : ∀ k, ((toProjectiveSpace n ∘ gU (φ k)) ∘ incl) =
        toProjectiveSpace n ∘ g (φ k) := fun k ↦ by
      funext p
      have hidx_eq := congrFun (hidx (φ k)) p
      simp [gU, incl, hidx_eq]
    intro K hK W hW
    filter_upwards [hcomp K hK W hW] with k hk x hx
    rw [← heq k]
    exact hk x hx
  have hB_one : IsOnePointNormal (EuclideanSpace ℂ (Fin n)) n
      (Set.range fun k : ℕ ↦ fun p : B_open ↦ F^[k] p.1) :=
    hB_proj.isOnePointNormal (by
      rintro _ ⟨k, rfl⟩
      exact restrict_domain_differentiable B_open (hF.iterate k))
  exact ⟨B_open, mem_ball_self hr, hB_one⟩

/-- **$(\\widehat{\\mathbb{C}})^n$-Fatou set is contained in $\\widehat{\\mathbb{C}^n}$-Fatou set**:
$\\mathcal{F}_{(\\widehat{\\mathbb{C}})^n}(F) \\subseteq \\mathcal{F}_{\\widehat{\\mathbb{C}^n}}(F)$
for any holomorphic self-map $F : \\mathbb{C}^n \\to \\mathbb{C}^n$. -/
theorem productSphereFatouSet_subset_onePointFatouSet {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    productSphereFatouSet F ⊆ onePointFatouSet F := by
  intro z hz
  obtain ⟨U_open, hzU, hnorm⟩ := hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U_open.isOpen z hzU
  let B_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)) := ⟨ball z r, isOpen_ball⟩
  have hBU : B_open ≤ U_open := hball
  let incl : B_open → U_open := TopologicalSpace.Opens.inclusion hBU
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  have hincl_diff : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      𝓘(ℂ, EuclideanSpace ℂ (Fin n)) incl :=
    (contMDiff_inclusion hBU).mdifferentiable one_ne_zero
  have : PreconnectedSpace B_open :=
    Subtype.preconnectedSpace (convex_ball z r).isPreconnected
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) B_open :=
    TopologicalSpace.Opens.instChartedSpace B_open
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) U_open :=
    TopologicalSpace.Opens.instChartedSpace U_open
  have hB_prod : IsProductSphereNormal (EuclideanSpace ℂ (Fin n)) n
      (Set.range fun k : ℕ ↦ fun p : B_open ↦ F^[k] p.1) := by
    intro g hg
    choose idx hidx using hg
    let gU : ℕ → U_open → EuclideanSpace ℂ (Fin n) := fun k p ↦ F^[idx k] p.1
    obtain ⟨φ, Φ, hφ, hΦ, hconv⟩ := hnorm gU fun k ↦ ⟨idx k, rfl⟩
    refine ⟨φ, Φ ∘ incl, hφ, fun p ↦ (hΦ (incl p)).comp p (hincl_diff p), ?_⟩
    have hcomp := hconv.comp_continuous hincl_cont
    have heq : ∀ k, ((toProductSphere n ∘ gU (φ k)) ∘ incl) =
        toProductSphere n ∘ g (φ k) := fun k ↦ by
      funext p
      have hidx_eq := congrFun (hidx (φ k)) p
      simp [gU, incl, hidx_eq]
    intro K hK W hW
    filter_upwards [hcomp K hK W hW] with k hk x hx
    rw [← heq k]
    exact hk x hx
  have hB_one : IsOnePointNormal (EuclideanSpace ℂ (Fin n)) n
      (Set.range fun k : ℕ ↦ fun p : B_open ↦ F^[k] p.1) :=
    hB_prod.isOnePointNormal (by
      rintro _ ⟨k, rfl⟩
      exact restrict_domain_differentiable B_open (hF.iterate k))
  exact ⟨B_open, mem_ball_self hr, hB_one⟩

private lemma mdifferentiable_restrict_cod {n : ℕ}
    {V W : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n))}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F)
    (hmaps : ∀ p : V, F p.1 ∈ W) :
    let : ChartedSpace (EuclideanSpace ℂ (Fin n)) V := TopologicalSpace.Opens.instChartedSpace V
    let : ChartedSpace (EuclideanSpace ℂ (Fin n)) W := TopologicalSpace.Opens.instChartedSpace W
    MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      (fun p : V ↦ (⟨F p.1, hmaps p⟩ : W)) := by
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) V := TopologicalSpace.Opens.instChartedSpace V
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) W := TopologicalSpace.Opens.instChartedSpace W
  let F_map : V → W := fun p ↦ ⟨F p.1, hmaps p⟩
  have hcont : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ (Subtype.val ∘ F_map) := by
    change ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ (fun p : V ↦ F p.1)
    have hF_c : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
        𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ F :=
      (hF.mdifferentiable.contMDiff (n := ∞))
    have hsub : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
        𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ (Subtype.val : V → EuclideanSpace ℂ (Fin n)) :=
      contMDiff_subtype_val
    exact hF_c.comp hsub
  have hF_c := (ContMDiff.subtypeVal_comp_iff W F_map).mp hcont
  exact hF_c.mdifferentiable (by simp)

private lemma pos_from_tail_of_not_infinite (k : ℕ → ℕ)
    (hk0 : ¬ {j : ℕ | k j = 0}.Infinite) :
    ∃ N : ℕ, ∀ j ≥ N, 0 < k j := by
  have hfin0 : {j : ℕ | k j = 0}.Finite := Set.not_infinite.mp hk0
  by_cases hne : {j : ℕ | k j = 0}.Nonempty
  · refine ⟨Finset.max' hfin0.toFinset (hfin0.toFinset_nonempty.mpr hne) + 1, fun j hj ↦ ?_⟩
    by_contra hle
    exact (Nat.lt_succ_of_le (Finset.le_max' _ j
      (hfin0.mem_toFinset.mpr (Nat.eq_zero_of_le_zero (not_lt.mp hle))))).not_ge hj
  · exact ⟨0, fun j _ ↦ Nat.pos_of_ne_zero fun h0 ↦ hne ⟨j, h0⟩⟩

private noncomputable def preimageOpens {n : ℕ}
    (W_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)) :=
  ⟨F ⁻¹' W_open, W_open.isOpen.preimage hF.continuous⟩

private noncomputable def preimageRestrict {n : ℕ}
    (W_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F)
    (p : preimageOpens W_open hF) : W_open :=
  ⟨F p.1, p.2⟩

private lemma continuous_preimageRestrict {n : ℕ}
    (W_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    Continuous (preimageRestrict W_open hF) :=
  Continuous.subtype_mk (hF.continuous.comp continuous_subtype_val) _

private lemma mdifferentiable_preimageRestrict {n : ℕ}
    (W_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    let : ChartedSpace (EuclideanSpace ℂ (Fin n)) (preimageOpens W_open hF) :=
      TopologicalSpace.Opens.instChartedSpace (preimageOpens W_open hF)
    let : ChartedSpace (EuclideanSpace ℂ (Fin n)) W_open :=
      TopologicalSpace.Opens.instChartedSpace W_open
    MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      (preimageRestrict W_open hF) :=
  mdifferentiable_restrict_cod hF fun p ↦ p.2

private lemma tendsto_postcomp_of_inf_zero {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (V_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {g : ℕ → V_open → EuclideanSpace ℂ (Fin n)}
    {k : ℕ → ℕ} (hk : ∀ j, (fun p : V_open ↦ F^[k j] p.1) = g j)
    (hk0 : {j : ℕ | k j = 0}.Infinite) (emb : EuclideanSpace ℂ (Fin n) → Y) :
    let φ : ℕ → ℕ := Nat.nth (fun j ↦ k j = 0)
    StrictMono φ ∧
      TendstoUniformlyOnCompacts (fun j ↦ emb ∘ g (φ j)) (fun p : V_open ↦ emb p.1) := by
  classical
  refine ⟨Nat.nth_strictMono hk0, fun K hK U' hU' ↦ ?_⟩
  have hdiag : ∀ p : V_open, (emb p.1, emb p.1) ∈ U' :=
    fun p ↦ mem_of_mem_nhds (nhds_le_nhdsSet (mem_diagonal (emb p.1)) hU')
  filter_upwards with j p _
  have hj0 : k (Nat.nth (fun j ↦ k j = 0) j) = 0 := Nat.nth_mem_of_infinite hk0 j
  have hgk : g (Nat.nth (fun j ↦ k j = 0) j) p = p.1 := by
    have h := congrFun (hk (Nat.nth (fun j ↦ k j = 0) j)) p
    simpa [hj0] using h.symm
  change (emb p.1, emb (g (Nat.nth (fun j ↦ k j = 0) j) p)) ∈ U'
  rw [hgk]
  exact hdiag p

private lemma preimage_emb_normal_of_normal {n : ℕ} {Y MY HY : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup MY] [NormedSpace ℂ MY] [TopologicalSpace HY]
    [ChartedSpace HY Y] {I_Y : ModelWithCorners ℂ MY HY}
    (W_open : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F)
    (emb : EuclideanSpace ℂ (Fin n) → Y)
    (hemb : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) I_Y emb)
    (hW : ∀ h : ℕ → W_open → EuclideanSpace ℂ (Fin n),
      (∀ j, h j ∈ Set.range fun k : ℕ ↦ fun q : W_open ↦ F^[k] q.1) →
      ∃ (ψ : ℕ → ℕ) (Φ : W_open → Y),
        StrictMono ψ ∧
        (let : ChartedSpace (EuclideanSpace ℂ (Fin n)) W_open :=
          TopologicalSpace.Opens.instChartedSpace W_open
        MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) I_Y Φ) ∧
        TendstoUniformlyOnCompacts (fun j ↦ emb ∘ h (ψ j)) Φ) :
    ∀ g : ℕ → preimageOpens W_open hF → EuclideanSpace ℂ (Fin n),
      (∀ j, g j ∈ Set.range fun k : ℕ ↦ fun p : preimageOpens W_open hF ↦ F^[k] p.1) →
      ∃ (φ : ℕ → ℕ) (Φ : preimageOpens W_open hF → Y),
        StrictMono φ ∧
        (let : ChartedSpace (EuclideanSpace ℂ (Fin n)) (preimageOpens W_open hF) :=
          TopologicalSpace.Opens.instChartedSpace (preimageOpens W_open hF)
        MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) I_Y Φ) ∧
        TendstoUniformlyOnCompacts (fun j ↦ emb ∘ g (φ j)) Φ := by
  let V_open := preimageOpens W_open hF
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) V_open :=
    TopologicalSpace.Opens.instChartedSpace V_open
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) W_open :=
    TopologicalSpace.Opens.instChartedSpace W_open
  let F_map := preimageRestrict W_open hF
  have hF_map_cont := continuous_preimageRestrict W_open hF
  have hF_map_diff := mdifferentiable_preimageRestrict W_open hF
  intro g hg
  choose k hk using hg
  by_cases hk0 : {j : ℕ | k j = 0}.Infinite
  · obtain ⟨hφ, hconv⟩ := tendsto_postcomp_of_inf_zero V_open hk hk0 emb
    have hΨ_diff : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) I_Y
        (fun p : V_open ↦ emb p.1) := fun p ↦
      (hemb p.1).comp p
        ((contMDiff_subtype_val (n := 1) (U := V_open)).mdifferentiable one_ne_zero p)
    exact ⟨_, _, hφ, hΨ_diff, hconv⟩
  · obtain ⟨N, hN⟩ := pos_from_tail_of_not_infinite k hk0
    let m : ℕ → ℕ := fun j ↦ k (j + N) - 1
    let gW : ℕ → W_open → EuclideanSpace ℂ (Fin n) := fun j q ↦ F^[m j] q.1
    obtain ⟨ψ, Φ, hψ, hΦ_diff, hΦ_conv⟩ := hW gW fun j ↦ ⟨m j, rfl⟩
    let φ : ℕ → ℕ := fun l ↦ ψ l + N
    have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N
    refine ⟨φ, Φ ∘ F_map, hφ, fun p ↦ (hΦ_diff (F_map p)).comp p (hF_map_diff p), ?_⟩
    have hcomp := hΦ_conv.comp_continuous hF_map_cont
    have heq : ∀ l, ((emb ∘ gW (ψ l)) ∘ F_map) = emb ∘ g (φ l) := fun l ↦ by
      funext p
      have hm_eq : m (ψ l) + 1 = k (φ l) :=
        Nat.sub_add_cancel (hN (ψ l + N) (Nat.le_add_left N (ψ l)))
      have hgk := congrFun (hk (φ l)) p
      dsimp [gW, F_map, preimageRestrict]
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hm_eq]
      exact congrArg emb hgk
    intro K hK W hW
    filter_upwards [hcomp K hK W hW] with l hl x hx
    rw [← heq l]
    exact hl x hx

/-- **Backward invariance of $\widehat{\mathbb{C}^n}$-Fatou set**: for any entire self-map
$F : \mathbb{C}^n \to \mathbb{C}^n$, $F^{-1}(\mathcal{F}_{\widehat{\mathbb{C}^n}}(F)) \subseteq
\mathcal{F}_{\widehat{\mathbb{C}^n}}(F)$. -/
theorem preimage_onePointFatouSet_subset {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    F ⁻¹' onePointFatouSet F ⊆ onePointFatouSet F := by
  rintro z₀ ⟨W_open, hFz₀W, hWnorm⟩
  let V_open := preimageOpens W_open hF
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) V_open :=
    TopologicalSpace.Opens.instChartedSpace V_open
  let : ChartedSpace (EuclideanSpace ℂ (Fin n)) W_open :=
    TopologicalSpace.Opens.instChartedSpace W_open
  let F_map := preimageRestrict W_open hF
  have hF_map_cont := continuous_preimageRestrict W_open hF
  have hF_map_diff := mdifferentiable_preimageRestrict W_open hF
  refine ⟨V_open, hFz₀W, ?_⟩
  rw [isOnePointNormal_iff_subseq (EuclideanSpace ℂ (Fin n))]
  intro g hg
  choose k hk using hg
  by_cases hk0 : {j : ℕ | k j = 0}.Infinite
  · obtain ⟨hφ, hconv⟩ := tendsto_postcomp_of_inf_zero V_open hk hk0 id
    have hΨ_diff : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
        𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (fun p : V_open ↦ p.1) :=
      (contMDiff_subtype_val (n := 1) (U := V_open)).mdifferentiable one_ne_zero
    exact ⟨_, hφ, Or.inl ⟨fun p : V_open ↦ p.1, hΨ_diff, hconv⟩⟩
  · obtain ⟨N, hN⟩ := pos_from_tail_of_not_infinite k hk0
    let m : ℕ → ℕ := fun j ↦ k (j + N) - 1
    let gW : ℕ → W_open → EuclideanSpace ℂ (Fin n) := fun j q ↦ F^[m j] q.1
    obtain ⟨ψ, hψ, ⟨Φ, hΦ_diff, hΦ_conv⟩ | hdiv⟩ :=
      (isOnePointNormal_iff_subseq (EuclideanSpace ℂ (Fin n))).mp hWnorm gW fun j ↦ ⟨m j, rfl⟩
    · let φ : ℕ → ℕ := fun l ↦ ψ l + N
      have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N
      refine ⟨φ, hφ, Or.inl ⟨Φ ∘ F_map, fun p ↦ (hΦ_diff (F_map p)).comp p (hF_map_diff p), ?_⟩⟩
      have hcomp := hΦ_conv.comp_continuous hF_map_cont
      have heq : ∀ l, (fun p : V_open ↦ gW (ψ l) (F_map p)) = g (φ l) := fun l ↦ by
        funext p
        have hm_eq : m (ψ l) + 1 = k (φ l) :=
          Nat.sub_add_cancel (hN (ψ l + N) (Nat.le_add_left N (ψ l)))
        have hgk := congrFun (hk (φ l)) p
        dsimp [gW, F_map, preimageRestrict]
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hm_eq]
        exact hgk
      intro K hK W hW
      filter_upwards [hcomp K hK W hW] with l hl x hx
      rw [← heq l]
      exact hl x hx
    · let φ : ℕ → ℕ := fun l ↦ ψ l + N
      have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N
      refine ⟨φ, hφ, Or.inr ?_⟩
      intro K hK M
      filter_upwards [(hdiv.comp_continuous hF_map_cont) K hK M] with l hl p hp
      have hm_eq : m (ψ l) + 1 = k (φ l) :=
        Nat.sub_add_cancel (hN (ψ l + N) (Nat.le_add_left N (ψ l)))
      have hgk := congrFun (hk (φ l)) p
      have hval : g (φ l) p = F^[m (ψ l)] (F p.1) := by
        have hgk' : F^[k (φ l)] p.1 = g (φ l) p := hgk
        rw [← hgk', ← hm_eq, Function.iterate_succ_apply]
      rw [hval]
      exact hl p hp

/-- **Backward invariance of $\mathbf{P}_n\mathbb{C}$-Fatou set**: for any entire self-map
$F : \mathbb{C}^n \to \mathbb{C}^n$, $F^{-1}(\mathcal{F}_{\mathbf{P}_n\mathbb{C}}(F)) \subseteq
\mathcal{F}_{\mathbf{P}_n\mathbb{C}}(F)$. -/
theorem preimage_projectiveFatouSet_subset {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    F ⁻¹' projectiveFatouSet F ⊆ projectiveFatouSet F := by
  rintro z₀ ⟨W_open, hFz₀W, hWnorm⟩
  exact ⟨preimageOpens W_open hF, hFz₀W,
    preimage_emb_normal_of_normal W_open hF (toProjectiveSpace n)
      (mdifferentiable_toProjectiveSpace n) hWnorm⟩

/-- **Backward invariance of $(\widehat{\mathbb{C}})^n$-Fatou set**: for any entire self-map
$F : \mathbb{C}^n \to \mathbb{C}^n$, $F^{-1}(\mathcal{F}_{(\widehat{\mathbb{C}})^n}(F)) \subseteq
\mathcal{F}_{(\widehat{\mathbb{C}})^n}(F)$. -/
theorem preimage_productSphereFatouSet_subset {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hF : Differentiable ℂ F) :
    F ⁻¹' productSphereFatouSet F ⊆ productSphereFatouSet F := by
  rintro z₀ ⟨W_open, hFz₀W, hWnorm⟩
  exact ⟨preimageOpens W_open hF, hFz₀W,
    preimage_emb_normal_of_normal W_open hF (toProductSphere n)
      (mdifferentiable_toProductSphere n) hWnorm⟩

end HigherDimFatouJulia

/-! ### Part 5: Holomorphic Skew-Products on $\mathbb{C}^2$ and Bulging of Fatou Components -/

section SkewProductsAndBulging

/-- First coordinate projection $\pi_z : \mathbb{C}^2 \to \mathbb{C}$ on
`EuclideanSpace ℂ (Fin 2)`. -/
def projZ (p : EuclideanSpace ℂ (Fin 2)) : ℂ := p 0

/-- Second coordinate projection $\pi_w : \mathbb{C}^2 \to \mathbb{C}$ on
`EuclideanSpace ℂ (Fin 2)`. -/
def projW (p : EuclideanSpace ℂ (Fin 2)) : ℂ := p 1

/-- Definitional unfolding of `projZ`. -/
@[simp, grind =]
theorem projZ_def (p : EuclideanSpace ℂ (Fin 2)) : projZ p = p 0 := rfl

/-- Definitional unfolding of `projW`. -/
@[simp, grind =]
theorem projW_def (p : EuclideanSpace ℂ (Fin 2)) : projW p = p 1 := rfl

/-- Evaluation of `projZ` on `!₂[z, w]`. -/
@[simp, grind =]
theorem projZ_mk (z w : ℂ) : projZ !₂[z, w] = z := rfl

/-- Evaluation of `projW` on `!₂[z, w]`. -/
@[simp, grind =]
theorem projW_mk (z w : ℂ) : projW !₂[z, w] = w := rfl

/-- General holomorphic skew-product $F(z, w) = (f(z) + w \cdot h(z, w), g(w))$ on
`EuclideanSpace ℂ (Fin 2)`. -/
def skewProduct (f g : ℂ → ℂ) (h : ℂ → ℂ → ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[f (p 0) + p 1 * h (p 0) (p 1), g (p 1)]

/-- Definitional unfolding of `skewProduct`. -/
theorem skewProduct_def (f g : ℂ → ℂ) (h : ℂ → ℂ → ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    skewProduct f g h p = !₂[f (p 0) + p 1 * h (p 0) (p 1), g (p 1)] := rfl

/-- Pointwise evaluation of `skewProduct` on `!₂[z, w]`. -/
@[simp, grind =]
theorem skewProduct_apply (f g : ℂ → ℂ) (h : ℂ → ℂ → ℂ) (z w : ℂ) :
    skewProduct f g h !₂[z, w] = !₂[f z + w * h z w, g w] := rfl

/-- Fiber-linear holomorphic skew-product $F_h(z, w) = (f(z) + w \cdot h(z), g(w))$ on
`EuclideanSpace ℂ (Fin 2)`. -/
def linearSkewProduct (f g h : ℂ → ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  skewProduct f g (fun z _ ↦ h z) p

/-- Definitional unfolding of `linearSkewProduct`. -/
theorem linearSkewProduct_def (f g h : ℂ → ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    linearSkewProduct f g h p = !₂[f (p 0) + p 1 * h (p 0), g (p 1)] := rfl

/-- Pointwise evaluation of `linearSkewProduct` on `!₂[z, w]`. -/
@[simp, grind =]
theorem linearSkewProduct_apply (f g h : ℂ → ℂ) (z w : ℂ) :
    linearSkewProduct f g h !₂[z, w] = !₂[f z + w * h z, g w] := rfl

/-- `projZ` is complex-differentiable. -/
theorem differentiable_projZ : Differentiable ℂ projZ :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).differentiable

/-- `projW` is complex-differentiable. -/
theorem differentiable_projW : Differentiable ℂ projW :=
  (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).differentiable

/-- A skew-product `skewProduct f g h` is entire whenever $f, g$ are entire and
$(z, w) \mapsto h(z, w)$ is entire on $\mathbb{C}^2$. -/
theorem differentiable_skewProduct {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ (fun p : EuclideanSpace ℂ (Fin 2) ↦ h (p 0) (p 1))) :
    Differentiable ℂ (skewProduct f g h) := by
  rw [show skewProduct f g h = fun p ↦ WithLp.toLp 2
      ![f (p 0) + p 1 * h (p 0) (p 1), g (p 1)] from rfl]
  rw [← (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).comp_differentiable_iff]
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact (hf.comp differentiable_projZ).add (differentiable_projW.mul hh)
  · exact hg.comp differentiable_projW

/-- A fiber-linear skew-product `linearSkewProduct f g h` is entire whenever $f, g, h$
are entire. -/
theorem differentiable_linearSkewProduct {f g h : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    Differentiable ℂ (linearSkewProduct f g h) :=
  differentiable_skewProduct hf hg (h := fun z _ ↦ h z) (hh.comp differentiable_projZ)

/-- Iterate formula for the invariant fiber $w = 0$ of a skew-product with $g(0) = 0$. -/
theorem skewProduct_iterate_fiber_zero {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ} (hg0 : g 0 = 0)
    (k : ℕ) (z : ℂ) :
    (skewProduct f g h)^[k] !₂[z, 0] = !₂[f^[k] z, 0] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, skewProduct_apply, zero_mul, add_zero, hg0,
      Function.iterate_succ_apply']

/-- Iterate formula for the second coordinate of a skew-product: $\pi_w(F^{[k]}(z, w)) =
g^{[k]}(w)$. -/
theorem projW_skewProduct_iterate {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ}
    (k : ℕ) (z w : ℂ) :
    projW ((skewProduct f g h)^[k] !₂[z, w]) = g^[k] w := by
  induction k generalizing z w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, skewProduct_apply, ih, Function.iterate_succ_apply]

/-- Fiber slice $U \times \{w_0\} \subseteq \mathbb{C}^2$ for $U \subseteq \mathbb{C}$ and
$w_0 \in \mathbb{C}$. -/
def fiberSlice (U : Set ℂ) (w₀ : ℂ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {p | p 0 ∈ U ∧ p 1 = w₀}

/-- Membership characterization for `fiberSlice`. -/
@[simp, grind =]
theorem mem_fiberSlice_iff {U : Set ℂ} {w₀ : ℂ} {p : EuclideanSpace ℂ (Fin 2)} :
    p ∈ fiberSlice U w₀ ↔ p 0 ∈ U ∧ p 1 = w₀ := Iff.rfl

/-- `!₂[z, w₀]` belongs to `fiberSlice U w₀` iff $z \in U$. -/
theorem mk_mem_fiberSlice_iff {U : Set ℂ} {w₀ z : ℂ} :
    !₂[z, w₀] ∈ fiberSlice U w₀ ↔ z ∈ U := by
  simp [fiberSlice]

/-- A Fatou component $U \subseteq \mathbb{C}$ on an invariant fiber $\{w = w_0\}$ of $F$
**bulges to a $\widehat{\mathbb{C}^2}$-Fatou component of $F$** if $U \times \{w_0\} \subseteq
\mathcal{F}_{\widehat{\mathbb{C}^2}}(F)$. -/
def IsOnePointBulging (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (U : Set ℂ) (w₀ : ℂ) : Prop :=
  fiberSlice U w₀ ⊆ onePointFatouSet F

/-- Definitional unfolding of `IsOnePointBulging`. -/
theorem isOnePointBulging_def (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (U : Set ℂ) (w₀ : ℂ) :
    IsOnePointBulging F U w₀ = (fiberSlice U w₀ ⊆ onePointFatouSet F) := rfl

/-- Unfolding characterization of `IsOnePointBulging`. -/
@[simp, grind =]
theorem isOnePointBulging_iff {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {U : Set ℂ} {w₀ : ℂ} :
    IsOnePointBulging F U w₀ ↔ ∀ z ∈ U, !₂[z, w₀] ∈ onePointFatouSet F := by
  constructor
  · intro h z hz
    exact h (mk_mem_fiberSlice_iff.mpr hz)
  · intro h p ⟨hp0, hp1⟩
    have hp_eq : p = !₂[p 0, w₀] := by
      ext i
      fin_cases i
      · rfl
      · exact hp1
    rw [hp_eq]
    exact h (p 0) hp0

/-- A Fatou component $U \subseteq \mathbb{C}$ on an invariant fiber $\{w = w_0\}$ of $F$
**bulges to a $\mathbf{P}_2\mathbb{C}$-Fatou component of $F$** if $U \times \{w_0\} \subseteq
\mathcal{F}_{\mathbf{P}_2\mathbb{C}}(F)$. -/
def IsProjectiveBulging (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (U : Set ℂ) (w₀ : ℂ) : Prop :=
  fiberSlice U w₀ ⊆ projectiveFatouSet F

/-- Definitional unfolding of `IsProjectiveBulging`. -/
theorem isProjectiveBulging_def (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (U : Set ℂ) (w₀ : ℂ) :
    IsProjectiveBulging F U w₀ = (fiberSlice U w₀ ⊆ projectiveFatouSet F) := rfl

/-- Unfolding characterization of `IsProjectiveBulging`. -/
@[simp, grind =]
theorem isProjectiveBulging_iff {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {U : Set ℂ} {w₀ : ℂ} :
    IsProjectiveBulging F U w₀ ↔ ∀ z ∈ U, !₂[z, w₀] ∈ projectiveFatouSet F := by
  constructor
  · intro h z hz
    exact h (mk_mem_fiberSlice_iff.mpr hz)
  · intro h p ⟨hp0, hp1⟩
    have hp_eq : p = !₂[p 0, w₀] := by
      ext i
      fin_cases i
      · rfl
      · exact hp1
    rw [hp_eq]
    exact h (p 0) hp0

/-- A Fatou component $U \subseteq \mathbb{C}$ on an invariant fiber $\{w = w_0\}$ of $F$
**bulges to a $(\widehat{\mathbb{C}})^2$-Fatou component of $F$** if $U \times \{w_0\} \subseteq
\mathcal{F}_{(\widehat{\mathbb{C}})^2}(F)$. -/
def IsProductSphereBulging (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (U : Set ℂ) (w₀ : ℂ) : Prop :=
  fiberSlice U w₀ ⊆ productSphereFatouSet F

/-- Definitional unfolding of `IsProductSphereBulging`. -/
theorem isProductSphereBulging_def (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (U : Set ℂ) (w₀ : ℂ) :
    IsProductSphereBulging F U w₀ = (fiberSlice U w₀ ⊆ productSphereFatouSet F) := rfl

/-- Unfolding characterization of `IsProductSphereBulging`. -/
@[simp, grind =]
theorem isProductSphereBulging_iff {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {U : Set ℂ} {w₀ : ℂ} :
    IsProductSphereBulging F U w₀ ↔ ∀ z ∈ U, !₂[z, w₀] ∈ productSphereFatouSet F := by
  constructor
  · intro h z hz
    exact h (mk_mem_fiberSlice_iff.mpr hz)
  · intro h p ⟨hp0, hp1⟩
    have hp_eq : p = !₂[p 0, w₀] := by
      ext i
      fin_cases i
      · rfl
      · exact hp1
    rw [hp_eq]
    exact h (p 0) hp0

/-- If $U \times \{w_0\}$ bulges in $\mathbf{P}_2\mathbb{C}$ for an entire map
$F : \mathbb{C}^2 \to \mathbb{C}^2$, then it also bulges in $\widehat{\mathbb{C}^2}$. -/
theorem IsProjectiveBulging.isOnePointBulging
    {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hF : Differentiable ℂ F)
    {U : Set ℂ} {w₀ : ℂ} (h : IsProjectiveBulging F U w₀) :
    IsOnePointBulging F U w₀ :=
  h.trans (projectiveFatouSet_subset_onePointFatouSet hF)

/-- If $U \times \{w_0\}$ bulges in $(\widehat{\mathbb{C}})^2$ for an entire map
$F : \mathbb{C}^2 \to \mathbb{C}^2$, then it also bulges in $\widehat{\mathbb{C}^2}$. -/
theorem IsProductSphereBulging.isOnePointBulging
    {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hF : Differentiable ℂ F)
    {U : Set ℂ} {w₀ : ℂ} (h : IsProductSphereBulging F U w₀) :
    IsOnePointBulging F U w₀ :=
  h.trans (productSphereFatouSet_subset_onePointFatouSet hF)

end SkewProductsAndBulging

end Papers.arxiv_2603_26202
