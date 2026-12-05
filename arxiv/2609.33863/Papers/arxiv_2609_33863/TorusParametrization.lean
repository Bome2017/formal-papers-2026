module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykhailo Koreshkov, Maryna Nesterenko,
   "Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal",
   arXiv:2609.33863, https://arxiv.org/abs/2609.33863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2609_33863.CutAndProject

/-!
# Torus Parametrization of Cut-and-Project Local Hulls

This module formalizes the general torus parametrization theory of Section 3 of Koreshkov and
Nesterenko (`arXiv:2609.33863`, lines 322–361):

- **Lattice torus & Haar measure** (`CapTorus C`, `torusMk C`, `torusHaarMeasure C`): the quotient
  torus `(E_phys × E_int) / L̃`, compactness and Hausdorff separation, and its additive Haar measure
  induced from a `ℤ`-basis fundamental domain.
- **Density of the physical line (Proposition 3, `prop_moody`, `main.tex` lines 341–343)**:
  `denseRange_torusPhysLine` proves that `{(t, 0)_L | t ∈ E_phys}` is dense in
  `(E_phys × E_int) / L̃`.
- **Torus parametrization of the local hull (Proposition 4, `prop_s_b`, `main.tex` lines 346–356)**:
  for a regular window `W` with `closure (interior W) = closure W`, `torusParam` defines a
  continuous surjection `β : localHull baseModelSetDelone → CapTorus C` that is
  Haar-almost-everywhere injective (`ae_subsingleton_preimage_torusParam`), equivariant
  (`torusParam_vadd`), and satisfies `β(t + Λ) = (t, 0)_L` (`torusParam_vadd_base`).
- **Singular locus (`main.tex` lines 358–361)**: `torusSingularSet` characterizes points where
  the shifted lattice meets `frontier W`, proves non-injective fibers lie in `torusSingularSet`
  (`singular_of_not_subsingleton_preimage`), and proves `torusSingularSet` has Haar measure zero.
-/

open MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2609_33863

@[expose] public section

section TorusQuotient

variable {d p : ℕ}

/-- The quotient torus `(E_phys × E_int) / L̃` associated with a cut-and-project scheme `C`
(`main.tex` line 333). -/
abbrev CapTorus (C : CutAndProjectScheme d p) : Type :=
  (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ⧸ C.lattice.toAddSubgroup

/-- Canonical quotient projection `(a, b) ↦ (a, b)_L ∈ (E_phys × E_int) / L̃`. -/
noncomputable def torusMk (C : CutAndProjectScheme d p) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) →+ CapTorus C :=
  QuotientAddGroup.mk' C.lattice.toAddSubgroup

@[simp] theorem torusMk_apply (C : CutAndProjectScheme d p)
    (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :
    torusMk C x = (x : CapTorus C) := rfl

theorem continuous_torusMk (C : CutAndProjectScheme d p) : Continuous (torusMk C) :=
  continuous_quotient_mk'

theorem surjective_torusMk (C : CutAndProjectScheme d p) : Function.Surjective (torusMk C) :=
  QuotientAddGroup.mk'_surjective _

theorem torusMk_eq_iff (C : CutAndProjectScheme d p)
    (x y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :
    torusMk C x = torusMk C y ↔ -x + y ∈ C.lattice :=
  QuotientAddGroup.eq

/-- `C.lattice` is closed in `E_phys × E_int`. -/
theorem isClosed_cutAndProject_lattice (C : CutAndProjectScheme d p) :
    IsClosed
      (C.lattice.toAddSubgroup : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))) := by
  have : DiscreteTopology C.lattice.toAddSubgroup := C.discrete
  exact C.lattice.toAddSubgroup.isClosed_of_discreteTopology

/-- `CapTorus C` is Hausdorff (`T2Space`). -/
instance instT2SpaceCapTorus (C : CutAndProjectScheme d p) : T2Space (CapTorus C) := by
  have : IsClosed (C.lattice.toAddSubgroup :
      Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))) :=
    isClosed_cutAndProject_lattice C
  infer_instance

/-- `CapTorus C` is compact (`CompactSpace`). -/
instance instCompactSpaceCapTorus (C : CutAndProjectScheme d p) : CompactSpace (CapTorus C) := by
  have : DiscreteTopology C.lattice := C.discrete
  have : IsZLattice ℝ C.lattice := C.zlattice
  have hcpt : IsCompact (Set.range (torusMk C)) :=
    IsZLattice.isCompact_range_of_periodic (L := C.lattice) (torusMk C) (continuous_torusMk C)
      fun z w hw ↦ by
        change torusMk C (z + w) = torusMk C z
        rw [torusMk_eq_iff]
        have heq : -(z + w) + z = -w := by abel
        rw [heq]; exact C.lattice.neg_mem hw
  rw [(surjective_torusMk C).range_eq] at hcpt
  exact ⟨hcpt⟩

/-- Fundamental domain in `E_phys × E_int` for a chosen `ℤ`-basis of `C.lattice`. -/
noncomputable def capFundamentalDomain (C : CutAndProjectScheme d p) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :=
  have : DiscreteTopology C.lattice := C.discrete
  have : IsZLattice ℝ C.lattice := C.zlattice
  ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ C.lattice).ofZLatticeBasis ℝ C.lattice)

theorem isAddFundamentalDomain_capFundamentalDomain (C : CutAndProjectScheme d p) :
    IsAddFundamentalDomain C.lattice.toAddSubgroup.op (capFundamentalDomain C) volume := by
  have : DiscreteTopology C.lattice := C.discrete
  have : IsZLattice ℝ C.lattice := C.zlattice
  let bL := Module.Free.chooseBasis ℤ C.lattice
  let bR := bL.ofZLatticeBasis ℝ C.lattice
  have hspan : Submodule.span ℤ (Set.range bR) = C.lattice := bL.ofZLatticeBasis_span ℝ
  have hfd : IsAddFundamentalDomain (Submodule.span ℤ (Set.range bR))
      (capFundamentalDomain C) volume :=
    ZSpan.isAddFundamentalDomain bR (volume : Measure _)
  refine ⟨hfd.nullMeasurableSet, ?_, ?_⟩
  · refine hfd.ae_covers.mono fun x ⟨g, hg⟩ ↦ ?_
    have hgL : g.1 ∈ C.lattice := (SetLike.ext_iff.mp hspan g.1).mp g.2
    refine ⟨⟨AddOpposite.op g.1, hgL⟩, ?_⟩
    change x + g.1 ∈ capFundamentalDomain C
    rw [add_comm]
    exact hg
  · intro g₁ g₂ hne
    have hne' : (⟨g₁.1.unop, (SetLike.ext_iff.mp hspan g₁.1.unop).mpr g₁.2⟩ :
        Submodule.span ℤ (Set.range bR)) ≠
        ⟨g₂.1.unop, (SetLike.ext_iff.mp hspan g₂.1.unop).mpr g₂.2⟩ := by
      intro heq
      apply hne
      ext
      exact AddOpposite.unop_injective (congrArg Subtype.val heq)
    have hdisj := hfd.aedisjoint hne'
    have hs1 : g₁ +ᵥ capFundamentalDomain C =
        (⟨g₁.1.unop, (SetLike.ext_iff.mp hspan g₁.1.unop).mpr g₁.2⟩ :
          Submodule.span ℤ (Set.range bR)) +ᵥ capFundamentalDomain C := by
      ext x; simp only [Set.mem_vadd_set]; constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, (add_comm g₁.1.unop y).trans hxy⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, (add_comm y g₁.1.unop).trans hxy⟩
    have hs2 : g₂ +ᵥ capFundamentalDomain C =
        (⟨g₂.1.unop, (SetLike.ext_iff.mp hspan g₂.1.unop).mpr g₂.2⟩ :
          Submodule.span ℤ (Set.range bR)) +ᵥ capFundamentalDomain C := by
      ext x; simp only [Set.mem_vadd_set]; constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, (add_comm g₂.1.unop y).trans hxy⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, (add_comm y g₂.1.unop).trans hxy⟩
    change AEDisjoint volume (g₁ +ᵥ capFundamentalDomain C) (g₂ +ᵥ capFundamentalDomain C)
    rwa [hs1, hs2]

/-- Additive Haar measure on `CapTorus C` obtained by pushing forward Lebesgue measure on a
fundamental domain of `C.lattice`. -/
noncomputable def torusHaarMeasure (C : CutAndProjectScheme d p) : Measure (CapTorus C) :=
  (volume.restrict (capFundamentalDomain C)).map (torusMk C)

instance instIsFiniteMeasureTorusHaarMeasure (C : CutAndProjectScheme d p) :
    IsFiniteMeasure (torusHaarMeasure C) := by
  have : DiscreteTopology C.lattice := C.discrete
  have : IsZLattice ℝ C.lattice := C.zlattice
  let bL := Module.Free.chooseBasis ℤ C.lattice
  let bR := bL.ofZLatticeBasis ℝ C.lattice
  have hcov_ne_top : volume (capFundamentalDomain C) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded bR).measure_lt_top.ne
  refine ⟨?_⟩
  rw [torusHaarMeasure, Measure.map_apply (continuous_torusMk C).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  exact hcov_ne_top.lt_top

/-- Any Lebesgue-null set in `E_phys × E_int` projects to a Haar-null set in `CapTorus C`. -/
theorem torusHaarMeasure_image_eq_zero_of_volume_eq_zero (C : CutAndProjectScheme d p)
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))} (hS : volume S = 0) :
    torusHaarMeasure C (torusMk C '' S) = 0 := by
  have : DiscreteTopology C.lattice := C.discrete
  have : IsZLattice ℝ C.lattice := C.zlattice
  have : Countable C.lattice := instCountable_of_discrete_submodule C.lattice
  let ν : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) := volume
  let M := toMeasurable ν S
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable ν S
  have hM_null : ν M = 0 := (measure_toMeasurable S).trans hS
  have hpre_eq : torusMk C ⁻¹' (torusMk C '' M) = ⋃ z : C.lattice, (fun x ↦ x + z.1) ⁻¹' M := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, torusMk_eq_iff]
    constructor
    · rintro ⟨y, hyM, hxy⟩
      refine ⟨⟨-x + y, by
        have hneg := C.lattice.neg_mem hxy
        simpa [sub_eq_add_neg, add_comm] using hneg⟩, ?_⟩
      have heq : x + (-x + y) = y := add_neg_cancel_left x y
      rwa [heq]
    · rintro ⟨z, hzM⟩
      refine ⟨x + z.1, hzM, ?_⟩
      have heq : -(x + z.1) + x = -z.1 := by abel
      rw [heq]; exact C.lattice.neg_mem z.2
  have hpre_meas : MeasurableSet (torusMk C ⁻¹' (torusMk C '' M)) := by
    rw [hpre_eq]
    exact MeasurableSet.iUnion fun z ↦
      hM_meas.preimage (continuous_id.add continuous_const).measurable
  have hpre_null : ν (torusMk C ⁻¹' (torusMk C '' M)) = 0 := by
    rw [hpre_eq]
    refine measure_iUnion_null fun z ↦ ?_
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p) ↦
        x + z.1) ν ν := by
      have h1 := measurePreserving_add_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) z.1.1
      have h2 := measurePreserving_add_right
        (volume : Measure (EuclideanSpace ℝ (Fin p))) z.1.2
      have hprod : ν = (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          (volume : Measure (EuclideanSpace ℝ (Fin p))) :=
        Measure.volume_eq_prod _ _
      rw [hprod]
      exact h1.prod h2
    rw [hmp.measure_preimage hM_meas.nullMeasurableSet]
    exact hM_null
  have himg_M : torusHaarMeasure C (torusMk C '' M) = 0 := by
    refine le_antisymm ?_ (by simp)
    calc torusHaarMeasure C (torusMk C '' M)
        ≤ ν (torusMk C ⁻¹' (torusMk C '' M) ∩ capFundamentalDomain C) := by
          rw [torusHaarMeasure, Measure.map_apply (continuous_torusMk C).measurable hpre_meas,
            Measure.restrict_apply hpre_meas]
      _ ≤ ν (torusMk C ⁻¹' (torusMk C '' M)) := measure_mono Set.inter_subset_left
      _ = 0 := hpre_null
  exact measure_mono_null (Set.image_mono (subset_toMeasurable ν S)) himg_M

/-- Open ball image lifting: for every `x₀` and `r`, `torusMk C '' Metric.ball x₀ r` is an open
set in `CapTorus C`. -/
theorem isOpen_torusMk_image_ball (C : CutAndProjectScheme d p)
    (x₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    IsOpen (torusMk C '' Metric.ball x₀ r) := by
  rw [isOpen_coinduced, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨u, hu_ball, hu_eq⟩ := hy
  have hdiff : -u + y ∈ C.lattice := (torusMk_eq_iff C u y).mp hu_eq
  let z := -u + y
  have hy_ball : y ∈ Metric.ball (x₀ + z) r := by
    rw [Metric.mem_ball, dist_eq_norm] at hu_ball ⊢
    have heq : y - (x₀ + z) = u - x₀ := by simp [z]; abel
    rwa [heq]
  refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy_ball) ?_
  intro w hw
  refine ⟨w - z, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have heq : (w - z) - x₀ = w - (x₀ + z) := by abel
    rwa [heq]
  · change torusMk C (w - z) = torusMk C w
    rw [torusMk_eq_iff]
    have heq : -(w - z) + w = z := by abel
    rw [heq]; exact hdiff

end TorusQuotient

/-! ### Proposition 3 (`prop_moody`, `main.tex` lines 341–343): Density of the Physical Line -/

section MoodyDensity

variable {d p : ℕ}

/-- **Proposition 3** (`prop_moody`, `main.tex` lines 341–343): The physical-space orbit
`{(t, 0)_L | t ∈ E_phys}` is dense in the torus `(E_phys × E_int) / L̃`. -/
theorem denseRange_torusPhysLine (C : CutAndProjectScheme d p) :
    DenseRange (fun t : EuclideanSpace ℝ (Fin d) ↦ torusMk C (t, 0)) := by
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro ξ
  rw [mem_closure_iff]
  intro U hU hξU
  obtain ⟨⟨a, b⟩, rfl⟩ := surjective_torusMk C ξ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage (continuous_torusMk C)) (a, b) hξU
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp C.denseInt b ε hε
  refine ⟨torusMk C (a - z.1.1, 0), ?_, ⟨a - z.1.1, rfl⟩⟩
  have hmem : (a, z.1.2) ∈ Metric.ball (a, b) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hε, ?_⟩
    change dist z.1.2 b < ε
    rw [dist_comm]
    exact hz
  have heq : torusMk C (a - z.1.1, 0) = torusMk C (a, z.1.2) := by
    rw [torusMk_eq_iff]
    have hdiff : -(a - z.1.1, (0 : EuclideanSpace ℝ (Fin p))) + (a, z.1.2) = z.1 := by
      ext <;> simp
    rw [hdiff]; exact z.2
  rw [heq]; exact hball hmem

end MoodyDensity

/-! ### Proposition 4 (`prop_s_b`, `main.tex` lines 346–356) & Singular Locus (`lines 358–361`) -/

section TorusParametrization

variable {d p : ℕ}

theorem shiftedModelSet_mono (C : CutAndProjectScheme d p)
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin p))} (hsub : W₁ ⊆ W₂)
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    shiftedModelSet C W₁ a b ⊆ shiftedModelSet C W₂ a b := by
  intro x hx
  obtain ⟨z, hzL, rfl, hzW⟩ := mem_shiftedModelSet_iff.mp hx
  exact mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, hsub hzW⟩

/-- Shifted model set using the open interior `interior W`. -/
def innerModelSet (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  shiftedModelSet C (interior W) a b

/-- Shifted model set using the topological closure `closure W`. -/
def outerModelSet (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  shiftedModelSet C (closure W) a b

theorem innerModelSet_subset_shiftedModelSet (C : CutAndProjectScheme d p)
    (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    innerModelSet C W a b ⊆ shiftedModelSet C W a b :=
  shiftedModelSet_mono C interior_subset a b

theorem shiftedModelSet_subset_outerModelSet (C : CutAndProjectScheme d p)
    (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    shiftedModelSet C W a b ⊆ outerModelSet C W a b :=
  shiftedModelSet_mono C subset_closure a b

/-- The sandwich relation `Λ_{(a,b)}(int W) ⊆ Λ' ⊆ Λ_{(a,b)}(cl W)` characterizing the fiber
over `(a, b)_L` in the torus parametrization. -/
def torusSandwich (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p))
    (Λ' : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  innerModelSet C W a b ⊆ Λ' ∧ Λ' ⊆ outerModelSet C W a b

theorem torusSandwich_shiftedModelSet (C : CutAndProjectScheme d p)
    (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    torusSandwich C W a b (shiftedModelSet C W a b) :=
  ⟨innerModelSet_subset_shiftedModelSet C W a b, shiftedModelSet_subset_outerModelSet C W a b⟩

theorem torusSandwich_of_torusMk_eq (C : CutAndProjectScheme d p)
    (W : Set (EuclideanSpace ℝ (Fin p))) {a₁ a₂ : EuclideanSpace ℝ (Fin d)}
    {b₁ b₂ : EuclideanSpace ℝ (Fin p)} {Λ' : Set (EuclideanSpace ℝ (Fin d))}
    (heq : torusMk C (a₁, b₁) = torusMk C (a₂, b₂))
    (hs : torusSandwich C W a₁ b₁ Λ') : torusSandwich C W a₂ b₂ Λ' := by
  have hsub : (a₁ - a₂, b₁ - b₂) ∈ C.lattice := by
    have h := C.lattice.neg_mem ((torusMk_eq_iff C (a₁, b₁) (a₂, b₂)).mp heq)
    simpa [sub_eq_add_neg, add_comm] using h
  refine ⟨?_, ?_⟩
  · have h1 := hs.1
    rwa [innerModelSet, ← shiftedModelSet_eq_of_sub_mem C (interior W) hsub]
  · have h2 := hs.2
    rwa [outerModelSet, ← shiftedModelSet_eq_of_sub_mem C (closure W) hsub]

theorem torusSandwich_vadd (C : CutAndProjectScheme d p)
    (W : Set (EuclideanSpace ℝ (Fin p))) {a : EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin p)} {Λ' : Set (EuclideanSpace ℝ (Fin d))}
    (t : EuclideanSpace ℝ (Fin d)) (hs : torusSandwich C W a b Λ') :
    torusSandwich C W (a + t) b (t +ᵥ Λ') := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨z, hzL, rfl, hzW⟩ := mem_shiftedModelSet_iff.mp hx
    have hmem : z.1 + a ∈ innerModelSet C W a b :=
      mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, hzW⟩
    refine ⟨z.1 + a, hs.1 hmem, ?_⟩
    simp only [vadd_eq_add]; abel
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hzL, rfl, hzW⟩ := mem_shiftedModelSet_iff.mp (hs.2 hx)
    refine mem_shiftedModelSet_iff.mpr ⟨z, hzL, ?_, hzW⟩
    simp only [vadd_eq_add]; abel

/-- **Uniqueness of the torus parameter**: for a regular window `W` satisfying
`closure (interior W) = closure W`, at most one torus point `(a, b)_L ∈ CapTorus C` can sandwich
a given subset `Λ' ⊆ E_phys`. -/
theorem torusSandwich_unique (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (hW_reg : closure (interior W) = closure W)
    {a₁ a₂ : EuclideanSpace ℝ (Fin d)} {b₁ b₂ : EuclideanSpace ℝ (Fin p)}
    {Λ' : Set (EuclideanSpace ℝ (Fin d))}
    (hs₁ : torusSandwich C W a₁ b₁ Λ') (hs₂ : torusSandwich C W a₂ b₂ Λ') :
    torusMk C (a₁, b₁) = torusMk C (a₂, b₂) := by
  have hsub : innerModelSet C W a₁ b₁ ⊆ outerModelSet C W a₂ b₂ := hs₁.1.trans hs₂.2
  obtain ⟨u₀, hu₀⟩ := hW.nonemptyInterior
  have hdense_shift : DenseRange (fun z : C.lattice ↦ z.1.2 + b₁) :=
    (Homeomorph.addRight b₁).surjective.denseRange.comp C.denseInt
      (Homeomorph.addRight b₁).continuous
  obtain ⟨y₀, hy₀_int, z₀, hz₀_eq⟩ := hdense_shift.inter_open_nonempty (interior W) isOpen_interior
    hW.nonemptyInterior
  dsimp only at hz₀_eq
  have hz₀_int : z₀.1.2 + b₁ ∈ interior W := hz₀_eq.symm ▸ hy₀_int
  have hz₀_mem : z₀.1.1 + a₁ ∈ innerModelSet C W a₁ b₁ :=
    mem_shiftedModelSet_iff.mpr ⟨z₀.1, z₀.2, rfl, hz₀_int⟩
  obtain ⟨z', hz'L, hz'_eq, _⟩ := mem_shiftedModelSet_iff.mp (hsub hz₀_mem)
  let w : C.lattice := ⟨z₀.1 - z', C.lattice.sub_mem z₀.2 hz'L⟩
  have hw1 : w.1.1 = a₂ - a₁ := by
    calc w.1.1 = (z₀.1.1 + a₁) - z'.1 - a₁ := by dsimp only [w, Prod.fst_sub]; abel
      _ = (z'.1 + a₂) - z'.1 - a₁ := by rw [hz'_eq]
      _ = a₂ - a₁ := by abel
  let δ : EuclideanSpace ℝ (Fin p) := w.1.2 + b₁ - b₂
  have hint_sub : interior W ⊆ (fun y ↦ δ + y) '' closure W := by
    have hcl_closed : IsClosed ((fun y ↦ δ + y) '' closure W) :=
      (Homeomorph.addLeft δ).isClosed_image.mpr isClosed_closure
    intro y hy
    have hy_cl : y ∈ closure ((fun y ↦ δ + y) '' closure W) := by
      rw [mem_closure_iff]
      intro U hU hyU
      obtain ⟨y₁, ⟨hy₁U, hy₁_int⟩, z, hz_eq⟩ := hdense_shift.inter_open_nonempty (U ∩ interior W)
        (hU.inter isOpen_interior) ⟨y, hyU, hy⟩
      dsimp only at hz_eq
      have hz_inner : z.1.1 + a₁ ∈ innerModelSet C W a₁ b₁ :=
        mem_shiftedModelSet_iff.mpr ⟨z.1, z.2, rfl, hz_eq.symm ▸ hy₁_int⟩
      obtain ⟨z₁, hz₁L, hz₁_eq, hz₁_cl⟩ := mem_shiftedModelSet_iff.mp (hsub hz_inner)
      have hzw : (⟨z.1 - z₁, C.lattice.sub_mem z.2 hz₁L⟩ : C.lattice) = w := by
        apply C.injPhys
        have hw1' : (⟨z.1 - z₁, C.lattice.sub_mem z.2 hz₁L⟩ : C.lattice).1.1 = a₂ - a₁ := by
          calc (⟨z.1 - z₁, C.lattice.sub_mem z.2 hz₁L⟩ : C.lattice).1.1
              = (z.1.1 + a₁) - z₁.1 - a₁ := by dsimp only [Prod.fst_sub]; abel
            _ = (z₁.1 + a₂) - z₁.1 - a₁ := by rw [hz₁_eq]
            _ = a₂ - a₁ := by abel
        exact hw1'.trans hw1.symm
      have hw2 : z.1.2 - z₁.2 = w.1.2 := congrArg (fun u : C.lattice ↦ u.1.2) hzw
      refine ⟨y₁, hy₁U, ⟨z₁.2 + b₂, hz₁_cl, ?_⟩⟩
      rw [← hz_eq]
      dsimp only [δ]
      rw [← hw2]
      abel
    rwa [hcl_closed.closure_eq] at hy_cl
  have hcl_sub : closure W ⊆ (fun y ↦ δ + y) '' closure W := by
    have hcl_closed : IsClosed ((fun y ↦ δ + y) '' closure W) :=
      (Homeomorph.addLeft δ).isClosed_image.mpr isClosed_closure
    calc closure W = closure (interior W) := hW_reg.symm
      _ ⊆ (fun y ↦ δ + y) '' closure W := closure_minimal hint_sub hcl_closed
  have hδ0 : δ = 0 := by
    obtain ⟨M₀, hM₀⟩ := hW.isBounded.closure.subset_closedBall 0
    have hiter : ∀ n : ℕ, u₀ - (n : ℝ) • δ ∈ closure W := by
      intro n
      induction n with
      | zero => simpa using subset_closure (interior_subset hu₀)
      | succ n ih =>
        obtain ⟨y, hy_cl, hy_eq⟩ := hcl_sub ih
        dsimp only at hy_eq
        have hstep : u₀ - ((n + 1 : ℕ) : ℝ) • δ = y := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          calc u₀ - ((n : ℝ) • δ + δ) = (u₀ - (n : ℝ) • δ) - δ := by abel
            _ = (δ + y) - δ := by rw [hy_eq]
            _ = y := by abel
        rwa [hstep]
    by_contra hδ_ne
    have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖u₀‖ + max M₀ 0) / ‖δ‖)
    have hmemN := hM₀ (hiter N)
    rw [Metric.mem_closedBall, dist_zero_right] at hmemN
    have hle1 : (N : ℝ) * ‖δ‖ ≤ ‖u₀‖ + max M₀ 0 := by
      calc (N : ℝ) * ‖δ‖ = ‖(N : ℝ) • δ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg N)]
        _ = ‖u₀ - (u₀ - (N : ℝ) • δ)‖ := by congr 1; abel
        _ ≤ ‖u₀‖ + ‖u₀ - (N : ℝ) • δ‖ := norm_sub_le _ _
        _ ≤ ‖u₀‖ + max M₀ 0 := by linarith [le_max_left M₀ 0]
    have hlt1 : ‖u₀‖ + max M₀ 0 < (N : ℝ) * ‖δ‖ := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  have hw2 : w.1.2 = b₂ - b₁ := by
    calc w.1.2 = δ + (b₂ - b₁) := by dsimp only [δ]; abel
      _ = b₂ - b₁ := by rw [hδ0, zero_add]
  rw [torusMk_eq_iff]
  have heq : -(a₁, b₁) + (a₂, b₂) = w.1 := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_neg, hw1]; abel
    · simp only [Prod.snd_add, Prod.snd_neg, hw2]; abel
  rw [heq]; exact w.2

/-- Canonical base point `Λ(W)` in `DeloneSpace d r R` for a regular window `W`. -/
noncomputable def baseModelSetDelone (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W) :
    DeloneSpace d (Classical.choose (exists_isDeloneWith_shiftedModelSet C hW))
      (Classical.choose (Classical.choose_spec (exists_isDeloneWith_shiftedModelSet C hW))) :=
  ⟨modelSet C W,
    shiftedModelSet_zero C W ▸
      (Classical.choose_spec (Classical.choose_spec (exists_isDeloneWith_shiftedModelSet C hW)))
        0 0⟩

/-- **Existence of the torus parameter**: every element `Λ' ∈ localHull (baseModelSetDelone C hW)`
is sandwiched between `innerModelSet C W a b` and `outerModelSet C W a b` for some `(a, b)`. -/
theorem exists_torusSandwich_of_mem_localHull (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    {Λ' : DeloneSpace d (Classical.choose (exists_isDeloneWith_shiftedModelSet C hW))
      (Classical.choose (Classical.choose_spec (exists_isDeloneWith_shiftedModelSet C hW)))}
    (hΛ' : Λ' ∈ localHull (baseModelSetDelone C hW)) :
    ∃ ξ : CapTorus C, ∀ a b, torusMk C (a, b) = ξ → torusSandwich C W a b Λ'.1 := by
  let r₀ := Classical.choose (exists_isDeloneWith_shiftedModelSet C hW)
  let R₀ := Classical.choose (Classical.choose_spec (exists_isDeloneWith_shiftedModelSet C hW))
  have hdel_all : ∀ a b, IsDeloneWith r₀ R₀ (shiftedModelSet C W a b) :=
    Classical.choose_spec (Classical.choose_spec (exists_isDeloneWith_shiftedModelSet C hW))
  have hr₀ : 0 < r₀ := (hdel_all 0 0).1.1
  have hclose : ∀ n : ℕ, ∃ t : EuclideanSpace ℝ (Fin d),
      localClose ((n : ℝ) + 1) (min (r₀ / 2) (1 / ((n : ℝ) + 1)))
        (t +ᵥ modelSet C W) Λ'.1 := by
    intro n
    rw [mem_localHull_iff_forall_localClose] at hΛ'
    obtain ⟨t, ht⟩ := hΛ' ((n : ℝ) + 1) (by positivity) (min (r₀ / 2) (1 / ((n : ℝ) + 1)))
      (lt_min (half_pos hr₀) (by positivity))
    exact ⟨t, localClose_symm ht⟩
  choose t ht using hclose
  let ξseq : ℕ → CapTorus C := fun n ↦ torusMk C (t n, 0)
  have : FirstCountableTopology (CapTorus C) := by
    refine ⟨fun ξ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := surjective_torusMk C ξ
    have hnhds_eq : 𝓝 (torusMk C x₀) = (𝓝 x₀).map (torusMk C) := by
      refine le_antisymm ?_ (continuous_torusMk C).continuousAt
      intro U hU
      rw [Filter.mem_map] at hU
      obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
      refine Filter.mem_of_superset
        ((isOpen_torusMk_image_ball C x₀ ε).mem_nhds ⟨x₀, Metric.mem_ball_self hε, rfl⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hball hu
    rw [hnhds_eq]
    infer_instance
  obtain ⟨ξ₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := ξseq) (fun _ ↦ Set.mem_univ _)
  obtain ⟨⟨a, b⟩, rfl⟩ := surjective_torusMk C ξ₀
  have h_lift : ∀ k : ℕ, ∃ m ≥ k, ∃ a' b',
      torusMk C (a', b') = ξseq m ∧ dist (a', b') (a, b) < 1 / ((k : ℝ) + 1) := by
    intro k
    have hopen : IsOpen (torusMk C '' Metric.ball (a, b) (1 / ((k : ℝ) + 1))) :=
      isOpen_torusMk_image_ball C (a, b) (1 / ((k : ℝ) + 1))
    have hmem : torusMk C (a, b) ∈ torusMk C '' Metric.ball (a, b) (1 / ((k : ℝ) + 1)) :=
      ⟨(a, b), Metric.mem_ball_self (by positivity), rfl⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hφ_tendsto.eventually (hopen.mem_nhds hmem))
    let j := max k N
    obtain ⟨⟨a', b'⟩, hball, heq⟩ := hN j (le_max_right k N)
    exact ⟨φ j, (le_max_left k N).trans (hφ_mono.id_le j), a', b', heq, Metric.mem_ball.mp hball⟩
  choose m hm_ge aseq bseq hab_eq hab_dist using h_lift
  refine ⟨torusMk C (a, b), fun a₁ b₁ h₁ ↦ ?_⟩
  apply torusSandwich_of_torusMk_eq C W h₁.symm
  refine ⟨?_, ?_⟩
  · -- Inclusion `innerModelSet C W a b ⊆ Λ'.1`
    intro x hx
    obtain ⟨z, hzL, rfl, hz_int⟩ := mem_shiftedModelSet_iff.mp hx
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (z.2 + b) hz_int
    have hΛ'_closed : IsClosed Λ'.1 := Λ'.2.1.isClosed
    rw [← hΛ'_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (max (‖z.1 + a‖ + 2) (max (2 / δ) (2 / ε)))
    have hK_norm : ‖z.1 + a‖ + 2 < (K : ℝ) := (le_max_left _ _).trans_lt hK
    have hK_δ : 2 / δ < (K : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK
    have hK_ε : 2 / ε < (K : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK
    have hab_K : dist (aseq K, bseq K) (a, b) < 1 / ((K : ℝ) + 1) := hab_dist K
    have ha_K : dist (aseq K) a < 1 / ((K : ℝ) + 1) :=
      (le_max_left _ _).trans_lt hab_K
    have hb_K : dist (bseq K) b < 1 / ((K : ℝ) + 1) :=
      (le_max_right _ _).trans_lt hab_K
    have h1K_lt_δ : 1 / ((K : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK_δ
      nlinarith
    have h1K_lt_ε2 : 1 / ((K : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK_ε
      nlinarith
    have hzW_K : z.2 + bseq K ∈ W := by
      apply interior_subset
      apply hδ_sub
      rw [Metric.mem_ball, dist_eq_norm, show z.2 + bseq K - (z.2 + b) = bseq K - b by abel,
        ← dist_eq_norm]
      exact hb_K.trans h1K_lt_δ
    have hxK_mem : z.1 + aseq K ∈ shiftedModelSet C W (aseq K) (bseq K) :=
      mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, hzW_K⟩
    have hshift_eq : shiftedModelSet C W (aseq K) (bseq K) = t (m K) +ᵥ modelSet C W := by
      have hsub_L : (aseq K - t (m K), bseq K - 0) ∈ C.lattice := by
        have h := C.lattice.neg_mem
          ((torusMk_eq_iff C (aseq K, bseq K) (t (m K), 0)).mp (hab_eq K))
        simpa [sub_eq_add_neg, add_comm] using h
      rw [shiftedModelSet_eq_of_sub_mem C W hsub_L, ← shiftedModelSet_zero C W,
        vadd_shiftedModelSet]
      simp
    rw [hshift_eq] at hxK_mem
    have hxK_ball : z.1 + aseq K ∈ Metric.ball 0 ((m K : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hmK : (K : ℝ) ≤ (m K : ℝ) := Nat.cast_le.mpr (hm_ge K)
      have ha_lt1 : dist (aseq K) a < 1 :=
        ha_K.trans_le (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by positivity))
      have h1 : z.1 + aseq K = (z.1 + a) + (aseq K - a) := by abel
      calc ‖z.1 + aseq K‖ = ‖(z.1 + a) + (aseq K - a)‖ := by rw [h1]
        _ ≤ ‖z.1 + a‖ + ‖aseq K - a‖ := norm_add_le _ _
        _ < (m K : ℝ) + 1 := by
          rw [← dist_eq_norm]
          linarith
    obtain ⟨y, hyΛ', hdist_y⟩ := mem_add_ball_zero_iff.mp ((ht (m K)).2 ⟨hxK_mem, hxK_ball⟩)
    refine ⟨y, hyΛ', ?_⟩
    have hm_le_K : 1 / ((m K : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hmK : (K : ℝ) ≤ (m K : ℝ) := Nat.cast_le.mpr (hm_ge K)
      linarith
    have hxy1 : dist (z.1 + a) (z.1 + aseq K) < ε / 2 := by
      rw [dist_eq_norm, show z.1 + a - (z.1 + aseq K) = a - aseq K by abel, ← dist_eq_norm,
        dist_comm]
      exact ha_K.trans h1K_lt_ε2
    have hxy2 : dist (z.1 + aseq K) y < ε / 2 :=
      hdist_y.trans_le ((min_le_right _ _).trans (hm_le_K.trans h1K_lt_ε2.le))
    exact (dist_triangle (z.1 + a) (z.1 + aseq K) y).trans_lt (by linarith)
  · -- Inclusion `Λ'.1 ⊆ outerModelSet C W a b`
    intro y hyΛ'
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (‖y‖ + 1)
    have h_step : ∀ k : ℕ, ∃ z : C.lattice,
        dist y (z.1.1 + aseq (k + K₀)) < 1 / (((k + K₀ : ℕ) : ℝ) + 1) ∧
          z.1.2 + bseq (k + K₀) ∈ W := by
      intro k
      let n := k + K₀
      have hy_ball : y ∈ Metric.ball 0 ((m n : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hn1 : ‖y‖ + 1 < (n : ℝ) := lt_of_lt_of_le hK₀ (Nat.cast_le.mpr (Nat.le_add_left K₀ k))
        have hmn : (n : ℝ) ≤ (m n : ℝ) := Nat.cast_le.mpr (hm_ge n)
        linarith
      obtain ⟨x, hx_mem, hdist_x⟩ :=
        mem_add_ball_zero_iff.mp ((ht (m n)).1 ⟨hyΛ', hy_ball⟩)
      have hshift_eq : shiftedModelSet C W (aseq n) (bseq n) = t (m n) +ᵥ modelSet C W := by
        have hsub_L : (aseq n - t (m n), bseq n - 0) ∈ C.lattice := by
          have h := C.lattice.neg_mem
            ((torusMk_eq_iff C (aseq n, bseq n) (t (m n), 0)).mp (hab_eq n))
          simpa [sub_eq_add_neg, add_comm] using h
        rw [shiftedModelSet_eq_of_sub_mem C W hsub_L, ← shiftedModelSet_zero C W,
          vadd_shiftedModelSet]
        simp
      rw [← hshift_eq] at hx_mem
      obtain ⟨z, hzL, rfl, hzW⟩ := mem_shiftedModelSet_iff.mp hx_mem
      have hm_le_n : 1 / ((m n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hmn : (n : ℝ) ≤ (m n : ℝ) := Nat.cast_le.mpr (hm_ge n)
        linarith
      exact ⟨⟨z, hzL⟩, hdist_x.trans_le ((min_le_right _ _).trans hm_le_n), hzW⟩
    choose zseq hz_dist hz_W using h_step
    obtain ⟨MW, hMW⟩ := hW.isBounded.subset_closedBall 0
    let Kbox : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :=
      Metric.closedBall 0 (‖y‖ + ‖a‖ + 2) ×ˢ Metric.closedBall 0 (max MW 0 + ‖b‖ + 1)
    have hKbox_cpt : IsCompact Kbox :=
      (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
    have hL_closed : IsClosed
        (C.lattice.toAddSubgroup : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))) :=
      isClosed_cutAndProject_lattice C
    have : DiscreteTopology C.lattice := C.discrete
    have hpre_fin : ((Subtype.val : C.lattice → _) ⁻¹' Kbox).Finite :=
      ((hL_closed.isClosedEmbedding_subtypeVal).isCompact_preimage hKbox_cpt).finite_of_discrete
    have : Finite ↥((Subtype.val : C.lattice → _) ⁻¹' Kbox) := hpre_fin.to_subtype
    have hz_in_box : ∀ k : ℕ, zseq k ∈ (Subtype.val : C.lattice → _) ⁻¹' Kbox := by
      intro k
      let n := k + K₀
      have ha_n : dist (aseq n) a < 1 :=
        ((le_max_left _ _).trans_lt (hab_dist n)).trans_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have hb_n : dist (bseq n) b < 1 :=
        ((le_max_right _ _).trans_lt (hab_dist n)).trans_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have hd_n : dist y ((zseq k).1.1 + aseq n) < 1 :=
        (hz_dist k).trans_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : (zseq k).1.1 =
            ((zseq k).1.1 + aseq n - y) + (y - a) + (a - aseq n) := by abel
        rw [h1]
        have hn1 : ‖(zseq k).1.1 + aseq n - y‖ ≤ 1 := by
          rw [← dist_eq_norm, dist_comm]; exact hd_n.le
        have hn2 : ‖y - a‖ ≤ ‖y‖ + ‖a‖ := norm_sub_le y a
        have hn3 : ‖a - aseq n‖ ≤ 1 := by
          rw [← dist_eq_norm, dist_comm]; exact ha_n.le
        exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hn3).trans (by linarith))
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h2 : (zseq k).1.2 = ((zseq k).1.2 + bseq n) - b + (b - bseq n) := by abel
        rw [h2]
        have hn1 : ‖(zseq k).1.2 + bseq n‖ ≤ max MW 0 := by
          have h := hMW (hz_W k)
          rw [Metric.mem_closedBall, dist_zero_right] at h
          exact h.trans (le_max_left MW 0)
        have hn2 : ‖b - bseq n‖ ≤ 1 := by
          rw [← dist_eq_norm, dist_comm]; exact hb_n.le
        exact (norm_add_le _ _).trans
          ((add_le_add (norm_sub_le _ _) hn2).trans (by linarith))
    obtain ⟨z_star, hinf⟩ :=
      Finite.exists_infinite_fiber (f := fun k : ℕ ↦ (⟨zseq k, hz_in_box k⟩ :
        ↥((Subtype.val : C.lattice → _) ⁻¹' Kbox)))
    have hfreq : ∃ᶠ k in Filter.atTop, zseq k = z_star.1 := by
      rw [Filter.frequently_atTop]
      intro N
      have hdiff_inf : ((fun k : ℕ ↦ (⟨zseq k, hz_in_box k⟩ :
          ↥((Subtype.val : C.lattice → _) ⁻¹' Kbox))) ⁻¹' {z_star} \ ↑(Finset.range N)).Infinite :=
        (Set.infinite_coe_iff.mp hinf).sdiff (Finset.finite_toSet _)
      obtain ⟨k, hk_pre, hk_not⟩ := hdiff_inf.nonempty
      refine ⟨k, not_lt.mp (Finset.mem_range.not.mp hk_not), congrArg Subtype.val hk_pre⟩
    refine mem_shiftedModelSet_iff.mpr ⟨z_star.1.1, z_star.1.2, ?_, ?_⟩
    · apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 / ε)
      obtain ⟨k, hk_ge, hzk⟩ := Filter.frequently_atTop.mp hfreq K₁
      let n := k + K₀
      have hn_gt : 2 / ε < (n : ℝ) :=
        hK₁.trans_le (Nat.cast_le.mpr (hk_ge.trans (Nat.le_add_right k K₀)))
      have h1n : 1 / ((n : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
        nlinarith
      have hd1 : dist (z_star.1.1.1 + a) (z_star.1.1.1 + aseq n) < ε / 2 := by
        rw [dist_eq_norm, show z_star.1.1.1 + a - (z_star.1.1.1 + aseq n) = a - aseq n by abel,
          ← dist_eq_norm, dist_comm]
        exact ((le_max_left _ _).trans_lt (hab_dist n)).trans h1n
      have hd2 : dist (z_star.1.1.1 + aseq n) y < ε / 2 := by
        rw [← hzk, dist_comm]; exact (hz_dist k).trans h1n
      have htri := dist_triangle (z_star.1.1.1 + a) (z_star.1.1.1 + aseq n) y
      linarith [hd1, hd2, htri]
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / ε)
      obtain ⟨k, hk_ge, hzk⟩ := Filter.frequently_atTop.mp hfreq K₁
      let n := k + K₀
      have hn_gt : 1 / ε < (n : ℝ) :=
        hK₁.trans_le (Nat.cast_le.mpr (hk_ge.trans (Nat.le_add_right k K₀)))
      have h1n : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
        nlinarith
      refine ⟨z_star.1.1.2 + bseq n, hzk ▸ hz_W k, ?_⟩
      rw [dist_eq_norm, show z_star.1.1.2 + b - (z_star.1.1.2 + bseq n) = b - bseq n by abel,
        ← dist_eq_norm, dist_comm]
      exact ((le_max_right _ _).trans_lt (hab_dist n)).trans h1n

/-- **Torus parametrization map** `β : X(Λ) → (E_phys × E_int) / L̃` (`main.tex` line 348). -/
noncomputable def torusParam (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (Λ' : localHull (baseModelSetDelone C hW)) : CapTorus C :=
  Classical.choose (exists_torusSandwich_of_mem_localHull C hW Λ'.2)

theorem torusParam_spec (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (Λ' : localHull (baseModelSetDelone C hW))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p))
    (h : torusMk C (a, b) = torusParam C hW Λ') :
    torusSandwich C W a b Λ'.1.1 :=
  Classical.choose_spec (exists_torusSandwich_of_mem_localHull C hW Λ'.2) a b h

theorem torusParam_eq_of_torusSandwich (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (hW_reg : closure (interior W) = closure W)
    (Λ' : localHull (baseModelSetDelone C hW))
    {a : EuclideanSpace ℝ (Fin d)} {b : EuclideanSpace ℝ (Fin p)}
    (hs : torusSandwich C W a b Λ'.1.1) :
    torusParam C hW Λ' = torusMk C (a, b) := by
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := surjective_torusMk C (torusParam C hW Λ')
  rw [← h₀]
  exact torusSandwich_unique C hW hW_reg (torusParam_spec C hW Λ' a₀ b₀ h₀) hs

/-- **Proposition 4 (4)** (`prop_s_b`, `main.tex` line 354): `β(t + Λ) = (t, 0)_L` for all
`t ∈ E_phys`. -/
theorem torusParam_vadd_base (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (hW_reg : closure (interior W) = closure W)
    (t : EuclideanSpace ℝ (Fin d)) :
    torusParam C hW ⟨t +ᵥ baseModelSetDelone C hW,
      vadd_mem_localHull (subset_closure ⟨0, zero_vadd _ _⟩) t⟩ = torusMk C (t, 0) := by
  apply torusParam_eq_of_torusSandwich C hW hW_reg
  have heq : (t +ᵥ baseModelSetDelone C hW).1 = shiftedModelSet C W t 0 := by
    change t +ᵥ modelSet C W = shiftedModelSet C W t 0
    rw [← shiftedModelSet_zero C W, vadd_shiftedModelSet]
    simp
  rw [heq]
  exact torusSandwich_shiftedModelSet C W t 0

/-- **Proposition 4 (3)** (`prop_s_b`, `main.tex` line 353): `β(t + Λ') = β(Λ') + (t, 0)_L`
for all `t ∈ E_phys` and `Λ' ∈ X(Λ)`. -/
theorem torusParam_vadd (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (hW_reg : closure (interior W) = closure W)
    (t : EuclideanSpace ℝ (Fin d)) (Λ' : localHull (baseModelSetDelone C hW)) :
    torusParam C hW ⟨t +ᵥ Λ'.1, vadd_mem_localHull Λ'.2 t⟩ =
      torusParam C hW Λ' + torusMk C (t, 0) := by
  obtain ⟨⟨a, b⟩, hab⟩ := surjective_torusMk C (torusParam C hW Λ')
  rw [← hab, ← map_add, Prod.mk_add_mk, add_zero]
  apply torusParam_eq_of_torusSandwich C hW hW_reg
  exact torusSandwich_vadd C W t (torusParam_spec C hW Λ' a b hab)

/-- **Proposition 4 (continuity)** (`prop_s_b`, `main.tex` line 347): `β : X(Λ) → CapTorus C`
is continuous. -/
theorem continuous_torusParam (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (hW_reg : closure (interior W) = closure W) :
    Continuous (torusParam C hW) := by
  rw [continuous_iff_isClosed_graph, isClosed_iff_nhds]
  rintro ⟨Λ₀, ξ₀⟩ hnhds
  rw [nhds_prod_eq] at hnhds
  obtain ⟨⟨a, b⟩, rfl⟩ := surjective_torusMk C ξ₀
  suffices hsand : torusSandwich C W a b Λ₀.1.1 by
    change torusParam C hW Λ₀ = torusMk C (a, b)
    exact torusParam_eq_of_torusSandwich C hW hW_reg Λ₀ hsand
  refine ⟨?_, ?_⟩
  · -- `innerModelSet C W a b ⊆ Λ₀.1.1`
    intro x hx
    obtain ⟨z, hzL, rfl, hz_int⟩ := mem_shiftedModelSet_iff.mp hx
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (z.2 + b) hz_int
    have hΛ₀_closed : IsClosed Λ₀.1.1 := Λ₀.1.2.1.isClosed
    rw [← hΛ₀_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let η : ℝ := min 1 (min (δ / 2) (ε / 2))
    have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (half_pos hδ_pos) (half_pos hε))
    have hnbhd_Λ : {Λ : localHull (baseModelSetDelone C hW) |
        localClose (‖z.1 + a‖ + 2) η Λ₀.1.1 Λ.1.1} ∈ 𝓝 Λ₀ := by
      have hbase : {B | localClose (‖z.1 + a‖ + 2) η Λ₀.1.1 B.1} ∈ 𝓝 Λ₀.1 :=
        mem_nhds_localClose Λ₀.1 (by positivity) hη_pos
      exact continuous_subtype_val.continuousAt hbase
    have hnbhd_ξ : (torusMk C '' Metric.ball (a, b) η) ∈ 𝓝 (torusMk C (a, b)) :=
      (isOpen_torusMk_image_ball C (a, b) η).mem_nhds ⟨(a, b), Metric.mem_ball_self hη_pos, rfl⟩
    obtain ⟨⟨Λ₁, ξ₁⟩, ⟨hclose₁, ⟨⟨a₁, b₁⟩, hball₁, rfl⟩⟩, hgraph₁⟩ :=
      hnhds _ (Filter.prod_mem_prod hnbhd_Λ hnbhd_ξ)
    change torusParam C hW Λ₁ = torusMk C (a₁, b₁) at hgraph₁
    have ha₁ : dist a₁ a < η := (le_max_left _ _).trans_lt (Metric.mem_ball.mp hball₁)
    have hb₁ : dist b₁ b < η := (le_max_right _ _).trans_lt (Metric.mem_ball.mp hball₁)
    have hzW₁ : z.2 + b₁ ∈ interior W := by
      apply hδ_sub
      rw [Metric.mem_ball, dist_eq_norm, show z.2 + b₁ - (z.2 + b) = b₁ - b by abel, ← dist_eq_norm]
      exact hb₁.trans_le
        ((min_le_right _ _).trans ((min_le_left _ _).trans (half_lt_self hδ_pos).le))
    have hx₁_mem : z.1 + a₁ ∈ Λ₁.1.1 :=
      (torusParam_spec C hW Λ₁ a₁ b₁ hgraph₁.symm).1
        (mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, hzW₁⟩)
    have hx₁_ball : z.1 + a₁ ∈ Metric.ball 0 (‖z.1 + a‖ + 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖z.1 + a₁‖ ≤ ‖z.1 + a‖ + ‖(z.1 + a₁) - (z.1 + a)‖ := by
        simpa using norm_add_le (z.1 + a) ((z.1 + a₁) - (z.1 + a))
      have hna : ‖(z.1 + a₁) - (z.1 + a)‖ ≤ 1 := by
        rw [show (z.1 + a₁) - (z.1 + a) = a₁ - a by abel, ← dist_eq_norm]
        exact ha₁.le.trans (min_le_left _ _)
      linarith
    have hpair₁ : z.1 + a₁ ∈ Λ₁.1.1 ∩ Metric.ball 0 (‖z.1 + a‖ + 2) := ⟨hx₁_mem, hx₁_ball⟩
    obtain ⟨y, hyΛ₀, hdist_y⟩ := mem_add_ball_zero_iff.mp (hclose₁.1 hpair₁)
    refine ⟨y, hyΛ₀, ?_⟩
    have hxy1 : dist (z.1 + a) (z.1 + a₁) < ε / 2 := by
      rw [dist_eq_norm, show z.1 + a - (z.1 + a₁) = a - a₁ by abel, ← dist_eq_norm, dist_comm]
      exact ha₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hxy2 : dist (z.1 + a₁) y < ε / 2 :=
      hdist_y.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact (dist_triangle (z.1 + a) (z.1 + a₁) y).trans_lt (by linarith)
  · -- `Λ₀.1.1 ⊆ outerModelSet C W a b`
    intro y hyΛ₀
    have h_step : ∀ n : ℕ, ∃ z : C.lattice,
        dist y (z.1.1 + a) < 2 / ((n : ℝ) + 1) ∧
          ∃ b₁ : EuclideanSpace ℝ (Fin p), dist b₁ b < 1 / ((n : ℝ) + 1) ∧
            z.1.2 + b₁ ∈ closure W := by
      intro n
      let η : ℝ := 1 / ((n : ℝ) + 1)
      have hη_pos : 0 < η := by positivity
      have hnbhd_Λ : {Λ : localHull (baseModelSetDelone C hW) |
          localClose (‖y‖ + 1) η Λ₀.1.1 Λ.1.1} ∈ 𝓝 Λ₀ := by
        have hbase : {B | localClose (‖y‖ + 1) η Λ₀.1.1 B.1} ∈ 𝓝 Λ₀.1 :=
          mem_nhds_localClose Λ₀.1 (by positivity) hη_pos
        exact continuous_subtype_val.continuousAt hbase
      have hnbhd_ξ : (torusMk C '' Metric.ball (a, b) η) ∈ 𝓝 (torusMk C (a, b)) :=
        (isOpen_torusMk_image_ball C (a, b) η).mem_nhds ⟨(a, b), Metric.mem_ball_self hη_pos, rfl⟩
      obtain ⟨⟨Λ₁, ξ₁⟩, ⟨hclose₁, ⟨⟨a₁, b₁⟩, hball₁, rfl⟩⟩, hgraph₁⟩ :=
        hnhds _ (Filter.prod_mem_prod hnbhd_Λ hnbhd_ξ)
      change torusParam C hW Λ₁ = torusMk C (a₁, b₁) at hgraph₁
      have ha₁ : dist a₁ a < η := (le_max_left _ _).trans_lt (Metric.mem_ball.mp hball₁)
      have hb₁ : dist b₁ b < η := (le_max_right _ _).trans_lt (Metric.mem_ball.mp hball₁)
      have hy_ball : y ∈ Metric.ball 0 (‖y‖ + 1) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have hpair₀ : y ∈ Λ₀.1.1 ∩ Metric.ball 0 (‖y‖ + 1) := ⟨hyΛ₀, hy_ball⟩
      obtain ⟨x₁, hx₁_mem, hdist_x₁⟩ := mem_add_ball_zero_iff.mp (hclose₁.2 hpair₀)
      obtain ⟨z, hzL, rfl, hz_cl⟩ := mem_shiftedModelSet_iff.mp
        ((torusParam_spec C hW Λ₁ a₁ b₁ hgraph₁.symm).2 hx₁_mem)
      refine ⟨⟨z, hzL⟩, ?_, b₁, hb₁, hz_cl⟩
      have hd_a : dist (z.1 + a₁) (z.1 + a) < η := by
        rw [dist_eq_norm, show z.1 + a₁ - (z.1 + a) = a₁ - a by abel, ← dist_eq_norm]
        exact ha₁
      have h2η : η + η = 2 / ((n : ℝ) + 1) := by dsimp only [η]; ring
      exact (dist_triangle y (z.1 + a₁) (z.1 + a)).trans_lt (by linarith)
    choose zseq hz_dist bseq hb_dist hz_cl using h_step
    obtain ⟨MW, hMW⟩ := hW.isBounded.closure.subset_closedBall 0
    let Kbox : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :=
      Metric.closedBall 0 (‖y‖ + ‖a‖ + 2) ×ˢ Metric.closedBall 0 (max MW 0 + ‖b‖ + 1)
    have hKbox_cpt : IsCompact Kbox :=
      (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
    have hL_closed : IsClosed
        (C.lattice.toAddSubgroup : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))) :=
      isClosed_cutAndProject_lattice C
    have : DiscreteTopology C.lattice := C.discrete
    have hpre_fin : ((Subtype.val : C.lattice → _) ⁻¹' Kbox).Finite :=
      ((hL_closed.isClosedEmbedding_subtypeVal).isCompact_preimage hKbox_cpt).finite_of_discrete
    have : Finite ↥((Subtype.val : C.lattice → _) ⁻¹' Kbox) := hpre_fin.to_subtype
    have hz_in_box : ∀ n : ℕ, zseq n ∈ (Subtype.val : C.lattice → _) ⁻¹' Kbox := by
      intro n
      have hd_n : dist y ((zseq n).1.1 + a) < 2 :=
        (hz_dist n).trans_le
          ((div_le_div_of_nonneg_left zero_le_two zero_lt_one
            (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by norm_num))
      have hb_n : dist (bseq n) b < 1 :=
        (hb_dist n).trans_le
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : (zseq n).1.1 = ((zseq n).1.1 + a - y) + (y - a) := by abel
        rw [h1]
        have hn1 : ‖(zseq n).1.1 + a - y‖ ≤ 2 := by
          rw [← dist_eq_norm, dist_comm]; exact hd_n.le
        exact (norm_add_le _ _).trans (by linarith [norm_sub_le y a])
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h2 : (zseq n).1.2 = ((zseq n).1.2 + bseq n) - b + (b - bseq n) := by abel
        rw [h2]
        have hn1 : ‖(zseq n).1.2 + bseq n‖ ≤ max MW 0 := by
          have h := hMW (hz_cl n)
          rw [Metric.mem_closedBall, dist_zero_right] at h
          exact h.trans (le_max_left MW 0)
        have hn2 : ‖b - bseq n‖ ≤ 1 := by
          rw [← dist_eq_norm, dist_comm]; exact hb_n.le
        exact (norm_add_le _ _).trans
          ((add_le_add (norm_sub_le _ _) hn2).trans (by linarith))
    obtain ⟨z_star, hinf⟩ :=
      Finite.exists_infinite_fiber (f := fun n : ℕ ↦ (⟨zseq n, hz_in_box n⟩ :
        ↥((Subtype.val : C.lattice → _) ⁻¹' Kbox)))
    have hfreq : ∃ᶠ n in Filter.atTop, zseq n = z_star.1 := by
      rw [Filter.frequently_atTop]
      intro N
      have hdiff_inf : ((fun n : ℕ ↦ (⟨zseq n, hz_in_box n⟩ :
          ↥((Subtype.val : C.lattice → _) ⁻¹' Kbox))) ⁻¹' {z_star} \ ↑(Finset.range N)).Infinite :=
        (Set.infinite_coe_iff.mp hinf).sdiff (Finset.finite_toSet _)
      obtain ⟨n, hk_pre, hk_not⟩ := hdiff_inf.nonempty
      refine ⟨n, not_lt.mp (Finset.mem_range.not.mp hk_not), congrArg Subtype.val hk_pre⟩
    refine mem_shiftedModelSet_iff.mpr ⟨z_star.1.1, z_star.1.2, ?_, ?_⟩
    · apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 / ε)
      obtain ⟨n, hn_ge, hzn⟩ := Filter.frequently_atTop.mp hfreq K₁
      have hn_gt : 2 / ε < (n : ℝ) := hK₁.trans_le (Nat.cast_le.mpr hn_ge)
      have h2n : 2 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
        nlinarith
      rw [dist_comm, ← hzn]
      exact (hz_dist n).le.trans h2n.le
    · rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / ε)
      obtain ⟨n, hn_ge, hzn⟩ := Filter.frequently_atTop.mp hfreq K₁
      have hn_gt : 1 / ε < (n : ℝ) := hK₁.trans_le (Nat.cast_le.mpr hn_ge)
      have h1n : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
        nlinarith
      refine ⟨z_star.1.1.2 + bseq n, hzn ▸ hz_cl n, ?_⟩
      rw [dist_eq_norm, show z_star.1.1.2 + b - (z_star.1.1.2 + bseq n) = b - bseq n by abel,
        ← dist_eq_norm, dist_comm]
      exact (hb_dist n).trans h1n

/-- **Proposition 4 (1)** (`prop_s_b`, `main.tex` line 351): `β : X(Λ) → CapTorus C` is
surjective. -/
theorem surjective_torusParam (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    (hW_reg : closure (interior W) = closure W) :
    Function.Surjective (torusParam C hW) := by
  have : CompactSpace (localHull (baseModelSetDelone C hW)) :=
    isCompact_iff_compactSpace.mp (isCompact_localHull _)
  have hcont : Continuous (torusParam C hW) := continuous_torusParam C hW hW_reg
  have hcpt : IsCompact (Set.range (torusParam C hW)) := isCompact_range hcont
  have hdense : DenseRange (torusParam C hW) := by
    rw [denseRange_iff_closure_range, eq_univ_iff_forall]
    intro ξ
    have hsub : Set.range (fun t : EuclideanSpace ℝ (Fin d) ↦ torusMk C (t, 0)) ⊆
        Set.range (torusParam C hW) := by
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨t +ᵥ baseModelSetDelone C hW,
        vadd_mem_localHull (subset_closure ⟨0, zero_vadd _ _⟩) t⟩,
        torusParam_vadd_base C hW hW_reg t⟩
    have hcl : closure (Set.range (fun t : EuclideanSpace ℝ (Fin d) ↦ torusMk C (t, 0))) =
        Set.univ :=
      (denseRange_torusPhysLine C).closure_range
    have huniv : ξ ∈ closure (Set.range (fun t : EuclideanSpace ℝ (Fin d) ↦ torusMk C (t, 0))) := by
      rw [hcl]
      exact Set.mem_univ ξ
    exact closure_mono hsub huniv
  intro ξ
  have hmem : ξ ∈ closure (Set.range (torusParam C hW)) := by
    rw [DenseRange.closure_range hdense]
    exact Set.mem_univ ξ
  rwa [hcpt.isClosed.closure_eq] at hmem

/-- **Singular locus of the torus parametrization** (`main.tex` lines 358–361): points
`(a, b)_L ∈ (E_phys × E_int) / L̃` for which some lattice translate `z.2 + b` lies on the
boundary `frontier W = ∂W`. -/
def torusSingularSet (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p))) :
    Set (CapTorus C) :=
  {ξ | ∃ (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) (z : C.lattice),
    torusMk C (a, b) = ξ ∧ z.1.2 + b ∈ frontier W}

/-- **Boundary-ambiguity characterization (`main.tex` lines 358–361)**: if the fiber
`β⁻¹({ξ})` has more than one point, then `ξ` lies in `torusSingularSet C W`. -/
theorem singular_of_not_subsingleton_preimage (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W)
    {ξ : CapTorus C} (hnot : ¬ ((torusParam C hW) ⁻¹' {ξ}).Subsingleton) :
    ξ ∈ torusSingularSet C W := by
  by_contra hnsing
  apply hnot
  intro Λ₁ hΛ₁ Λ₂ hΛ₂
  obtain ⟨⟨a, b⟩, hab⟩ := surjective_torusMk C ξ
  have hs₁ : torusSandwich C W a b Λ₁.1.1 :=
    torusParam_spec C hW Λ₁ a b (hab.trans hΛ₁.symm)
  have hs₂ : torusSandwich C W a b Λ₂.1.1 :=
    torusParam_spec C hW Λ₂ a b (hab.trans hΛ₂.symm)
  have hio : outerModelSet C W a b ⊆ innerModelSet C W a b := by
    intro x hx
    obtain ⟨z, hzL, rfl, hz_cl⟩ := mem_shiftedModelSet_iff.mp hx
    refine mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, ?_⟩
    by_contra hz_nint
    exact hnsing ⟨a, b, ⟨z, hzL⟩, hab, ⟨hz_cl, hz_nint⟩⟩
  have heq₁ : Λ₁.1.1 = innerModelSet C W a b :=
    le_antisymm (hs₁.2.trans hio) hs₁.1
  have heq₂ : Λ₂.1.1 = innerModelSet C W a b :=
    le_antisymm (hs₂.2.trans hio) hs₂.1
  exact Subtype.ext (Subtype.ext (heq₁.trans heq₂.symm))

/-- The singular locus `torusSingularSet C W` has Haar measure zero on `CapTorus C`. -/
theorem torusHaarMeasure_torusSingularSet_eq_zero (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W) :
    torusHaarMeasure C (torusSingularSet C W) = 0 := by
  have : DiscreteTopology C.lattice := C.discrete
  have : IsZLattice ℝ C.lattice := C.zlattice
  have : Countable C.lattice := instCountable_of_discrete_submodule C.lattice
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :=
    ⋃ z : C.lattice, Set.univ ×ˢ ((fun y ↦ -z.1.2 + y) '' frontier W)
  have hsub : torusSingularSet C W ⊆ torusMk C '' S := by
    rintro ξ ⟨a, b, z, rfl, hfr⟩
    refine ⟨(a, b), Set.mem_iUnion.mpr ⟨z, Set.mem_univ a, ⟨z.1.2 + b, hfr, ?_⟩⟩, rfl⟩
    abel_nf
  have hS_null : volume S = 0 := by
    refine measure_iUnion_null fun z ↦ ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hshift_null : volume ((fun y ↦ -z.1.2 + y) '' frontier W) = 0 := by
      have himg : (fun y ↦ -z.1.2 + y) '' frontier W = (fun y ↦ z.1.2 + y) ⁻¹' frontier W := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ by
          have : z.1.2 + y = u := by rw [← heq]; abel
          rwa [this],
          fun hy ↦ ⟨z.1.2 + y, hy, by abel⟩⟩
      rw [himg, measure_preimage_add]
      exact hW.measureFrontier
    rw [hshift_null, mul_zero]
  exact measure_mono_null hsub (torusHaarMeasure_image_eq_zero_of_volume_eq_zero C hS_null)

/-- **Proposition 4 (2)** (`prop_s_b`, `main.tex` line 352): `β : X(Λ) → CapTorus C` is
injective almost everywhere with respect to the Haar measure on `CapTorus C`. -/
theorem ae_subsingleton_preimage_torusParam (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W) :
    ∀ᵐ ξ ∂(torusHaarMeasure C), ((torusParam C hW) ⁻¹' {ξ}).Subsingleton := by
  rw [ae_iff]
  have hsub : {ξ | ¬ ((torusParam C hW) ⁻¹' {ξ}).Subsingleton} ⊆ torusSingularSet C W :=
    fun _ h ↦ singular_of_not_subsingleton_preimage C hW h
  exact measure_mono_null hsub (torusHaarMeasure_torusSingularSet_eq_zero C hW)

end TorusParametrization

end

end Papers.arxiv_2609_33863
