module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Gibson, "Sheaves as a Means of
   Maintaining Consistency in Model-based Systems Engineering", arXiv:2605.08609 (v1),
   https://arxiv.org/abs/2605.08609. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Papers.arxiv_2605_08609.ArchitecturalSite

/-!
# Worked Example: Three-View Architectural Site

This module formalizes the concrete three-view architectural site, coupling parameter presheaf,
sheaf and pairwise-intersection consistency properties, explicit coordinate equivalences, and unique
gluing theorem for Section 5 of Josh Gibson, *"Sheaves as a Means of Maintaining Consistency in
Model-based Systems Engineering"* (`arXiv:2605.08609v1`).

## Main declarations

* `Site`: the three-point discrete architectural site `discreteSite (Fin 3)`, where `0` is the
  electro-mechanical (EM) interface, `1` is the electro-thermal (ET) interface, and `2` is the
  thermo-mechanical (TM) interface.
* `electricalView`, `thermalView`, `mechanicalView`: open subsets `{0, 1}`, `{1, 2}`, `{0, 2}` of
  `Site`, together with pairwise intersection lemmas (`electrical_thermal_overlap`,
  `electrical_mechanical_overlap`, `thermal_mechanical_overlap`) and covering (`views_cover`).
* `threeViewInterfaceEquiv` and `siteIsoInterfaceSite`: equivalence and homeomorphic isomorphism
  identifying `Site` with `interfaceSite (⊤ : SimpleGraph (Fin 3))`, transporting the three views
  to `viewOpen ⊤ 0`, `viewOpen ⊤ 1`, and `viewOpen ⊤ 2`.
* `DesignParams` and `designPresheaf`: finite coupling parameter types (`Fin 4`, `Fin 3`, `Fin 5`)
  and the resulting section design presheaf, proved to satisfy `IsSheaf` (`designPresheaf_isSheaf`)
  and `IsSheafPairwiseIntersections` (`global_iff_pairwise`, `pairwise_consistency_holds`).
* `ViewIndex`, `viewFamily`, `viewFamily_covers`, and `unique_gluing`: indexed three-view cover
  and unique gluing of compatible local designs.
* `electricalSectionEquiv`, `thermalSectionEquiv`, `mechanicalSectionEquiv`, `globalSectionEquiv`,
  `concrete_three_view_gluing`, `concrete_three_view_witness`, and `three_view_main`: explicit
  product-type coordinates, concrete compatibility witness, and main consistency theorem.

## Source correspondence

* `Site`, `electricalView`, `thermalView`, `mechanicalView`, the pairwise overlap lemmas, and
  `views_cover` formalize Section 5.1.
* `DesignParams` and `designPresheaf` formalize Sections 5.2 and 5.3.
* `designPresheaf_isSheaf`, `global_iff_pairwise`, `pairwise_consistency_holds`, `ViewIndex`,
  `viewFamily`, `unique_gluing`, and `three_view_main` formalize Sections 5.4--5.7.
-/

@[expose] public section

namespace Papers.arxiv_2605_08609

open CategoryTheory TopologicalSpace Opposite

/-- The three-point discrete architectural site whose points represent the three pairwise
interfaces among the electrical, thermal, and mechanical views: `0` for electro-mechanical (EM),
`1` for electro-thermal (ET), and `2` for thermo-mechanical (TM). -/
def Site : ArchitecturalSite.{0} :=
  discreteSite (Fin 3)

/-- Discrete topological space structure on `Site`. -/
instance instDiscreteTopologySite : DiscreteTopology Site :=
  instDiscreteTopologyDiscreteSite (Fin 3)

/-- Finite type instance on `Site`. -/
instance instFintypeSite : Fintype Site :=
  inferInstanceAs (Fintype (Fin 3))

/-- Decidable equality instance on `Site`. -/
instance instDecidableEqSite : DecidableEq Site :=
  instDecidableEqFin 3

/-- Numeric literal instance on `Site` inherited from `Fin 3`. -/
instance instOfNatSite (n : ℕ) : OfNat Site n :=
  Fin.instOfNat

/-- Every point of `Site` is `0`, `1`, or `2`. -/
theorem site_eq_zero_or_one_or_two (x : Site) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have h : ∀ y : Fin 3, (y : Site) = 0 ∨ (y : Site) = 1 ∨ (y : Site) = 2 := by
    intro y
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact h x

/-- The open set of `Site` corresponding to the electrical view, covering the electro-mechanical
interface (`0`) and the electro-thermal interface (`1`). -/
def electricalView : Opens Site :=
  ⟨{0, 1}, isOpen_discrete _⟩

/-- The open set of `Site` corresponding to the thermal view, covering the electro-thermal
interface (`1`) and the thermo-mechanical interface (`2`). -/
def thermalView : Opens Site :=
  ⟨{1, 2}, isOpen_discrete _⟩

/-- The open set of `Site` corresponding to the mechanical view, covering the electro-mechanical
interface (`0`) and the thermo-mechanical interface (`2`). -/
def mechanicalView : Opens Site :=
  ⟨{0, 2}, isOpen_discrete _⟩

/-- Membership in `electricalView` holds if and only if the interface point is `0` or `1`. -/
@[simp]
theorem mem_electricalView_iff (x : Site) :
    x ∈ electricalView ↔ x = 0 ∨ x = 1 :=
  Iff.rfl

/-- Membership in `thermalView` holds if and only if the interface point is `1` or `2`. -/
@[simp]
theorem mem_thermalView_iff (x : Site) :
    x ∈ thermalView ↔ x = 1 ∨ x = 2 :=
  Iff.rfl

/-- Membership in `mechanicalView` holds if and only if the interface point is `0` or `2`. -/
@[simp]
theorem mem_mechanicalView_iff (x : Site) :
    x ∈ mechanicalView ↔ x = 0 ∨ x = 2 :=
  Iff.rfl

/-- Any point of `electricalView` distinct from `0` equals `1`. -/
theorem eq_one_of_mem_electricalView_ne_zero {x : Site} (hx : x ∈ electricalView)
    (h0 : x ≠ 0) : x = 1 := by
  rw [mem_electricalView_iff] at hx
  rcases hx with rfl | rfl
  · exact False.elim (h0 rfl)
  · rfl

/-- Any point of `thermalView` distinct from `1` equals `2`. -/
theorem eq_two_of_mem_thermalView_ne_one {x : Site} (hx : x ∈ thermalView)
    (h1 : x ≠ 1) : x = 2 := by
  rw [mem_thermalView_iff] at hx
  rcases hx with rfl | rfl
  · exact False.elim (h1 rfl)
  · rfl

/-- Any point of `mechanicalView` distinct from `0` equals `2`. -/
theorem eq_two_of_mem_mechanicalView_ne_zero {x : Site} (hx : x ∈ mechanicalView)
    (h0 : x ≠ 0) : x = 2 := by
  rw [mem_mechanicalView_iff] at hx
  rcases hx with rfl | rfl
  · exact False.elim (h0 rfl)
  · rfl

/-- Any point of `Site` distinct from `0` and `1` equals `2`. -/
theorem eq_two_of_ne_zero_ne_one {x : Site} (h0 : x ≠ 0) (h1 : x ≠ 1) : x = 2 := by
  rcases site_eq_zero_or_one_or_two x with rfl | rfl | rfl
  · exact False.elim (h0 rfl)
  · exact False.elim (h1 rfl)
  · rfl

/-- The intersection of `electricalView` and `thermalView` is the singleton `{1}` representing
the electro-thermal interface. -/
theorem electrical_thermal_overlap :
    electricalView ⊓ thermalView = ⟨{1}, isOpen_discrete _⟩ := by
  refine SetLike.ext fun x => ?_
  simp only [Opens.mem_inf, mem_electricalView_iff, mem_thermalView_iff, Opens.mem_mk,
    Set.mem_singleton_iff]
  rcases site_eq_zero_or_one_or_two x with rfl | rfl | rfl <;> decide

/-- The intersection of `electricalView` and `mechanicalView` is the singleton `{0}` representing
the electro-mechanical interface. -/
theorem electrical_mechanical_overlap :
    electricalView ⊓ mechanicalView = ⟨{0}, isOpen_discrete _⟩ := by
  refine SetLike.ext fun x => ?_
  simp only [Opens.mem_inf, mem_electricalView_iff, mem_mechanicalView_iff, Opens.mem_mk,
    Set.mem_singleton_iff]
  rcases site_eq_zero_or_one_or_two x with rfl | rfl | rfl <;> decide

/-- The intersection of `thermalView` and `mechanicalView` is the singleton `{2}` representing
the thermo-mechanical interface. -/
theorem thermal_mechanical_overlap :
    thermalView ⊓ mechanicalView = ⟨{2}, isOpen_discrete _⟩ := by
  refine SetLike.ext fun x => ?_
  simp only [Opens.mem_inf, mem_thermalView_iff, mem_mechanicalView_iff, Opens.mem_mk,
    Set.mem_singleton_iff]
  rcases site_eq_zero_or_one_or_two x with rfl | rfl | rfl <;> decide

/-- The electrical, thermal, and mechanical views jointly cover the entire three-point site. -/
theorem views_cover :
    electricalView ⊔ thermalView ⊔ mechanicalView = ⊤ := by
  refine SetLike.ext fun x => ?_
  simp only [Opens.mem_sup, mem_electricalView_iff, mem_thermalView_iff, mem_mechanicalView_iff,
    Opens.mem_top, iff_true]
  rcases site_eq_zero_or_one_or_two x with rfl | rfl | rfl <;> decide

private theorem interfacePoint_top_fin3_cases (e : InterfacePoint (⊤ : SimpleGraph (Fin 3))) :
    e = ⟨s(0, 2), by decide⟩ ∨ e = ⟨s(0, 1), by decide⟩ ∨ e = ⟨s(1, 2), by decide⟩ := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := hab
  fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- Explicit equivalence between `Site` and `InterfacePoint (⊤ : SimpleGraph (Fin 3))`,
mapping `0` to `s(0, 2)` (EM), `1` to `s(0, 1)` (ET), and `2` to `s(1, 2)` (TM). -/
def threeViewInterfaceEquiv : Site ≃ InterfacePoint (⊤ : SimpleGraph (Fin 3)) where
  toFun x :=
    if x = 0 then ⟨s(0, 2), by decide⟩
    else if x = 1 then ⟨s(0, 1), by decide⟩
    else ⟨s(1, 2), by decide⟩
  invFun e :=
    if (0 : Fin 3) ∈ e.edge then
      if (1 : Fin 3) ∈ e.edge then 1 else 0
    else 2
  left_inv x := by
    rcases site_eq_zero_or_one_or_two x with rfl | rfl | rfl <;> decide
  right_inv e := by
    rcases interfacePoint_top_fin3_cases e with rfl | rfl | rfl <;> decide

/-- Evaluation of `threeViewInterfaceEquiv` on a point of `Site`. -/
@[simp]
theorem threeViewInterfaceEquiv_apply (x : Site) :
    threeViewInterfaceEquiv x =
      if x = 0 then ⟨s(0, 2), by decide⟩
      else if x = 1 then ⟨s(0, 1), by decide⟩
      else ⟨s(1, 2), by decide⟩ :=
  rfl

/-- Evaluation of the inverse of `threeViewInterfaceEquiv` on an interface point of the complete
three-view graph. -/
@[simp]
theorem threeViewInterfaceEquiv_symm_apply (e : InterfacePoint (⊤ : SimpleGraph (Fin 3))) :
    threeViewInterfaceEquiv.symm e =
      if (0 : Fin 3) ∈ e.edge then
        if (1 : Fin 3) ∈ e.edge then 1 else 0
      else 2 :=
  rfl

/-- `threeViewInterfaceEquiv` maps interface point `0` to the EM edge `s(0, 2)`. -/
theorem threeViewInterfaceEquiv_zero :
    threeViewInterfaceEquiv 0 = ⟨s(0, 2), by decide⟩ :=
  rfl

/-- `threeViewInterfaceEquiv` maps interface point `1` to the ET edge `s(0, 1)`. -/
theorem threeViewInterfaceEquiv_one :
    threeViewInterfaceEquiv 1 = ⟨s(0, 1), by decide⟩ :=
  rfl

/-- `threeViewInterfaceEquiv` maps interface point `2` to the TM edge `s(1, 2)`. -/
theorem threeViewInterfaceEquiv_two :
    threeViewInterfaceEquiv 2 = ⟨s(1, 2), by decide⟩ :=
  rfl

/-- Homeomorphism between the discrete topological spaces `Site` and
`InterfacePoint (⊤ : SimpleGraph (Fin 3))` underlying `threeViewInterfaceEquiv`. -/
def threeViewInterfaceHomeo : Site ≃ₜ InterfacePoint (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := threeViewInterfaceEquiv
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Isomorphism in `TopCat` between `Site` and `interfaceSite (⊤ : SimpleGraph (Fin 3))`. -/
def siteIsoInterfaceSite : Site ≅ interfaceSite (⊤ : SimpleGraph (Fin 3)) :=
  TopCat.isoOfHomeo threeViewInterfaceHomeo

/-- Action of `siteIsoInterfaceSite.hom` on points of `Site`. -/
theorem siteIsoInterfaceSite_hom_apply (x : Site) :
    siteIsoInterfaceSite.hom x = threeViewInterfaceEquiv x :=
  rfl

/-- Action of `siteIsoInterfaceSite.inv` on interface points of `interfaceSite ⊤`. -/
theorem siteIsoInterfaceSite_inv_apply (e : interfaceSite (⊤ : SimpleGraph (Fin 3))) :
    siteIsoInterfaceSite.inv e = threeViewInterfaceEquiv.symm e :=
  rfl

/-- Preimage of `electricalView` under `siteIsoInterfaceSite.inv` equals `viewOpen ⊤ 0`. -/
theorem map_siteIsoInterfaceSite_inv_electricalView :
    (Opens.map siteIsoInterfaceSite.inv).obj electricalView =
      viewOpen (⊤ : SimpleGraph (Fin 3)) 0 := by
  refine SetLike.ext fun e => ?_
  rw [Opens.mem_map, siteIsoInterfaceSite_inv_apply, mem_electricalView_iff,
    threeViewInterfaceEquiv_symm_apply, mem_viewOpen_iff]
  rcases interfacePoint_top_fin3_cases e with rfl | rfl | rfl <;> decide

/-- Preimage of `thermalView` under `siteIsoInterfaceSite.inv` equals `viewOpen ⊤ 1`. -/
theorem map_siteIsoInterfaceSite_inv_thermalView :
    (Opens.map siteIsoInterfaceSite.inv).obj thermalView =
      viewOpen (⊤ : SimpleGraph (Fin 3)) 1 := by
  refine SetLike.ext fun e => ?_
  rw [Opens.mem_map, siteIsoInterfaceSite_inv_apply, mem_thermalView_iff,
    threeViewInterfaceEquiv_symm_apply, mem_viewOpen_iff]
  rcases interfacePoint_top_fin3_cases e with rfl | rfl | rfl <;> decide

/-- Preimage of `mechanicalView` under `siteIsoInterfaceSite.inv` equals `viewOpen ⊤ 2`. -/
theorem map_siteIsoInterfaceSite_inv_mechanicalView :
    (Opens.map siteIsoInterfaceSite.inv).obj mechanicalView =
      viewOpen (⊤ : SimpleGraph (Fin 3)) 2 := by
  refine SetLike.ext fun e => ?_
  rw [Opens.mem_map, siteIsoInterfaceSite_inv_apply, mem_mechanicalView_iff,
    threeViewInterfaceEquiv_symm_apply, mem_viewOpen_iff]
  rcases interfacePoint_top_fin3_cases e with rfl | rfl | rfl <;> decide

/-- Coupling parameter types at the three interface points: `Fin 4` at the EM interface (`0`),
`Fin 3` at the ET interface (`1`), and `Fin 5` at the TM interface (`2`). -/
def DesignParams : Fin 3 → Type
  | 0 => Fin 4
  | 1 => Fin 3
  | 2 => Fin 5

/-- The coupling parameter type at interface point `0` (EM) is `Fin 4`. -/
@[simp]
theorem designParams_zero : DesignParams 0 = Fin 4 :=
  rfl

/-- The coupling parameter type at interface point `1` (ET) is `Fin 3`. -/
@[simp]
theorem designParams_one : DesignParams 1 = Fin 3 :=
  rfl

/-- The coupling parameter type at interface point `2` (TM) is `Fin 5`. -/
@[simp]
theorem designParams_two : DesignParams 2 = Fin 5 :=
  rfl

/-- The design presheaf on `Site` assigning to each open set `U` the dependent product of
coupling parameter choices over all interface points in `U`. -/
def designPresheaf : DesignPresheaf Site Type :=
  sectionDesignPresheaf Site DesignParams

/-- Definitional equality relating `designPresheaf` to `sectionDesignPresheaf`. -/
theorem designPresheaf_def :
    designPresheaf = sectionDesignPresheaf Site DesignParams :=
  rfl

/-- Sections of `designPresheaf` over `U` are dependent functions
`∀ x : U.unop, DesignParams x.1`. -/
theorem designPresheaf_obj (U : (Opens Site)ᵒᵖ) :
    designPresheaf.obj U = ∀ x : U.unop, DesignParams x.1 :=
  rfl

/-- Restriction maps of `designPresheaf` project dependent functions to smaller open views. -/
@[simp]
theorem designPresheaf_map {U V : (Opens Site)ᵒᵖ} (f : U ⟶ V)
    (s : ∀ x : U.unop, DesignParams x.1) :
    dsimp% designPresheaf.map f s = fun x : V.unop => s ⟨x.1, leOfHom f.unop x.2⟩ :=
  rfl

/-- The three-view design presheaf satisfies the sheaf condition. -/
theorem designPresheaf_isSheaf : designPresheaf.IsSheaf :=
  sectionDesignPresheaf_isSheaf Site DesignParams

/-- Bundled sheaf of coupling parameters on the three-view architectural site `Site`. -/
def designSheaf : TopCat.Sheaf Type Site :=
  ⟨designPresheaf, designPresheaf_isSheaf⟩

/-- The underlying presheaf of `designSheaf` is `designPresheaf`. -/
@[simp]
theorem designSheaf_val : designSheaf.1 = designPresheaf :=
  rfl

/-- Global consistency of `designPresheaf` is equivalent to consistency on pairwise view
intersections. -/
theorem global_iff_pairwise :
    designPresheaf.IsSheaf ↔ designPresheaf.IsSheafPairwiseIntersections :=
  designPresheaf.isSheaf_iff_isSheafPairwiseIntersections

/-- The three-view design presheaf satisfies the pairwise intersection sheaf condition. -/
theorem pairwise_consistency_holds :
    designPresheaf.IsSheafPairwiseIntersections :=
  global_iff_pairwise.mp designPresheaf_isSheaf

/-- Index type for the three engineering views in the worked example. -/
inductive ViewIndex : Type
  /-- The electrical engineering view. -/
  | elec
  /-- The thermal engineering view. -/
  | therm
  /-- The mechanical engineering view. -/
  | mech
  deriving DecidableEq

/-- Explicit equivalence between `ViewIndex` and `Fin 3`. -/
def viewIndexEquivFin3 : ViewIndex ≃ Fin 3 where
  toFun
    | .elec => 0
    | .therm => 1
    | .mech => 2
  invFun
    | 0 => .elec
    | 1 => .therm
    | 2 => .mech
  left_inv i := by cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Finite type instance on `ViewIndex` induced by `viewIndexEquivFin3`. -/
instance instFintypeViewIndex : Fintype ViewIndex :=
  Fintype.ofEquiv (Fin 3) viewIndexEquivFin3.symm

/-- The family of open subsets of `Site` indexed by `ViewIndex`. -/
def viewFamily : ViewIndex → Opens Site
  | .elec => electricalView
  | .therm => thermalView
  | .mech => mechanicalView

/-- The open set assigned to `.elec` in `viewFamily` is `electricalView`. -/
@[simp]
theorem viewFamily_elec : viewFamily .elec = electricalView :=
  rfl

/-- The open set assigned to `.therm` in `viewFamily` is `thermalView`. -/
@[simp]
theorem viewFamily_therm : viewFamily .therm = thermalView :=
  rfl

/-- The open set assigned to `.mech` in `viewFamily` is `mechanicalView`. -/
@[simp]
theorem viewFamily_mech : viewFamily .mech = mechanicalView :=
  rfl

/-- The indexed family `viewFamily` covers the entire three-point site `Site`. -/
theorem viewFamily_covers : iSup viewFamily = ⊤ := by
  refine SetLike.ext fun x => ?_
  simp only [Opens.mem_iSup, Opens.mem_top, iff_true]
  rcases site_eq_zero_or_one_or_two x with rfl | rfl | rfl
  · exact ⟨.elec, by simp only [viewFamily_elec, mem_electricalView_iff]; decide⟩
  · exact ⟨.elec, by simp only [viewFamily_elec, mem_electricalView_iff]; decide⟩
  · exact ⟨.therm, by simp only [viewFamily_therm, mem_thermalView_iff]; decide⟩

/-- Any pairwise compatible family of local designs over `viewFamily` glues to a unique global
section over `iSup viewFamily`. -/
theorem unique_gluing
    (sf : (i : ViewIndex) → designPresheaf.obj (op (viewFamily i)))
    (compat : designPresheaf.IsCompatible viewFamily sf) :
    ∃! s : designPresheaf.obj (op (iSup viewFamily)),
      designPresheaf.IsGluing viewFamily sf s :=
  sectionDesignPresheaf_unique_gluing Site DesignParams viewFamily sf compat

/-- Explicit equivalence identifying sections of `designPresheaf` over `electricalView` with
`Fin 4 × Fin 3` (EM and ET coupling parameters). -/
def electricalSectionEquiv : designPresheaf.obj (op electricalView) ≃ Fin 4 × Fin 3 where
  toFun s :=
    (s ⟨0, (mem_electricalView_iff 0).mpr (Or.inl rfl)⟩,
     s ⟨1, (mem_electricalView_iff 1).mpr (Or.inr rfl)⟩)
  invFun p x :=
    if h0 : x.1 = 0 then h0 ▸ p.1
    else eq_one_of_mem_electricalView_ne_zero x.2 h0 ▸ p.2
  left_inv s := by
    funext x
    rcases x with ⟨v, hv⟩
    change v ∈ electricalView at hv
    rw [mem_electricalView_iff] at hv
    rcases hv with rfl | rfl <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

/-- Evaluation of `electricalSectionEquiv` on a section over `electricalView`. -/
@[simp]
theorem electricalSectionEquiv_apply (s : designPresheaf.obj (op electricalView)) :
    electricalSectionEquiv s =
      (s ⟨0, (mem_electricalView_iff 0).mpr (Or.inl rfl)⟩,
       s ⟨1, (mem_electricalView_iff 1).mpr (Or.inr rfl)⟩) :=
  rfl

/-- Evaluation of the inverse of `electricalSectionEquiv` on a pair `(a, b) : Fin 4 × Fin 3`. -/
@[simp]
theorem electricalSectionEquiv_symm_apply (p : Fin 4 × Fin 3) (x : electricalView) :
    electricalSectionEquiv.symm p x =
      if h0 : x.1 = 0 then h0 ▸ p.1
      else eq_one_of_mem_electricalView_ne_zero x.2 h0 ▸ p.2 :=
  rfl

/-- Explicit equivalence identifying sections of `designPresheaf` over `thermalView` with
`Fin 3 × Fin 5` (ET and TM coupling parameters). -/
def thermalSectionEquiv : designPresheaf.obj (op thermalView) ≃ Fin 3 × Fin 5 where
  toFun s :=
    (s ⟨1, (mem_thermalView_iff 1).mpr (Or.inl rfl)⟩,
     s ⟨2, (mem_thermalView_iff 2).mpr (Or.inr rfl)⟩)
  invFun p x :=
    if h1 : x.1 = 1 then h1 ▸ p.1
    else eq_two_of_mem_thermalView_ne_one x.2 h1 ▸ p.2
  left_inv s := by
    funext x
    rcases x with ⟨v, hv⟩
    change v ∈ thermalView at hv
    rw [mem_thermalView_iff] at hv
    rcases hv with rfl | rfl <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

/-- Evaluation of `thermalSectionEquiv` on a section over `thermalView`. -/
@[simp]
theorem thermalSectionEquiv_apply (s : designPresheaf.obj (op thermalView)) :
    thermalSectionEquiv s =
      (s ⟨1, (mem_thermalView_iff 1).mpr (Or.inl rfl)⟩,
       s ⟨2, (mem_thermalView_iff 2).mpr (Or.inr rfl)⟩) :=
  rfl

/-- Evaluation of the inverse of `thermalSectionEquiv` on a pair `(a, b) : Fin 3 × Fin 5`. -/
@[simp]
theorem thermalSectionEquiv_symm_apply (p : Fin 3 × Fin 5) (x : thermalView) :
    thermalSectionEquiv.symm p x =
      if h1 : x.1 = 1 then h1 ▸ p.1
      else eq_two_of_mem_thermalView_ne_one x.2 h1 ▸ p.2 :=
  rfl

/-- Explicit equivalence identifying sections of `designPresheaf` over `mechanicalView` with
`Fin 4 × Fin 5` (EM and TM coupling parameters). -/
def mechanicalSectionEquiv : designPresheaf.obj (op mechanicalView) ≃ Fin 4 × Fin 5 where
  toFun s :=
    (s ⟨0, (mem_mechanicalView_iff 0).mpr (Or.inl rfl)⟩,
     s ⟨2, (mem_mechanicalView_iff 2).mpr (Or.inr rfl)⟩)
  invFun p x :=
    if h0 : x.1 = 0 then h0 ▸ p.1
    else eq_two_of_mem_mechanicalView_ne_zero x.2 h0 ▸ p.2
  left_inv s := by
    funext x
    rcases x with ⟨v, hv⟩
    change v ∈ mechanicalView at hv
    rw [mem_mechanicalView_iff] at hv
    rcases hv with rfl | rfl <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

/-- Evaluation of `mechanicalSectionEquiv` on a section over `mechanicalView`. -/
@[simp]
theorem mechanicalSectionEquiv_apply (s : designPresheaf.obj (op mechanicalView)) :
    mechanicalSectionEquiv s =
      (s ⟨0, (mem_mechanicalView_iff 0).mpr (Or.inl rfl)⟩,
       s ⟨2, (mem_mechanicalView_iff 2).mpr (Or.inr rfl)⟩) :=
  rfl

/-- Evaluation of the inverse of `mechanicalSectionEquiv` on a pair `(a, b) : Fin 4 × Fin 5`. -/
@[simp]
theorem mechanicalSectionEquiv_symm_apply (p : Fin 4 × Fin 5) (x : mechanicalView) :
    mechanicalSectionEquiv.symm p x =
      if h0 : x.1 = 0 then h0 ▸ p.1
      else eq_two_of_mem_mechanicalView_ne_zero x.2 h0 ▸ p.2 :=
  rfl

/-- Explicit equivalence identifying global sections of `designPresheaf` over `⊤` with
`Fin 4 × Fin 3 × Fin 5` (EM, ET, and TM coupling parameters). -/
def globalSectionEquiv : designPresheaf.obj (op ⊤) ≃ Fin 4 × Fin 3 × Fin 5 where
  toFun s := (s ⟨0, trivial⟩, s ⟨1, trivial⟩, s ⟨2, trivial⟩)
  invFun p x :=
    if h0 : x.1 = 0 then h0 ▸ p.1
    else if h1 : x.1 = 1 then h1 ▸ p.2.1
    else eq_two_of_ne_zero_ne_one h0 h1 ▸ p.2.2
  left_inv s := by
    funext x
    rcases x with ⟨v, hv⟩
    rcases site_eq_zero_or_one_or_two v with rfl | rfl | rfl <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

/-- Evaluation of `globalSectionEquiv` on a global section over `⊤`. -/
@[simp]
theorem globalSectionEquiv_apply (s : designPresheaf.obj (op ⊤)) :
    globalSectionEquiv s = (s ⟨0, trivial⟩, s ⟨1, trivial⟩, s ⟨2, trivial⟩) :=
  rfl

/-- Evaluation of `globalSectionEquiv.symm` on `(a, b, c) : Fin 4 × Fin 3 × Fin 5`. -/
@[simp]
theorem globalSectionEquiv_symm_apply (p : Fin 4 × Fin 3 × Fin 5) (x : (⊤ : Opens Site)) :
    globalSectionEquiv.symm p x =
      if h0 : x.1 = 0 then h0 ▸ p.1
      else if h1 : x.1 = 1 then h1 ▸ p.2.1
      else eq_two_of_ne_zero_ne_one h0 h1 ▸ p.2.2 :=
  rfl

/-- Family of local sections over `viewFamily` assembled from coordinate pairs `sE`, `sT`, `sM`. -/
def threeViewSectionFamily (sE : Fin 4 × Fin 3) (sT : Fin 3 × Fin 5) (sM : Fin 4 × Fin 5) :
    (i : ViewIndex) → designPresheaf.obj (op (viewFamily i))
  | .elec => electricalSectionEquiv.symm sE
  | .therm => thermalSectionEquiv.symm sT
  | .mech => mechanicalSectionEquiv.symm sM

/-- The `.elec` component of `threeViewSectionFamily` corresponds to `sE`. -/
@[simp]
theorem threeViewSectionFamily_elec (sE : Fin 4 × Fin 3) (sT : Fin 3 × Fin 5)
    (sM : Fin 4 × Fin 5) :
    threeViewSectionFamily sE sT sM .elec = electricalSectionEquiv.symm sE :=
  rfl

/-- The `.therm` component of `threeViewSectionFamily` corresponds to `sT`. -/
@[simp]
theorem threeViewSectionFamily_therm (sE : Fin 4 × Fin 3) (sT : Fin 3 × Fin 5)
    (sM : Fin 4 × Fin 5) :
    threeViewSectionFamily sE sT sM .therm = thermalSectionEquiv.symm sT :=
  rfl

/-- The `.mech` component of `threeViewSectionFamily` corresponds to `sM`. -/
@[simp]
theorem threeViewSectionFamily_mech (sE : Fin 4 × Fin 3) (sT : Fin 3 × Fin 5)
    (sM : Fin 4 × Fin 5) :
    threeViewSectionFamily sE sT sM .mech = mechanicalSectionEquiv.symm sM :=
  rfl

/-- Coordinate agreement on the three shared interfaces implies presheaf compatibility of
`threeViewSectionFamily sE sT sM`. -/
theorem threeViewSectionFamily_isCompatible
    (sE : Fin 4 × Fin 3) (sT : Fin 3 × Fin 5) (sM : Fin 4 × Fin 5)
    (hET : sE.2 = sT.1) (hEM : sE.1 = sM.1) (hTM : sT.2 = sM.2) :
    designPresheaf.IsCompatible viewFamily (threeViewSectionFamily sE sT sM) := by
  intro i j
  funext x
  rcases x with ⟨v, hv⟩
  change v ∈ viewFamily i ⊓ viewFamily j at hv
  rw [Opens.mem_inf] at hv
  rcases site_eq_zero_or_one_or_two v with rfl | rfl | rfl <;>
    cases i <;> cases j <;>
    simp only [viewFamily_elec, viewFamily_therm, viewFamily_mech,
      mem_electricalView_iff, mem_thermalView_iff, mem_mechanicalView_iff] at hv
  all_goals
    first
    | rfl
    | exact hET
    | exact hET.symm
    | exact hEM
    | exact hEM.symm
    | exact hTM
    | exact hTM.symm
    | (exfalso; revert hv; decide)

/-- Gluing of a global section over `iSup viewFamily` to `threeViewSectionFamily sE sT sM` is
equivalent to matching the three coordinate projections `sE`, `sT`, and `sM`. -/
theorem threeViewSectionFamily_isGluing_iff
    (sE : Fin 4 × Fin 3) (sT : Fin 3 × Fin 5) (sM : Fin 4 × Fin 5)
    (s : designPresheaf.obj (op (iSup viewFamily))) :
    designPresheaf.IsGluing viewFamily (threeViewSectionFamily sE sT sM) s ↔
      let g := globalSectionEquiv (designPresheaf.map (homOfLE viewFamily_covers.ge).op s)
      (g.1, g.2.1) = sE ∧ (g.2.1, g.2.2) = sT ∧ (g.1, g.2.2) = sM := by
  constructor
  · intro hglue
    have hE := congrArg electricalSectionEquiv (hglue .elec)
    have hT := congrArg thermalSectionEquiv (hglue .therm)
    have hM := congrArg mechanicalSectionEquiv (hglue .mech)
    simp only [Equiv.apply_symm_apply, threeViewSectionFamily_elec,
      threeViewSectionFamily_therm, threeViewSectionFamily_mech] at hE hT hM
    rw [← hE, ← hT, ← hM]
    refine ⟨Prod.ext rfl rfl, Prod.ext rfl rfl, Prod.ext rfl rfl⟩
  · rintro ⟨hE, hT, hM⟩ i
    funext x
    rcases x with ⟨v, hv⟩
    change v ∈ viewFamily i at hv
    rcases site_eq_zero_or_one_or_two v with rfl | rfl | rfl <;>
      cases i <;>
      simp only [viewFamily_elec, viewFamily_therm, viewFamily_mech,
        mem_electricalView_iff, mem_thermalView_iff, mem_mechanicalView_iff] at hv
    all_goals
      first
      | exact congrArg Prod.fst hE
      | exact congrArg Prod.snd hE
      | exact congrArg Prod.fst hT
      | exact congrArg Prod.snd hT
      | exact congrArg Prod.fst hM
      | exact congrArg Prod.snd hM
      | (exfalso; revert hv; decide)

private theorem globalSectionEquiv_transport_symm (g : Fin 4 × Fin 3 × Fin 5) :
    globalSectionEquiv
      (designPresheaf.map (homOfLE viewFamily_covers.ge).op
        (designPresheaf.map (homOfLE le_top).op (globalSectionEquiv.symm g))) = g := by
  rcases g with ⟨a, b, c⟩
  rfl

/-- Any pairwise compatible triple of local designs `sE : Fin 4 × Fin 3`, `sT : Fin 3 × Fin 5`,
and `sM : Fin 4 × Fin 5` glues to a unique global design `s : Fin 4 × Fin 3 × Fin 5`. -/
theorem concrete_three_view_gluing
    (sE : Fin 4 × Fin 3) (sT : Fin 3 × Fin 5) (sM : Fin 4 × Fin 5)
    (hET : sE.2 = sT.1) (hEM : sE.1 = sM.1) (hTM : sT.2 = sM.2) :
    ∃! s : Fin 4 × Fin 3 × Fin 5,
      (s.1, s.2.1) = sE ∧ (s.2.1, s.2.2) = sT ∧ (s.1, s.2.2) = sM := by
  have hcompat := threeViewSectionFamily_isCompatible sE sT sM hET hEM hTM
  obtain ⟨s₀, hs₀, huniq⟩ := unique_gluing (threeViewSectionFamily sE sT sM) hcompat
  let g₀ : Fin 4 × Fin 3 × Fin 5 :=
    globalSectionEquiv (designPresheaf.map (homOfLE viewFamily_covers.ge).op s₀)
  refine ⟨g₀, (threeViewSectionFamily_isGluing_iff sE sT sM s₀).mp hs₀, ?_⟩
  rintro g ⟨hE, hT, hM⟩
  let s' : designPresheaf.obj (op (iSup viewFamily)) :=
    designPresheaf.map (homOfLE le_top).op (globalSectionEquiv.symm g)
  have hs' : designPresheaf.IsGluing viewFamily (threeViewSectionFamily sE sT sM) s' := by
    rw [threeViewSectionFamily_isGluing_iff]
    dsimp only [s']
    rw [globalSectionEquiv_transport_symm]
    exact ⟨hE, hT, hM⟩
  have heq : s' = s₀ := huniq s' hs'
  have heq' :=
    congrArg (fun u =>
      globalSectionEquiv (designPresheaf.map (homOfLE viewFamily_covers.ge).op u)) heq
  dsimp only [s'] at heq'
  rw [globalSectionEquiv_transport_symm] at heq'
  exact heq'

/-- Concrete non-vacuity witness showing that the compatible local designs `sE = (2, 1)`,
`sT = (1, 4)`, and `sM = (2, 4)` glue uniquely via `unique_gluing` to `(2, 1, 4)`. -/
theorem concrete_three_view_witness :
    let sf : (i : ViewIndex) → designPresheaf.obj (op (viewFamily i))
      | .elec => electricalSectionEquiv.symm (2, 1)
      | .therm => thermalSectionEquiv.symm (1, 4)
      | .mech => mechanicalSectionEquiv.symm (2, 4)
    designPresheaf.IsCompatible viewFamily sf ∧
    (∃! s : designPresheaf.obj (op (iSup viewFamily)),
      designPresheaf.IsGluing viewFamily sf s ∧
      globalSectionEquiv (designPresheaf.map (homOfLE viewFamily_covers.ge).op s) =
        (2, 1, 4)) := by
  change designPresheaf.IsCompatible viewFamily (threeViewSectionFamily (2, 1) (1, 4) (2, 4)) ∧
    (∃! s : designPresheaf.obj (op (iSup viewFamily)),
      designPresheaf.IsGluing viewFamily (threeViewSectionFamily (2, 1) (1, 4) (2, 4)) s ∧
      globalSectionEquiv (designPresheaf.map (homOfLE viewFamily_covers.ge).op s) =
        (2, 1, 4))
  have hcompat :
      designPresheaf.IsCompatible viewFamily (threeViewSectionFamily (2, 1) (1, 4) (2, 4)) :=
    threeViewSectionFamily_isCompatible (2, 1) (1, 4) (2, 4) rfl rfl rfl
  refine ⟨hcompat, ?_⟩
  obtain ⟨s, hs, huniq⟩ := unique_gluing (threeViewSectionFamily (2, 1) (1, 4) (2, 4)) hcompat
  have hcoords := (threeViewSectionFamily_isGluing_iff (2, 1) (1, 4) (2, 4) s).mp hs
  have hglob :
      globalSectionEquiv (designPresheaf.map (homOfLE viewFamily_covers.ge).op s) =
        (2, 1, 4) := by
    rcases hcoords with ⟨hE, hT, _⟩
    ext <;> simp_all [Prod.ext_iff]
  exact ⟨s, ⟨hs, hglob⟩, fun s' ⟨hs', _⟩ => huniq s' hs'⟩

/-- Main consistency theorem for the worked three-view example: the design presheaf is a sheaf,
its sheaf condition is equivalent to pairwise intersection consistency, and every pairwise
compatible family of local designs glues to a unique global design. -/
theorem three_view_main :
    designPresheaf.IsSheaf
    ∧ (designPresheaf.IsSheaf ↔ designPresheaf.IsSheafPairwiseIntersections)
    ∧ (∀ (sf : (i : ViewIndex) → designPresheaf.obj (op (viewFamily i))),
         designPresheaf.IsCompatible viewFamily sf →
         ∃! s : designPresheaf.obj (op (iSup viewFamily)),
           designPresheaf.IsGluing viewFamily sf s) :=
  ⟨designPresheaf_isSheaf, global_iff_pairwise, unique_gluing⟩

end Papers.arxiv_2605_08609
