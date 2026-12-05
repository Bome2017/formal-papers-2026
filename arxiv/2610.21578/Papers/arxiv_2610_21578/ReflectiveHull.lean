module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxi Chen, Qingguo Li, Longchun Wang,
   "$PF$-well-filtered spaces", arXiv:2610.21578v1, https://arxiv.org/abs/2610.21578v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.PFWellFiltered
public import PaperLib.Topology.DomainTopology.ReflectiveHull
import PaperLib.Topology.Order.ScottLawson

/-!
# The Reflective Hulls of $PF$-Sober Spaces and $PF$-Well-Filtered Spaces in $\mathbf{Top}_0$

This module formalizes Section 5 (Definition 5.1 through Corollary 5.4) of Ruoxi Chen,
Qingguo Li, and Longchun Wang, "$PF$-well-filtered spaces" (`arXiv:2610.21578v1`), establishing
that the reflective hulls of both $\mathbf{PFSOB}$ (the full subcategory of $PF$-sober spaces)
and $\mathbf{PFWF}$ (the full subcategory of $PF$-well-filtered spaces) in $\mathbf{Top}_0$ coincide
with $\mathbf{Top}_0$ itself.

## Main declarations

- `Papers.arxiv_2610_21578.pfWellFilteredProperty`,
  `Papers.arxiv_2610_21578.pfSoberProperty`,
  `Papers.arxiv_2610_21578.PFWFCat`, `Papers.arxiv_2610_21578.PFSobCat`,
  `Papers.arxiv_2610_21578.pfSoberProperty_le_pfWellFilteredProperty`: the object properties and
  full subcategories $\mathbf{PFWF}$ and $\mathbf{PFSOB}$ of $\mathbf{Top}_0$ (`T0TopCat.{u}`),
  together with the inclusion $\mathbf{PFSOB} \subseteq \mathbf{PFWF}$.
- `Papers.arxiv_2610_21578.IsReflectiveSubcategory`,
  `Papers.arxiv_2610_21578.reflectiveHull`: replete reflective subcategories of $\mathbf{Top}_0$
  and the reflective hull operator (Definition 5.1).
- `Papers.arxiv_2610_21578.exists_reflectiveHull_of_exists_not_t1Space`: existence of the
  reflective hull in $\mathbf{Top}_0$ for any class containing a non-$T_1$ space (Lemma 5.2).
- `Papers.arxiv_2610_21578.ScottUnitInterval`,
  `Papers.arxiv_2610_21578.isPFSoberSpace_scottUnitInterval`,
  `Papers.arxiv_2610_21578.exists_not_t1Space_pfSoberProperty`,
  `Papers.arxiv_2610_21578.isReflectiveSubcategory_reflectiveHull_pfSober`: $PF$-sobriety and
  non-$T_1$ witness property of the Scott unit interval $[0, 1]_{\sigma}$, yielding existence of
  the reflective hull of $\mathbf{PFSOB}$.
- `Papers.arxiv_2610_21578.ScottCube`,
  `Papers.arxiv_2610_21578.isPFSoberSpace_scottCube`,
  `Papers.arxiv_2610_21578.canonicalScottEmbedding`,
  `Papers.arxiv_2610_21578.isEmbedding_canonicalScottEmbedding`,
  `Papers.arxiv_2610_21578.isPFSoberSpace_puncturedScottCube`,
  `Papers.arxiv_2610_21578.reflectiveHull_pfSober_eq_top`: canonical embedding of any $T_0$ space
  $X$ into $Y = [0, 1]_{\sigma}^{\mathcal{O}(X)}$, $PF$-sobriety of every single-point complement
  $Y \setminus \{p\}$, and proof that the reflective hull of $\mathbf{PFSOB}$ in $\mathbf{Top}_0$
  is $\mathbf{Top}_0$ (Theorem 5.3).
- `Papers.arxiv_2610_21578.reflectiveHull_pfWellFiltered_eq_top`: proof that the reflective hull
  of $\mathbf{PFWF}$ in $\mathbf{Top}_0$ is $\mathbf{Top}_0$ (Corollary 5.4).

## Source correspondence

Cites `PF-well-filtered_spaces.tex` (`arXiv:2610.21578v1`):

- Section 5, introductory paragraph (line 386):
  `Papers.arxiv_2610_21578.pfWellFilteredProperty`,
  `Papers.arxiv_2610_21578.pfSoberProperty`,
  `Papers.arxiv_2610_21578.PFWFCat`, `Papers.arxiv_2610_21578.PFSobCat`,
  `Papers.arxiv_2610_21578.pfSoberProperty_le_pfWellFilteredProperty`.
- Section 5, Definition 5.1 (lines 388--391):
  `Papers.arxiv_2610_21578.IsReflectiveSubcategory`,
  `Papers.arxiv_2610_21578.reflectiveHull`.
- Section 5, Lemma 5.2 (lines 393--395):
  `Papers.arxiv_2610_21578.exists_reflectiveHull_of_exists_not_t1Space`.
- Section 5, Theorem 5.3 (lines 397--428):
  `Papers.arxiv_2610_21578.ScottUnitInterval`,
  `Papers.arxiv_2610_21578.isPFSoberSpace_scottUnitInterval`,
  `Papers.arxiv_2610_21578.exists_not_t1Space_pfSoberProperty`,
  `Papers.arxiv_2610_21578.isReflectiveSubcategory_reflectiveHull_pfSober`,
  `Papers.arxiv_2610_21578.ScottCube`,
  `Papers.arxiv_2610_21578.isPFSoberSpace_scottCube`,
  `Papers.arxiv_2610_21578.canonicalScottEmbedding`,
  `Papers.arxiv_2610_21578.isEmbedding_canonicalScottEmbedding`,
  `Papers.arxiv_2610_21578.isPFSoberSpace_puncturedScottCube`,
  `Papers.arxiv_2610_21578.reflectiveHull_pfSober_eq_top`.
- Section 5, Corollary 5.4 (lines 430--436):
  `Papers.arxiv_2610_21578.reflectiveHull_pfWellFiltered_eq_top`.

## Formalization Notes

None.
-/

public section

open CategoryTheory Set Filter Topology TopologicalSpace

universe u

namespace Papers.arxiv_2610_21578

/-! ### Categories $\mathbf{PFWF}$ and $\mathbf{PFSOB}$ and Definition 5.1 -/

section CategoriesAndDefinition

/-- The object property on `T0TopCat.{u}` cutting out the $PF$-well-filtered $T_0$ spaces
($\mathbf{PFWF}$). -/
@[expose] def pfWellFilteredProperty : CategoryTheory.ObjectProperty T0TopCat.{u} :=
  fun X ↦ IsPFWellFilteredSpace X.obj

/-- Definitional unfolding of `pfWellFilteredProperty`. -/
theorem pfWellFilteredProperty_def :
    pfWellFilteredProperty.{u} = fun X ↦ IsPFWellFilteredSpace X.obj :=
  rfl

/-- Membership characterization for `pfWellFilteredProperty`. -/
@[simp, grind =]
theorem pfWellFilteredProperty_apply (X : T0TopCat.{u}) :
    pfWellFilteredProperty X ↔ IsPFWellFilteredSpace X.obj :=
  Iff.rfl

/-- The full subcategory $\mathbf{PFWF}$ of `T0TopCat.{u}` consisting of all $PF$-well-filtered
$T_0$ spaces and continuous maps. -/
abbrev PFWFCat := pfWellFilteredProperty.{u}.FullSubcategory

/-- The object property on `T0TopCat.{u}` cutting out the $PF$-sober $T_0$ spaces
($\mathbf{PFSOB}$). -/
@[expose] def pfSoberProperty : CategoryTheory.ObjectProperty T0TopCat.{u} :=
  fun X ↦ IsPFSoberSpace X.obj

/-- Definitional unfolding of `pfSoberProperty`. -/
theorem pfSoberProperty_def :
    pfSoberProperty.{u} = fun X ↦ IsPFSoberSpace X.obj :=
  rfl

/-- Membership characterization for `pfSoberProperty`. -/
@[simp, grind =]
theorem pfSoberProperty_apply (X : T0TopCat.{u}) :
    pfSoberProperty X ↔ IsPFSoberSpace X.obj :=
  Iff.rfl

/-- The full subcategory $\mathbf{PFSOB}$ of `T0TopCat.{u}` consisting of all $PF$-sober $T_0$
spaces and continuous maps. -/
abbrev PFSobCat := pfSoberProperty.{u}.FullSubcategory

/-- Every $PF$-sober $T_0$ space is $PF$-well-filtered ($\mathbf{PFSOB} \subseteq \mathbf{PFWF}$).
-/
theorem pfSoberProperty_le_pfWellFilteredProperty :
    pfSoberProperty.{u} ≤ pfWellFilteredProperty.{u} :=
  fun _ hX ↦ hX.isPFWellFilteredSpace

/-- A full subcategory $\mathcal{K}$ of $\mathbf{Top}_0$ (`T0TopCat.{u}`) is *reflective* if it is
replete and every $T_0$ space $X$ admits a reflection unit $\mu_X : X \to K_X$ into some
$K_X \in \mathcal{K}$ through which every continuous map $f : X \to Z$ ($Z \in \mathcal{K}$)
factors uniquely. -/
@[expose] def IsReflectiveSubcategory (𝒦 : CategoryTheory.ObjectProperty T0TopCat.{u}) : Prop :=
  IsReflectiveT0Subcategory 𝒦

/-- Definitional unfolding of `IsReflectiveSubcategory`. -/
theorem isReflectiveSubcategory_def (𝒦 : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    IsReflectiveSubcategory 𝒦 ↔ IsReflectiveT0Subcategory 𝒦 :=
  Iff.rfl

/-- Characterization of `IsReflectiveSubcategory`. -/
@[simp, grind =]
theorem isReflectiveSubcategory_iff (𝒦 : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    IsReflectiveSubcategory 𝒦 ↔ IsReflectiveT0Subcategory 𝒦 :=
  Iff.rfl

/-- The *reflective hull* of a class $\mathcal{C}$ of $T_0$ spaces in $\mathbf{Top}_0$: the
smallest replete reflective subcategory of `T0TopCat.{u}` containing $\mathcal{C}$. -/
@[expose] def reflectiveHull (𝒞 : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    CategoryTheory.ObjectProperty T0TopCat.{u} :=
  reflectiveHullT0 𝒞

/-- Definitional unfolding of `reflectiveHull`. -/
theorem reflectiveHull_def (𝒞 : CategoryTheory.ObjectProperty T0TopCat.{u}) :
    reflectiveHull 𝒞 = reflectiveHullT0 𝒞 :=
  rfl

/-- Membership characterization for `reflectiveHull`. -/
@[simp, grind =]
theorem mem_reflectiveHull_iff (𝒞 : CategoryTheory.ObjectProperty T0TopCat.{u})
    (X : T0TopCat.{u}) :
    reflectiveHull 𝒞 X ↔ reflectiveHullT0 𝒞 X :=
  Iff.rfl

end CategoriesAndDefinition

/-! ### Lemma 5.2: Existence of the Reflective Hull -/

section Lemma52

/-- **Lemma 5.2**: Let $\mathcal{C}$ be a subcategory of $\mathbf{Top}_0$ (`T0TopCat.{u}`)
containing at least one non-$T_1$ space. Then the reflective hull of $\mathcal{C}$ exists as the
smallest replete reflective subcategory $\mathcal{H}$ containing $\mathcal{C}$. -/
theorem exists_reflectiveHull_of_exists_not_t1Space
    {𝒞 : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (h : ∃ X : T0TopCat.{u}, 𝒞 X ∧ ¬ T1Space X.obj) :
    ∃ ℋ : CategoryTheory.ObjectProperty T0TopCat.{u},
      𝒞 ≤ ℋ ∧ IsReflectiveSubcategory ℋ ∧
        ∀ P : CategoryTheory.ObjectProperty T0TopCat.{u},
          𝒞 ≤ P → IsReflectiveSubcategory P → ℋ ≤ P :=
  exists_reflectiveHullT0_of_exists_not_t1Space h

/-- Whenever $\mathcal{C}$ contains a non-$T_1$ $T_0$-space, `reflectiveHull 𝒞` is a replete
reflective subcategory of `T0TopCat.{u}`. -/
theorem isReflectiveSubcategory_reflectiveHull_of_exists_not_t1Space
    {𝒞 : CategoryTheory.ObjectProperty T0TopCat.{u}}
    (h : ∃ X : T0TopCat.{u}, 𝒞 X ∧ ¬ T1Space X.obj) :
    IsReflectiveSubcategory (reflectiveHull 𝒞) :=
  isReflectiveT0Subcategory_reflectiveHullT0 h

end Lemma52

/-! ### Theorem 5.3: The Reflective Hull of $\mathbf{PFSOB}$ in $\mathbf{Top}_0$ -/

section Theorem53

/-- The unit interval $I = [0, 1]$ equipped with the Scott topology under its usual order,
lifted to universe `u`. -/
abbrev ScottUnitInterval :=
  ULift.{u} (Topology.WithScott (Set.Icc (0 : ℝ) 1))

private instance instPartialOrderScottUnitInterval : PartialOrder ScottUnitInterval.{u} :=
  PartialOrder.lift ULift.down ULift.down_injective

private lemma scottUnitInterval_specializes_iff_le {a b : ScottUnitInterval.{u}} :
    a ⤳ b ↔ b ≤ a := by
  let e : ScottUnitInterval.{u} ≃ₜ WithScott (Set.Icc (0 : ℝ) 1) := Homeomorph.ulift
  refine e.isEmbedding.specializes_iff.symm.trans ?_
  rw [specializes_iff_mem_closure, IsScott.closure_singleton]
  exact Iff.rfl

private instance instT0SpaceScottUnitInterval : T0Space ScottUnitInterval.{u} :=
  Homeomorph.ulift.isEmbedding.t0Space

private instance instQuasiSoberScottUnitInterval : QuasiSober ScottUnitInterval.{u} :=
  Homeomorph.ulift.isClosedEmbedding.quasiSober

/-- The Scott unit interval $I = [0, 1]_{\sigma}$ (`ScottUnitInterval.{u}`) is $PF$-sober. -/
theorem isPFSoberSpace_scottUnitInterval : IsPFSoberSpace ScottUnitInterval.{u} :=
  IsPFSoberSpace.of_quasiSober

private def scottUnitIntervalT0 : T0TopCat.{u} :=
  ⟨TopCat.of ScottUnitInterval.{u}, (t0Property_apply _).mpr inferInstance⟩

private lemma not_t1Space_scottUnitInterval : ¬ T1Space ScottUnitInterval.{u} := by
  intro ht1
  let z₀ : ScottUnitInterval.{u} := ULift.up (WithScott.toScott ⟨0, le_rfl, zero_le_one⟩)
  let z₁ : ScottUnitInterval.{u} := ULift.up (WithScott.toScott ⟨1, zero_le_one, le_rfl⟩)
  have hsp : z₁ ⤳ z₀ :=
    scottUnitInterval_specializes_iff_le.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have heq : z₁ = z₀ := @Specializes.eq _ _ ht1 _ _ hsp
  have h01 : (1 : ℝ) = 0 :=
    congrArg (fun w : ScottUnitInterval.{u} ↦ (WithScott.ofScott w.down).1) heq
  norm_num at h01

/-- $\mathbf{PFSOB}$ contains a non-$T_1$ space, namely the Scott unit interval
$I = [0, 1]_{\sigma}$. -/
theorem exists_not_t1Space_pfSoberProperty :
    ∃ X : T0TopCat.{u}, pfSoberProperty X ∧ ¬ T1Space X.obj :=
  ⟨scottUnitIntervalT0.{u}, isPFSoberSpace_scottUnitInterval.{u}, not_t1Space_scottUnitInterval.{u}⟩

/-- By Lemma 5.2, the reflective hull of $\mathbf{PFSOB}$ in $\mathbf{Top}_0$ is a replete
reflective subcategory. -/
theorem isReflectiveSubcategory_reflectiveHull_pfSober :
    IsReflectiveSubcategory (reflectiveHull pfSoberProperty.{u}) :=
  isReflectiveSubcategory_reflectiveHull_of_exists_not_t1Space
    exists_not_t1Space_pfSoberProperty.{u}

/-- The Scott cube $Y = I^{\mathcal{O}(X)}$ indexed by the open subsets of a $T_0$ space $X$,
equipped with the product topology. -/
abbrev ScottCube (X : T0TopCat.{u}) :=
  Opens X.obj → ScottUnitInterval.{u}

/-- For every $T_0$ space $X$, the Scott cube $Y = I^{\mathcal{O}(X)}$ is quasi-sober. -/
theorem quasiSober_scottCube (X : T0TopCat.{u}) : QuasiSober (ScottCube X) := by
  have hHSobFactor : SubsetSelection.irreducible.{u}.IsHSober ScottUnitInterval.{u} :=
    SubsetSelection.isHSober_irreducible_iff_quasiSober.mpr instQuasiSoberScottUnitInterval.{u}
  have hHSobCube : SubsetSelection.irreducible.{u}.IsHSober (ScottCube X) :=
    SubsetSelection.IsHSober.pi SubsetSelection.isIrreducible_irreducible fun _ ↦ hHSobFactor
  exact SubsetSelection.isHSober_irreducible_iff_quasiSober.mp hHSobCube

/-- For every $T_0$ space $X$, the Scott cube $Y = I^{\mathcal{O}(X)}$ is $PF$-sober. -/
theorem isPFSoberSpace_scottCube (X : T0TopCat.{u}) : IsPFSoberSpace (ScottCube X) :=
  let _ : QuasiSober (ScottCube X) := quasiSober_scottCube X
  IsPFSoberSpace.of_quasiSober

/-- The canonical evaluation map $e : X \to I^{\mathcal{O}(X)}$ sending $x \in X$ to the
characteristic function $e(x)_U = 1$ if $x \in U$ and $0$ if $x \notin U$. -/
@[expose] noncomputable def canonicalScottEmbedding (X : T0TopCat.{u}) : X.obj → ScottCube X := by
  classical
  exact fun x U ↦ ULift.up (WithScott.toScott
    (if x ∈ U then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩))

/-- Definitional unfolding of `canonicalScottEmbedding`. -/
theorem canonicalScottEmbedding_def (X : T0TopCat.{u}) :
    canonicalScottEmbedding X = by
      classical
      exact fun x U ↦ ULift.up (WithScott.toScott
        (if x ∈ U then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩)) :=
  rfl

/-- Evaluation of `canonicalScottEmbedding X x` at an open set $U$ containing $x$. -/
@[simp, grind =]
theorem canonicalScottEmbedding_apply_of_mem {X : T0TopCat.{u}} {x : X.obj} {U : Opens X.obj}
    (hx : x ∈ U) :
    canonicalScottEmbedding X x U =
      ULift.up (WithScott.toScott ⟨1, zero_le_one, le_rfl⟩) := by
  classical
  simp [canonicalScottEmbedding_def, hx]

/-- Evaluation of `canonicalScottEmbedding X x` at an open set $U$ not containing $x$. -/
@[simp, grind =]
theorem canonicalScottEmbedding_apply_of_notMem {X : T0TopCat.{u}} {x : X.obj} {U : Opens X.obj}
    (hx : x ∉ U) :
    canonicalScottEmbedding X x U =
      ULift.up (WithScott.toScott ⟨0, le_rfl, zero_le_one⟩) := by
  classical
  simp [canonicalScottEmbedding_def, hx]

private def scottHalfOpen : Set ScottUnitInterval.{u} :=
  {w | (1 / 2 : ℝ) < (WithScott.ofScott w.down).1}

private lemma isOpen_scottHalfOpen : IsOpen scottHalfOpen.{u} := by
  let halfPt : WithScott (Set.Icc (0 : ℝ) 1) :=
    WithScott.toScott ⟨1 / 2, by norm_num, by norm_num⟩
  have hpre : ULift.up ⁻¹' scottHalfOpen.{u} = (Set.Iic halfPt)ᶜ := by
    ext w
    simp only [scottHalfOpen, mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_Iic]
    exact not_le.symm
  have hopen_pre : IsOpen (ULift.up ⁻¹' scottHalfOpen.{u}) := by
    rw [hpre]
    exact isClosed_Iic.isOpen_compl
  exact hopen_pre.preimage Homeomorph.ulift.continuous

/-- For every open set $U \in \mathcal{O}(X)$, the image $e(U)$ equals
$e(X) \cap \{z \in I^{\mathcal{O}(X)} \mid z_U > 1/2\}$. -/
theorem image_canonicalScottEmbedding_eq_range_inter (X : T0TopCat.{u}) (U : Opens X.obj) :
    canonicalScottEmbedding X '' (U : Set X.obj) =
      Set.range (canonicalScottEmbedding X) ∩
        {z : ScottCube X | (1 / 2 : ℝ) < (WithScott.ofScott (z U).down).1} := by
  ext z
  simp only [mem_image, SetLike.mem_coe, mem_inter_iff, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxU, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [canonicalScottEmbedding_apply_of_mem hxU]
    norm_num
  · rintro ⟨⟨x, rfl⟩, hhalf⟩
    refine ⟨x, ?_, rfl⟩
    by_contra hxU
    rw [canonicalScottEmbedding_apply_of_notMem hxU] at hhalf
    norm_num at hhalf

/-- For every $T_0$ space $X$, the canonical map $e : X \to I^{\mathcal{O}(X)}$ is a topological
embedding. -/
theorem isEmbedding_canonicalScottEmbedding (X : T0TopCat.{u}) :
    Topology.IsEmbedding (canonicalScottEmbedding X) := by
  have hinj : Function.Injective (canonicalScottEmbedding X) := by
    intro x y heq
    by_contra hne
    have hnot : ¬ Inseparable x y := fun hins ↦ hne hins.eq
    rw [inseparable_iff_forall_isOpen] at hnot
    push Not at hnot
    obtain ⟨W, hW, hiff⟩ := hnot
    let U : Opens X.obj := ⟨W, hW⟩
    have hU := congrArg (fun f : ScottCube X ↦ (WithScott.ofScott (f U).down).1) heq
    rcases hiff with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [canonicalScottEmbedding_apply_of_mem (U := U) hx,
        canonicalScottEmbedding_apply_of_notMem (U := U) hy] at hU
      norm_num at hU
    · rw [canonicalScottEmbedding_apply_of_mem (U := U) hy,
        canonicalScottEmbedding_apply_of_notMem (U := U) hx] at hU
      norm_num at hU
  have hcont : Continuous (canonicalScottEmbedding X) := by
    refine continuous_pi fun U ↦ ?_
    rw [continuous_def]
    intro W hW
    let W₀ : Set (WithScott (Set.Icc (0 : ℝ) 1)) := ULift.up ⁻¹' W
    have hW₀_open : IsOpen W₀ := hW.preimage Homeomorph.ulift.symm.continuous
    have hW₀_up : IsUpperSet W₀ := IsScott.isUpperSet_of_isOpen (D := univ) hW₀_open
    let p₀ : WithScott (Set.Icc (0 : ℝ) 1) := WithScott.toScott ⟨0, le_rfl, zero_le_one⟩
    let p₁ : WithScott (Set.Icc (0 : ℝ) 1) := WithScott.toScott ⟨1, zero_le_one, le_rfl⟩
    have hp₀_mem : p₀ ∈ W₀ ↔ ULift.up p₀ ∈ W := Iff.rfl
    have hp₁_mem : p₁ ∈ W₀ ↔ ULift.up p₁ ∈ W := Iff.rfl
    by_cases hp₀ : p₀ ∈ W₀
    · have hp₁ : p₁ ∈ W₀ := hW₀_up (show (0 : ℝ) ≤ 1 by norm_num) hp₀
      have hpre : (fun x : X.obj ↦ canonicalScottEmbedding X x U) ⁻¹' W = Set.univ := by
        ext x
        by_cases hx : x ∈ U
        · simp only [mem_preimage, canonicalScottEmbedding_apply_of_mem hx, Set.mem_univ, iff_true]
          exact hp₁_mem.mp hp₁
        · simp only [mem_preimage, canonicalScottEmbedding_apply_of_notMem hx, Set.mem_univ,
            iff_true]
          exact hp₀_mem.mp hp₀
      rw [hpre]
      exact isOpen_univ
    · by_cases hp₁ : p₁ ∈ W₀
      · have hpre : (fun x : X.obj ↦ canonicalScottEmbedding X x U) ⁻¹' W = (U : Set X.obj) := by
          ext x
          by_cases hx : x ∈ U
          · simp only [mem_preimage, canonicalScottEmbedding_apply_of_mem hx, SetLike.mem_coe, hx,
              iff_true]
            exact hp₁_mem.mp hp₁
          · simp only [mem_preimage, canonicalScottEmbedding_apply_of_notMem hx, SetLike.mem_coe,
              hx, iff_false]
            exact fun h ↦ hp₀ (hp₀_mem.mpr h)
        rw [hpre]
        exact U.isOpen
      · have hpre : (fun x : X.obj ↦ canonicalScottEmbedding X x U) ⁻¹' W = ∅ := by
          ext x
          by_cases hx : x ∈ U
          · simp only [mem_preimage, canonicalScottEmbedding_apply_of_mem hx, mem_empty_iff_false,
              iff_false]
            exact fun h ↦ hp₁ (hp₁_mem.mpr h)
          · simp only [mem_preimage, canonicalScottEmbedding_apply_of_notMem hx,
              mem_empty_iff_false, iff_false]
            exact fun h ↦ hp₀ (hp₀_mem.mpr h)
        rw [hpre]
        exact isOpen_empty
  refine Topology.IsEmbedding.mk ⟨?_⟩ hinj
  refine le_antisymm (continuous_iff_le_induced.mp hcont) fun W hW ↦ ?_
  let U : Opens X.obj := ⟨W, hW⟩
  let V : Set (ScottCube X) := (fun z : ScottCube X ↦ z U) ⁻¹' scottHalfOpen.{u}
  refine ⟨V, isOpen_scottHalfOpen.preimage (continuous_apply U), ?_⟩
  ext x
  change (1 / 2 : ℝ) < (WithScott.ofScott (canonicalScottEmbedding X x U).down).1 ↔ x ∈ U
  by_cases hx : x ∈ U
  · rw [canonicalScottEmbedding_apply_of_mem hx]
    simp only [WithScott.ofScott_toScott, hx, iff_true]
    norm_num
  · rw [canonicalScottEmbedding_apply_of_notMem hx]
    simp only [WithScott.ofScott_toScott, hx, iff_false]
    norm_num

private lemma scottCube_specializes_iff_le {X : T0TopCat.{u}} {y₁ y₂ : ScottCube X} :
    y₁ ⤳ y₂ ↔ y₂ ≤ y₁ := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h U ↦ ?_, fun hle W hW hy₂W ↦ ?_⟩
  · have hspU : y₁ U ⤳ y₂ U := (specializes_iff_forall_open.mpr h).map (continuous_apply U)
    exact scottUnitInterval_specializes_iff_le.mp hspU
  · have hsp : ∀ U, y₁ U ⤳ y₂ U := fun U ↦ scottUnitInterval_specializes_iff_le.mpr (hle U)
    exact (specializes_pi.mpr hsp).mem_open hW hy₂W

private noncomputable def puncturedScottApprox {X : T0TopCat.{u}} (p : ScottCube X)
    (U : Opens X.obj) (n : ℕ) : ScottCube X := by
  classical
  exact fun V ↦
    if V = U then
      let pu : ℝ := (WithScott.ofScott (p U).down).1
      have hpu0 : 0 ≤ pu := (WithScott.ofScott (p U).down).2.1
      have hpu1 : pu ≤ 1 := (WithScott.ofScott (p U).down).2.2
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      ULift.up (WithScott.toScott ⟨pu + (1 - pu) / ((n : ℝ) + 1),
        by linarith [div_nonneg (sub_nonneg.mpr hpu1) hn.le],
        by
          have hdiv : (1 - pu) / ((n : ℝ) + 1) ≤ 1 - pu :=
            div_le_self (sub_nonneg.mpr hpu1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith⟩)
    else p V

private lemma puncturedScottApprox_gt {X : T0TopCat.{u}} {p : ScottCube X} {U : Opens X.obj}
    (hpU : (WithScott.ofScott (p U).down).1 < 1) (n : ℕ) :
    p < puncturedScottApprox p U n := by
  classical
  refine lt_of_le_of_ne (fun V ↦ ?_) (fun heq ↦ ?_)
  · by_cases hVU : V = U
    · subst hVU
      simp only [puncturedScottApprox, ↓reduceIte]
      change (WithScott.ofScott (p V).down).1 ≤
        (WithScott.ofScott (p V).down).1 +
          (1 - (WithScott.ofScott (p V).down).1) / ((n : ℝ) + 1)
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [div_nonneg (sub_nonneg.mpr (WithScott.ofScott (p V).down).2.2) hn.le]
    · simp [puncturedScottApprox, hVU]
  · have hU := congrArg (fun f : ScottCube X ↦ (WithScott.ofScott (f U).down).1) heq
    simp only [puncturedScottApprox, ↓reduceIte, WithScott.ofScott_toScott] at hU
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos : 0 < (1 - (WithScott.ofScott (p U).down).1) / ((n : ℝ) + 1) :=
      div_pos (sub_pos.mpr hpU) hn
    linarith

private lemma le_of_forall_le_puncturedScottApprox {X : T0TopCat.{u}} {p y : ScottCube X}
    {U : Opens X.obj} (hpU : (WithScott.ofScott (p U).down).1 < 1)
    (hy : ∀ n : ℕ, y ≤ puncturedScottApprox p U n) :
    y ≤ p := by
  classical
  intro V
  by_cases hVU : V = U
  · subst hVU
    change (WithScott.ofScott (y V).down).1 ≤ (WithScott.ofScott (p V).down).1
    by_contra! hgt
    let pu : ℝ := (WithScott.ofScott (p V).down).1
    let yu : ℝ := (WithScott.ofScott (y V).down).1
    have hε : 0 < yu - pu := sub_pos.mpr hgt
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - pu) / (yu - pu))
    have hN1 : (1 - pu) / (yu - pu) < (N : ℝ) + 1 := lt_trans hN (by linarith)
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hdiv : (1 - pu) / ((N : ℝ) + 1) < yu - pu := by
      rw [div_lt_iff₀ hNpos]
      have hmul : 1 - pu < ((N : ℝ) + 1) * (yu - pu) := by
        have := (div_lt_iff₀ hε).mp hN1
        linarith
      linarith
    have hyN : yu ≤ pu + (1 - pu) / ((N : ℝ) + 1) := by
      have hle := hy N V
      simp only [puncturedScottApprox, ↓reduceIte] at hle
      exact hle
    linarith
  · have hle := hy 0 V
    simpa [puncturedScottApprox, hVU] using hle

/-- **Claim in Theorem 5.3**: For every $T_0$ space $X$ and every point $p \in Y =
I^{\mathcal{O}(X)}$, the punctured Scott cube $A_p = Y \setminus \{p\}$ endowed with the subspace
topology is $PF$-sober. -/
theorem isPFSoberSpace_puncturedScottCube (X : T0TopCat.{u}) (p : ScottCube X) :
    IsPFSoberSpace {z : ScottCube X // z ≠ p} := by
  rw [isPFSoberSpace_iff_forall_isIrreducible_cut]
  intro C hCcl hCirr
  refine Subset.antisymm (fun z hz ↦ ?_)
    (subset_lowerBounds_upperBounds (Specialization.ofEquiv ⁻¹' C))
  let a : {z : ScottCube X // z ≠ p} := Specialization.ofEquiv z
  change a ∈ C
  have hQS : QuasiSober (ScottCube X) := quasiSober_scottCube X
  obtain ⟨q, hq⟩ := @QuasiSober.sober (ScottCube X) _ hQS (closure (Subtype.val '' C))
    (hCirr.image Subtype.val continuous_subtype_val.continuousOn).closure isClosed_closure
  have hmemC_iff : ∀ b : {z : ScottCube X // z ≠ p}, b ∈ C ↔ (b : ScottCube X) ≤ q := by
    intro b
    have hsub_ind : Topology.IsInducing ((↑) : {z : ScottCube X | z ≠ p} → ScottCube X) :=
      Topology.IsInducing.subtypeVal
    have hb_cl : b ∈ closure C ↔ (b : ScottCube X) ∈ closure ((↑) '' C) := by
      rw [hsub_ind.closure_eq_preimage_closure_image (s := C)]
      rfl
    rw [← hCcl.closure_eq, hb_cl, ← hq.def, ← specializes_iff_mem_closure,
      scottCube_specializes_iff_le]
  have hsp_sub : ∀ b₁ b₂ : {z : ScottCube X // z ≠ p},
      b₁ ⤳ b₂ ↔ (b₂ : ScottCube X) ≤ (b₁ : ScottCube X) := by
    intro b₁ b₂
    rw [← Topology.IsEmbedding.subtypeVal.specializes_iff, scottCube_specializes_iff_le]
  by_cases hqp : q ≠ p
  · let q' : {z : ScottCube X // z ≠ p} := ⟨q, hqp⟩
    have hq'_ub : Specialization.toEquiv q' ∈ upperBounds (Specialization.ofEquiv ⁻¹' C) := by
      intro d hd
      have hdC : Specialization.ofEquiv d ∈ C := hd
      have hsp : q' ⤳ Specialization.ofEquiv d :=
        (hsp_sub q' (Specialization.ofEquiv d)).mpr ((hmemC_iff _).mp hdC)
      exact Specialization.ofEquiv_specializes_ofEquiv.mp hsp
    have hza : q' ⤳ a := Specialization.ofEquiv_specializes_ofEquiv.mp (hz hq'_ub)
    exact (hmemC_iff a).mpr ((hsp_sub q' a).mp hza)
  · push Not at hqp
    subst hqp
    by_cases htop : ∀ U : Opens X.obj, (WithScott.ofScott (q U).down).1 = 1
    · refine (hmemC_iff a).mpr fun U ↦ ?_
      change (WithScott.ofScott (a.1 U).down).1 ≤ (WithScott.ofScott (q U).down).1
      rw [htop U]
      exact (WithScott.ofScott (a.1 U).down).2.2
    · push Not at htop
      obtain ⟨U, hne1⟩ := htop
      have hpU : (WithScott.ofScott (q U).down).1 < 1 :=
        lt_of_le_of_ne (WithScott.ofScott (q U).down).2.2 hne1
      have ha_le_approx : ∀ n : ℕ, (a : ScottCube X) ≤ puncturedScottApprox q U n := by
        intro n
        have hgt : q < puncturedScottApprox q U n := puncturedScottApprox_gt hpU n
        let qn' : {z : ScottCube X // z ≠ q} := ⟨puncturedScottApprox q U n, ne_of_gt hgt⟩
        have hqn'_ub : Specialization.toEquiv qn' ∈ upperBounds (Specialization.ofEquiv ⁻¹' C) := by
          intro d hd
          let d' : {z : ScottCube X // z ≠ q} := Specialization.ofEquiv d
          have hle_q : (d' : ScottCube X) ≤ q := (hmemC_iff d').mp hd
          exact Specialization.ofEquiv_specializes_ofEquiv.mp
            ((hsp_sub qn' d').mpr (hle_q.trans (le_of_lt hgt)))
        exact (hsp_sub qn' a).mp (Specialization.ofEquiv_specializes_ofEquiv.mp (hz hqn'_ub))
      exact (hmemC_iff a).mpr (le_of_forall_le_puncturedScottApprox hpU ha_le_approx)

/-- **Theorem 5.3**: The reflective hull of $\mathbf{PFSOB}$ in $\mathbf{Top}_0$ (`T0TopCat.{u}`)
is all of $\mathbf{Top}_0$ (`⊤`). -/
theorem reflectiveHull_pfSober_eq_top : reflectiveHull pfSoberProperty.{u} = ⊤ := by
  rw [reflectiveHull_def]
  refine reflectiveHullT0_eq_top_of_contains fun X ↦ ?_
  let Y : T0TopCat.{u} := ⟨TopCat.of (ScottCube X), (t0Property_apply _).mpr inferInstance⟩
  refine ⟨Y, canonicalScottEmbedding X, ?_, isEmbedding_canonicalScottEmbedding X, fun p _ ↦ ?_⟩
  · exact (pfSoberProperty_apply Y).mpr (isPFSoberSpace_scottCube X)
  · exact (pfSoberProperty_apply _).mpr (isPFSoberSpace_puncturedScottCube X p)

end Theorem53

/-! ### Corollary 5.4: The Reflective Hull of $\mathbf{PFWF}$ in $\mathbf{Top}_0$ -/

/-- **Corollary 5.4**: The reflective hull of $\mathbf{PFWF}$ in $\mathbf{Top}_0$ (`T0TopCat.{u}`)
is all of $\mathbf{Top}_0$ (`⊤`). -/
theorem reflectiveHull_pfWellFiltered_eq_top : reflectiveHull pfWellFilteredProperty.{u} = ⊤ := by
  rw [reflectiveHull_def]
  exact le_antisymm le_top
    (reflectiveHull_pfSober_eq_top.{u} ▸
      reflectiveHullT0_mono pfSoberProperty_le_pfWellFilteredProperty.{u})

end Papers.arxiv_2610_21578
