module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07387.SelectionSemantics
public import Mathlib.Order.RelClasses
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.WellFounded

/-!
# World Well-Ordering and Induced Quotient Well-Ordering on Local Domains

This module formalizes the first half of Section 3 (`\label{sec:proof}`, lines 391–623) of
Kocurek, Walsh, and Weiss, *Stalnaker's logical problem of conditionals is unsolvable*
(`arXiv:2608.07387v1`), under standard Lean axioms:

- **Definition 8 & Lemma 3**: `worldLe` ($v \preceq_w u$) and
  `worldLt` ($v \prec_w u$) on `selAccSet F w`, with direct proofs of reflexivity, transitivity,
  antisymmetry, totality, well-foundedness, and `IsWellOrder (selAccSet F w) (worldLt F w)`.
- **Syntactic Formulas & Semantic Extensions (lines 491–511)**: `FAtom`, `AAtom`, `MAtom`,
  `NForm`, `ltForm`, `equivForm` (`occursFree` and `UsesOnlyPreds` `@[simp]` API), and
  `FProp`, `NwSet`, `domLt`, `domEquiv`.
- **Lemmas 4–6 & Corollary 2**: unique world witness `HasBarWorld` / `barWorld`, order
  correspondence, `nwSetoid`, quotient `NwQuot`, strict order `quotLt`, `isWellOrder_quotLt`,
  and canonical `LinearOrder` and `WellFoundedLT` instances on `NwQuot hF w`.
-/

public section

namespace Papers.arxiv_2608_07387

open ConditionalLogic

universe u v

/-! ### 1. Well-Ordering of Selection-Accessible Worlds -/

/-- Non-strict world comparison $v \preceq_w u$ on `selAccSet F w`, defined by
$v \in f(\{v, u\}, w)$. -/
def worldLe (F : SelectionFrame.{u, v}) (w : F.World) (v u : selAccSet F w) : Prop :=
  v.1 ∈ F.sel {v.1, u.1} w
theorem worldLe_def (F : SelectionFrame.{u, v}) (w : F.World) (v u : selAccSet F w) :
    worldLe F w v u = (v.1 ∈ F.sel {v.1, u.1} w) := by rfl
@[simp] theorem worldLe_iff {F : SelectionFrame.{u, v}} {w : F.World} {v u : selAccSet F w} :
    worldLe F w v u ↔ v.1 ∈ F.sel {v.1, u.1} w := by rfl

/-- Strict world comparison $v \prec_w u$ on `selAccSet F w`, defined by
$v \preceq_w u \land v \neq u$. -/
def worldLt (F : SelectionFrame.{u, v}) (w : F.World) (v u : selAccSet F w) : Prop :=
  worldLe F w v u ∧ v ≠ u
theorem worldLt_def (F : SelectionFrame.{u, v}) (w : F.World) (v u : selAccSet F w) :
    worldLt F w v u = (worldLe F w v u ∧ v ≠ u) := by rfl
section WorldOrder

variable {F : SelectionFrame.{u, v}}

@[simp] theorem worldLt_iff {w : F.World} {v u : selAccSet F w} :
    worldLt F w v u ↔ worldLe F w v u ∧ v ≠ u := by rfl

/-- For every selection-accessible world `v ∈ selAccSet F w` in a weakly Stalnakerian frame,
`F.sel {v} w = {v}`. -/
theorem sel_singleton_eq_of_mem_selAccSet (hF : F.IsWeaklyStalnakerian) {w : F.World}
    (v : selAccSet F w) : F.sel {v.1} w = {v.1} := by
  rcases F.isWeaklyStalnakerian_iff.mp hF with ⟨hsuc, _, _, huniq⟩
  rcases mem_selAccSet_iff.mp v.2 with ⟨P, hvP⟩
  have hsub : ({v.1} : Set F.World) ⊆ P :=
    Set.singleton_subset_iff.mpr (F.hasSuccess_iff.mp hsuc P w hvP)
  exact (sel_eq_of_subset_of_inter_nonempty hF hsub ⟨v.1, hvP, rfl⟩).trans
    (sel_eq_singleton_of_mem_sel huniq hvP)

/-- Reflexivity of `worldLe` on `selAccSet F w` in a weakly Stalnakerian frame. -/
theorem worldLe_refl (hF : F.IsWeaklyStalnakerian) {w : F.World} (v : selAccSet F w) :
    worldLe F w v v := by
  rw [worldLe_iff, Set.pair_eq_singleton, sel_singleton_eq_of_mem_selAccSet hF v]
  exact Set.mem_singleton v.1

/-- Transitivity of `worldLe` on `selAccSet F w` in a weakly Stalnakerian frame. -/
theorem worldLe_trans (hF : F.IsWeaklyStalnakerian) {w : F.World} {x y z : selAccSet F w}
    (hxy : worldLe F w x y) (hyz : worldLe F w y z) : worldLe F w x z := by
  rw [worldLe_iff] at hxy hyz ⊢
  have hsuc := (F.isWeaklyStalnakerian_iff.mp hF).1
  have hwla := hasWeakLimitAssumption_of_isWeaklyStalnakerian hF
  let T : Set F.World := {x.1, y.1, z.1}
  have hT_ne : (F.sel T w).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    Set.eq_empty_iff_forall_notMem.mp (F.hasWeakLimitAssumption_iff.mp hwla T {x.1, y.1} w hemp)
      x.1 ⟨Or.inl rfl, hxy⟩
  have hyz_sub : ({y.1, z.1} : Set F.World) ⊆ T := fun _ hu ↦ Or.inr hu
  have hxy_sub : ({x.1, y.1} : Set F.World) ⊆ T := by
    rintro _ (rfl | rfl); exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  have hxz_sub : ({x.1, z.1} : Set F.World) ⊆ T := by
    rintro _ (rfl | rfl); exacts [Or.inl rfl, Or.inr (Or.inr rfl)]
  have h_z_imp_y : z.1 ∈ F.sel T w → y.1 ∈ F.sel T w := fun hzT ↦
    sel_eq_of_subset_of_inter_nonempty hF hyz_sub ⟨z.1, hzT, Or.inr rfl⟩ ▸ hyz
  have h_y_imp_x : y.1 ∈ F.sel T w → x.1 ∈ F.sel T w := fun hyT ↦
    sel_eq_of_subset_of_inter_nonempty hF hxy_sub ⟨y.1, hyT, Or.inr rfl⟩ ▸ hxy
  rcases hT_ne with ⟨u, huT⟩
  have hxT : x.1 ∈ F.sel T w := by
    rcases F.hasSuccess_iff.mp hsuc T w huT with rfl | rfl | rfl
    exacts [huT, h_y_imp_x huT, h_y_imp_x (h_z_imp_y huT)]
  exact (sel_eq_of_subset_of_inter_nonempty hF hxz_sub ⟨x.1, hxT, Or.inl rfl⟩).symm ▸ hxT

/-- Antisymmetry of `worldLe` on `selAccSet F w` in a weakly Stalnakerian frame. -/
theorem worldLe_antisymm (hF : F.IsWeaklyStalnakerian) {w : F.World} {x y : selAccSet F w}
    (hxy : worldLe F w x y) (hyx : worldLe F w y x) : x = y := by
  rw [worldLe_iff] at hxy hyx; rw [Set.pair_comm] at hyx
  exact Subtype.ext
    (F.hasUniqueness_iff.mp (F.isWeaklyStalnakerian_iff.mp hF).2.2.2 {x.1, y.1} w hxy hyx)

/-- Totality of `worldLe` on `selAccSet F w` in a weakly Stalnakerian frame. -/
theorem worldLe_total (hF : F.IsWeaklyStalnakerian) {w : F.World} (x y : selAccSet F w) :
    worldLe F w x y ∨ worldLe F w y x := by
  have hsuc := (F.isWeaklyStalnakerian_iff.mp hF).1
  have hwla := hasWeakLimitAssumption_of_isWeaklyStalnakerian hF
  rcases mem_selAccSet_iff.mp x.2 with ⟨P, hxP⟩
  have hne : (F.sel {x.1, y.1} w).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    Set.eq_empty_iff_forall_notMem.mp (F.hasWeakLimitAssumption_iff.mp hwla {x.1, y.1} P w hemp)
      x.1 ⟨Or.inl rfl, hxP⟩
  rcases hne with ⟨u, hu⟩
  rcases F.hasSuccess_iff.mp hsuc {x.1, y.1} w hu with rfl | rfl
  · exact Or.inl hu
  · rw [Set.pair_comm] at hu; exact Or.inr hu

theorem worldLt_irrefl {w : F.World} (v : selAccSet F w) : ¬ worldLt F w v v := fun h ↦ h.2 rfl
theorem worldLt_asymm (hF : F.IsWeaklyStalnakerian) {w : F.World} {x y : selAccSet F w}
    (hxy : worldLt F w x y) : ¬ worldLt F w y x := fun hyx ↦ hxy.2 (worldLe_antisymm hF hxy.1 hyx.1)
theorem worldLt_trans (hF : F.IsWeaklyStalnakerian) {w : F.World} {x y z : selAccSet F w}
    (hxy : worldLt F w x y) (hyz : worldLt F w y z) : worldLt F w x z :=
  ⟨worldLe_trans hF hxy.1 hyz.1, fun hxz ↦ hyz.2 (worldLe_antisymm hF hyz.1 (hxz ▸ hxy.1))⟩

theorem worldLt_trichotomous (hF : F.IsWeaklyStalnakerian) {w : F.World} (x y : selAccSet F w) :
    worldLt F w x y ∨ x = y ∨ worldLt F w y x := by
  by_cases h : x = y
  · exact Or.inr (Or.inl h)
  · exact (worldLe_total hF x y).imp (fun hxy ↦ ⟨hxy, h⟩) (fun hyx ↦ Or.inr ⟨hyx, Ne.symm h⟩)

/-- Every nonempty subset of `selAccSet F w` has a `worldLe`-least element in a weakly
Stalnakerian frame. -/
theorem exists_worldLe_min_of_nonempty (hF : F.IsWeaklyStalnakerian) {w : F.World}
    {S : Set (selAccSet F w)} (hS : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, worldLe F w m y := by
  have hsuc := (F.isWeaklyStalnakerian_iff.mp hF).1
  have hwla := hasWeakLimitAssumption_of_isWeaklyStalnakerian hF
  let P : Set F.World := Subtype.val '' S
  rcases hS with ⟨v₀, hv₀⟩
  have hP_ne : (F.sel P w).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    Set.eq_empty_iff_forall_notMem.mp (inter_selAccSet_eq_empty_of_sel_eq_empty hwla hemp) v₀.1
      ⟨⟨v₀, hv₀, rfl⟩, v₀.2⟩
  rcases hP_ne with ⟨m₀, hm₀⟩
  rcases F.hasSuccess_iff.mp hsuc P w hm₀ with ⟨m, hmS, rfl⟩
  refine ⟨m, hmS, fun y hyS ↦ worldLe_iff.mpr ?_⟩
  have hsub : ({m.1, y.1} : Set F.World) ⊆ P := by
    rintro _ (rfl | rfl); exacts [⟨m, hmS, rfl⟩, ⟨y, hyS, rfl⟩]
  exact (sel_eq_of_subset_of_inter_nonempty hF hsub ⟨m.1, hm₀, Or.inl rfl⟩).symm ▸ hm₀

/-- Well-foundedness of `worldLt` on `selAccSet F w` in a weakly Stalnakerian frame. -/
theorem worldLt_wellFounded (hF : F.IsWeaklyStalnakerian) (w : F.World) :
    WellFounded (worldLt F w) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hS
  rcases exists_worldLe_min_of_nonempty hF hS with ⟨m, hmS, hmin⟩
  exact ⟨m, hmS, fun y hyS hlt ↦ hlt.2 (worldLe_antisymm hF hlt.1 (hmin y hyS))⟩

/-- `worldLt F w` is a strict partial order on `selAccSet F w` when `F` is weakly Stalnakerian. -/
theorem isStrictOrder_worldLt (hF : F.IsWeaklyStalnakerian) (w : F.World) :
    IsStrictOrder (selAccSet F w) (worldLt F w) where
  irrefl := worldLt_irrefl
  trans _ _ _ := worldLt_trans hF

/-- `worldLt F w` is a strict well-order on `selAccSet F w` when `F` is weakly Stalnakerian. -/
theorem isWellOrder_worldLt (hF : F.IsWeaklyStalnakerian) (w : F.World) :
    IsWellOrder (selAccSet F w) (worldLt F w) where
  trichotomous x y hxy hyx := (worldLt_trichotomous hF x y).resolve_left hxy |>.resolve_right hyx
  wf := worldLt_wellFounded hF w

end WorldOrder

/-! ### 2. Predicates, Syntactic Abbreviations, and Local-Domain Semantic Extensions -/

/-- Unary predicate atom $F(x) \coloneqq P^1_0(x)$. -/
def FAtom (x : ℕ) : CondFormula := .atom 1 0 (fun _ ↦ x)
theorem FAtom_def (x : ℕ) : FAtom x = .atom 1 0 (fun _ ↦ x) := by rfl
/-- Ternary addition predicate atom $A(x, y, z) \coloneqq P^3_0(x, y, z)$. -/
def AAtom (x y z : ℕ) : CondFormula := .atom 3 0 ![x, y, z]
theorem AAtom_def (x y z : ℕ) : AAtom x y z = .atom 3 0 ![x, y, z] := by rfl
/-- Ternary multiplication predicate atom $M(x, y, z) \coloneqq P^3_1(x, y, z)$. -/
def MAtom (x y z : ℕ) : CondFormula := .atom 3 1 ![x, y, z]
theorem MAtom_def (x y z : ℕ) : MAtom x y z = .atom 3 1 ![x, y, z] := by rfl
/-- Syntactic domain predicate $N(x) \coloneqq \Diamond F(x)$. -/
def NForm (x : ℕ) : CondFormula := (FAtom x).dia
theorem NForm_def (x : ℕ) : NForm x = (FAtom x).dia := by rfl

/-- Syntactic strict-order abbreviation
$x < y \coloneqq N(x) \land (N(y) \land ((F(x) \lor F(y)) > \neg F(y)))$. -/
def ltForm (x y : ℕ) : CondFormula :=
  (NForm x).and ((NForm y).and (((FAtom x).or (FAtom y)).cond (FAtom y).neg))
theorem ltForm_def (x y : ℕ) :
    ltForm x y = (NForm x).and ((NForm y).and (((FAtom x).or (FAtom y)).cond (FAtom y).neg)) := by
  rfl

/-- Syntactic equivalence abbreviation
$x \equiv y \coloneqq N(x) \land (N(y) \land ((F(x) \lor F(y)) > (F(x) \land F(y))))$. -/
def equivForm (x y : ℕ) : CondFormula :=
  (NForm x).and ((NForm y).and (((FAtom x).or (FAtom y)).cond ((FAtom x).and (FAtom y))))
theorem equivForm_def (x y : ℕ) : equivForm x y =
    (NForm x).and ((NForm y).and (((FAtom x).or (FAtom y)).cond ((FAtom x).and (FAtom y)))) := by
  rfl

@[simp] theorem occursFree_FAtom (x v : ℕ) : (FAtom x).occursFree v = (x == v) := by
  rw [FAtom_def, CondFormula.occursFree_atom]; simp
@[simp] theorem occursFree_AAtom (x y z v : ℕ) :
    (AAtom x y z).occursFree v = ((x == v) || (y == v) || (z == v)) := by
  rw [AAtom_def, CondFormula.occursFree_atom]; simp [Bool.or_assoc]
@[simp] theorem occursFree_MAtom (x y z v : ℕ) :
    (MAtom x y z).occursFree v = ((x == v) || (y == v) || (z == v)) := by
  rw [MAtom_def, CondFormula.occursFree_atom]; simp [Bool.or_assoc]
@[simp] theorem occursFree_NForm (x v : ℕ) : (NForm x).occursFree v = (x == v) := by
  rw [NForm_def, CondFormula.occursFree_dia, occursFree_FAtom]
@[simp] theorem occursFree_ltForm (x y v : ℕ) :
    (ltForm x y).occursFree v = ((x == v) || (y == v)) := by
  rw [ltForm_def]
  simp only [CondFormula.occursFree_and, CondFormula.occursFree_cond, CondFormula.occursFree_or,
    CondFormula.occursFree_neg, occursFree_NForm, occursFree_FAtom]
  cases (x == v) <;> cases (y == v) <;> rfl
@[simp] theorem occursFree_equivForm (x y v : ℕ) :
    (equivForm x y).occursFree v = ((x == v) || (y == v)) := by
  rw [equivForm_def]
  simp only [CondFormula.occursFree_and, CondFormula.occursFree_cond, CondFormula.occursFree_or,
    occursFree_NForm, occursFree_FAtom]
  cases (x == v) <;> cases (y == v) <;> rfl

@[simp] theorem usesOnlyPreds_FAtom (x : ℕ) (S : Set (ℕ × ℕ)) :
    (FAtom x).UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [FAtom_def, CondFormula.usesOnlyPreds_atom]
@[simp] theorem usesOnlyPreds_AAtom (x y z : ℕ) (S : Set (ℕ × ℕ)) :
    (AAtom x y z).UsesOnlyPreds S ↔ (3, 0) ∈ S := by rw [AAtom_def, CondFormula.usesOnlyPreds_atom]
@[simp] theorem usesOnlyPreds_MAtom (x y z : ℕ) (S : Set (ℕ × ℕ)) :
    (MAtom x y z).UsesOnlyPreds S ↔ (3, 1) ∈ S := by rw [MAtom_def, CondFormula.usesOnlyPreds_atom]
@[simp] theorem usesOnlyPreds_NForm (x : ℕ) (S : Set (ℕ × ℕ)) :
    (NForm x).UsesOnlyPreds S ↔ (1, 0) ∈ S := by
  rw [NForm_def, CondFormula.usesOnlyPreds_dia, usesOnlyPreds_FAtom, and_self]
@[simp] theorem usesOnlyPreds_ltForm (x y : ℕ) (S : Set (ℕ × ℕ)) :
    (ltForm x y).UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [ltForm_def]; simp
@[simp] theorem usesOnlyPreds_equivForm (x y : ℕ) (S : Set (ℕ × ℕ)) :
    (equivForm x y).UsesOnlyPreds S ↔ (1, 0) ∈ S := by rw [equivForm_def]; simp

/-- The proposition $[F(a)] = \{v \in W \mid \langle a \rangle \in I(F, v)\}$ associated with an
element `a : M.frame.Domain`. -/
def FProp (M : SelectionStructure.{u, v}) (a : M.frame.Domain) : Set M.frame.World :=
  {v | (fun _ : Fin 1 ↦ a) ∈ M.interp 1 0 v}
theorem FProp_def (M : SelectionStructure.{u, v}) (a : M.frame.Domain) :
    FProp M a = {v | (fun _ : Fin 1 ↦ a) ∈ M.interp 1 0 v} := by rfl
@[simp] theorem mem_FProp_iff {M : SelectionStructure.{u, v}} {a : M.frame.Domain}
    {v : M.frame.World} : v ∈ FProp M a ↔ (fun _ : Fin 1 ↦ a) ∈ M.interp 1 0 v := by rfl

@[simp] theorem satisfies_FAtom (M : SelectionStructure.{u, v}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (x : ℕ) : (FAtom x).Satisfies M w g ↔ w ∈ FProp M (g x) := by
  rw [FAtom_def, CondFormula.satisfies_atom, mem_FProp_iff]
@[simp] theorem truthSet_FAtom (M : SelectionStructure.{u, v}) (g : ℕ → M.frame.Domain) (x : ℕ) :
    (FAtom x).truthSet M g = FProp M (g x) :=
  Set.ext fun v ↦ (CondFormula.mem_truthSet_iff M v g _).trans (satisfies_FAtom M v g x)

private theorem map_vec3_eq {D : Type v} (g : ℕ → D) (x y z : ℕ) :
    (fun i : Fin 3 ↦ g (![x, y, z] i)) = ![g x, g y, g z] := by
  funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

@[simp] theorem satisfies_AAtom (M : SelectionStructure.{u, v}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (x y z : ℕ) :
    (AAtom x y z).Satisfies M w g ↔ ![g x, g y, g z] ∈ M.interp 3 0 w := by
  rw [AAtom_def, CondFormula.satisfies_atom, map_vec3_eq]
@[simp] theorem satisfies_MAtom (M : SelectionStructure.{u, v}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (x y z : ℕ) :
    (MAtom x y z).Satisfies M w g ↔ ![g x, g y, g z] ∈ M.interp 3 1 w := by
  rw [MAtom_def, CondFormula.satisfies_atom, map_vec3_eq]
@[simp] theorem satisfies_NForm (M : SelectionStructure.{u, v}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (x : ℕ) :
    (NForm x).Satisfies M w g ↔ (M.frame.sel (FProp M (g x)) w).Nonempty := by
  rw [NForm_def, CondFormula.satisfies_dia, truthSet_FAtom]

theorem satisfies_ltForm (M : SelectionStructure.{u, v}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (x y : ℕ) :
    (ltForm x y).Satisfies M w g ↔
      (M.frame.sel (FProp M (g x)) w).Nonempty ∧ (M.frame.sel (FProp M (g y)) w).Nonempty ∧
        M.frame.sel (FProp M (g x) ∪ FProp M (g y)) w ⊆ (FProp M (g y))ᶜ := by
  rw [ltForm_def]
  simp only [CondFormula.satisfies_and, CondFormula.satisfies_cond, CondFormula.truthSet_or,
    CondFormula.truthSet_neg, satisfies_NForm, truthSet_FAtom]

theorem satisfies_equivForm (M : SelectionStructure.{u, v}) (w : M.frame.World)
    (g : ℕ → M.frame.Domain) (x y : ℕ) :
    (equivForm x y).Satisfies M w g ↔
      (M.frame.sel (FProp M (g x)) w).Nonempty ∧ (M.frame.sel (FProp M (g y)) w).Nonempty ∧
        M.frame.sel (FProp M (g x) ∪ FProp M (g y)) w ⊆ FProp M (g x) ∩ FProp M (g y) := by
  rw [equivForm_def]
  simp only [CondFormula.satisfies_and, CondFormula.satisfies_cond, CondFormula.truthSet_or,
    CondFormula.truthSet_and, satisfies_NForm, truthSet_FAtom]

/-- Semantic extension $N_w = \{a \in d(w) \mid \mathcal{M}, w \Vdash N(a)\}$ at world `w`. -/
def NwSet (M : SelectionStructure.{u, v}) (w : M.frame.World) : Set M.frame.Domain :=
  {a ∈ M.frame.localDomain w | (M.frame.sel (FProp M a) w).Nonempty}
theorem NwSet_def (M : SelectionStructure.{u, v}) (w : M.frame.World) :
    NwSet M w = {a ∈ M.frame.localDomain w | (M.frame.sel (FProp M a) w).Nonempty} := by rfl
theorem NwSet_subset_localDomain (M : SelectionStructure.{u, v}) (w : M.frame.World) :
    NwSet M w ⊆ M.frame.localDomain w := fun _ ha ↦ ha.1

/-- Semantic strict-order relation $<_w$ on `M.frame.Domain`, restricted to `M.frame.localDomain w`
and defined by universal assignment satisfaction of `ltForm 0 1` under `0 ↦ a, 1 ↦ b`. -/
def domLt (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : M.frame.Domain) : Prop :=
  a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
    ∀ g : ℕ → M.frame.Domain,
      (ltForm 0 1).Satisfies M w (Function.update (Function.update g 0 a) 1 b)
theorem domLt_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : M.frame.Domain) :
    domLt M w a b = (a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
      ∀ g : ℕ → M.frame.Domain,
        (ltForm 0 1).Satisfies M w (Function.update (Function.update g 0 a) 1 b)) := by rfl

/-- Semantic equivalence relation $\equiv_w$ on `M.frame.Domain`, restricted to
`M.frame.localDomain w` and defined by universal assignment satisfaction of `equivForm 0 1`
under `0 ↦ a, 1 ↦ b`. -/
def domEquiv (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : M.frame.Domain) : Prop :=
  a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
    ∀ g : ℕ → M.frame.Domain,
      (equivForm 0 1).Satisfies M w (Function.update (Function.update g 0 a) 1 b)
theorem domEquiv_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : M.frame.Domain) :
    domEquiv M w a b = (a ∈ M.frame.localDomain w ∧ b ∈ M.frame.localDomain w ∧
      ∀ g : ℕ → M.frame.Domain,
        (equivForm 0 1).Satisfies M w (Function.update (Function.update g 0 a) 1 b)) := by rfl

/-- Definedness predicate for $\bar{a}$: there is a unique world `v` with
`M.frame.sel (FProp M a) w = {v}`. -/
def HasBarWorld (M : SelectionStructure.{u, v}) (w : M.frame.World) (a : M.frame.Domain) : Prop :=
  ∃! v : M.frame.World, M.frame.sel (FProp M a) w = {v}
theorem hasBarWorld_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a : M.frame.Domain) :
    HasBarWorld M w a = ∃! v : M.frame.World, M.frame.sel (FProp M a) w = {v} := by rfl

/-- Restriction of `domLt M w` to the subtype `NwSet M w`. -/
def nwLt (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : NwSet M w) : Prop :=
  domLt M w a.1 b.1
theorem nwLt_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : NwSet M w) :
    nwLt M w a b = domLt M w a.1 b.1 := by rfl
/-- Restriction of `domEquiv M w` to the subtype `NwSet M w`. -/
def nwEquiv (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : NwSet M w) : Prop :=
  domEquiv M w a.1 b.1
theorem nwEquiv_def (M : SelectionStructure.{u, v}) (w : M.frame.World) (a b : NwSet M w) :
    nwEquiv M w a b = domEquiv M w a.1 b.1 := by rfl

section DomainAndQuotientOrders

variable {M : SelectionStructure.{u, v}}

@[simp] theorem mem_NwSet_iff {w : M.frame.World} {a : M.frame.Domain} :
    a ∈ NwSet M w ↔ a ∈ M.frame.localDomain w ∧ (M.frame.sel (FProp M a) w).Nonempty := by rfl

/-- Characterization of `NwSet M w` by universal variable-assignment satisfaction of `NForm 0`. -/
theorem mem_NwSet_iff_worldSatisfies {w : M.frame.World} {a : M.frame.Domain} :
    a ∈ NwSet M w ↔ a ∈ M.frame.localDomain w ∧
      ∀ g : ℕ → M.frame.Domain, (NForm 0).Satisfies M w (Function.update g 0 a) := by
  rw [mem_NwSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hne g ↦ by simpa using hne, fun h ↦ ?_⟩
  simpa using h (fun _ ↦ M.frame.nonemptyDomain.some)

theorem satisfies_NForm_iff_mem_NwSet {w : M.frame.World} {g : ℕ → M.frame.Domain} {x : ℕ}
    (hx : g x ∈ M.frame.localDomain w) : (NForm x).Satisfies M w g ↔ g x ∈ NwSet M w := by
  rw [satisfies_NForm, mem_NwSet_iff]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

@[simp] theorem domLt_iff {w : M.frame.World} {a b : M.frame.Domain} :
    domLt M w a b ↔ a ∈ NwSet M w ∧ b ∈ NwSet M w ∧
      M.frame.sel (FProp M a ∪ FProp M b) w ⊆ (FProp M b)ᶜ := by
  rw [domLt_def, mem_NwSet_iff, mem_NwSet_iff]; have h01 : (0 : ℕ) ≠ 1 := by decide
  constructor
  · rintro ⟨ha, hb, hall⟩
    have h₀ := (satisfies_ltForm M w _ 0 1).mp (hall (fun _ ↦ M.frame.nonemptyDomain.some))
    simp only [Function.update_self, Function.update_of_ne h01] at h₀
    exact ⟨⟨ha, h₀.1⟩, ⟨hb, h₀.2.1⟩, h₀.2.2⟩
  · rintro ⟨⟨ha, hnea⟩, ⟨hb, hneb⟩, hsub⟩
    refine ⟨ha, hb, fun g ↦ (satisfies_ltForm M w _ 0 1).mpr ?_⟩
    simp only [Function.update_self, Function.update_of_ne h01]; exact ⟨hnea, hneb, hsub⟩

theorem domLt.left_mem_NwSet {w : M.frame.World} {a b : M.frame.Domain} (h : domLt M w a b) :
    a ∈ NwSet M w := (domLt_iff.mp h).1
theorem domLt.right_mem_NwSet {w : M.frame.World} {a b : M.frame.Domain} (h : domLt M w a b) :
    b ∈ NwSet M w := (domLt_iff.mp h).2.1
theorem domLt.left_mem_localDomain {w : M.frame.World} {a b : M.frame.Domain} (h : domLt M w a b) :
    a ∈ M.frame.localDomain w := h.left_mem_NwSet.1
theorem domLt.right_mem_localDomain {w : M.frame.World} {a b : M.frame.Domain} (h : domLt M w a b) :
    b ∈ M.frame.localDomain w := h.right_mem_NwSet.1
theorem satisfies_ltForm_iff_domLt {w : M.frame.World} {g : ℕ → M.frame.Domain} {x y : ℕ}
    (hx : g x ∈ M.frame.localDomain w) (hy : g y ∈ M.frame.localDomain w) :
    (ltForm x y).Satisfies M w g ↔ domLt M w (g x) (g y) := by
  rw [satisfies_ltForm, domLt_iff, mem_NwSet_iff, mem_NwSet_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩, h₃⟩, fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[simp] theorem domEquiv_iff {w : M.frame.World} {a b : M.frame.Domain} :
    domEquiv M w a b ↔ a ∈ NwSet M w ∧ b ∈ NwSet M w ∧
      M.frame.sel (FProp M a ∪ FProp M b) w ⊆ FProp M a ∩ FProp M b := by
  rw [domEquiv_def, mem_NwSet_iff, mem_NwSet_iff]; have h01 : (0 : ℕ) ≠ 1 := by decide
  constructor
  · rintro ⟨ha, hb, hall⟩
    have h₀ := (satisfies_equivForm M w _ 0 1).mp (hall (fun _ ↦ M.frame.nonemptyDomain.some))
    simp only [Function.update_self, Function.update_of_ne h01] at h₀
    exact ⟨⟨ha, h₀.1⟩, ⟨hb, h₀.2.1⟩, h₀.2.2⟩
  · rintro ⟨⟨ha, hnea⟩, ⟨hb, hneb⟩, hsub⟩
    refine ⟨ha, hb, fun g ↦ (satisfies_equivForm M w _ 0 1).mpr ?_⟩
    simp only [Function.update_self, Function.update_of_ne h01]; exact ⟨hnea, hneb, hsub⟩

theorem domEquiv.left_mem_NwSet {w : M.frame.World} {a b : M.frame.Domain} (h : domEquiv M w a b) :
    a ∈ NwSet M w := (domEquiv_iff.mp h).1
theorem domEquiv.right_mem_NwSet {w : M.frame.World} {a b : M.frame.Domain} (h : domEquiv M w a b) :
    b ∈ NwSet M w := (domEquiv_iff.mp h).2.1
theorem domEquiv.left_mem_localDomain {w : M.frame.World} {a b : M.frame.Domain}
    (h : domEquiv M w a b) : a ∈ M.frame.localDomain w := h.left_mem_NwSet.1
theorem domEquiv.right_mem_localDomain {w : M.frame.World} {a b : M.frame.Domain}
    (h : domEquiv M w a b) : b ∈ M.frame.localDomain w := h.right_mem_NwSet.1
theorem satisfies_equivForm_iff_domEquiv {w : M.frame.World} {g : ℕ → M.frame.Domain} {x y : ℕ}
    (hx : g x ∈ M.frame.localDomain w) (hy : g y ∈ M.frame.localDomain w) :
    (equivForm x y).Satisfies M w g ↔ domEquiv M w (g x) (g y) := by
  rw [satisfies_equivForm, domEquiv_iff, mem_NwSet_iff, mem_NwSet_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩, h₃⟩, fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-! ### 3. Unique World Witnesses and Order Correspondence on `NwSet` -/

@[simp] theorem hasBarWorld_iff {w : M.frame.World} {a : M.frame.Domain} :
    HasBarWorld M w a ↔ ∃! v : M.frame.World, M.frame.sel (FProp M a) w = {v} := by rfl

/-- For any `a ∈ M.frame.localDomain w` in a weakly Stalnakerian model, $\bar{a}$ is defined iff
`a ∈ NwSet M w`. -/
theorem hasBarWorld_iff_mem_NwSet (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    {a : M.frame.Domain} (ha : a ∈ M.frame.localDomain w) : HasBarWorld M w a ↔ a ∈ NwSet M w := by
  have huniq := (M.frame.isWeaklyStalnakerian_iff.mp hF).2.2.2
  rw [hasBarWorld_iff, mem_NwSet_iff]
  refine ⟨fun ⟨v, hv, _⟩ ↦ ⟨ha, v, by rw [hv]; exact Set.mem_singleton v⟩, fun ⟨_, v, hv⟩ ↦ ?_⟩
  have hv_eq : M.frame.sel (FProp M a) w = {v} := sel_eq_singleton_of_mem_sel huniq hv
  exact ⟨v, hv_eq, fun u hu ↦ Set.singleton_eq_singleton_iff.mp (hu.symm.trans hv_eq)⟩

/-- The unique selection-accessible world $\bar{a} \in R_f(w)$ satisfying
`M.frame.sel (FProp M a.1) w = {barWorld hF w a}` for `a : NwSet M w`. -/
noncomputable def barWorld (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a : NwSet M w) : selAccSet M.frame w :=
  let hex := (hasBarWorld_iff.mp ((hasBarWorld_iff_mem_NwSet hF w a.2.1).mpr a.2)).exists
  ⟨hex.choose,
    mem_selAccSet_iff.mpr ⟨FProp M a.1, (Set.ext_iff.mp hex.choose_spec hex.choose).mpr rfl⟩⟩

theorem sel_FProp_eq_singleton_barWorld (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a : NwSet M w) : M.frame.sel (FProp M a.1) w = {(barWorld hF w a).1} :=
  (hasBarWorld_iff.mp ((hasBarWorld_iff_mem_NwSet hF w a.2.1).mpr a.2)).exists.choose_spec
theorem barWorld_mem_sel_FProp (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a : NwSet M w) : (barWorld hF w a).1 ∈ M.frame.sel (FProp M a.1) w := by
  rw [sel_FProp_eq_singleton_barWorld hF w a]; exact Set.mem_singleton _
theorem barWorld_mem_FProp (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a : NwSet M w) : (barWorld hF w a).1 ∈ FProp M a.1 :=
  M.frame.hasSuccess_iff.mp (M.frame.isWeaklyStalnakerian_iff.mp hF).1 (FProp M a.1) w
    (barWorld_mem_sel_FProp hF w a)

private theorem sel_union_FProp_nonempty (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) : (M.frame.sel (FProp M a.1 ∪ FProp M b.1) w).Nonempty := by
  have hwla := hasWeakLimitAssumption_of_isWeaklyStalnakerian hF
  refine Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
  have hinter := M.frame.hasWeakLimitAssumption_iff.mp hwla
    (FProp M a.1 ∪ FProp M b.1) (FProp M a.1) w hemp
  exact Set.eq_empty_iff_forall_notMem.mp hinter (barWorld hF w a).1
    ⟨Or.inl (barWorld_mem_FProp hF w a), barWorld_mem_sel_FProp hF w a⟩

/-- Order correspondence between `domLt` on `NwSet M w` and `worldLt` on `selAccSet M.frame w`:
for `a, b : NwSet M w`, $a <_w b \iff \bar{a} \prec_w \bar{b}$. -/
theorem domLt_iff_barWorld_lt (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) :
    domLt M w a.1 b.1 ↔ worldLt M.frame w (barWorld hF w a) (barWorld hF w b) := by
  have hsuc := (M.frame.isWeaklyStalnakerian_iff.mp hF).1
  have huniq := (M.frame.isWeaklyStalnakerian_iff.mp hF).2.2.2
  let Pab : Set M.frame.World := FProp M a.1 ∪ FProp M b.1
  let Q : Set M.frame.World := {(barWorld hF w a).1, (barWorld hF w b).1}
  have hQ_sub : Q ⊆ Pab := by
    rintro _ (rfl | rfl)
    exacts [Or.inl (barWorld_mem_FProp hF w a), Or.inr (barWorld_mem_FProp hF w b)]
  constructor
  · intro hab
    have hsub_compl : M.frame.sel Pab w ⊆ (FProp M b.1)ᶜ := (domLt_iff.mp hab).2.2
    have hsub_a : M.frame.sel Pab w ⊆ FProp M a.1 := fun u hu ↦
      (M.frame.hasSuccess_iff.mp hsuc Pab w hu).resolve_right (hsub_compl hu)
    rcases sel_union_FProp_nonempty hF w a b with ⟨u₀, hu₀⟩
    have heq_a : M.frame.sel Pab w = {(barWorld hF w a).1} :=
      (sel_eq_of_subset_of_inter_nonempty hF Set.subset_union_left ⟨u₀, hu₀, hsub_a hu₀⟩).symm.trans
        (sel_FProp_eq_singleton_barWorld hF w a)
    have hbara_Pab : (barWorld hF w a).1 ∈ M.frame.sel Pab w := by
      rw [heq_a]; exact Set.mem_singleton _
    have heq_Q : M.frame.sel Q w = {(barWorld hF w a).1} :=
      (sel_eq_of_subset_of_inter_nonempty hF hQ_sub
        ⟨(barWorld hF w a).1, hbara_Pab, Or.inl rfl⟩).trans heq_a
    have hwle : worldLe M.frame w (barWorld hF w a) (barWorld hF w b) := by
      rw [worldLe_iff]; change (barWorld hF w a).1 ∈ M.frame.sel Q w
      rw [heq_Q]; exact Set.mem_singleton _
    exact ⟨hwle, fun heq_bar ↦
      hsub_compl hbara_Pab (congrArg Subtype.val heq_bar ▸ barWorld_mem_FProp hF w b)⟩
  · rintro ⟨hle, hne⟩
    have hQ_eq : M.frame.sel Q w = {(barWorld hF w a).1} := sel_eq_singleton_of_mem_sel huniq hle
    refine domLt_iff.mpr ⟨a.2, b.2, fun u hu hub ↦ ?_⟩
    have heq_b : M.frame.sel Pab w = {(barWorld hF w b).1} :=
      (sel_eq_of_subset_of_inter_nonempty hF Set.subset_union_right ⟨u, hu, hub⟩).symm.trans
        (sel_FProp_eq_singleton_barWorld hF w b)
    have hbarb_Pab : (barWorld hF w b).1 ∈ M.frame.sel Pab w := by
      rw [heq_b]; exact Set.mem_singleton _
    have heq_Q : M.frame.sel Q w = M.frame.sel Pab w :=
      sel_eq_of_subset_of_inter_nonempty hF hQ_sub ⟨(barWorld hF w b).1, hbarb_Pab, Or.inr rfl⟩
    rw [hQ_eq, heq_b] at heq_Q
    exact hne (Subtype.ext (Set.singleton_eq_singleton_iff.mp heq_Q))

/-- Equivalence correspondence between `domEquiv` on `NwSet M w` and equality of `barWorld`:
for `a, b : NwSet M w`, $a \equiv_w b \iff \bar{a} = \bar{b}$. -/
theorem domEquiv_iff_barWorld_eq (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) : domEquiv M w a.1 b.1 ↔ barWorld hF w a = barWorld hF w b := by
  rcases M.frame.isWeaklyStalnakerian_iff.mp hF with ⟨hsuc, _, hunif, _⟩
  let Pab : Set M.frame.World := FProp M a.1 ∪ FProp M b.1
  constructor
  · intro hab
    have hsub : M.frame.sel Pab w ⊆ FProp M a.1 ∩ FProp M b.1 := (domEquiv_iff.mp hab).2.2
    have heq_a : M.frame.sel Pab w = {(barWorld hF w a).1} :=
      (M.frame.hasUniformity_iff.mp hunif Pab (FProp M a.1) w (fun _ hu ↦ (hsub hu).1)
        ((M.frame.hasSuccess_iff.mp hsuc (FProp M a.1) w).trans Set.subset_union_left)).trans
        (sel_FProp_eq_singleton_barWorld hF w a)
    have heq_b : M.frame.sel Pab w = {(barWorld hF w b).1} :=
      (M.frame.hasUniformity_iff.mp hunif Pab (FProp M b.1) w (fun _ hu ↦ (hsub hu).2)
        ((M.frame.hasSuccess_iff.mp hsuc (FProp M b.1) w).trans Set.subset_union_right)).trans
        (sel_FProp_eq_singleton_barWorld hF w b)
    exact Subtype.ext (Set.singleton_eq_singleton_iff.mp (heq_a.symm.trans heq_b))
  · intro heq
    have hsel_eq : M.frame.sel (FProp M a.1) w = M.frame.sel (FProp M b.1) w := by
      rw [sel_FProp_eq_singleton_barWorld hF w a, sel_FProp_eq_singleton_barWorld hF w b, heq]
    rcases sel_union_FProp_nonempty hF w a b with ⟨v, hv⟩
    have hPab_eq : M.frame.sel Pab w = M.frame.sel (FProp M a.1) w := by
      rcases M.frame.hasSuccess_iff.mp hsuc Pab w hv with hva | hvb
      · exact (sel_eq_of_subset_of_inter_nonempty hF Set.subset_union_left ⟨v, hv, hva⟩).symm
      · exact (sel_eq_of_subset_of_inter_nonempty hF Set.subset_union_right
          ⟨v, hv, hvb⟩).symm.trans hsel_eq.symm
    refine domEquiv_iff.mpr ⟨a.2, b.2, fun u hu ↦ ?_⟩
    have hua : u ∈ M.frame.sel (FProp M a.1) w := hPab_eq ▸ hu
    exact ⟨M.frame.hasSuccess_iff.mp hsuc (FProp M a.1) w hua,
      M.frame.hasSuccess_iff.mp hsuc (FProp M b.1) w (hsel_eq ▸ hua)⟩

/-! ### 4. Induced Strict Partial Order and Equivalence Relation on `NwSet` -/

@[simp] theorem nwLt_iff {w : M.frame.World} {a b : NwSet M w} :
    nwLt M w a b ↔ domLt M w a.1 b.1 := by rfl
@[simp] theorem nwEquiv_iff {w : M.frame.World} {a b : NwSet M w} :
    nwEquiv M w a b ↔ domEquiv M w a.1 b.1 := by rfl

theorem domLt_irrefl (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World} (a : M.frame.Domain) :
    ¬ domLt M w a a := fun h ↦
  worldLt_irrefl (barWorld hF w ⟨a, h.left_mem_NwSet⟩)
    ((domLt_iff_barWorld_lt hF w ⟨a, h.left_mem_NwSet⟩ ⟨a, h.left_mem_NwSet⟩).mp h)
theorem domLt_trans (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    {a b c : M.frame.Domain} (hab : domLt M w a b) (hbc : domLt M w b c) : domLt M w a c :=
  (domLt_iff_barWorld_lt hF w ⟨a, hab.left_mem_NwSet⟩ ⟨c, hbc.right_mem_NwSet⟩).mpr
    (worldLt_trans hF
      ((domLt_iff_barWorld_lt hF w ⟨a, hab.left_mem_NwSet⟩ ⟨b, hab.right_mem_NwSet⟩).mp hab)
      ((domLt_iff_barWorld_lt hF w ⟨b, hab.right_mem_NwSet⟩ ⟨c, hbc.right_mem_NwSet⟩).mp hbc))
theorem domLt_asymm (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World} {a b : M.frame.Domain}
    (hab : domLt M w a b) : ¬ domLt M w b a := fun hba ↦ domLt_irrefl hF a (domLt_trans hF hab hba)

/-- `nwLt M w` is a strict partial order on `NwSet M w` in any weakly Stalnakerian model. -/
theorem isStrictOrder_nwLt (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    IsStrictOrder (NwSet M w) (nwLt M w) where
  irrefl a := domLt_irrefl hF a.1
  trans _ _ _ := domLt_trans hF

theorem domEquiv_refl (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    {a : M.frame.Domain} (ha : a ∈ NwSet M w) : domEquiv M w a a :=
  (domEquiv_iff_barWorld_eq hF w ⟨a, ha⟩ ⟨a, ha⟩).mpr rfl
theorem domEquiv_symm (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    {a b : M.frame.Domain} (hab : domEquiv M w a b) : domEquiv M w b a :=
  (domEquiv_iff_barWorld_eq hF w ⟨b, hab.right_mem_NwSet⟩ ⟨a, hab.left_mem_NwSet⟩).mpr
    ((domEquiv_iff_barWorld_eq hF w ⟨a, hab.left_mem_NwSet⟩ ⟨b, hab.right_mem_NwSet⟩).mp hab).symm
theorem domEquiv_trans (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    {a b c : M.frame.Domain} (hab : domEquiv M w a b) (hbc : domEquiv M w b c) :
    domEquiv M w a c :=
  (domEquiv_iff_barWorld_eq hF w ⟨a, hab.left_mem_NwSet⟩ ⟨c, hbc.right_mem_NwSet⟩).mpr
    (((domEquiv_iff_barWorld_eq hF w ⟨a, hab.left_mem_NwSet⟩ ⟨b, hab.right_mem_NwSet⟩).mp hab).trans
      ((domEquiv_iff_barWorld_eq hF w ⟨b, hab.right_mem_NwSet⟩ ⟨c, hbc.right_mem_NwSet⟩).mp hbc))

/-- `nwEquiv M w` is an equivalence relation on `NwSet M w` in any weakly Stalnakerian model. -/
theorem nwEquiv_equivalence (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    Equivalence (nwEquiv M w) where
  refl a := domEquiv_refl hF a.2
  symm := domEquiv_symm hF
  trans := domEquiv_trans hF

/-- Setoid packaging `nwEquiv M w` on `NwSet M w` for a weakly Stalnakerian model. -/
def nwSetoid (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) : Setoid (NwSet M w) :=
  ⟨nwEquiv M w, nwEquiv_equivalence hF w⟩

/-- Incomparability under `domLt` on `NwSet M w` implies `domEquiv`. -/
theorem domEquiv_of_not_domLt (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    (a b : NwSet M w) (hab : ¬ domLt M w a.1 b.1) (hba : ¬ domLt M w b.1 a.1) :
    domEquiv M w a.1 b.1 :=
  (domEquiv_iff_barWorld_eq hF w a b).mpr
    ((worldLt_trichotomous hF (barWorld hF w a) (barWorld hF w b)).resolve_left
      (mt (domLt_iff_barWorld_lt hF w a b).mpr hab) |>.resolve_right
      (mt (domLt_iff_barWorld_lt hF w b a).mpr hba))

/-- Congruence of `domLt` with respect to `domEquiv` in a weakly Stalnakerian model. -/
theorem domLt_congr (hF : M.frame.IsWeaklyStalnakerian) {w : M.frame.World}
    {a a' b b' : M.frame.Domain} (ha : domEquiv M w a a') (hb : domEquiv M w b b') :
    domLt M w a b ↔ domLt M w a' b' := by
  let x : NwSet M w := ⟨a, ha.left_mem_NwSet⟩; let x' : NwSet M w := ⟨a', ha.right_mem_NwSet⟩
  let y : NwSet M w := ⟨b, hb.left_mem_NwSet⟩; let y' : NwSet M w := ⟨b', hb.right_mem_NwSet⟩
  rw [domLt_iff_barWorld_lt hF w x y, domLt_iff_barWorld_lt hF w x' y',
    (domEquiv_iff_barWorld_eq hF w x x').mp ha, (domEquiv_iff_barWorld_eq hF w y y').mp hb]

/-! ### 5. Quotient Carrier $N_w / {\equiv_w}$ and Well-Order Structure -/

/-- Quotient carrier $N_w / {\equiv_w}$ of `NwSet M w` modulo `nwSetoid hF w`. -/
def NwQuot (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) : Type v :=
  Quotient (nwSetoid hF w)
/-- Canonical quotient projection $a \mapsto a_\equiv$ into `NwQuot hF w`. -/
def nwQuotMk (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) (a : NwSet M w) :
    NwQuot hF w := Quotient.mk (nwSetoid hF w) a
@[simp] theorem nwQuotMk_eq_iff (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) : nwQuotMk hF w a = nwQuotMk hF w b ↔ domEquiv M w a.1 b.1 := Quotient.eq
theorem nwQuot_ind (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    {motive : NwQuot hF w → Prop} (h : ∀ a : NwSet M w, motive (nwQuotMk hF w a))
    (q : NwQuot hF w) : motive q := Quotient.ind h q
theorem exists_nwQuotMk_eq (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (q : NwQuot hF w) : ∃ a : NwSet M w, nwQuotMk hF w a = q := Quotient.exists_rep q

/-- Well-defined world-witness map $a_\equiv \mapsto \bar{a}$ from `NwQuot hF w` into
`selAccSet M.frame w`. -/
noncomputable def quotBarWorld (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    NwQuot hF w → selAccSet M.frame w :=
  Quotient.lift (barWorld hF w) fun a b hab ↦ (domEquiv_iff_barWorld_eq hF w a b).mp hab
@[simp] theorem quotBarWorld_mk (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a : NwSet M w) : quotBarWorld hF w (nwQuotMk hF w a) = barWorld hF w a := by rfl
theorem quotBarWorld_injective (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    Function.Injective (quotBarWorld hF w) := fun q₁ q₂ ↦
  Quotient.ind₂ (fun a b heq ↦
    (nwQuotMk_eq_iff hF w a b).mpr ((domEquiv_iff_barWorld_eq hF w a b).mpr heq)) q₁ q₂

/-- Induced strict order $<_w^*$ on `NwQuot hF w`. -/
def quotLt (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    NwQuot hF w → NwQuot hF w → Prop :=
  Quotient.lift₂ (nwLt M w) fun _ _ _ _ ha hb ↦ propext (domLt_congr hF ha hb)
@[simp] theorem quotLt_mk_iff (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) : quotLt hF w (nwQuotMk hF w a) (nwQuotMk hF w b) ↔ domLt M w a.1 b.1 := by
  rfl
theorem quotLt_iff_worldLt_quotBarWorld (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (q₁ q₂ : NwQuot hF w) :
    quotLt hF w q₁ q₂ ↔ worldLt M.frame w (quotBarWorld hF w q₁) (quotBarWorld hF w q₂) :=
  Quotient.ind₂ (fun a b ↦ domLt_iff_barWorld_lt hF w a b) q₁ q₂

theorem quotLt_irrefl (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) (q : NwQuot hF w) :
    ¬ quotLt hF w q q := by
  rcases exists_nwQuotMk_eq hF w q with ⟨a, rfl⟩; exact domLt_irrefl hF a.1
theorem quotLt_trans (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    {q₁ q₂ q₃ : NwQuot hF w} (h₁₂ : quotLt hF w q₁ q₂) (h₂₃ : quotLt hF w q₂ q₃) :
    quotLt hF w q₁ q₃ := by
  rcases exists_nwQuotMk_eq hF w q₁ with ⟨a, rfl⟩
  rcases exists_nwQuotMk_eq hF w q₂ with ⟨b, rfl⟩
  rcases exists_nwQuotMk_eq hF w q₃ with ⟨c, rfl⟩
  exact domLt_trans hF h₁₂ h₂₃

/-- `quotLt hF w` is a strict partial order on `NwQuot hF w`. -/
theorem isStrictOrder_quotLt (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    IsStrictOrder (NwQuot hF w) (quotLt hF w) where
  irrefl := quotLt_irrefl hF w
  trans _ _ _ := quotLt_trans hF w

/-- Totality (trichotomy) of `quotLt hF w` on `NwQuot hF w`. -/
theorem quotLt_trichotomous (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (q₁ q₂ : NwQuot hF w) : quotLt hF w q₁ q₂ ∨ q₁ = q₂ ∨ quotLt hF w q₂ q₁ := by
  refine Quotient.ind₂ (fun a b ↦ ?_) q₁ q₂
  by_cases heq : nwQuotMk hF w a = nwQuotMk hF w b
  · exact Or.inr (Or.inl heq)
  · by_cases hab : quotLt hF w (nwQuotMk hF w a) (nwQuotMk hF w b)
    · exact Or.inl hab
    · refine Or.inr (Or.inr ?_)
      have hbar_ne : barWorld hF w b ≠ barWorld hF w a := fun hba ↦
        heq ((nwQuotMk_eq_iff hF w a b).mpr ((domEquiv_iff_barWorld_eq hF w a b).mpr hba.symm))
      have hnot_sub : ¬ (M.frame.sel (FProp M a.1 ∪ FProp M b.1) w ⊆ (FProp M b.1)ᶜ) :=
        fun hsub ↦ hab ((quotLt_mk_iff hF w a b).mpr (domLt_iff.mpr ⟨a.2, b.2, hsub⟩))
      have hne_inter : (M.frame.sel (FProp M a.1 ∪ FProp M b.1) w ∩ FProp M b.1).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hnot_sub fun u hu hub ↦ Set.eq_empty_iff_forall_notMem.mp hemp u ⟨hu, hub⟩
      have heq_b : M.frame.sel (FProp M a.1 ∪ FProp M b.1) w = {(barWorld hF w b).1} :=
        (sel_eq_of_subset_of_inter_nonempty hF Set.subset_union_right hne_inter).symm.trans
          (sel_FProp_eq_singleton_barWorld hF w b)
      have hQ_sub : ({(barWorld hF w b).1, (barWorld hF w a).1} : Set M.frame.World) ⊆
          FProp M a.1 ∪ FProp M b.1 := by
        rintro _ (rfl | rfl)
        exacts [Or.inr (barWorld_mem_FProp hF w b), Or.inl (barWorld_mem_FProp hF w a)]
      have hbarb_Pab : (barWorld hF w b).1 ∈ M.frame.sel (FProp M a.1 ∪ FProp M b.1) w := by
        rw [heq_b]; exact Set.mem_singleton _
      have heq_Q : M.frame.sel {(barWorld hF w b).1, (barWorld hF w a).1} w =
          {(barWorld hF w b).1} :=
        (sel_eq_of_subset_of_inter_nonempty hF hQ_sub
          ⟨(barWorld hF w b).1, hbarb_Pab, Or.inl rfl⟩).trans heq_b
      have hwle : worldLe M.frame w (barWorld hF w b) (barWorld hF w a) := by
        rw [worldLe_iff, heq_Q]; exact Set.mem_singleton _
      exact (quotLt_mk_iff hF w b a).mpr ((domLt_iff_barWorld_lt hF w b a).mpr ⟨hwle, hbar_ne⟩)

/-- Well-foundedness of `quotLt hF w` on `NwQuot hF w`. -/
theorem quotLt_wellFounded (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    WellFounded (quotLt hF w) := by
  rw [WellFounded.wellFounded_iff_has_min]; intro X hX
  rcases (worldLt_wellFounded hF w).has_min (quotBarWorld hF w '' X)
    (hX.image (quotBarWorld hF w)) with ⟨_, ⟨d, hdX, rfl⟩, hmin⟩
  exact ⟨d, hdX, fun d' hd'X hlt ↦ hmin (quotBarWorld hF w d') ⟨d', hd'X, rfl⟩
    ((quotLt_iff_worldLt_quotBarWorld hF w d' d).mp hlt)⟩

/-- `quotLt hF w` is a strict well-order on `NwQuot hF w` in any weakly Stalnakerian model. -/
theorem isWellOrder_quotLt (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    IsWellOrder (NwQuot hF w) (quotLt hF w) where
  trichotomous q₁ q₂ h₁₂ h₂₁ :=
    (quotLt_trichotomous hF w q₁ q₂).resolve_left h₁₂ |>.resolve_right h₂₁
  wf := quotLt_wellFounded hF w

/-- Canonical `LinearOrder` structure on `NwQuot hF w` induced by `quotLt hF w`. -/
@[instance_reducible]
noncomputable def nwQuotLinearOrder (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    LinearOrder (NwQuot hF w) :=
  let _ : IsWellOrder (NwQuot hF w) (quotLt hF w) := isWellOrder_quotLt hF w
  IsWellOrder.linearOrder (quotLt hF w)
noncomputable instance instLinearOrderNwQuot (hF : M.frame.IsWeaklyStalnakerian)
    (w : M.frame.World) : LinearOrder (NwQuot hF w) := nwQuotLinearOrder hF w
instance instWellFoundedLTNwQuot (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    WellFoundedLT (NwQuot hF w) := quotLt_wellFounded hF w
theorem wellFoundedLT_nwQuot (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World) :
    WellFoundedLT (NwQuot hF w) := instWellFoundedLTNwQuot hF w

theorem nwQuot_lt_def (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (q₁ q₂ : NwQuot hF w) : (q₁ < q₂) = quotLt hF w q₁ q₂ := by rfl
theorem nwQuot_lt_iff_quotLt (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (q₁ q₂ : NwQuot hF w) : q₁ < q₂ ↔ quotLt hF w q₁ q₂ := by rfl
theorem nwQuot_le_iff (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (q₁ q₂ : NwQuot hF w) : q₁ ≤ q₂ ↔ q₁ = q₂ ∨ quotLt hF w q₁ q₂ := by rfl
@[simp] theorem nwQuotMk_lt_iff (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) : nwQuotMk hF w a < nwQuotMk hF w b ↔ domLt M w a.1 b.1 := by rfl
theorem nwQuotMk_le_iff (hF : M.frame.IsWeaklyStalnakerian) (w : M.frame.World)
    (a b : NwSet M w) :
    nwQuotMk hF w a ≤ nwQuotMk hF w b ↔ domEquiv M w a.1 b.1 ∨ domLt M w a.1 b.1 := by
  rw [nwQuot_le_iff, nwQuotMk_eq_iff, quotLt_mk_iff]

end DomainAndQuotientOrders

end Papers.arxiv_2608_07387
