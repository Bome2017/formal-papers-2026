module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Mandal, Lakshmi Kanta Dey,
   Pratikshan Mondal, "Unlocking novel topological structures via rough families",
   arXiv:2607.22018, https://arxiv.org/abs/2607.22018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.UpperVietoris
public import PaperLib.Topology.Sets.IdealTopology.LocalFunction
public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Order.SymmDiff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Rough Families, Rough Closure, Rough Interior, and Rough Open/Closed Sets

This module formalizes Sections 1 and 2 of Sourav Mandal, Lakshmi Kanta Dey, and Pratikshan
Mondal, *Unlocking Novel Topological Structures via Rough Families* (`arXiv:2607.22018`), under
standard Lean axioms.

## Main declarations

- `RoughFamily`, `RoughFamily.prod`, `pairRoughFamily`: rough families $x \mapsto F_x$ with
  $x \in F_x$, bounded-lattice order ($\bot = \mathscr{F}^\#$), product rough families, and
  two-point graph families $\{x, f(x)\}$.
- `IsRoughIdealLim`, `IsRoughIdealClusterPt`, `IsRoughSeqLim`: rough ideal convergence, rough
  ideal cluster points, and rough sequential convergence ($\mathcal{I}_{\mathrm{fin}}$).
- `IsRoughLimitPt`, `roughDerivedSet`, `roughClosure`, `IsRoughInteriorPt`, `roughInterior`:
  rough derived set, rough closure, and rough interior with neighborhood, ordinary
  closure/interior, and Čech closure operator characterizations.
- `isClosed_roughClosure_of_continuous_upperVietoris`,
  `isOpen_roughInterior_of_isOpen_of_trans`, `roughClosure_prod`, `roughInterior_prod`:
  hyperspace closedness, transitive openness, and finite-product identities.
- `IsRoughDense`, `IsRoughSeparable`, `IsRoughClosed`, `IsRoughOpen`: rough density, rough
  separability, and rough closed/open subsets with complement duality and monotonicity.

## Source correspondence

- Section 1, Def. 1.1: `RoughFamily`, `IsRoughIdealLim`, `IsRoughIdealClusterPt`,
  `IsRoughSeqLim`, `isRoughSeqLim_iff_eventually`, `isRoughSeqLim_bot_iff`.
- Section 2, Def. 2.1, Remark 1, Thm. 2.1, Ex. 1: `IsRoughLimitPt`,
  `roughDerivedSet`, `roughClosure`, `IsRoughInteriorPt`, `roughInterior`,
  `isRoughSeqLim_subset_isRoughIdealClusterPt`, `isRoughIdealClusterPt_subset_roughClosure`,
  `roughInterior_subset_interior`, `closure_subset_roughClosure`, `roughInterior_antitone`,
  `roughClosure_mono_family`, `roughClosure_example1`, `roughInterior_example1`.
- Section 2, Thm. 2.2, Thm. 2.3:
  `isClosed_roughClosure_of_continuous_upperVietoris`, `isOpen_roughInterior_of_isOpen_of_trans`,
  `roughClosure_mono`, `roughInterior_mono`, `roughClosure_union`, `roughInterior_union_subset`,
  `sorgenfrey_roughInterior_union_ne`, `roughClosure_inter_subset`, `roughInterior_inter`,
  `sorgenfrey_roughClosure_inter_ne`, `compl_roughClosure`, `compl_roughInterior`.
- Section 2, Thm. 2.4 & Cor. 1: `counterexample_thm2_4_empty`,
  `nontrivial_roughClosure_pairRoughFamily`, `counterexample_cor1_real`,
  `uIcc_subset_roughClosure_pairRoughFamily`, `existsUnique_preimage_uIcc_subset_roughClosure`.
- Section 2, Thm. 2.5, Ex. 2, Remark 2: `roughClosure_prod`,
  `roughInterior_prod`, `example2_roughClosure_prod_ne`, `example2_roughInterior_prod_ne`,
  `roughClosure_prod_subset_of_le`, `roughInterior_prod_subset_of_le`,
  `subset_roughClosure_prod_of_le`, `subset_roughInterior_prod_of_le`,
  `counterexample_remark2_iii_example2_roughInterior`,
  `counterexample_remark2_iii_example2_roughClosure`,
  `counterexample_remark2_iii_bool_roughInterior_forall`,
  `ne_prod_iff_exists_singleton_roughClosure_symmDiff_nonempty`.
- Section 2, Def. 2.2, Ex. 3, Def. 2.3, Ex. 4, Remark 3,
  Thms. 2.6, 2.7, 2.8: `IsRoughDense`, `IsRoughSeparable`,
  `not_separableSpace_real_discrete`, `isRoughDense_int_real_discrete`,
  `isRoughDense_rat_real_discrete`, `IsRoughClosed`, `IsRoughOpen`,
  `isRoughOpen_sorgenfrey_Ico_zero_one`, `isRoughClosed_sorgenfrey_Ico_zero_one`,
  `roughClosure_roughClosure_sorgenfrey_Ico_zero_one`,
  `roughInterior_roughInterior_sorgenfrey_Ico_zero_one`, `isRoughClosed_iff_isRoughOpen_compl`,
  `IsRoughOpen.mono_topologicalSpace`, `IsRoughClosed.mono_topologicalSpace`,
  `not_isRoughOpen_real_Ico_zero_one`, `IsRoughOpen.antitone_roughFamily`,
  `IsRoughClosed.antitone_roughFamily`, `IsRoughClosed.prod`, `IsRoughOpen.prod`.

## Formalization Notes

- **Theorem 2.4**: $\overline{\emptyset}^{\mathscr{F}} = \emptyset$ (`counterexample_thm2_4_empty`);
  adding $A \neq \emptyset$ yields `nontrivial_roughClosure_pairRoughFamily`.
- **Corollary 1**: On Euclidean $\mathbb{R}$ with $f(x) = x + 2$ and $A = \{2\}$,
  $\overline{A}^{\mathscr{F}} = \{0, 2\}$ omits $1 \in [0, 2]$ (`counterexample_cor1_real`).
  Monotonicity of $f$ with order-connected open sets restores the conclusion
  (`uIcc_subset_roughClosure_pairRoughFamily`, `nonvacuous_cor1_upperRayReal`).
- **Remark 2(iii)**: $G_{(x,y)} \neq F_x \times L_y$ does not preclude equality of rough closures
  or interiors on particular sets, or universally for rough interiors on `Bool × Bool`
  (`counterexample_remark2_iii_bool_roughInterior_forall`); singleton rough closures characterize
  $\mathcal{G} \neq \mathscr{F} \times \mathscr{L}$ on $T_1$ spaces
  (`ne_prod_iff_exists_singleton_roughClosure_symmDiff_nonempty`).
-/

@[expose] public section

namespace Papers.arxiv_2607_22018

open Filter PaperLib Set Topology TopologicalSpace

/-! ### Section 1: Rough families and rough ideal convergence -/

/-- A **rough family** on `X` assigns to each `x : X` a subset `ℱ x : Set X` containing `x`. -/
structure RoughFamily (X : Type*) where
  /-- Underlying assignment $x \mapsto F_x$. -/
  toFun : X → Set X
  /-- Reflexivity: $x \in F_x$ for every $x \in X$. -/
  mem_self : ∀ x : X, x ∈ toFun x

namespace RoughFamily

section Basic
variable {X Y : Type*}

instance instFunLike : FunLike (RoughFamily X) X (Set X) where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {ℱ ℛ : RoughFamily X} (h : ∀ x : X, ℱ x = ℛ x) : ℱ = ℛ := DFunLike.ext ℱ ℛ h
@[simp] lemma toFun_eq_coe (ℱ : RoughFamily X) : ℱ.toFun = ℱ := rfl
@[simp] lemma mk_apply (f : X → Set X) (hf : ∀ x : X, x ∈ f x) (x : X) :
    (⟨f, hf⟩ : RoughFamily X) x = f x := rfl
@[simp, grind ←] lemma mem_self_apply (ℱ : RoughFamily X) (x : X) : x ∈ ℱ x := ℱ.mem_self x
lemma apply_nonempty (ℱ : RoughFamily X) (x : X) : (ℱ x).Nonempty := ⟨x, ℱ.mem_self x⟩

instance instPartialOrder : PartialOrder (RoughFamily X) where
  le ℱ ℛ := ∀ x : X, ℱ x ⊆ ℛ x
  le_refl _ _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ Subset.antisymm (h₁ x) (h₂ x)

lemma le_def {ℱ ℛ : RoughFamily X} : ℱ ≤ ℛ ↔ ∀ x : X, ℱ x ⊆ ℛ x := Iff.rfl

instance instLattice : Lattice (RoughFamily X) where
  sup ℱ ℛ := ⟨fun x ↦ ℱ x ∪ ℛ x, fun x ↦ Or.inl (ℱ.mem_self x)⟩
  le_sup_left _ _ _ := subset_union_left
  le_sup_right _ _ _ := subset_union_right
  sup_le _ _ _ h₁ h₂ x := union_subset (h₁ x) (h₂ x)
  inf ℱ ℛ := ⟨fun x ↦ ℱ x ∩ ℛ x, fun x ↦ ⟨ℱ.mem_self x, ℛ.mem_self x⟩⟩
  inf_le_left _ _ _ := inter_subset_left
  inf_le_right _ _ _ := inter_subset_right
  le_inf _ _ _ h₁ h₂ x := subset_inter (h₁ x) (h₂ x)

@[simp, grind =] lemma sup_apply (ℱ ℛ : RoughFamily X) (x : X) : (ℱ ⊔ ℛ) x = ℱ x ∪ ℛ x := rfl
@[simp, grind =] lemma inf_apply (ℱ ℛ : RoughFamily X) (x : X) : (ℱ ⊓ ℛ) x = ℱ x ∩ ℛ x := rfl

/-- The singleton rough family $\mathscr{F}^\#$ (`⊥`), assigning `{x}` to each `x : X`. -/
instance instOrderBot : OrderBot (RoughFamily X) where
  bot := ⟨fun x ↦ {x}, fun x ↦ mem_singleton x⟩
  bot_le ℱ x := singleton_subset_iff.mpr (ℱ.mem_self x)

@[simp, grind =] lemma bot_apply (x : X) : (⊥ : RoughFamily X) x = {x} := rfl

/-- The universal rough family (`⊤`), assigning `Set.univ` to each `x : X`. -/
instance instOrderTop : OrderTop (RoughFamily X) where
  top := ⟨fun _ ↦ Set.univ, fun x ↦ mem_univ x⟩
  le_top _ _ := subset_univ _

@[simp, grind =] lemma top_apply (x : X) : (⊤ : RoughFamily X) x = Set.univ := rfl
instance instBoundedOrder : BoundedOrder (RoughFamily X) := { instOrderBot, instOrderTop with }
instance instInhabited : Inhabited (RoughFamily X) := ⟨⊥⟩
lemma eq_bot_iff {ℱ : RoughFamily X} : ℱ = ⊥ ↔ ∀ x : X, ℱ x = {x} :=
  ⟨fun h x ↦ by simp [h], fun h ↦ ext h⟩
lemma ne_bot_iff {ℱ : RoughFamily X} : ℱ ≠ ⊥ ↔ ∃ z a : X, a ∈ ℱ z ∧ a ≠ z := by
  rw [ne_eq, eq_bot_iff]
  refine ⟨fun h ↦ ?_, fun ⟨z, a, ha, hne⟩ h ↦ hne (mem_singleton_iff.mp (h z ▸ ha))⟩
  push Not at h; rcases h with ⟨z, hz⟩
  have hnsub : ¬ ℱ z ⊆ {z} := fun hsub ↦
    hz (Subset.antisymm hsub (singleton_subset_iff.mpr (ℱ.mem_self z)))
  rcases not_subset.mp hnsub with ⟨a, ha, hne⟩; exact ⟨z, a, ha, mem_singleton_iff.not.mp hne⟩
lemma eq_top_iff {ℱ : RoughFamily X} : ℱ = ⊤ ↔ ∀ x : X, ℱ x = Set.univ :=
  ⟨fun h x ↦ by simp [h], fun h ↦ ext h⟩

/-- Cartesian product of rough families: `(ℱ.prod ℒ) p = ℱ p.1 ×ˢ ℒ p.2`. -/
def prod (ℱ : RoughFamily X) (ℒ : RoughFamily Y) : RoughFamily (X × Y) where
  toFun p := ℱ p.1 ×ˢ ℒ p.2
  mem_self p := ⟨ℱ.mem_self p.1, ℒ.mem_self p.2⟩

lemma prod_def (ℱ : RoughFamily X) (ℒ : RoughFamily Y) :
    (ℱ.prod ℒ : X × Y → Set (X × Y)) = fun p ↦ ℱ p.1 ×ˢ ℒ p.2 := rfl
@[simp, grind =] lemma prod_apply (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (p : X × Y) :
    ℱ.prod ℒ p = ℱ p.1 ×ˢ ℒ p.2 := rfl
@[simp] lemma bot_prod_bot : (⊥ : RoughFamily X).prod (⊥ : RoughFamily Y) = ⊥ := by
  ext ⟨x, y⟩; simp [Set.singleton_prod_singleton]
@[simp] lemma top_prod_top : (⊤ : RoughFamily X).prod (⊤ : RoughFamily Y) = ⊤ := by
  ext ⟨x, y⟩; simp
lemma prod_mono {ℱ₁ ℱ₂ : RoughFamily X} {ℒ₁ ℒ₂ : RoughFamily Y}
    (hℱ : ℱ₁ ≤ ℱ₂) (hℒ : ℒ₁ ≤ ℒ₂) : ℱ₁.prod ℒ₁ ≤ ℱ₂.prod ℒ₂ :=
  fun p ↦ Set.prod_mono (hℱ p.1) (hℒ p.2)

end Basic
end RoughFamily

/-- Two-point graph rough family `x ↦ {x, f x}` associated with `f : X → X`. -/
def pairRoughFamily {X : Type*} (f : X → X) : RoughFamily X where
  toFun x := {x, f x}
  mem_self x := by simp

lemma pairRoughFamily_def {X : Type*} (f : X → X) :
    (pairRoughFamily f : X → Set X) = fun x ↦ {x, f x} := rfl
@[simp, grind =] lemma pairRoughFamily_apply {X : Type*} (f : X → X) (x : X) :
    pairRoughFamily f x = {x, f x} := rfl
lemma pairRoughFamily_ne_bot_of_forall_ne {X : Type*} [Nonempty X] {f : X → X}
    (hne : ∀ x : X, f x ≠ x) : pairRoughFamily f ≠ ⊥ := by
  rw [RoughFamily.ne_bot_iff]; obtain ⟨z⟩ := ‹Nonempty X›; exact ⟨z, f z, by simp, hne z⟩

section RoughIdealConvergence
variable {X : Type*} [TopologicalSpace X]

/-- `x` is **$\mathcal{I}$-convergent to `η` with roughness `ℱ`** if `{n | x n ∉ U} ∈ ℐ` for
every open `U` containing `ℱ η`. -/
def IsRoughIdealLim (ℐ : Order.Ideal (Set ℕ)) (ℱ : RoughFamily X) (x : ℕ → X) (η : X) : Prop :=
  ∀ U : Set X, IsOpen U → ℱ η ⊆ U → {n : ℕ | x n ∉ U} ∈ ℐ

lemma isRoughIdealLim_def (ℐ : Order.Ideal (Set ℕ)) (ℱ : RoughFamily X) (x : ℕ → X) (η : X) :
    IsRoughIdealLim ℐ ℱ x η =
      (∀ U : Set X, IsOpen U → ℱ η ⊆ U → {n : ℕ | x n ∉ U} ∈ ℐ) := rfl
@[grind =] lemma isRoughIdealLim_iff {ℐ : Order.Ideal (Set ℕ)} {ℱ : RoughFamily X} {x : ℕ → X}
    {η : X} : IsRoughIdealLim ℐ ℱ x η ↔
      ∀ U : Set X, IsOpen U → ℱ η ⊆ U → {n : ℕ | x n ∉ U} ∈ ℐ := Iff.rfl

/-- `η` is a **rough $\mathcal{I}$-cluster point** of `x` with roughness `ℱ` if
`{n | x n ∈ U} ∉ ℐ` for every open `U` containing `ℱ η`. -/
def IsRoughIdealClusterPt (ℐ : Order.Ideal (Set ℕ)) (ℱ : RoughFamily X) (x : ℕ → X)
    (η : X) : Prop := ∀ U : Set X, IsOpen U → ℱ η ⊆ U → {n : ℕ | x n ∈ U} ∉ ℐ

lemma isRoughIdealClusterPt_def (ℐ : Order.Ideal (Set ℕ)) (ℱ : RoughFamily X) (x : ℕ → X)
    (η : X) : IsRoughIdealClusterPt ℐ ℱ x η =
      (∀ U : Set X, IsOpen U → ℱ η ⊆ U → {n : ℕ | x n ∈ U} ∉ ℐ) := rfl
@[grind =] lemma isRoughIdealClusterPt_iff {ℐ : Order.Ideal (Set ℕ)} {ℱ : RoughFamily X}
    {x : ℕ → X} {η : X} : IsRoughIdealClusterPt ℐ ℱ x η ↔
      ∀ U : Set X, IsOpen U → ℱ η ⊆ U → {n : ℕ | x n ∈ U} ∉ ℐ := Iff.rfl

/-- Conventional **rough sequential convergence** (`IsRoughIdealLim` at `Order.Ideal.finite ℕ`). -/
def IsRoughSeqLim (ℱ : RoughFamily X) (x : ℕ → X) (η : X) : Prop :=
  IsRoughIdealLim (Order.Ideal.finite ℕ) ℱ x η
lemma isRoughSeqLim_def (ℱ : RoughFamily X) (x : ℕ → X) (η : X) :
    IsRoughSeqLim ℱ x η = IsRoughIdealLim (Order.Ideal.finite ℕ) ℱ x η := rfl
theorem isRoughSeqLim_iff_eventually {ℱ : RoughFamily X} {x : ℕ → X} {η : X} :
    IsRoughSeqLim ℱ x η ↔ ∀ U : Set X, IsOpen U → ℱ η ⊆ U → ∀ᶠ n in atTop, x n ∈ U := by
  simp only [IsRoughSeqLim, IsRoughIdealLim, Order.Ideal.mem_finite,
    ← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
@[simp] theorem isRoughSeqLim_bot_iff {x : ℕ → X} {η : X} :
    IsRoughSeqLim (⊥ : RoughFamily X) x η ↔ Tendsto x atTop (𝓝 η) := by
  rw [isRoughSeqLim_iff_eventually, tendsto_nhds]; simp [RoughFamily.bot_apply]
lemma IsRoughIdealLim.mono_roughFamily {ℐ : Order.Ideal (Set ℕ)} {ℱ ℛ : RoughFamily X}
    (hℱℛ : ℱ ≤ ℛ) {x : ℕ → X} {η : X} (h : IsRoughIdealLim ℐ ℱ x η) :
    IsRoughIdealLim ℐ ℛ x η := fun U hU hℛU ↦ h U hU ((hℱℛ η).trans hℛU)
lemma IsRoughSeqLim.mono_roughFamily {ℱ ℛ : RoughFamily X} (hℱℛ : ℱ ≤ ℛ) {x : ℕ → X} {η : X}
    (h : IsRoughSeqLim ℱ x η) : IsRoughSeqLim ℛ x η := IsRoughIdealLim.mono_roughFamily hℱℛ h
lemma Filter.Tendsto.isRoughSeqLim {x : ℕ → X} {η : X} (h : Tendsto x atTop (𝓝 η))
    (ℱ : RoughFamily X) : IsRoughSeqLim ℱ x η :=
  (isRoughSeqLim_bot_iff.mpr h).mono_roughFamily bot_le

end RoughIdealConvergence

/-! ### Section 2: Rough derived set, rough closure, and rough interior -/

section RoughClosureAndInterior
variable {X : Type*} [TopologicalSpace X]

/-- `x` is a **rough limit point** of `A` with roughness `ℱ` if every open set containing `ℱ x`
meets `A \ {x}`. -/
def IsRoughLimitPt (ℱ : RoughFamily X) (A : Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → ℱ x ⊆ U → ((U ∩ A) \ {x}).Nonempty
lemma isRoughLimitPt_def (ℱ : RoughFamily X) (A : Set X) (x : X) :
    IsRoughLimitPt ℱ A x =
      (∀ U : Set X, IsOpen U → ℱ x ⊆ U → ((U ∩ A) \ {x}).Nonempty) := rfl
@[grind =] lemma isRoughLimitPt_iff {ℱ : RoughFamily X} {A : Set X} {x : X} :
    IsRoughLimitPt ℱ A x ↔ ∀ U : Set X, IsOpen U → ℱ x ⊆ U → ((U ∩ A) \ {x}).Nonempty := Iff.rfl

/-- The **rough derived set** $A'^{\mathscr{F}}$ of `A` with roughness `ℱ`. -/
def roughDerivedSet (ℱ : RoughFamily X) (A : Set X) : Set X := {x : X | IsRoughLimitPt ℱ A x}
lemma roughDerivedSet_def (ℱ : RoughFamily X) (A : Set X) :
    roughDerivedSet ℱ A = {x : X | IsRoughLimitPt ℱ A x} := rfl
@[simp, grind =] lemma mem_roughDerivedSet_iff {ℱ : RoughFamily X} {A : Set X} {x : X} :
    x ∈ roughDerivedSet ℱ A ↔ IsRoughLimitPt ℱ A x := Iff.rfl

/-- The **rough closure** $\overline{A}^{\mathscr{F}} = A \cup A'^{\mathscr{F}}$. -/
def roughClosure (ℱ : RoughFamily X) (A : Set X) : Set X := A ∪ roughDerivedSet ℱ A
lemma roughClosure_def (ℱ : RoughFamily X) (A : Set X) :
    roughClosure ℱ A = A ∪ roughDerivedSet ℱ A := rfl

/-- `x` is a **rough interior point** of `A` with roughness `ℱ` if `x ∈ A` and some open `U`
satisfies `ℱ x ⊆ U ⊆ A`. -/
def IsRoughInteriorPt (ℱ : RoughFamily X) (A : Set X) (x : X) : Prop :=
  x ∈ A ∧ ∃ U : Set X, IsOpen U ∧ ℱ x ⊆ U ∧ U ⊆ A
lemma isRoughInteriorPt_def (ℱ : RoughFamily X) (A : Set X) (x : X) :
    IsRoughInteriorPt ℱ A x = (x ∈ A ∧ ∃ U : Set X, IsOpen U ∧ ℱ x ⊆ U ∧ U ⊆ A) := rfl
@[grind =] lemma isRoughInteriorPt_iff {ℱ : RoughFamily X} {A : Set X} {x : X} :
    IsRoughInteriorPt ℱ A x ↔ x ∈ A ∧ ∃ U : Set X, IsOpen U ∧ ℱ x ⊆ U ∧ U ⊆ A := Iff.rfl

/-- The **rough interior** $A^{o\mathscr{F}}$ of `A` with roughness `ℱ`. -/
def roughInterior (ℱ : RoughFamily X) (A : Set X) : Set X := {x : X | IsRoughInteriorPt ℱ A x}
lemma roughInterior_def (ℱ : RoughFamily X) (A : Set X) :
    roughInterior ℱ A = {x : X | IsRoughInteriorPt ℱ A x} := rfl

theorem mem_roughClosure_iff {ℱ : RoughFamily X} {A : Set X} {x : X} :
    x ∈ roughClosure ℱ A ↔ ∀ U : Set X, IsOpen U → ℱ x ⊆ U → (U ∩ A).Nonempty := by
  refine ⟨fun h U hU hℱU ↦ h.elim (fun hxA ↦ ⟨x, hℱU (ℱ.mem_self x), hxA⟩)
    (fun hxD ↦ (hxD U hU hℱU).mono sdiff_subset), fun h ↦ ?_⟩
  by_cases hxA : x ∈ A
  · exact Or.inl hxA
  · refine Or.inr fun U hU hℱU ↦ ?_
    rcases h U hU hℱU with ⟨y, hyU, hyA⟩; exact ⟨y, ⟨hyU, hyA⟩, fun hyx ↦ hxA (hyx ▸ hyA)⟩

theorem mem_roughClosure_iff_inter_closure_nonempty {ℱ : RoughFamily X} {A : Set X} {x : X} :
    x ∈ roughClosure ℱ A ↔ (ℱ x ∩ closure A).Nonempty := by
  rw [mem_roughClosure_iff]
  refine ⟨fun h ↦ ?_, fun ⟨z, hzℱ, hzcl⟩ U hU hℱU ↦ mem_closure_iff.mp hzcl U hU (hℱU hzℱ)⟩
  by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
  have hsub : ℱ x ⊆ (closure A)ᶜ :=
    subset_compl_iff_disjoint_right.mpr (disjoint_iff_inter_eq_empty.mpr hne)
  rcases h (closure A)ᶜ isClosed_closure.isOpen_compl hsub with ⟨y, hyc, hyA⟩
  exact hyc (subset_closure hyA)

theorem mem_roughInterior_iff {ℱ : RoughFamily X} {A : Set X} {x : X} :
    x ∈ roughInterior ℱ A ↔ ∃ U : Set X, IsOpen U ∧ ℱ x ⊆ U ∧ U ⊆ A :=
  ⟨fun h ↦ h.2, fun ⟨U, hU, hℱU, hUA⟩ ↦ ⟨hUA (hℱU (ℱ.mem_self x)), U, hU, hℱU, hUA⟩⟩

theorem mem_roughInterior_iff_subset_interior {ℱ : RoughFamily X} {A : Set X} {x : X} :
    x ∈ roughInterior ℱ A ↔ ℱ x ⊆ interior A := by
  rw [mem_roughInterior_iff]
  exact ⟨fun ⟨U, hU, hℱU, hUA⟩ ↦ hℱU.trans (interior_maximal hUA hU),
    fun h ↦ ⟨interior A, isOpen_interior, h, interior_subset⟩⟩

@[simp] theorem roughClosure_bot (A : Set X) : roughClosure (⊥ : RoughFamily X) A = closure A := by
  ext; simp [mem_roughClosure_iff_inter_closure_nonempty]
@[simp] theorem roughInterior_bot (A : Set X) :
    roughInterior (⊥ : RoughFamily X) A = interior A := by
  ext; simp [mem_roughInterior_iff_subset_interior]
@[simp, grind =] theorem roughClosure_empty (ℱ : RoughFamily X) :
    roughClosure ℱ (∅ : Set X) = ∅ := by ext; simp [mem_roughClosure_iff_inter_closure_nonempty]
@[simp, grind =] theorem roughInterior_empty (ℱ : RoughFamily X) :
    roughInterior ℱ (∅ : Set X) = ∅ := by
  ext x; simp [mem_roughInterior_iff_subset_interior, (ℱ.apply_nonempty x).ne_empty]
@[simp, grind =] theorem roughClosure_univ (ℱ : RoughFamily X) :
    roughClosure ℱ (Set.univ : Set X) = Set.univ := by
  ext x; simp [mem_roughClosure_iff_inter_closure_nonempty, ℱ.apply_nonempty x]
@[simp, grind =] theorem roughInterior_univ (ℱ : RoughFamily X) :
    roughInterior ℱ (Set.univ : Set X) = Set.univ := by
  ext; simp [mem_roughInterior_iff_subset_interior]

theorem roughInterior_subset_interior (ℱ : RoughFamily X) (A : Set X) :
    roughInterior ℱ A ⊆ interior A :=
  fun x hx ↦ (mem_roughInterior_iff_subset_interior.mp hx) (ℱ.mem_self x)
theorem roughInterior_subset (ℱ : RoughFamily X) (A : Set X) : roughInterior ℱ A ⊆ A :=
  (roughInterior_subset_interior ℱ A).trans interior_subset
theorem closure_subset_roughClosure (ℱ : RoughFamily X) (A : Set X) :
    closure A ⊆ roughClosure ℱ A :=
  fun x hx ↦ mem_roughClosure_iff_inter_closure_nonempty.mpr ⟨x, ℱ.mem_self x, hx⟩
theorem subset_roughClosure (ℱ : RoughFamily X) (A : Set X) : A ⊆ roughClosure ℱ A :=
  subset_closure.trans (closure_subset_roughClosure ℱ A)
theorem roughInterior_interior_closure_roughClosure_chain (ℱ : RoughFamily X) (A : Set X) :
    roughInterior ℱ A ⊆ interior A ∧ interior A ⊆ A ∧ A ⊆ closure A ∧
      closure A ⊆ roughClosure ℱ A :=
  ⟨roughInterior_subset_interior ℱ A, interior_subset, subset_closure,
    closure_subset_roughClosure ℱ A⟩
theorem roughInterior_antitone {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) (A : Set X) :
    roughInterior ℛ A ⊆ roughInterior ℱ A := fun x hx ↦
  mem_roughInterior_iff_subset_interior.mpr
    ((h x).trans (mem_roughInterior_iff_subset_interior.mp hx))
theorem roughClosure_mono_family {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) (A : Set X) :
    roughClosure ℱ A ⊆ roughClosure ℛ A := fun x hx ↦
  mem_roughClosure_iff_inter_closure_nonempty.mpr
    ((mem_roughClosure_iff_inter_closure_nonempty.mp hx).mono (inter_subset_inter_left _ (h x)))
theorem roughClosure_mono (ℱ : RoughFamily X) {A B : Set X} (hAB : A ⊆ B) :
    roughClosure ℱ A ⊆ roughClosure ℱ B := fun _ hx ↦
  mem_roughClosure_iff_inter_closure_nonempty.mpr
    ((mem_roughClosure_iff_inter_closure_nonempty.mp hx).mono
      (inter_subset_inter_right _ (closure_mono hAB)))
theorem roughInterior_mono (ℱ : RoughFamily X) {A B : Set X} (hAB : A ⊆ B) :
    roughInterior ℱ A ⊆ roughInterior ℱ B := fun _ hx ↦
  mem_roughInterior_iff_subset_interior.mpr
    ((mem_roughInterior_iff_subset_interior.mp hx).trans (interior_mono hAB))

@[simp] theorem roughClosure_union (ℱ : RoughFamily X) (A B : Set X) :
    roughClosure ℱ (A ∪ B) = roughClosure ℱ A ∪ roughClosure ℱ B := by
  ext; simp only [mem_union, mem_roughClosure_iff_inter_closure_nonempty, closure_union,
    inter_union_distrib_left, union_nonempty]
theorem isCechClosureOp_roughClosure (ℱ : RoughFamily X) : IsCechClosureOp (roughClosure ℱ) :=
  ⟨roughClosure_empty ℱ, subset_roughClosure ℱ, roughClosure_union ℱ⟩
theorem roughInterior_union_subset (ℱ : RoughFamily X) (A B : Set X) :
    roughInterior ℱ A ∪ roughInterior ℱ B ⊆ roughInterior ℱ (A ∪ B) :=
  union_subset (roughInterior_mono ℱ subset_union_left) (roughInterior_mono ℱ subset_union_right)
theorem roughClosure_inter_subset (ℱ : RoughFamily X) (A B : Set X) :
    roughClosure ℱ (A ∩ B) ⊆ roughClosure ℱ A ∩ roughClosure ℱ B :=
  (isCechClosureOp_roughClosure ℱ).inter_subset A B
@[simp] theorem roughInterior_inter (ℱ : RoughFamily X) (A B : Set X) :
    roughInterior ℱ (A ∩ B) = roughInterior ℱ A ∩ roughInterior ℱ B := by
  ext; simp only [mem_inter_iff, mem_roughInterior_iff_subset_interior, interior_inter,
    subset_inter_iff]
theorem compl_roughClosure (ℱ : RoughFamily X) (A : Set X) :
    (roughClosure ℱ A)ᶜ = roughInterior ℱ Aᶜ := by
  ext; rw [mem_compl_iff, mem_roughClosure_iff_inter_closure_nonempty, not_nonempty_iff_eq_empty,
    ← disjoint_iff_inter_eq_empty, ← subset_compl_iff_disjoint_right, ← interior_compl,
    mem_roughInterior_iff_subset_interior]
theorem compl_roughInterior (ℱ : RoughFamily X) (A : Set X) :
    (roughInterior ℱ A)ᶜ = roughClosure ℱ Aᶜ := by
  rw [← compl_inj_iff, compl_compl, compl_roughClosure, compl_compl]

/-! #### Remark 1: Rough sequential limits, cluster points, and rough closure -/

theorem isRoughIdealLim_subset_isRoughIdealClusterPt {ℐ : Order.Ideal (Set ℕ)}
    (hℐ : ℐ.IsProper) (ℱ : RoughFamily X) (x : ℕ → X) :
    {η : X | IsRoughIdealLim ℐ ℱ x η} ⊆ {η : X | IsRoughIdealClusterPt ℐ ℱ x η} := by
  intro η hlim U hU hℱU hmem
  have heq : ({n : ℕ | x n ∈ U} ∪ {n : ℕ | x n ∉ U} : Set ℕ) = Set.univ :=
    eq_univ_of_forall fun n ↦ em (x n ∈ U)
  have htop : (Set.univ : Set ℕ) ∈ ℐ := by rw [← heq]; exact ℐ.sup_mem hmem (hlim U hU hℱU)
  exact Order.Ideal.isProper_iff_top_notMem.mp hℐ htop

theorem isRoughSeqLim_subset_isRoughIdealClusterPt (ℱ : RoughFamily X) (x : ℕ → X) :
    {η : X | IsRoughSeqLim ℱ x η} ⊆
      {η : X | IsRoughIdealClusterPt (Order.Ideal.finite ℕ) ℱ x η} := by
  refine isRoughIdealLim_subset_isRoughIdealClusterPt ?_ ℱ x
  rw [Order.Ideal.isProper_iff_top_notMem, Set.top_eq_univ, Order.Ideal.mem_finite]
  exact Set.infinite_univ

theorem isRoughIdealClusterPt_subset_roughClosure_of_ideal (ℐ : Order.Ideal (Set ℕ))
    (ℱ : RoughFamily X) {x : ℕ → X} {A : Set X} (hx : ∀ n : ℕ, x n ∈ A) :
    {η : X | IsRoughIdealClusterPt ℐ ℱ x η} ⊆ roughClosure ℱ A := by
  intro η hcl; rw [mem_roughClosure_iff]; intro U hU hℱU
  have hne : ({n : ℕ | x n ∈ U} : Set ℕ).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro hemp
    have hbot : ({n : ℕ | x n ∈ U} : Set ℕ) ∈ ℐ := by rw [hemp]; exact ℐ.bot_mem
    exact hcl U hU hℱU hbot
  rcases hne with ⟨n, hnU⟩; exact ⟨x n, hnU, hx n⟩

theorem isRoughIdealClusterPt_subset_roughClosure (ℱ : RoughFamily X) {x : ℕ → X} {A : Set X}
    (hx : ∀ n : ℕ, x n ∈ A) :
    {η : X | IsRoughIdealClusterPt (Order.Ideal.finite ℕ) ℱ x η} ⊆ roughClosure ℱ A :=
  isRoughIdealClusterPt_subset_roughClosure_of_ideal (Order.Ideal.finite ℕ) ℱ hx

theorem isRoughSeqLim_subset_roughClosure (ℱ : RoughFamily X) {x : ℕ → X} {A : Set X}
    (hx : ∀ n : ℕ, x n ∈ A) : {η : X | IsRoughSeqLim ℱ x η} ⊆ roughClosure ℱ A :=
  (isRoughSeqLim_subset_isRoughIdealClusterPt ℱ x).trans
    (isRoughIdealClusterPt_subset_roughClosure ℱ hx)

end RoughClosureAndInterior

/-! ### Example 1, Theorem 2.2, and Theorem 2.3 witnesses -/

section Example1AndTheorem2_2

/-- Open-ball rough family `x ↦ (x - r, x + r)` on `ℝ` for `r > 0`. -/
def realIooRoughFamily (r : ℝ) (hr : 0 < r) : RoughFamily ℝ where
  toFun x := Set.Ioo (x - r) (x + r)
  mem_self x := by exact ⟨by linarith, by linarith⟩

@[simp, grind =] lemma realIooRoughFamily_apply (r : ℝ) (hr : 0 < r) (x : ℝ) :
    realIooRoughFamily r hr x = Set.Ioo (x - r) (x + r) := rfl

lemma roughClosure_realIooRoughFamily_Icc {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) :
    roughClosure (realIooRoughFamily r hr) (Set.Icc a b) = Set.Ioo (a - r) (b + r) := by
  ext x
  rw [mem_roughClosure_iff_inter_closure_nonempty, isClosed_Icc.closure_eq,
    realIooRoughFamily_apply, Set.mem_Ioo]
  refine ⟨fun ⟨_, ⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  refine ⟨max a (min b x), ⟨?_, ?_⟩, ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩
  · rcases le_or_gt b x with hbx | hxb
    · rw [min_eq_left hbx]; exact lt_max_of_lt_right (by linarith)
    · rw [min_eq_right hxb.le]; exact lt_max_of_lt_right (by linarith)
  · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))

lemma roughClosure_realIooRoughFamily_Ioo {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    roughClosure (realIooRoughFamily r hr) (Set.Ioo a b) = Set.Ioo (a - r) (b + r) := by
  ext x
  rw [mem_roughClosure_iff_inter_closure_nonempty, closure_Ioo hab.ne,
    realIooRoughFamily_apply, Set.mem_Ioo]
  refine ⟨fun ⟨_, ⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  let m : ℝ := max (x - r) a; let M : ℝ := min (x + r) b
  have hmM : m < M := max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) hab)
  exact ⟨(m + M) / 2,
    ⟨by linarith [le_max_left (x - r) a], by linarith [min_le_left (x + r) b]⟩,
    ⟨by linarith [le_max_right (x - r) a], by linarith [min_le_right (x + r) b]⟩⟩

lemma roughInterior_realIooRoughFamily_Ioo {r a b : ℝ} (hr : 0 < r) (hab : a + r ≤ b - r) :
    roughInterior (realIooRoughFamily r hr) (Set.Ioo a b) = Set.Icc (a + r) (b - r) := by
  ext x
  rw [mem_roughInterior_iff_subset_interior, isOpen_Ioo.interior_eq,
    realIooRoughFamily_apply, Set.mem_Icc]
  refine ⟨fun hsub ↦ ?_, fun ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcl : Set.Icc (x - r) (x + r) ⊆ Set.Icc a b := by
    have h₁ := closure_mono hsub
    rwa [closure_Ioo (by linarith : x - r ≠ x + r), closure_Ioo (by linarith : a ≠ b)] at h₁
  exact ⟨by linarith [(hcl ⟨le_rfl, by linarith⟩).1], by linarith [(hcl ⟨by linarith, le_rfl⟩).2]⟩

/-- The Euclidean rough family `x ↦ (x - 1/10, x + 1/10)` on `ℝ`. -/
noncomputable def example1RoughFamily : RoughFamily ℝ := realIooRoughFamily (1 / 10) (by norm_num)
@[simp, grind =] lemma example1RoughFamily_apply (x : ℝ) :
    example1RoughFamily x = Set.Ioo (x - 1 / 10) (x + 1 / 10) := rfl

theorem roughClosure_example1 :
    roughClosure example1RoughFamily (Set.Icc (1 : ℝ) 5) = Set.Ioo (9 / 10) (51 / 10) := by
  rw [example1RoughFamily, roughClosure_realIooRoughFamily_Icc (by norm_num) (by norm_num)]
  norm_num

theorem not_isClosed_roughClosure_example1 :
    ¬ IsClosed (roughClosure example1RoughFamily (Set.Icc (1 : ℝ) 5)) := by
  rw [roughClosure_example1]
  intro hcl
  have heq := hcl.closure_eq
  rw [closure_Ioo (by norm_num : (9 / 10 : ℝ) ≠ 51 / 10)] at heq
  have hmem : (9 / 10 : ℝ) ∈ Set.Icc (9 / 10 : ℝ) (51 / 10) := ⟨le_rfl, by norm_num⟩
  rw [heq] at hmem; exact lt_irrefl _ hmem.1

theorem roughInterior_example1 :
    roughInterior example1RoughFamily (Set.Ioo (1 : ℝ) 5) = Set.Icc (11 / 10) (49 / 10) := by
  rw [example1RoughFamily,
    roughInterior_realIooRoughFamily_Ioo (by norm_num)
      (by norm_num : (1 : ℝ) + 1 / 10 ≤ 5 - 1 / 10)]; norm_num

theorem not_isOpen_roughInterior_example1 :
    ¬ IsOpen (roughInterior example1RoughFamily (Set.Ioo (1 : ℝ) 5)) := by
  rw [roughInterior_example1]
  intro hop
  have heq := hop.interior_eq
  rw [interior_Icc] at heq
  have hmem : (11 / 10 : ℝ) ∈ Set.Icc (11 / 10 : ℝ) (49 / 10) := ⟨le_rfl, by norm_num⟩
  rw [← heq] at hmem; exact lt_irrefl _ hmem.1

/-- If every fiber `ℱ x` is closed and `x ↦ ℱ x` is continuous into
`UpperVietorisSpace {F : Set X | F.Nonempty ∧ IsClosed F}`, then `roughClosure ℱ A` is closed. -/
theorem isClosed_roughClosure_of_continuous_upperVietoris {X : Type*} [TopologicalSpace X]
    (ℱ : RoughFamily X) (hclosed : ∀ x : X, IsClosed (ℱ x))
    (hcont : Continuous (fun x : X ↦
      (⟨ℱ x, ⟨ℱ.apply_nonempty x, hclosed x⟩⟩ :
        UpperVietorisSpace {F : Set X | F.Nonempty ∧ IsClosed F})))
    (A : Set X) :
    IsClosed (roughClosure ℱ A) := by
  rw [← isOpen_compl_iff]
  let φ : X → UpperVietorisSpace {F : Set X | F.Nonempty ∧ IsClosed F} :=
    fun x ↦ ⟨ℱ x, ⟨ℱ.apply_nonempty x, hclosed x⟩⟩
  have hpre : (roughClosure ℱ A)ᶜ = φ ⁻¹' UpperVietorisSpace.upperBox (closure A)ᶜ := by
    ext x
    rw [mem_compl_iff, mem_roughClosure_iff_inter_closure_nonempty, not_nonempty_iff_eq_empty,
      ← disjoint_iff_inter_eq_empty, ← subset_compl_iff_disjoint_right, mem_preimage,
      UpperVietorisSpace.mem_upperBox_iff]
  rw [hpre]
  exact (UpperVietorisSpace.isOpen_upperBox isClosed_closure.isOpen_compl).preimage hcont

/-- If every fiber `ℱ x` is open and `y ∈ ℱ x → ℱ y ⊆ ℱ x`, then `roughInterior ℱ A` is open. -/
theorem isOpen_roughInterior_of_isOpen_of_trans {X : Type*} [TopologicalSpace X]
    (ℱ : RoughFamily X) (hopen : ∀ x : X, IsOpen (ℱ x))
    (htrans : ∀ x y : X, y ∈ ℱ x → ℱ y ⊆ ℱ x) (A : Set X) :
    IsOpen (roughInterior ℱ A) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rw [mem_roughInterior_iff_subset_interior] at hx
  exact ⟨ℱ x, fun y hy ↦ mem_roughInterior_iff_subset_interior.mpr ((htrans x y hy).trans hx),
    hopen x, ℱ.mem_self x⟩

end Example1AndTheorem2_2

section SorgenfreyWitnesses

open TopologicalSpace.SorgenfreyLine

/-- The Sorgenfrey rough family $x \mapsto \{x, 2x\}$. -/
noncomputable def sorgenfreyDoubleRoughFamily : RoughFamily SorgenfreyLine where
  toFun x := {x, ofReal (2 * x.toReal)}
  mem_self x := by simp
@[simp, grind =] lemma sorgenfreyDoubleRoughFamily_apply (x : SorgenfreyLine) :
    sorgenfreyDoubleRoughFamily x = {x, ofReal (2 * x.toReal)} := rfl

/-- The Sorgenfrey rough family $x \mapsto \{x, x / 2\}$. -/
noncomputable def sorgenfreyHalfRoughFamily : RoughFamily SorgenfreyLine where
  toFun x := {x, ofReal (x.toReal / 2)}
  mem_self x := by simp
@[simp, grind =] lemma sorgenfreyHalfRoughFamily_apply (x : SorgenfreyLine) :
    sorgenfreyHalfRoughFamily x = {x, ofReal (x.toReal / 2)} := rfl

private lemma mem_sorgenfreyIco_iff {x : SorgenfreyLine} {a b : ℝ} :
    x ∈ Set.Ico (ofReal a) (ofReal b) ↔ a ≤ x.toReal ∧ x.toReal < b := by
  rw [Set.mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]

lemma roughInterior_sorgenfreyDouble_Ico_zero {b : ℝ} (hb : 0 < b) :
    roughInterior sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 0) (ofReal b)) =
      Set.Ico (ofReal 0) (ofReal (b / 2)) := by
  ext x
  rw [mem_roughInterior_iff_subset_interior,
    (SorgenfreyLine.isOpen_Ico (ofReal 0) (ofReal b)).interior_eq,
    sorgenfreyDoubleRoughFamily_apply, insert_subset_iff, singleton_subset_iff,
    mem_sorgenfreyIco_iff, mem_sorgenfreyIco_iff, mem_sorgenfreyIco_iff, toReal_ofReal]
  exact ⟨fun ⟨⟨h₁, _⟩, ⟨_, h₄⟩⟩ ↦ ⟨h₁, by linarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

theorem roughInterior_sorgenfreyDouble_Ico_zero_one :
    roughInterior sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 0) (ofReal 1)) =
      Set.Ico (ofReal 0) (ofReal (1 / 2)) := roughInterior_sorgenfreyDouble_Ico_zero zero_lt_one

theorem roughInterior_sorgenfreyDouble_Ico_one_two :
    roughInterior sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 1) (ofReal 2)) = ∅ := by
  ext x
  rw [mem_roughInterior_iff_subset_interior,
    (SorgenfreyLine.isOpen_Ico (ofReal 1) (ofReal 2)).interior_eq,
    sorgenfreyDoubleRoughFamily_apply, insert_subset_iff, singleton_subset_iff,
    mem_sorgenfreyIco_iff, mem_sorgenfreyIco_iff, toReal_ofReal, mem_empty_iff_false, iff_false]
  rintro ⟨⟨h₁, _⟩, ⟨_, h₄⟩⟩; linarith

theorem sorgenfrey_roughInterior_union_ne :
    let A := Set.Ico (ofReal 0) (ofReal 1)
    let B := Set.Ico (ofReal 1) (ofReal 2)
    roughInterior sorgenfreyDoubleRoughFamily A ∪ roughInterior sorgenfreyDoubleRoughFamily B =
        Set.Ico (ofReal 0) (ofReal (1 / 2)) ∧
      roughInterior sorgenfreyDoubleRoughFamily (A ∪ B) = Set.Ico (ofReal 0) (ofReal 1) ∧
      roughInterior sorgenfreyDoubleRoughFamily A ∪ roughInterior sorgenfreyDoubleRoughFamily B ≠
        roughInterior sorgenfreyDoubleRoughFamily (A ∪ B) := by
  have hunion : Set.Ico (ofReal 0) (ofReal 1) ∪ Set.Ico (ofReal 1) (ofReal 2) =
      Set.Ico (ofReal 0) (ofReal 2) :=
    Set.Ico_union_Ico_eq_Ico (ofReal_le_ofReal.mpr (by norm_num))
      (ofReal_le_ofReal.mpr (by norm_num))
  have hub : roughInterior sorgenfreyDoubleRoughFamily
      (Set.Ico (ofReal 0) (ofReal 1) ∪ Set.Ico (ofReal 1) (ofReal 2)) =
      Set.Ico (ofReal 0) (ofReal 1) := by
    rw [hunion, roughInterior_sorgenfreyDouble_Ico_zero (by norm_num)]; norm_num
  have hlhs : roughInterior sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 0) (ofReal 1)) ∪
      roughInterior sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 1) (ofReal 2)) =
      Set.Ico (ofReal 0) (ofReal (1 / 2)) := by
    rw [roughInterior_sorgenfreyDouble_Ico_zero_one, roughInterior_sorgenfreyDouble_Ico_one_two,
      union_empty]
  refine ⟨hlhs, hub, fun h ↦ ?_⟩
  have hmem : ofReal (1 / 2) ∈ Set.Ico (ofReal 0) (ofReal 1) :=
    ⟨ofReal_le_ofReal.mpr (by norm_num), ofReal_lt_ofReal.mpr (by norm_num)⟩
  rw [hlhs, hub] at h; rw [← h] at hmem; exact lt_irrefl _ hmem.2

private lemma pair_inter_nonempty_iff {α : Type*} {x y : α} {S : Set α} :
    ({x, y} ∩ S).Nonempty ↔ x ∈ S ∨ y ∈ S := by
  refine ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ?_, fun h ↦ h.elim (fun hx ↦ ⟨x, mem_insert _ _, hx⟩)
    (fun hy ↦ ⟨y, mem_insert_of_mem _ (mem_singleton _), hy⟩)⟩
  rcases mem_insert_iff.mp hz₁ with rfl | hz₁'
  · exact Or.inl hz₂
  · exact Or.inr (mem_singleton_iff.mp hz₁' ▸ hz₂)

lemma roughClosure_sorgenfreyHalf_Ico_zero {b : ℝ} (hb : 0 < b) :
    roughClosure sorgenfreyHalfRoughFamily (Set.Ico (ofReal 0) (ofReal b)) =
      Set.Ico (ofReal 0) (ofReal (2 * b)) := by
  ext x
  rw [mem_roughClosure_iff_inter_closure_nonempty,
    (SorgenfreyLine.isClosed_Ico (ofReal 0) (ofReal b)).closure_eq,
    sorgenfreyHalfRoughFamily_apply, pair_inter_nonempty_iff, mem_sorgenfreyIco_iff,
    mem_sorgenfreyIco_iff, mem_sorgenfreyIco_iff, toReal_ofReal]
  exact ⟨fun h ↦ h.elim (fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩)
      (fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩),
    fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨by linarith, by linarith⟩⟩

theorem roughClosure_sorgenfreyHalf_Ico_zero_one :
    roughClosure sorgenfreyHalfRoughFamily (Set.Ico (ofReal 0) (ofReal 1)) =
      Set.Ico (ofReal 0) (ofReal 2) := by
  rw [roughClosure_sorgenfreyHalf_Ico_zero zero_lt_one]; norm_num

theorem roughClosure_sorgenfreyHalf_Ico_one_two :
    roughClosure sorgenfreyHalfRoughFamily (Set.Ico (ofReal 1) (ofReal 2)) =
      Set.Ico (ofReal 1) (ofReal 4) := by
  ext x
  rw [mem_roughClosure_iff_inter_closure_nonempty,
    (SorgenfreyLine.isClosed_Ico (ofReal 1) (ofReal 2)).closure_eq,
    sorgenfreyHalfRoughFamily_apply, pair_inter_nonempty_iff, mem_sorgenfreyIco_iff,
    mem_sorgenfreyIco_iff, mem_sorgenfreyIco_iff, toReal_ofReal]
  refine ⟨fun h ↦ h.elim (fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩)
      (fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩), fun ⟨h₁, h₂⟩ ↦ ?_⟩
  by_cases hx2 : x.toReal < 2
  · exact Or.inl ⟨h₁, hx2⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem sorgenfrey_roughClosure_inter_ne :
    let A := Set.Ico (ofReal 0) (ofReal 1)
    let B := Set.Ico (ofReal 1) (ofReal 2)
    roughClosure sorgenfreyHalfRoughFamily (A ∩ B) = ∅ ∧
      roughClosure sorgenfreyHalfRoughFamily A ∩ roughClosure sorgenfreyHalfRoughFamily B =
        Set.Ico (ofReal 1) (ofReal 2) ∧
      roughClosure sorgenfreyHalfRoughFamily (A ∩ B) ≠
        roughClosure sorgenfreyHalfRoughFamily A ∩ roughClosure sorgenfreyHalfRoughFamily B := by
  have hdisj : Set.Ico (ofReal 0) (ofReal 1) ∩ Set.Ico (ofReal 1) (ofReal 2) = ∅ := by
    ext x; simp only [mem_inter_iff, Set.mem_Ico, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩; exact not_lt_of_ge h₂ h₁
  have hinter : Set.Ico (ofReal 0) (ofReal 2) ∩ Set.Ico (ofReal 1) (ofReal 4) =
      Set.Ico (ofReal 1) (ofReal 2) := by
    rw [Set.Ico_inter_Ico, max_eq_right (ofReal_le_ofReal.mpr (by norm_num)),
      min_eq_left (ofReal_le_ofReal.mpr (by norm_num))]
  refine ⟨by rw [hdisj, roughClosure_empty],
    by rw [roughClosure_sorgenfreyHalf_Ico_zero_one, roughClosure_sorgenfreyHalf_Ico_one_two,
      hinter], fun h ↦ ?_⟩
  rw [hdisj, roughClosure_empty, roughClosure_sorgenfreyHalf_Ico_zero_one,
    roughClosure_sorgenfreyHalf_Ico_one_two, hinter] at h
  have hmem : ofReal 1 ∈ Set.Ico (ofReal 1) (ofReal 2) :=
    ⟨le_rfl, ofReal_lt_ofReal.mpr (by norm_num)⟩
  rw [← h] at hmem; exact hmem

end SorgenfreyWitnesses

/-! ### Theorem 2.4 & Corollary 1: Two-point graph families, counterexamples, and repairs -/

section Theorem2_4

theorem counterexample_thm2_4_empty :
    let f : ℝ → ℝ := fun x ↦ x + 1
    Function.Bijective f ∧ (∀ x : ℝ, f x ≠ x) ∧ pairRoughFamily f ≠ ⊥ ∧
      roughClosure (pairRoughFamily f) (∅ : Set ℝ) = ∅ ∧
      ¬ (roughClosure (pairRoughFamily f) (∅ : Set ℝ)).Nontrivial := by
  refine ⟨⟨fun x y h ↦ by linarith, fun y ↦ ⟨y - 1, by ring⟩⟩, fun x h ↦ by linarith,
    pairRoughFamily_ne_bot_of_forall_ne (fun x h ↦ by linarith), roughClosure_empty _, ?_⟩
  rw [roughClosure_empty]; exact not_nontrivial_empty

theorem exists_ne_mem_roughClosure_pairRoughFamily {X : Type*} [TopologicalSpace X] {f : X → X}
    (hsurj : Function.Surjective f) (hne : ∀ x : X, f x ≠ x) {A : Set X} {a : X} (ha : a ∈ A) :
    ∃ b : X, b ≠ a ∧ f b = a ∧ {a, b} ⊆ roughClosure (pairRoughFamily f) A := by
  rcases hsurj a with ⟨b, hfb⟩
  refine ⟨b, fun h ↦ hne b (h ▸ hfb), hfb, ?_⟩
  rw [insert_subset_iff, singleton_subset_iff]
  exact ⟨subset_roughClosure _ A ha,
    mem_roughClosure_iff_inter_closure_nonempty.mpr ⟨a, by simp [hfb], subset_closure ha⟩⟩

theorem nontrivial_roughClosure_pairRoughFamily {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Function.Bijective f) (hne : ∀ x : X, f x ≠ x) {A : Set X} (hA : A.Nonempty) :
    (roughClosure (pairRoughFamily f) A).Nontrivial := by
  rcases hA with ⟨a, ha⟩
  rcases exists_ne_mem_roughClosure_pairRoughFamily hf.2 hne ha with ⟨b, hba, -, hsub⟩
  exact ⟨b, hsub (mem_insert_of_mem _ (mem_singleton _)), a, hsub (mem_insert _ _), hba⟩

theorem counterexample_cor1_real :
    let f : ℝ → ℝ := fun x ↦ x + 2
    let A : Set ℝ := {2}
    let a : ℝ := 2
    let b : ℝ := 0
    Function.Bijective f ∧ (∀ x : ℝ, f x ≠ x) ∧ StrictMono f ∧ Continuous f ∧
      a ∈ A ∧ f b = a ∧
      roughClosure (pairRoughFamily f) A = ({0, 2} : Set ℝ) ∧
      ¬ Set.uIcc a b ⊆ roughClosure (pairRoughFamily f) A ∧
      ¬ ((a ≤ b ∧ Set.Icc a b ⊆ roughClosure (pairRoughFamily f) A) ∨
        (b ≤ a ∧ Set.Icc b a ⊆ roughClosure (pairRoughFamily f) A)) := by
  intro f A a b
  have hcl : roughClosure (pairRoughFamily f) A = ({0, 2} : Set ℝ) := by
    ext x
    rw [mem_roughClosure_iff_inter_closure_nonempty, isClosed_singleton.closure_eq,
      pairRoughFamily_apply, inter_singleton_nonempty, mem_insert_iff, mem_singleton_iff,
      mem_insert_iff, mem_singleton_iff]
    dsimp [f]
    exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inr hx.symm) (fun hx ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun hx ↦ Or.inr (by linarith)) (fun hx ↦ Or.inl hx.symm)⟩
  refine ⟨⟨fun x y h ↦ by dsimp [f] at h; linarith, fun y ↦ ⟨y - 2, by dsimp [f]; ring⟩⟩,
    fun x h ↦ by dsimp [f] at h; linarith, fun x y hxy ↦ by dsimp [f]; linarith,
    continuous_id.add continuous_const, mem_singleton 2, by dsimp [f, a, b]; norm_num, hcl, ?_, ?_⟩
  · rw [hcl, Set.uIcc_of_ge (by dsimp [a, b]; norm_num)]
    intro hsub
    have h1 : (1 : ℝ) ∈ ({0, 2} : Set ℝ) := hsub ⟨by dsimp [b]; norm_num, by dsimp [a]; norm_num⟩
    rcases h1 with h1 | h1 <;> norm_num at h1
  · rw [hcl]
    rintro (⟨hab, _⟩ | ⟨_, hsub⟩)
    · dsimp [a, b] at hab; linarith
    · have h1 : (1 : ℝ) ∈ ({0, 2} : Set ℝ) :=
        hsub ⟨by dsimp [b]; norm_num, by dsimp [a]; norm_num⟩
      rcases h1 with h1 | h1 <;> norm_num at h1

theorem uIcc_subset_roughClosure_pairRoughFamily {X : Type*} [LinearOrder X] [TopologicalSpace X]
    {f : X → X} (hmono : Monotone f) (hconv : ∀ U : Set X, IsOpen U → U.OrdConnected)
    {A : Set X} {a b : X} (ha : a ∈ A) (hb : f b = a) :
    Set.uIcc a b ⊆ roughClosure (pairRoughFamily f) A := by
  intro c hc
  rw [mem_roughClosure_iff]
  intro U hU hfcU
  have hcU : c ∈ U := hfcU (mem_insert _ _)
  have hfcU' : f c ∈ U := hfcU (mem_insert_of_mem _ (mem_singleton _))
  refine ⟨a, ?_, ha⟩
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hc; exact (hconv U hU).out hfcU' hcU ⟨hb ▸ hmono hc.2, hc.1⟩
  · rw [Set.uIcc_of_ge hba] at hc; exact (hconv U hU).out hcU hfcU' ⟨hc.2, hb ▸ hmono hc.1⟩

theorem existsUnique_preimage_uIcc_subset_roughClosure {X : Type*} [LinearOrder X]
    [TopologicalSpace X] {f : X → X} (hf : Function.Bijective f) (hne : ∀ x : X, f x ≠ x)
    (hmono : Monotone f) (hconv : ∀ U : Set X, IsOpen U → U.OrdConnected) {A : Set X} {a : X}
    (ha : a ∈ A) :
    ∃! b : X, f b = a ∧ Set.uIcc a b ⊆ roughClosure (pairRoughFamily f) A ∧
      ((a < b ∧ Set.Icc a b ⊆ roughClosure (pairRoughFamily f) A) ∨
        (b < a ∧ Set.Icc b a ⊆ roughClosure (pairRoughFamily f) A)) := by
  let b : X := (Equiv.ofBijective f hf).symm a
  have hfb : f b = a := Equiv.ofBijective_apply_symm_apply f hf a
  have hba : b ≠ a := fun h ↦ hne b (h ▸ hfb)
  have huIcc : Set.uIcc a b ⊆ roughClosure (pairRoughFamily f) A :=
    uIcc_subset_roughClosure_pairRoughFamily hmono hconv ha hfb
  have hdisj :
      (a < b ∧ Set.Icc a b ⊆ roughClosure (pairRoughFamily f) A) ∨
        (b < a ∧ Set.Icc b a ⊆ roughClosure (pairRoughFamily f) A) :=
    (lt_or_gt_of_ne hba.symm).elim
      (fun hab ↦ Or.inl ⟨hab, Set.uIcc_of_le hab.le ▸ huIcc⟩)
      (fun hba' ↦ Or.inr ⟨hba', Set.uIcc_of_ge hba'.le ▸ huIcc⟩)
  refine ⟨b, ⟨hfb, huIcc, hdisj⟩, fun _ hb' ↦ hf.1 (hb'.1.trans hfb.symm)⟩

theorem nonvacuous_cor1_upperRayReal :
    let τ : TopologicalSpace ℝ :=
      { IsOpen := IsUpperSet
        isOpen_univ := isUpperSet_univ
        isOpen_inter := fun _ _ h₁ h₂ ↦ h₁.inter h₂
        isOpen_sUnion := fun _ hS ↦ isUpperSet_sUnion hS }
    let f : ℝ → ℝ := fun x ↦ x + 2
    Function.Bijective f ∧ (∀ x : ℝ, f x ≠ x) ∧ Monotone f ∧
      (∀ U : Set ℝ, @IsOpen ℝ τ U → U.OrdConnected) ∧
      Set.Icc (0 : ℝ) 2 ⊆ @roughClosure ℝ τ (pairRoughFamily f) {2} := by
  intro τ f
  have hmono : Monotone f := fun _ _ hxy ↦ by dsimp [f]; linarith
  have hconv : ∀ U : Set ℝ, @IsOpen ℝ τ U → U.OrdConnected := fun _ hU ↦ hU.ordConnected
  refine ⟨⟨fun _ _ h ↦ by dsimp [f] at h; linarith, fun y ↦ ⟨y - 2, by dsimp [f]; ring⟩⟩,
    fun _ h ↦ by dsimp [f] at h; linarith, hmono, hconv, ?_⟩
  have hu := @uIcc_subset_roughClosure_pairRoughFamily ℝ _ τ f hmono hconv {2} 2 0
    (mem_singleton 2) (by dsimp [f]; norm_num)
  rwa [Set.uIcc_of_ge (by norm_num)] at hu

end Theorem2_4

/-! ### Theorem 2.5, Example 2, and Remark 2: Finite products -/

section Products

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[simp]
theorem roughClosure_prod (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (A : Set X) (B : Set Y) :
    roughClosure (ℱ.prod ℒ) (A ×ˢ B) = roughClosure ℱ A ×ˢ roughClosure ℒ B := by
  ext ⟨x, y⟩
  simp only [mem_prod, mem_roughClosure_iff_inter_closure_nonempty, RoughFamily.prod_apply,
    closure_prod_eq, prod_inter_prod, prod_nonempty_iff]

@[simp]
theorem roughInterior_prod (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (A : Set X) (B : Set Y) :
    roughInterior (ℱ.prod ℒ) (A ×ˢ B) = roughInterior ℱ A ×ˢ roughInterior ℒ B := by
  ext ⟨x, y⟩
  rw [mem_roughInterior_iff_subset_interior, RoughFamily.prod_apply, interior_prod_eq, mem_prod,
    mem_roughInterior_iff_subset_interior, mem_roughInterior_iff_subset_interior,
    prod_subset_prod_iff]
  exact ⟨fun h ↦ h.elim id fun hemp ↦ hemp.elim
      (fun h₁ ↦ False.elim ((ℱ.apply_nonempty x).ne_empty h₁))
      (fun h₂ ↦ False.elim ((ℒ.apply_nonempty y).ne_empty h₂)),
    fun h ↦ Or.inl h⟩

theorem roughClosure_prod_subset_of_le {𝒢 : RoughFamily (X × Y)} {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} (h : 𝒢 ≤ ℱ.prod ℒ) (A : Set X) (B : Set Y) :
    roughClosure 𝒢 (A ×ˢ B) ⊆ roughClosure ℱ A ×ˢ roughClosure ℒ B :=
  roughClosure_prod ℱ ℒ A B ▸ roughClosure_mono_family h (A ×ˢ B)

theorem roughInterior_prod_subset_of_le {𝒢 : RoughFamily (X × Y)} {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} (h : 𝒢 ≤ ℱ.prod ℒ) (A : Set X) (B : Set Y) :
    roughInterior ℱ A ×ˢ roughInterior ℒ B ⊆ roughInterior 𝒢 (A ×ˢ B) :=
  roughInterior_prod ℱ ℒ A B ▸ roughInterior_antitone h (A ×ˢ B)

theorem subset_roughClosure_prod_of_le {𝒢 : RoughFamily (X × Y)} {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} (h : ℱ.prod ℒ ≤ 𝒢) (A : Set X) (B : Set Y) :
    roughClosure ℱ A ×ˢ roughClosure ℒ B ⊆ roughClosure 𝒢 (A ×ˢ B) :=
  roughClosure_prod ℱ ℒ A B ▸ roughClosure_mono_family h (A ×ˢ B)

theorem subset_roughInterior_prod_of_le {𝒢 : RoughFamily (X × Y)} {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} (h : ℱ.prod ℒ ≤ 𝒢) (A : Set X) (B : Set Y) :
    roughInterior 𝒢 (A ×ˢ B) ⊆ roughInterior ℱ A ×ˢ roughInterior ℒ B :=
  roughInterior_prod ℱ ℒ A B ▸ roughInterior_antitone h (A ×ˢ B)

/-- On $T_1$ spaces, `𝒢 ≠ ℱ.prod ℒ` iff some singleton product `{a} ×ˢ {b}` separates
`roughClosure 𝒢 ({a} ×ˢ {b})` from `roughClosure ℱ {a} ×ˢ roughClosure ℒ {b}`. -/
theorem ne_prod_iff_exists_singleton_roughClosure_symmDiff_nonempty [T1Space X] [T1Space Y]
    {𝒢 : RoughFamily (X × Y)} {ℱ : RoughFamily X} {ℒ : RoughFamily Y} :
    𝒢 ≠ ℱ.prod ℒ ↔
      ∃ (a : X) (b : Y),
        (symmDiff (roughClosure 𝒢 ({a} ×ˢ {b}))
          (roughClosure ℱ {a} ×ˢ roughClosure ℒ {b})).Nonempty := by
  constructor
  · intro hne
    have hex : ∃ p : X × Y, 𝒢 p ≠ (ℱ.prod ℒ) p := by
      by_contra hall; push Not at hall; exact hne (RoughFamily.ext hall)
    rcases hex with ⟨p, hp⟩
    rcases Set.symmDiff_nonempty.mpr hp with ⟨⟨a, b⟩, hab⟩
    refine ⟨a, b, p, ?_⟩
    have hG : p ∈ roughClosure 𝒢 ({a} ×ˢ {b}) ↔ (a, b) ∈ 𝒢 p := by
      rw [Set.singleton_prod_singleton, mem_roughClosure_iff_inter_closure_nonempty,
        isClosed_singleton.closure_eq, inter_singleton_nonempty]
    have hFL : p ∈ roughClosure ℱ {a} ×ˢ roughClosure ℒ {b} ↔ (a, b) ∈ (ℱ.prod ℒ) p := by
      rw [mem_prod, mem_roughClosure_iff_inter_closure_nonempty,
        mem_roughClosure_iff_inter_closure_nonempty, isClosed_singleton.closure_eq,
        isClosed_singleton.closure_eq, inter_singleton_nonempty, inter_singleton_nonempty,
        RoughFamily.prod_apply, mem_prod]
    simp only [Set.mem_symmDiff, hG, hFL] at hab ⊢; exact hab
  · rintro ⟨a, b, hne⟩ heq
    rw [heq, roughClosure_prod, symmDiff_self] at hne; exact not_nonempty_empty hne

end Products

section Example2AndRemark2

/-- The unit-radius open-interval rough family $x \mapsto (x - 1, x + 1)$ on $\mathbb{R}$. -/
def example2FactorRoughFamily : RoughFamily ℝ := realIooRoughFamily 1 zero_lt_one
@[simp, grind =] lemma example2FactorRoughFamily_apply (x : ℝ) :
    example2FactorRoughFamily x = Set.Ioo (x - 1) (x + 1) := rfl

/-- The half-radius box rough family on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def example2BoxRoughFamily : RoughFamily (ℝ × ℝ) where
  toFun p := Set.Ioo (p.1 - 1 / 2) (p.1 + 1 / 2) ×ˢ Set.Ioo (p.2 - 1 / 2) (p.2 + 1 / 2)
  mem_self p := by exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
@[simp, grind =] lemma example2BoxRoughFamily_apply (p : ℝ × ℝ) :
    example2BoxRoughFamily p =
      Set.Ioo (p.1 - 1 / 2) (p.1 + 1 / 2) ×ˢ Set.Ioo (p.2 - 1 / 2) (p.2 + 1 / 2) := rfl

lemma example2BoxRoughFamily_eq_prod :
    example2BoxRoughFamily =
      (realIooRoughFamily (1 / 2) (by norm_num)).prod
        (realIooRoughFamily (1 / 2) (by norm_num)) := by ext p; rfl

theorem example2_roughClosure_prod_ne :
    let A := Set.Ioo (0 : ℝ) 5; let B := Set.Ioo (1 : ℝ) 6
    roughClosure example2FactorRoughFamily A = Set.Ioo (-1) 6 ∧
      roughClosure example2FactorRoughFamily B = Set.Ioo 0 7 ∧
      ((-1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
        roughClosure example2FactorRoughFamily A ×ˢ roughClosure example2FactorRoughFamily B ∧
      ((-1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ roughClosure example2BoxRoughFamily (A ×ˢ B) ∧
      roughClosure example2BoxRoughFamily (A ×ˢ B) ≠
        roughClosure example2FactorRoughFamily A ×ˢ roughClosure example2FactorRoughFamily B := by
  intro A B
  have hA : roughClosure example2FactorRoughFamily A = Set.Ioo (-1) 6 := by
    rw [example2FactorRoughFamily,
      roughClosure_realIooRoughFamily_Ioo zero_lt_one (by norm_num : (0 : ℝ) < 5)]; norm_num
  have hB : roughClosure example2FactorRoughFamily B = Set.Ioo 0 7 := by
    rw [example2FactorRoughFamily,
      roughClosure_realIooRoughFamily_Ioo zero_lt_one (by norm_num : (1 : ℝ) < 6)]; norm_num
  have hG : roughClosure example2BoxRoughFamily (A ×ˢ B) =
      Set.Ioo (-1 / 2 : ℝ) (11 / 2) ×ˢ Set.Ioo (1 / 2 : ℝ) (13 / 2) := by
    rw [example2BoxRoughFamily_eq_prod, roughClosure_prod,
      roughClosure_realIooRoughFamily_Ioo (by norm_num) (by norm_num : (0 : ℝ) < 5),
      roughClosure_realIooRoughFamily_Ioo (by norm_num) (by norm_num : (1 : ℝ) < 6)]; norm_num
  have hmem : ((-1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
      roughClosure example2FactorRoughFamily A ×ˢ roughClosure example2FactorRoughFamily B := by
    rw [hA, hB]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hnmem : ((-1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ roughClosure example2BoxRoughFamily (A ×ˢ B) := by
    rw [hG]; rintro ⟨⟨h₁, _⟩, _⟩; exact lt_irrefl _ h₁
  exact ⟨hA, hB, hmem, hnmem, fun heq ↦ hnmem (heq ▸ hmem)⟩

theorem example2_roughInterior_prod_ne :
    let A := Set.Ioo (0 : ℝ) 5; let B := Set.Ioo (1 : ℝ) 6
    roughInterior example2FactorRoughFamily A = Set.Icc 1 4 ∧
      roughInterior example2FactorRoughFamily B = Set.Icc 2 5 ∧
      roughInterior example2BoxRoughFamily (A ×ˢ B) =
        Set.Icc (1 / 2) (9 / 2) ×ˢ Set.Icc (3 / 2) (11 / 2) ∧
      roughInterior example2BoxRoughFamily (A ×ˢ B) ≠
        roughInterior example2FactorRoughFamily A ×ˢ roughInterior example2FactorRoughFamily B := by
  intro A B
  have hA : roughInterior example2FactorRoughFamily A = Set.Icc 1 4 := by
    rw [example2FactorRoughFamily,
      roughInterior_realIooRoughFamily_Ioo zero_lt_one (by norm_num : (0 : ℝ) + 1 ≤ 5 - 1)]
    norm_num
  have hB : roughInterior example2FactorRoughFamily B = Set.Icc 2 5 := by
    rw [example2FactorRoughFamily,
      roughInterior_realIooRoughFamily_Ioo zero_lt_one (by norm_num : (1 : ℝ) + 1 ≤ 6 - 1)]
    norm_num
  have hG : roughInterior example2BoxRoughFamily (A ×ˢ B) =
      Set.Icc (1 / 2 : ℝ) (9 / 2) ×ˢ Set.Icc (3 / 2 : ℝ) (11 / 2) := by
    rw [example2BoxRoughFamily_eq_prod, roughInterior_prod,
      roughInterior_realIooRoughFamily_Ioo (by norm_num)
        (by norm_num : (0 : ℝ) + 1 / 2 ≤ 5 - 1 / 2),
      roughInterior_realIooRoughFamily_Ioo (by norm_num)
        (by norm_num : (1 : ℝ) + 1 / 2 ≤ 6 - 1 / 2)]; norm_num
  refine ⟨hA, hB, hG, fun heq ↦ ?_⟩
  have hmem : ((1 / 2 : ℝ), (3 / 2 : ℝ)) ∈
      Set.Icc (1 / 2 : ℝ) (9 / 2) ×ˢ Set.Icc (3 / 2 : ℝ) (11 / 2) :=
    ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  rw [← hG, heq, hA, hB] at hmem; linarith [hmem.1.1]

lemma example2_pointwise_ne_prod :
    example2FactorRoughFamily ≠ ⊥ ∧ example2BoxRoughFamily ≠ ⊥ ∧
      ∀ p : ℝ × ℝ,
        example2BoxRoughFamily p ≠
          example2FactorRoughFamily p.1 ×ˢ example2FactorRoughFamily p.2 := by
  refine ⟨RoughFamily.ne_bot_iff.mpr ⟨0, 1 / 2, by simp; norm_num, by norm_num⟩,
    RoughFamily.ne_bot_iff.mpr ⟨(0, 0), (1 / 4, 0), by simp; norm_num, fun h ↦ by
      have h₁ := congrArg Prod.fst h; norm_num at h₁⟩, fun p heq ↦ ?_⟩
  have hmem : (p.1 + 3 / 4, p.2) ∈
      example2FactorRoughFamily p.1 ×ˢ example2FactorRoughFamily p.2 := by
    simp only [mem_prod, example2FactorRoughFamily_apply, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [← heq, example2BoxRoughFamily_apply, mem_prod, Set.mem_Ioo] at hmem; linarith [hmem.1.2]

theorem counterexample_remark2_iii_example2_roughInterior :
    let A := Set.Ioo (0 : ℝ) (1 / 2); let B := Set.Ioo (0 : ℝ) (1 / 2)
    (∀ p : ℝ × ℝ, example2BoxRoughFamily p ≠
        example2FactorRoughFamily p.1 ×ˢ example2FactorRoughFamily p.2) ∧
      symmDiff (roughInterior example2FactorRoughFamily A ×ˢ
          roughInterior example2FactorRoughFamily B)
        (roughInterior example2BoxRoughFamily (A ×ˢ B)) = ∅ := by
  intro A B
  refine ⟨example2_pointwise_ne_prod.2.2, ?_⟩
  have hemp : ∀ {r : ℝ} (_hr : 1 / 4 < r),
      roughInterior (realIooRoughFamily r (by linarith)) A = ∅ := by
    intro r hr; ext x
    rw [mem_roughInterior_iff_subset_interior, isOpen_Ioo.interior_eq,
      realIooRoughFamily_apply, mem_empty_iff_false, iff_false]
    intro hsub
    have h₁ : x - 1 / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) := hsub ⟨by linarith, by linarith⟩
    have h₂ : x + 1 / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) := hsub ⟨by linarith, by linarith⟩
    linarith [h₁.1, h₂.2]
  rw [example2FactorRoughFamily, example2BoxRoughFamily_eq_prod, roughInterior_prod,
    hemp (by norm_num : (1 / 4 : ℝ) < 1), hemp (by norm_num : (1 / 4 : ℝ) < 1 / 2)]; simp

theorem counterexample_remark2_iii_example2_roughClosure :
    let A := Set.range ((↑) : ℚ → ℝ); let B := Set.range ((↑) : ℚ → ℝ)
    (∀ p : ℝ × ℝ, example2BoxRoughFamily p ≠
        example2FactorRoughFamily p.1 ×ˢ example2FactorRoughFamily p.2) ∧
      symmDiff (roughClosure example2BoxRoughFamily (A ×ˢ B))
        (roughClosure example2FactorRoughFamily A ×ˢ roughClosure example2FactorRoughFamily B) =
          ∅ := by
  intro A B
  refine ⟨example2_pointwise_ne_prod.2.2, ?_⟩
  have hclQ : closure A = Set.univ := Rat.denseRange_cast.closure_eq
  have huniv : ∀ ℋ : RoughFamily ℝ, roughClosure ℋ A = Set.univ := fun ℋ ↦ by
    ext x; simp [mem_roughClosure_iff_inter_closure_nonempty, hclQ, ℋ.apply_nonempty x]
  rw [example2BoxRoughFamily_eq_prod, roughClosure_prod,
    huniv (realIooRoughFamily (1 / 2) (by norm_num)), huniv example2FactorRoughFamily]; simp

/-- Punctured-antipode rough family on `Bool × Bool`: `p ↦ {q | q ≠ (!p.1, !p.2)}`. -/
def boolPuncturedRoughFamily : RoughFamily (Bool × Bool) where
  toFun p := {q : Bool × Bool | q ≠ (!p.1, !p.2)}
  mem_self p h := by have h₁ := congrArg Prod.fst h; cases hp : p.1 <;> simp [hp] at h₁
@[simp, grind =] lemma boolPuncturedRoughFamily_apply (p : Bool × Bool) :
    boolPuncturedRoughFamily p = {q : Bool × Bool | q ≠ (!p.1, !p.2)} := rfl

theorem counterexample_remark2_iii_bool_roughInterior_forall :
    let ℱ : RoughFamily Bool := ⊤; let ℒ : RoughFamily Bool := ⊤
    let 𝒢 : RoughFamily (Bool × Bool) := boolPuncturedRoughFamily
    ℱ ≠ ⊥ ∧ ℒ ≠ ⊥ ∧ 𝒢 ≠ ⊥ ∧ (∀ p : Bool × Bool, 𝒢 p ≠ ℱ p.1 ×ˢ ℒ p.2) ∧
      ∀ A B : Set Bool, roughInterior 𝒢 (A ×ˢ B) = roughInterior ℱ A ×ˢ roughInterior ℒ B := by
  intro ℱ ℒ 𝒢
  refine ⟨RoughFamily.ne_bot_iff.mpr ⟨true, false, mem_univ _, by decide⟩,
    RoughFamily.ne_bot_iff.mpr ⟨true, false, mem_univ _, by decide⟩,
    RoughFamily.ne_bot_iff.mpr ⟨(true, true), (true, false),
      by change (true, false) ≠ (!true, !true); decide, by decide⟩,
    fun p heq ↦ ?_, fun A B ↦ ?_⟩
  · have hmem : (!p.1, !p.2) ∈ ℱ p.1 ×ˢ ℒ p.2 := ⟨mem_univ _, mem_univ _⟩
    rw [← heq] at hmem; exact hmem rfl
  · have htop : ∀ {S : Set Bool}, S ≠ Set.univ → roughInterior (⊤ : RoughFamily Bool) S = ∅ := by
      intro S hS; obtain ⟨c, hc⟩ := not_forall.mp fun h ↦ hS (eq_univ_of_forall h)
      ext z; rw [mem_roughInterior_iff_subset_interior, (isOpen_discrete S).interior_eq,
        mem_empty_iff_false, iff_false]; exact fun hsub ↦ hc (hsub (mem_univ c))
    by_cases hA : A = Set.univ
    · by_cases hB : B = Set.univ
      · rw [hA, hB, univ_prod_univ, roughInterior_univ, roughInterior_univ, univ_prod_univ]
      · obtain ⟨b₀, hb₀⟩ := not_forall.mp fun h ↦ hB (eq_univ_of_forall h)
        have hempG : roughInterior 𝒢 (A ×ˢ B) = ∅ := by
          ext p; rw [mem_roughInterior_iff_subset_interior, (isOpen_discrete (A ×ˢ B)).interior_eq,
            boolPuncturedRoughFamily_apply, mem_empty_iff_false, iff_false]
          intro hsub
          have hne : (p.1, b₀) ≠ (!p.1, !p.2) := fun h ↦ by
            have h₁ := congrArg Prod.fst h; cases hp : p.1 <;> simp [hp] at h₁
          exact hb₀ (hsub hne).2
        rw [htop hB, hempG, prod_empty]
    · obtain ⟨a₀, ha₀⟩ := not_forall.mp fun h ↦ hA (eq_univ_of_forall h)
      have hempG : roughInterior 𝒢 (A ×ˢ B) = ∅ := by
        ext p; rw [mem_roughInterior_iff_subset_interior, (isOpen_discrete (A ×ˢ B)).interior_eq,
          boolPuncturedRoughFamily_apply, mem_empty_iff_false, iff_false]
        intro hsub
        have hne : (a₀, p.2) ≠ (!p.1, !p.2) := fun h ↦ by
          have h₂ := congrArg Prod.snd h; cases hp : p.2 <;> simp [hp] at h₂
        exact ha₀ (hsub hne).1
      rw [htop hA, hempG, empty_prod]

end Example2AndRemark2

/-! ### Definition 2.2 & Example 3: Rough density and rough separability -/

section RoughSeparability

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A ⊆ X` is **rough dense** (`ℱ`-dense) in `X` if `roughClosure ℱ A = Set.univ`. -/
def IsRoughDense (ℱ : RoughFamily X) (A : Set X) : Prop := roughClosure ℱ A = Set.univ
lemma isRoughDense_def (ℱ : RoughFamily X) (A : Set X) :
    IsRoughDense ℱ A = (roughClosure ℱ A = Set.univ) := rfl
@[grind =] lemma isRoughDense_iff {ℱ : RoughFamily X} {A : Set X} :
    IsRoughDense ℱ A ↔ roughClosure ℱ A = Set.univ := Iff.rfl

theorem isRoughDense_iff_forall_inter_closure_nonempty {ℱ : RoughFamily X} {A : Set X} :
    IsRoughDense ℱ A ↔ ∀ x : X, (ℱ x ∩ closure A).Nonempty := by
  rw [IsRoughDense, eq_univ_iff_forall]; simp only [mem_roughClosure_iff_inter_closure_nonempty]

@[simp] theorem isRoughDense_bot_iff {A : Set X} :
    IsRoughDense (⊥ : RoughFamily X) A ↔ Dense A := by
  rw [IsRoughDense, roughClosure_bot, dense_iff_closure_eq]

lemma Dense.isRoughDense {A : Set X} (hA : Dense A) (ℱ : RoughFamily X) : IsRoughDense ℱ A := by
  rw [IsRoughDense, ← univ_subset_iff, ← hA.closure_eq]; exact closure_subset_roughClosure ℱ A

lemma IsRoughDense.mono_roughFamily {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) {A : Set X}
    (hA : IsRoughDense ℱ A) : IsRoughDense ℛ A := by
  rw [IsRoughDense, ← univ_subset_iff, ← hA]; exact roughClosure_mono_family h A

/-- A space `X` is **rough separable** (`ℱ`-separable) if it has a countable `ℱ`-dense subset. -/
def IsRoughSeparable (ℱ : RoughFamily X) : Prop := ∃ A : Set X, A.Countable ∧ IsRoughDense ℱ A
lemma isRoughSeparable_def (ℱ : RoughFamily X) :
    IsRoughSeparable ℱ = (∃ A : Set X, A.Countable ∧ IsRoughDense ℱ A) := rfl
@[grind =] lemma isRoughSeparable_iff {ℱ : RoughFamily X} :
    IsRoughSeparable ℱ ↔ ∃ A : Set X, A.Countable ∧ IsRoughDense ℱ A := Iff.rfl

@[simp] theorem isRoughSeparable_bot_iff :
    IsRoughSeparable (⊥ : RoughFamily X) ↔ SeparableSpace X := by
  simp only [IsRoughSeparable, isRoughDense_bot_iff, TopologicalSpace.separableSpace_iff]

theorem SeparableSpace.isRoughSeparable [SeparableSpace X] (ℱ : RoughFamily X) :
    IsRoughSeparable ℱ := by
  rcases exists_countable_dense X with ⟨A, hAcount, hAdense⟩
  exact ⟨A, hAcount, Dense.isRoughDense hAdense ℱ⟩

lemma IsRoughSeparable.mono_roughFamily {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ)
    (hℱ : IsRoughSeparable ℱ) : IsRoughSeparable ℛ := by
  rcases hℱ with ⟨A, hAcount, hAdense⟩; exact ⟨A, hAcount, hAdense.mono_roughFamily h⟩

end RoughSeparability

section Example3

/-- The closed-interval rough family `x ↦ [x, x + α]` on `ℝ` for `α ≥ 0`. -/
def realIccShiftRoughFamily (α : ℝ) (hα : 0 ≤ α) : RoughFamily ℝ where
  toFun x := Set.Icc x (x + α)
  mem_self x := by exact ⟨le_rfl, by linarith⟩
@[simp, grind =] lemma realIccShiftRoughFamily_apply (α : ℝ) (hα : 0 ≤ α) (x : ℝ) :
    realIccShiftRoughFamily α hα x = Set.Icc x (x + α) := rfl

theorem not_separableSpace_real_discrete : ¬ @SeparableSpace ℝ ⊥ := by
  let _ : TopologicalSpace ℝ := ⊥; have _ : DiscreteTopology ℝ := ⟨rfl⟩
  intro hsep
  rcases @SeparableSpace.exists_countable_dense ℝ ⊥ hsep with ⟨A, hAcount, hAdense⟩
  have hcl : closure A = A := (isClosed_discrete A).closure_eq
  rw [hAdense.closure_eq] at hcl
  exact not_countable_iff.mpr (inferInstance : Uncountable ℝ)
    (Set.countable_univ_iff.mp (hcl ▸ hAcount))

theorem isRoughDense_int_real_discrete :
    @IsRoughDense ℝ ⊥ (realIccShiftRoughFamily 1 zero_le_one) (Set.range ((↑) : ℤ → ℝ)) := by
  let _ : TopologicalSpace ℝ := ⊥; have _ : DiscreteTopology ℝ := ⟨rfl⟩
  rw [isRoughDense_iff_forall_inter_closure_nonempty]
  intro x; rw [(isClosed_discrete _).closure_eq]
  exact ⟨(⌈x⌉ : ℝ), ⟨Int.le_ceil x, (Int.ceil_lt_add_one x).le⟩, ⌈x⌉, rfl⟩

theorem isRoughSeparable_unitIcc_real_discrete :
    @IsRoughSeparable ℝ ⊥ (realIccShiftRoughFamily 1 zero_le_one) :=
  ⟨Set.range ((↑) : ℤ → ℝ), Set.countable_range _, isRoughDense_int_real_discrete⟩

theorem isRoughDense_rat_real_discrete {α : ℝ} (hα : 0 < α) :
    @IsRoughDense ℝ ⊥ (realIccShiftRoughFamily α hα.le) (Set.range ((↑) : ℚ → ℝ)) := by
  let _ : TopologicalSpace ℝ := ⊥; have _ : DiscreteTopology ℝ := ⟨rfl⟩
  rw [isRoughDense_iff_forall_inter_closure_nonempty]
  intro x; rw [(isClosed_discrete _).closure_eq]
  rcases exists_rat_btwn (by linarith : x < x + α) with ⟨q, hxq, hqxα⟩
  exact ⟨(q : ℝ), ⟨hxq.le, hqxα.le⟩, q, rfl⟩

theorem isRoughSeparable_posIcc_real_discrete {α : ℝ} (hα : 0 < α) :
    @IsRoughSeparable ℝ ⊥ (realIccShiftRoughFamily α hα.le) :=
  ⟨Set.range ((↑) : ℚ → ℝ), Set.countable_range _, isRoughDense_rat_real_discrete hα⟩

end Example3

/-! ### Definition 2.3, Example 4, Remark 3, and Theorems 2.6–2.8: Rough open and closed sets -/

section RoughOpenAndClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A ⊆ X` is **rough closed** (`ℱ`-closed) if `roughClosure ℱ A = A`. -/
def IsRoughClosed (ℱ : RoughFamily X) (A : Set X) : Prop := roughClosure ℱ A = A
lemma isRoughClosed_def (ℱ : RoughFamily X) (A : Set X) :
    IsRoughClosed ℱ A = (roughClosure ℱ A = A) := rfl

/-- A subset `A ⊆ X` is **rough open** (`ℱ`-open) if `roughInterior ℱ A = A`. -/
def IsRoughOpen (ℱ : RoughFamily X) (A : Set X) : Prop := roughInterior ℱ A = A
lemma isRoughOpen_def (ℱ : RoughFamily X) (A : Set X) :
    IsRoughOpen ℱ A = (roughInterior ℱ A = A) := rfl

lemma IsRoughClosed.roughClosure_eq {ℱ : RoughFamily X} {A : Set X} (hA : IsRoughClosed ℱ A) :
    roughClosure ℱ A = A := hA
lemma IsRoughOpen.roughInterior_eq {ℱ : RoughFamily X} {A : Set X} (hA : IsRoughOpen ℱ A) :
    roughInterior ℱ A = A := hA

theorem isRoughClosed_iff_subset {ℱ : RoughFamily X} {A : Set X} :
    IsRoughClosed ℱ A ↔ roughClosure ℱ A ⊆ A :=
  ⟨fun h ↦ h.le, fun h ↦ Subset.antisymm h (subset_roughClosure ℱ A)⟩

theorem isRoughOpen_iff_subset {ℱ : RoughFamily X} {A : Set X} :
    IsRoughOpen ℱ A ↔ A ⊆ roughInterior ℱ A :=
  ⟨fun h ↦ h.ge, fun h ↦ Subset.antisymm (roughInterior_subset ℱ A) h⟩

/-- `A` is `ℱ`-open iff `A` is open and `∀ x ∈ A, ℱ x ⊆ A`. -/
theorem isRoughOpen_iff {ℱ : RoughFamily X} {A : Set X} :
    IsRoughOpen ℱ A ↔ IsOpen A ∧ ∀ x ∈ A, ℱ x ⊆ A := by
  rw [isRoughOpen_iff_subset]
  constructor
  · intro h
    have hop : IsOpen A := subset_interior_iff_isOpen.mp fun x hx ↦
      (mem_roughInterior_iff_subset_interior.mp (h hx)) (ℱ.mem_self x)
    exact ⟨hop, fun x hx ↦ (mem_roughInterior_iff_subset_interior.mp (h hx)).trans interior_subset⟩
  · rintro ⟨hop, hsat⟩ x hx
    rw [mem_roughInterior_iff_subset_interior, hop.interior_eq]; exact hsat x hx

lemma IsRoughOpen.isOpen {ℱ : RoughFamily X} {A : Set X} (hA : IsRoughOpen ℱ A) : IsOpen A :=
  (isRoughOpen_iff.mp hA).1
lemma IsRoughOpen.subset_of_mem {ℱ : RoughFamily X} {A : Set X} (hA : IsRoughOpen ℱ A) {x : X}
    (hx : x ∈ A) : ℱ x ⊆ A := (isRoughOpen_iff.mp hA).2 x hx

/-- `A` is `ℱ`-closed iff `A` is closed and `∀ x, (ℱ x ∩ A).Nonempty → x ∈ A`. -/
theorem isRoughClosed_iff {ℱ : RoughFamily X} {A : Set X} :
    IsRoughClosed ℱ A ↔ IsClosed A ∧ ∀ x : X, (ℱ x ∩ A).Nonempty → x ∈ A := by
  rw [isRoughClosed_iff_subset]
  constructor
  · intro h
    have hcl : IsClosed A := isClosed_of_closure_subset ((closure_subset_roughClosure ℱ A).trans h)
    refine ⟨hcl, fun x hx ↦ h ?_⟩
    rw [mem_roughClosure_iff_inter_closure_nonempty, hcl.closure_eq]; exact hx
  · rintro ⟨hcl, hsat⟩ x hx
    rw [mem_roughClosure_iff_inter_closure_nonempty, hcl.closure_eq] at hx; exact hsat x hx

lemma IsRoughClosed.isClosed {ℱ : RoughFamily X} {A : Set X} (hA : IsRoughClosed ℱ A) :
    IsClosed A := (isRoughClosed_iff.mp hA).1
lemma IsRoughClosed.mem_of_inter_nonempty {ℱ : RoughFamily X} {A : Set X}
    (hA : IsRoughClosed ℱ A) {x : X} (hx : (ℱ x ∩ A).Nonempty) : x ∈ A :=
  (isRoughClosed_iff.mp hA).2 x hx

@[simp, grind =] theorem isRoughOpen_bot_iff {A : Set X} :
    IsRoughOpen (⊥ : RoughFamily X) A ↔ IsOpen A := by simp [isRoughOpen_iff]
@[simp, grind =] theorem isRoughClosed_bot_iff {A : Set X} :
    IsRoughClosed (⊥ : RoughFamily X) A ↔ IsClosed A := by
  simp [IsRoughClosed, closure_eq_iff_isClosed]

@[simp] theorem isRoughOpen_top_iff {A : Set X} :
    IsRoughOpen (⊤ : RoughFamily X) A ↔ A = ∅ ∨ A = Set.univ := by
  rw [isRoughOpen_iff]
  refine ⟨fun ⟨_, hsat⟩ ↦ ?_, fun h ↦ h.elim (fun hA ↦ by simp [hA]) (fun hA ↦ by simp [hA])⟩
  by_cases hne : A.Nonempty
  · rcases hne with ⟨x, hx⟩; exact Or.inr (univ_subset_iff.mp (hsat x hx))
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

theorem isRoughOpen_iff_of_discreteTopology [DiscreteTopology X] {ℱ : RoughFamily X} {A : Set X} :
    IsRoughOpen ℱ A ↔ ∀ x ∈ A, ℱ x ⊆ A := by rw [isRoughOpen_iff]; simp
@[simp, grind ←] theorem isRoughClosed_empty (ℱ : RoughFamily X) :
    IsRoughClosed ℱ (∅ : Set X) := roughClosure_empty ℱ
@[simp, grind ←] theorem isRoughOpen_empty (ℱ : RoughFamily X) :
    IsRoughOpen ℱ (∅ : Set X) := roughInterior_empty ℱ
@[simp, grind ←] theorem isRoughClosed_univ (ℱ : RoughFamily X) :
    IsRoughClosed ℱ (Set.univ : Set X) := roughClosure_univ ℱ
@[simp, grind ←] theorem isRoughOpen_univ (ℱ : RoughFamily X) :
    IsRoughOpen ℱ (Set.univ : Set X) := roughInterior_univ ℱ

theorem IsRoughOpen.inter {ℱ : RoughFamily X} {A B : Set X} (hA : IsRoughOpen ℱ A)
    (hB : IsRoughOpen ℱ B) : IsRoughOpen ℱ (A ∩ B) := by
  rw [IsRoughOpen, roughInterior_inter, hA.roughInterior_eq, hB.roughInterior_eq]

theorem IsRoughOpen.sUnion {ℱ : RoughFamily X} {𝒮 : Set (Set X)}
    (h𝒮 : ∀ U ∈ 𝒮, IsRoughOpen ℱ U) : IsRoughOpen ℱ (⋃₀ 𝒮) := by
  rw [isRoughOpen_iff]
  refine ⟨isOpen_sUnion fun U hU ↦ (h𝒮 U hU).isOpen, ?_⟩
  rintro x ⟨U, hU𝒮, hxU⟩; exact ((h𝒮 U hU𝒮).subset_of_mem hxU).trans (subset_sUnion_of_mem hU𝒮)

theorem IsRoughOpen.union {ℱ : RoughFamily X} {A B : Set X} (hA : IsRoughOpen ℱ A)
    (hB : IsRoughOpen ℱ B) : IsRoughOpen ℱ (A ∪ B) := by
  rw [← sUnion_pair]; exact IsRoughOpen.sUnion (by rintro U (rfl | rfl) <;> assumption)

theorem IsRoughOpen.iUnion {ι : Sort*} {ℱ : RoughFamily X} {U : ι → Set X}
    (hU : ∀ i, IsRoughOpen ℱ (U i)) : IsRoughOpen ℱ (⋃ i, U i) := by
  rw [← sUnion_range]; exact IsRoughOpen.sUnion (by rintro _ ⟨i, rfl⟩; exact hU i)

/-- `A` is `ℱ`-closed iff `Aᶜ` is `ℱ`-open. -/
theorem isRoughClosed_iff_isRoughOpen_compl {ℱ : RoughFamily X} {A : Set X} :
    IsRoughClosed ℱ A ↔ IsRoughOpen ℱ Aᶜ := by
  rw [IsRoughClosed, IsRoughOpen, ← compl_roughClosure, compl_inj_iff]

theorem isRoughOpen_iff_isRoughClosed_compl {ℱ : RoughFamily X} {A : Set X} :
    IsRoughOpen ℱ A ↔ IsRoughClosed ℱ Aᶜ := by
  rw [isRoughClosed_iff_isRoughOpen_compl, compl_compl]

lemma IsRoughClosed.isRoughOpen_compl {ℱ : RoughFamily X} {A : Set X} (hA : IsRoughClosed ℱ A) :
    IsRoughOpen ℱ Aᶜ := isRoughClosed_iff_isRoughOpen_compl.mp hA
lemma IsRoughOpen.isRoughClosed_compl {ℱ : RoughFamily X} {A : Set X} (hA : IsRoughOpen ℱ A) :
    IsRoughClosed ℱ Aᶜ := isRoughOpen_iff_isRoughClosed_compl.mp hA

theorem IsRoughClosed.union {ℱ : RoughFamily X} {A B : Set X} (hA : IsRoughClosed ℱ A)
    (hB : IsRoughClosed ℱ B) : IsRoughClosed ℱ (A ∪ B) := by
  rw [IsRoughClosed, roughClosure_union, hA.roughClosure_eq, hB.roughClosure_eq]

theorem IsRoughClosed.sInter {ℱ : RoughFamily X} {𝒮 : Set (Set X)}
    (h𝒮 : ∀ C ∈ 𝒮, IsRoughClosed ℱ C) : IsRoughClosed ℱ (⋂₀ 𝒮) := by
  rw [isRoughClosed_iff_isRoughOpen_compl, compl_sInter]
  exact IsRoughOpen.sUnion (by rintro _ ⟨C, hC, rfl⟩; exact (h𝒮 C hC).isRoughOpen_compl)

theorem IsRoughClosed.inter {ℱ : RoughFamily X} {A B : Set X} (hA : IsRoughClosed ℱ A)
    (hB : IsRoughClosed ℱ B) : IsRoughClosed ℱ (A ∩ B) := by
  rw [isRoughClosed_iff_isRoughOpen_compl, compl_inter]
  exact hA.isRoughOpen_compl.union hB.isRoughOpen_compl

theorem IsRoughClosed.iInter {ι : Sort*} {ℱ : RoughFamily X} {C : ι → Set X}
    (hC : ∀ i, IsRoughClosed ℱ (C i)) : IsRoughClosed ℱ (⋂ i, C i) := by
  rw [← sInter_range]; exact IsRoughClosed.sInter (by rintro _ ⟨i, rfl⟩; exact hC i)

theorem closed_not_isRoughClosed_and_open_not_isRoughOpen_example1 :
    IsClosed (Set.Icc (1 : ℝ) 5) ∧ ¬ IsRoughClosed example1RoughFamily (Set.Icc (1 : ℝ) 5) ∧
      IsOpen (Set.Ioo (1 : ℝ) 5) ∧ ¬ IsRoughOpen example1RoughFamily (Set.Ioo (1 : ℝ) 5) :=
  ⟨isClosed_Icc, fun h ↦ not_isClosed_roughClosure_example1 (h.roughClosure_eq.symm ▸ isClosed_Icc),
    isOpen_Ioo, fun h ↦ not_isOpen_roughInterior_example1 (h.roughInterior_eq.symm ▸ isOpen_Ioo)⟩

theorem IsRoughOpen.antitone_roughFamily {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) {A : Set X}
    (hA : IsRoughOpen ℛ A) : IsRoughOpen ℱ A :=
  isRoughOpen_iff_subset.mpr ((isRoughOpen_iff_subset.mp hA).trans (roughInterior_antitone h A))

theorem IsRoughClosed.antitone_roughFamily {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) {A : Set X}
    (hA : IsRoughClosed ℛ A) : IsRoughClosed ℱ A :=
  isRoughClosed_iff_subset.mpr
    ((roughClosure_mono_family h A).trans (isRoughClosed_iff_subset.mp hA))

end RoughOpenAndClosed

/-! ### Example 4, Remark 3(iv), and Theorems 2.7–2.8 -/

section Example4AndRefinement

open TopologicalSpace.SorgenfreyLine

theorem isRoughOpen_sorgenfrey_Ico_zero_one :
    IsRoughOpen sorgenfreyHalfRoughFamily (Set.Ico (ofReal 0) (ofReal 1)) := by
  rw [isRoughOpen_iff]; refine ⟨SorgenfreyLine.isOpen_Ico _ _, fun x hx ↦ ?_⟩
  rw [sorgenfreyHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
  rw [mem_sorgenfreyIco_iff] at hx
  exact ⟨mem_sorgenfreyIco_iff.mpr hx,
    mem_sorgenfreyIco_iff.mpr ⟨by simp; linarith, by simp; linarith⟩⟩

theorem isRoughClosed_sorgenfrey_Ico_zero_one :
    IsRoughClosed sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 0) (ofReal 1)) := by
  rw [isRoughClosed_iff]; refine ⟨SorgenfreyLine.isClosed_Ico _ _, fun x ⟨y, hyG, hyA⟩ ↦ ?_⟩
  rcases mem_insert_iff.mp hyG with rfl | hy'
  · exact hyA
  · rw [mem_singleton_iff.mp hy', mem_sorgenfreyIco_iff, toReal_ofReal] at hyA
    exact mem_sorgenfreyIco_iff.mpr ⟨by linarith, by linarith⟩

theorem not_necessary_thm2_2_ii_sorgenfrey :
    IsOpen (roughInterior sorgenfreyHalfRoughFamily (Set.Ico (ofReal 0) (ofReal 1))) ∧
      ¬ (∀ x : SorgenfreyLine, IsOpen (sorgenfreyHalfRoughFamily x)) ∧
      ¬ (∀ x y : SorgenfreyLine, y ∈ sorgenfreyHalfRoughFamily x →
          sorgenfreyHalfRoughFamily y ⊆ sorgenfreyHalfRoughFamily x) := by
  refine ⟨isRoughOpen_sorgenfrey_Ico_zero_one.roughInterior_eq.symm ▸
      SorgenfreyLine.isOpen_Ico _ _, fun hop ↦ ?_, fun htrans ↦ ?_⟩
  · have h0 := hop (ofReal 0)
    have hsing : sorgenfreyHalfRoughFamily (ofReal 0) = {ofReal 0} := by ext y; simp
    rw [hsing, SorgenfreyLine.isOpen_iff_forall_exists_Ico] at h0
    rcases h0 (ofReal 0) (mem_singleton _) with ⟨b, hb0, hsub⟩
    have hbpos : (0 : ℝ) < b.toReal := hb0
    have hz : ofReal (b.toReal / 2) ∈ Set.Ico (ofReal 0) b :=
      ⟨ofReal_le_ofReal.mpr (by linarith),
        (toReal_lt_toReal (x := ofReal (b.toReal / 2)) (y := b)).mp (by simp; linarith)⟩
    have hzeq : b.toReal / 2 = 0 := congrArg SorgenfreyLine.toReal (mem_singleton_iff.mp (hsub hz))
    linarith
  · have h12 : ofReal 1 ∈ sorgenfreyHalfRoughFamily (ofReal 2) :=
      mem_insert_of_mem _ (mem_singleton_iff.mpr (SorgenfreyLine.ext (by norm_num)))
    have hhalf : ofReal (1 / 2) ∈ sorgenfreyHalfRoughFamily (ofReal 1) :=
      mem_insert_of_mem _ (mem_singleton_iff.mpr (SorgenfreyLine.ext (by norm_num)))
    rcases htrans (ofReal 2) (ofReal 1) h12 hhalf with h | h <;>
    · have hr := congrArg SorgenfreyLine.toReal h; norm_num at hr

theorem roughClosure_roughClosure_sorgenfrey_Ico_zero_one :
    roughClosure sorgenfreyHalfRoughFamily
        (roughClosure sorgenfreyHalfRoughFamily (Set.Ico (ofReal 0) (ofReal 1))) =
      Set.Ico (ofReal 0) (ofReal 4) := by
  rw [roughClosure_sorgenfreyHalf_Ico_zero_one,
    roughClosure_sorgenfreyHalf_Ico_zero (by norm_num)]; norm_num

theorem not_isRoughClosed_roughClosure_sorgenfrey_Ico_zero_one :
    ¬ IsRoughClosed sorgenfreyHalfRoughFamily
        (roughClosure sorgenfreyHalfRoughFamily (Set.Ico (ofReal 0) (ofReal 1))) := by
  intro hcl
  have heq : Set.Ico (ofReal 0) (ofReal 4) = Set.Ico (ofReal 0) (ofReal 2) := by
    rw [← roughClosure_roughClosure_sorgenfrey_Ico_zero_one, hcl.roughClosure_eq,
      roughClosure_sorgenfreyHalf_Ico_zero_one]
  have hmem : ofReal 2 ∈ Set.Ico (ofReal 0) (ofReal 4) :=
    ⟨ofReal_le_ofReal.mpr (by norm_num), ofReal_lt_ofReal.mpr (by norm_num)⟩
  rw [heq] at hmem; exact lt_irrefl _ hmem.2

theorem roughInterior_roughInterior_sorgenfrey_Ico_zero_one :
    roughInterior sorgenfreyDoubleRoughFamily
        (roughInterior sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 0) (ofReal 1))) =
      Set.Ico (ofReal 0) (ofReal (1 / 4)) := by
  rw [roughInterior_sorgenfreyDouble_Ico_zero_one,
    roughInterior_sorgenfreyDouble_Ico_zero (by norm_num)]; norm_num

theorem not_isRoughOpen_roughInterior_sorgenfrey_Ico_zero_one :
    ¬ IsRoughOpen sorgenfreyDoubleRoughFamily
        (roughInterior sorgenfreyDoubleRoughFamily (Set.Ico (ofReal 0) (ofReal 1))) := by
  intro hop
  have heq : Set.Ico (ofReal 0) (ofReal (1 / 4)) = Set.Ico (ofReal 0) (ofReal (1 / 2)) := by
    rw [← roughInterior_roughInterior_sorgenfrey_Ico_zero_one, hop.roughInterior_eq,
      roughInterior_sorgenfreyDouble_Ico_zero_one]
  have hmem : ofReal (1 / 4) ∈ Set.Ico (ofReal 0) (ofReal (1 / 2)) :=
    ⟨ofReal_le_ofReal.mpr (by norm_num), ofReal_lt_ofReal.mpr (by norm_num)⟩
  rw [← heq] at hmem; exact lt_irrefl _ hmem.2

theorem roughInterior_mono_topologicalSpace {X : Type*} {ζ τ : TopologicalSpace X} (h : ζ ≤ τ)
    (ℱ : RoughFamily X) (A : Set X) :
    @roughInterior X τ ℱ A ⊆ @roughInterior X ζ ℱ A := by
  intro x hx; rcases (@mem_roughInterior_iff X τ ℱ A x).mp hx with ⟨U, hUτ, hℱU, hUA⟩
  exact (@mem_roughInterior_iff X ζ ℱ A x).mpr ⟨U, TopologicalSpace.le_def.mp h U hUτ, hℱU, hUA⟩

theorem roughClosure_antitone_topologicalSpace {X : Type*} {ζ τ : TopologicalSpace X} (h : ζ ≤ τ)
    (ℱ : RoughFamily X) (A : Set X) :
    @roughClosure X ζ ℱ A ⊆ @roughClosure X τ ℱ A :=
  fun x hx ↦ (@mem_roughClosure_iff X τ ℱ A x).mpr fun U hUτ hℱU ↦
    (@mem_roughClosure_iff X ζ ℱ A x).mp hx U (TopologicalSpace.le_def.mp h U hUτ) hℱU

theorem IsRoughOpen.mono_topologicalSpace {X : Type*} {ζ τ : TopologicalSpace X} (h : ζ ≤ τ)
    {ℱ : RoughFamily X} {A : Set X} (hA : @IsRoughOpen X τ ℱ A) : @IsRoughOpen X ζ ℱ A :=
  (@isRoughOpen_iff_subset X ζ ℱ A).mpr
    (((@isRoughOpen_iff_subset X τ ℱ A).mp hA).trans (roughInterior_mono_topologicalSpace h ℱ A))

theorem IsRoughClosed.mono_topologicalSpace {X : Type*} {ζ τ : TopologicalSpace X} (h : ζ ≤ τ)
    {ℱ : RoughFamily X} {A : Set X} (hA : @IsRoughClosed X τ ℱ A) : @IsRoughClosed X ζ ℱ A :=
  (@isRoughClosed_iff_subset X ζ ℱ A).mpr
    ((roughClosure_antitone_topologicalSpace h ℱ A).trans
      ((@isRoughClosed_iff_subset X τ ℱ A).mp hA))

/-- The Euclidean rough family $x \mapsto \{x, x / 2\}$ on $\mathbb{R}$. -/
noncomputable def realHalfRoughFamily : RoughFamily ℝ where
  toFun x := {x, x / 2}
  mem_self x := by simp
@[simp, grind =] lemma realHalfRoughFamily_apply (x : ℝ) : realHalfRoughFamily x = {x, x / 2} := rfl

theorem roughInterior_realHalf_Ico_zero_one :
    roughInterior realHalfRoughFamily (Set.Ico (0 : ℝ) 1) = Set.Ioo 0 1 := by
  ext x; rw [mem_roughInterior_iff_subset_interior, interior_Ico, realHalfRoughFamily_apply,
    insert_subset_iff, singleton_subset_iff, Set.mem_Ioo, Set.mem_Ioo]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun ⟨hx₁, hx₂⟩ ↦ ⟨⟨hx₁, hx₂⟩, ⟨by linarith, by linarith⟩⟩⟩

theorem not_isRoughOpen_real_Ico_zero_one :
    let τ_eucl : TopologicalSpace ℝ := inferInstance
    let τ_sorg : TopologicalSpace ℝ :=
      TopologicalSpace.induced SorgenfreyLine.ofReal SorgenfreyLine.instTopologicalSpace
    τ_sorg ≤ τ_eucl ∧ @IsRoughOpen ℝ τ_sorg realHalfRoughFamily (Set.Ico (0 : ℝ) 1) ∧
      @roughInterior ℝ τ_eucl realHalfRoughFamily (Set.Ico (0 : ℝ) 1) = Set.Ioo 0 1 ∧
      ¬ @IsRoughOpen ℝ τ_eucl realHalfRoughFamily (Set.Ico (0 : ℝ) 1) := by
  intro τ_eucl τ_sorg
  have hle : τ_sorg ≤ τ_eucl := by
    rw [TopologicalSpace.le_def]; intro U hU
    exact ⟨SorgenfreyLine.toReal ⁻¹' U,
      @IsOpen.preimage SorgenfreyLine ℝ SorgenfreyLine.instTopologicalSpace τ_eucl
        SorgenfreyLine.toReal SorgenfreyLine.continuous_toReal U hU, rfl⟩
  have hsorg_open : @IsOpen ℝ τ_sorg (Set.Ico (0 : ℝ) 1) := by
    refine ⟨Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1),
      SorgenfreyLine.isOpen_Ico _ _, ?_⟩
    ext x; simp [Set.mem_Ico, ← SorgenfreyLine.ofReal_le_ofReal, ← SorgenfreyLine.ofReal_lt_ofReal]
  have hsorg : @IsRoughOpen ℝ τ_sorg realHalfRoughFamily (Set.Ico (0 : ℝ) 1) := by
    rw [@isRoughOpen_iff ℝ τ_sorg]; refine ⟨hsorg_open, fun x hx ↦ ?_⟩
    rw [realHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
    exact ⟨hx, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  refine ⟨hle, hsorg, roughInterior_realHalf_Ico_zero_one, fun hop ↦ ?_⟩
  have heq : Set.Ioo (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
    roughInterior_realHalf_Ico_zero_one.symm.trans hop
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  rw [← heq] at h0; exact lt_irrefl _ h0.1

theorem IsRoughClosed.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {A : Set X} {B : Set Y}
    (hA : IsRoughClosed ℱ A) (hB : IsRoughClosed ℒ B) :
    IsRoughClosed (ℱ.prod ℒ) (A ×ˢ B) := by
  rw [IsRoughClosed, roughClosure_prod, hA.roughClosure_eq, hB.roughClosure_eq]

theorem IsRoughOpen.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {A : Set X} {B : Set Y}
    (hA : IsRoughOpen ℱ A) (hB : IsRoughOpen ℒ B) :
    IsRoughOpen (ℱ.prod ℒ) (A ×ˢ B) := by
  rw [IsRoughOpen, roughInterior_prod, hA.roughInterior_eq, hB.roughInterior_eq]

end Example4AndRefinement

end Papers.arxiv_2607_22018
