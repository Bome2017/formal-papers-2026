module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hal Simpson, Paul J. Truman, "Bicyclic
   biskew braces", arXiv:2606.23004, https://arxiv.org/abs/2606.23004. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.SkewBrace.Holomorph
public import PaperLib.Algebra.SkewBrace.Nilpotency
public import PaperLib.Algebra.SkewBrace.Opposite
public import Mathlib.Data.ZMod.Aut
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Tactic.Ring

/-!
# Tools for Classifying Skew Braces and Biskew Braces

This module formalizes the foundational theory of Section 2 of Hal Simpson and Paul J. Truman,
*Bicyclic biskew braces* (`arXiv:2606.23004`), together with the shared holomorph, isomorphism
class, and circle-operation carriers over $\mathbb{Z}/n\mathbb{Z}$ used across Sections 3--5,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_23004.IsBicyclicBrace`,
  `Papers.arxiv_2606_23004.IsBicyclicBrace.toLeftBrace`,
  `Papers.arxiv_2606_23004.not_isBicyclicBrace_zmod4LeftBrace`: predicate mixin for skew left
  braces whose additive and multiplicative groups are both cyclic, promotion to `LeftBrace`, and
  transfer/witnesses.
- `Papers.arxiv_2606_23004.IsBiSkewBrace`,
  `Papers.arxiv_2606_23004.IsBiSkewBrace.toBiSkewBrace`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_prod_iff`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_pi_iff`: predicate mixin for biskew braces on an
  existing `SkewLeftBrace` instance, with closure under products, subbraces, and ideals.
- `Papers.arxiv_2606_23004.addLeftRegHom`, `Papers.arxiv_2606_23004.addLeftRegSubgroup`,
  `Papers.arxiv_2606_23004.mulLeftRegHom`, `Papers.arxiv_2606_23004.mulLeftRegSubgroup`,
  `Papers.arxiv_2606_23004.mulLeftRegSubgroup_le_normalizer_addLeftRegSubgroup`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_iff_addLeftRegSubgroup_le_normalizer`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_iff_mutual_normalizer`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_iff_translationSubgroup_le_normalizer`: left-regular
  permutation subgroups $\lambda_+(B), \lambda_\circ(B) \le \mathrm{Perm}(B)$ and the
  mutual-normalization characterization of biskew braces.
- `Papers.arxiv_2606_23004.mul_eq_add_of_mem_compl_ideals`,
  `Papers.arxiv_2606_23004.internalDirectProductEquiv`,
  `Papers.arxiv_2606_23004.sylowAddIdeal`,
  `Papers.arxiv_2606_23004.sylowDecompositionEquiv`,
  `Papers.arxiv_2606_23004.isBicyclicBrace_prod_iff_of_coprime`,
  `Papers.arxiv_2606_23004.isBicyclicBrace_pi_iff_of_pairwise_coprime`,
  `Papers.arxiv_2606_23004.instIsBicyclicBraceSylowAddIdeal`: internal direct product of
  complementary ideals and Sylow decomposition of finite skew braces with abelian additive and
  multiplicative groups.
- `Papers.arxiv_2606_23004.unitsMulEquivMulAut`, `Papers.arxiv_2606_23004.holMk`,
  `Papers.arxiv_2606_23004.BicyclicBraceIsoClass`,
  `Papers.arxiv_2606_23004.BicyclicBiSkewBraceIsoClass`,
  `Papers.arxiv_2606_23004.bicyclicIsoClassOfCard`,
  `Papers.arxiv_2606_23004.bicyclicIsoClassEquivCyclicRegularConjClass`: explicit arithmetic in
  $\mathrm{Hol}(\mathbb{Z}/n\mathbb{Z}) \cong (\mathbb{Z}/n\mathbb{Z}) \rtimes
  (\mathbb{Z}/n\mathbb{Z})^\times$ and canonical isomorphism-class types for bicyclic braces of
  order $n$.
- `Papers.arxiv_2606_23004.circleOp`, `Papers.arxiv_2606_23004.ZModCircleBrace`,
  `Papers.arxiv_2606_23004.for_all_isUnit_one_add_mul_of_prime_dvd`,
  `Papers.arxiv_2606_23004.regularSubgroupBraceZPowersEquivZModCircleBrace`,
  `Papers.arxiv_2606_23004.zmodCircleBraceProdEquiv`: explicit circle operation
  $x \circ_w y = x + y + w x y$ on $\mathbb{Z}/n\mathbb{Z}$, bridge from cyclic regular subgroups
  $\langle (1, t) \rangle$, and Chinese Remainder Theorem splitting.

## Source correspondence

- `main.tex`, Section 2:
  - Lines 83, 100--107: `IsBicyclicBrace`, `IsBiSkewBrace`, `addLeftRegHom`, `addLeftRegSubgroup`,
    `mulLeftRegHom`, `mulLeftRegSubgroup`, `mulLeftRegSubgroup_le_normalizer_addLeftRegSubgroup`,
    `isBiSkewBrace_iff_addLeftRegSubgroup_le_normalizer`, `isBiSkewBrace_iff_mutual_normalizer`,
    `isBiSkewBrace_iff_translationSubgroup_le_normalizer`,
    `bicyclicIsoClassEquivCyclicRegularConjClass`.
  - `\label{lemma_internal_direct_product}`: `mul_eq_add_of_mem_compl_ideals`,
    `internalDirectProductEquiv`, `nonempty_skewLeftBraceEquiv_prod_of_ideals`.
  - `\label{lemma_decomposition}`: `sylowAddIdeal`, `subsingleton_sylow_multiplicative`,
    `toAddSubgroup_sylow_eq_sylowAddIdeal`, `sylowDecompositionEquiv`,
    `nonempty_skewLeftBraceEquiv_pi_sylowAddIdeal`, `instIsBicyclicBraceSylowAddIdeal`.
  - Shared foundations for Sections 3--5: `unitsMulEquivMulAut`, `holMk`, `BicyclicBraceIsoClass`,
    `bicyclicIsoClassOfCard`, `circleOp`, `ZModCircleBrace`,
    `isUnit_one_add_sub_one_mul_of_isRegularSubgroup_zpowers`,
    `regularSubgroupBraceZPowersEquivZModCircleBrace`, `zmodCircleBraceProdEquiv`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2606_23004

open PaperLib
open scoped IsMulCommutative

/-! ### 1. Bicyclic Braces (`IsBicyclicBrace`) and Biskew Prop Mixin (`IsBiSkewBrace`) -/

section BicyclicAndBiSkew

/-- A skew left brace $(B, +, \cdot)$ is **bicyclic** if both its additive group $(B, +)$ and its
multiplicative group $(B, \cdot)$ are cyclic. -/
class IsBicyclicBrace (B : Type*) [SkewLeftBrace B] : Prop where
  /-- The additive group $(B, +)$ is cyclic. -/
  isAddCyclic : IsAddCyclic B
  /-- The multiplicative group $(B, \cdot)$ is cyclic. -/
  isCyclic : IsCyclic B

attribute [instance] IsBicyclicBrace.isAddCyclic IsBicyclicBrace.isCyclic

/-- Definitional expansion of `IsBicyclicBrace`. -/
theorem isBicyclicBrace_def (B : Type*) [SkewLeftBrace B] :
    IsBicyclicBrace B = (IsAddCyclic B ∧ IsCyclic B) :=
  propext ⟨fun h ↦ ⟨h.isAddCyclic, h.isCyclic⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Logical characterization of `IsBicyclicBrace` as the conjunction of `IsAddCyclic` and
`IsCyclic`. -/
@[simp, grind =]
theorem isBicyclicBrace_iff {B : Type*} [SkewLeftBrace B] :
    IsBicyclicBrace B ↔ IsAddCyclic B ∧ IsCyclic B :=
  ⟨fun h ↦ ⟨h.isAddCyclic, h.isCyclic⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every bicyclic skew left brace has commutative additive group. -/
theorem isAddCommutative_of_isBicyclicBrace (B : Type*) [SkewLeftBrace B] [IsBicyclicBrace B] :
    IsAddCommutative B :=
  inferInstance

/-- Every bicyclic skew left brace has commutative multiplicative group. -/
theorem isMulCommutative_of_isBicyclicBrace (B : Type*) [SkewLeftBrace B] [IsBicyclicBrace B] :
    IsMulCommutative B :=
  inferInstance

/-- Promote a bicyclic skew left brace $B$ to a `LeftBrace B` whose underlying `AddGroup` and
`Group` coincide definitionally with those of `SkewLeftBrace B`. -/
@[instance_reducible]
def IsBicyclicBrace.toLeftBrace (B : Type*) [inst : SkewLeftBrace B] [IsBicyclicBrace B] :
    LeftBrace B where
  toAddGroup := inst.toAddGroup
  add_comm := add_comm'
  toGroup := inst.toGroup
  mul_add_add_self a b c := by
    rw [SkewLeftBrace.mul_add a b c, sub_eq_add_neg, add_assoc (a * b),
      add_comm' (-a) (a * c), add_assoc (a * b), add_assoc (a * c), neg_add_cancel, add_zero]

/-- Skew left brace isomorphisms preserve `IsBicyclicBrace`. -/
theorem isBicyclicBrace_iff_of_skewLeftBraceEquiv {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) :
    IsBicyclicBrace A ↔ IsBicyclicBrace B := by
  rw [isBicyclicBrace_iff, isBicyclicBrace_iff, e.toAddEquiv.isAddCyclic, e.toMulEquiv.isCyclic]

/-- Left brace isomorphisms preserve `IsBicyclicBrace`. -/
theorem isBicyclicBrace_iff_of_leftBraceEquiv {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : LeftBraceEquiv A B) :
    IsBicyclicBrace A ↔ IsBicyclicBrace B :=
  isBicyclicBrace_iff_of_skewLeftBraceEquiv (LeftBrace.skewLeftBraceEquivOfLeftBraceEquiv e)

/-- The trivial skew left brace on a cyclic additive group is bicyclic. -/
instance instIsBicyclicBraceTrivialSkewLeftBrace (G : Type*) [AddGroup G] [IsAddCyclic G] :
    IsBicyclicBrace (TrivialSkewLeftBrace G) where
  isAddCyclic :=
    let e : G ≃+ TrivialSkewLeftBrace G :=
      ⟨⟨TrivialSkewLeftBrace.ofAdd, TrivialSkewLeftBrace.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun _ _ ↦ rfl⟩
    e.isAddCyclic.mp inferInstance
  isCyclic :=
    let e : Multiplicative G ≃* TrivialSkewLeftBrace G :=
      ⟨⟨fun x ↦ TrivialSkewLeftBrace.ofAdd x.toAdd, fun y ↦ Multiplicative.ofAdd y.toAdd,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    e.isCyclic.mp inferInstance

/-- The trivial left brace on a cyclic additive commutative group is bicyclic. -/
instance instIsBicyclicBraceTrivialLeftBrace (G : Type*) [AddCommGroup G] [IsAddCyclic G] :
    IsBicyclicBrace (TrivialLeftBrace G) where
  isAddCyclic :=
    let e : G ≃+ TrivialLeftBrace G :=
      ⟨⟨TrivialLeftBrace.ofAdd, TrivialLeftBrace.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    e.isAddCyclic.mp inferInstance
  isCyclic :=
    let e : Multiplicative G ≃* TrivialLeftBrace G :=
      ⟨⟨fun x ↦ TrivialLeftBrace.ofAdd x.toAdd, fun y ↦ Multiplicative.ofAdd y.toAdd,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    e.isCyclic.mp inferInstance

private lemma zmod4LeftBrace_sq_eq_one : ∀ x : ZMod4LeftBrace, x ^ 2 = 1 := by decide

/-- The nontrivial left brace `ZMod4LeftBrace` of order $4$ has Klein four multiplicative group and
is therefore not bicyclic. -/
theorem not_isBicyclicBrace_zmod4LeftBrace : ¬ IsBicyclicBrace ZMod4LeftBrace := by
  intro h
  have hexp : Monoid.exponent ZMod4LeftBrace = 4 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card,
      Fintype.card_congr ZMod4LeftBrace.equiv, ZMod.card]
  have hdvd : Monoid.exponent ZMod4LeftBrace ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one zmod4LeftBrace_sq_eq_one
  rw [hexp] at hdvd
  revert hdvd
  decide

/-- Predicate mixin stating that an existing skew left brace $(B, +, \cdot)$ is a **biskew brace**,
meaning that the swapped structure $(B, \cdot, +)$ also satisfies the skew left brace relation
$a + (b \cdot c) = (a + b) \cdot a^{-1} \cdot (a + c)$. -/
class IsBiSkewBrace (B : Type*) [SkewLeftBrace B] : Prop where
  /-- Dual skew left distributivity $a + (b \cdot c) = (a + b) \cdot a^{-1} \cdot (a + c)$. -/
  add_mul : ∀ a b c : B, a + b * c = (a + b) * a⁻¹ * (a + c)

/-- Definitional expansion of `IsBiSkewBrace`. -/
theorem isBiSkewBrace_def (B : Type*) [SkewLeftBrace B] :
    IsBiSkewBrace B = (∀ a b c : B, a + b * c = (a + b) * a⁻¹ * (a + c)) :=
  propext ⟨fun h ↦ h.add_mul, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `IsBiSkewBrace`. -/
@[simp, grind =]
theorem isBiSkewBrace_iff {B : Type*} [SkewLeftBrace B] :
    IsBiSkewBrace B ↔ ∀ a b c : B, a + b * c = (a + b) * a⁻¹ * (a + c) :=
  ⟨fun h ↦ h.add_mul, fun h ↦ ⟨h⟩⟩

/-- Every `BiSkewBrace` satisfies `IsBiSkewBrace` for its underlying `SkewLeftBrace`. -/
instance instIsBiSkewBraceOfBiSkewBrace (B : Type*) [BiSkewBrace B] : IsBiSkewBrace B where
  add_mul := BiSkewBrace.add_mul

/-- Bundle a `SkewLeftBrace` satisfying `IsBiSkewBrace` into a `BiSkewBrace`. -/
@[instance_reducible]
def IsBiSkewBrace.toBiSkewBrace (B : Type*) [inst : SkewLeftBrace B] [IsBiSkewBrace B] :
    BiSkewBrace B where
  toSkewLeftBrace := inst
  add_mul := IsBiSkewBrace.add_mul

/-- Skew left brace isomorphisms preserve `IsBiSkewBrace`. -/
theorem isBiSkewBrace_iff_of_skewLeftBraceEquiv {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) :
    IsBiSkewBrace A ↔ IsBiSkewBrace B := by
  rw [isBiSkewBrace_iff, isBiSkewBrace_iff]
  constructor
  · intro h a b c
    calc
      a + b * c = e (e.symm a + e.symm b * e.symm c) := by
        rw [e.map_add, e.map_mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
      _ = e ((e.symm a + e.symm b) * (e.symm a)⁻¹ * (e.symm a + e.symm c)) := by rw [h]
      _ = (a + b) * a⁻¹ * (a + c) := by
        simp only [e.map_mul, e.map_add, e.map_inv, e.apply_symm_apply]
  · intro h a b c
    apply e.injective
    calc
      e (a + b * c) = e a + e b * e c := by rw [e.map_add, e.map_mul]
      _ = (e a + e b) * (e a)⁻¹ * (e a + e c) := h (e a) (e b) (e c)
      _ = e ((a + b) * a⁻¹ * (a + c)) := by simp only [e.map_mul, e.map_add, e.map_inv]

/-- Left brace isomorphisms preserve `IsBiSkewBrace`. -/
theorem isBiSkewBrace_iff_of_leftBraceEquiv {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : LeftBraceEquiv A B) :
    IsBiSkewBrace A ↔ IsBiSkewBrace B :=
  isBiSkewBrace_iff_of_skewLeftBraceEquiv (LeftBrace.skewLeftBraceEquivOfLeftBraceEquiv e)

/-- Every trivial skew left brace is biskew. -/
instance instIsBiSkewBraceTrivialSkewLeftBrace (G : Type*) [AddGroup G] :
    IsBiSkewBrace (TrivialSkewLeftBrace G) :=
  inferInstance

/-- Every trivial left brace is biskew. -/
instance instIsBiSkewBraceTrivialLeftBrace (G : Type*) [AddCommGroup G] :
    IsBiSkewBrace (TrivialLeftBrace G) where
  add_mul a b c := TrivialLeftBrace.ext <| by
    simp only [TrivialLeftBrace.toAdd_add, TrivialLeftBrace.toAdd_mul, TrivialLeftBrace.toAdd_inv]
    abel

/-- A binary direct product $A \times B$ of skew left braces is biskew if and only if both $A$ and
$B$ are biskew. -/
@[grind =]
theorem isBiSkewBrace_prod_iff {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B] :
    IsBiSkewBrace (A × B) ↔ IsBiSkewBrace A ∧ IsBiSkewBrace B := by
  rw [isBiSkewBrace_iff, isBiSkewBrace_iff, isBiSkewBrace_iff]
  exact ⟨fun h ↦ ⟨fun a b c ↦ congrArg Prod.fst (h (a, 0) (b, 0) (c, 0)),
      fun a b c ↦ congrArg Prod.snd (h (0, a) (0, b) (0, c))⟩,
    fun ⟨hA, hB⟩ x y z ↦ Prod.ext (hA x.1 y.1 z.1) (hB x.2 y.2 z.2)⟩

/-- Binary direct product instance for `IsBiSkewBrace`. -/
instance instIsBiSkewBraceProd {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    [IsBiSkewBrace A] [IsBiSkewBrace B] : IsBiSkewBrace (A × B) :=
  isBiSkewBrace_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- An indexed direct product $\prod_i K_i$ of skew left braces is biskew if and only if every
factor $K_i$ is biskew. -/
theorem isBiSkewBrace_pi_iff {ι : Type*} {K : ι → Type*} [∀ i, SkewLeftBrace (K i)] :
    IsBiSkewBrace (∀ i, K i) ↔ ∀ i, IsBiSkewBrace (K i) := by
  classical
  simp only [isBiSkewBrace_iff]
  exact ⟨fun h i a b c ↦ by
      simpa [Pi.single_apply] using
        congrFun (h (Pi.single i a) (Pi.single i b) (Pi.single i c)) i,
    fun h x y z ↦ funext fun i ↦ h i (x i) (y i) (z i)⟩

/-- Indexed direct product instance for `IsBiSkewBrace`. -/
instance instIsBiSkewBracePi {ι : Type*} {K : ι → Type*} [∀ i, SkewLeftBrace (K i)]
    [∀ i, IsBiSkewBrace (K i)] : IsBiSkewBrace (∀ i, K i) :=
  isBiSkewBrace_pi_iff.mpr inferInstance

/-- Every subbrace of a biskew brace is biskew. -/
instance instIsBiSkewBraceSubbrace {B : Type*} [SkewLeftBrace B] [IsBiSkewBrace B]
    (S : SkewLeftBrace.Subbrace B) : IsBiSkewBrace S where
  add_mul a b c := Subtype.ext (IsBiSkewBrace.add_mul a.1 b.1 c.1)

/-- Every ideal of a biskew brace is biskew. -/
instance instIsBiSkewBraceIdeal {B : Type*} [SkewLeftBrace B] [IsBiSkewBrace B]
    (I : SkewLeftBrace.Ideal B) : IsBiSkewBrace I :=
  instIsBiSkewBraceSubbrace I.toSubbrace

end BicyclicAndBiSkew

/-! ### 2. Left-Regular Permutations and Mutual-Normalization Characterization -/

section LeftRegularAndNormalizer

/-- The additive left-regular permutation representation $\lambda_+ : (B, +) \to \mathrm{Perm}(B)$
sending $x \mapsto (y \mapsto x + y)$. -/
def addLeftRegHom (B : Type*) [AddGroup B] : Multiplicative B →* Equiv.Perm B where
  toFun x := Equiv.addLeft x.toAdd
  map_one' := by ext y; simp
  map_mul' x₁ x₂ := by ext y; simp

/-- Definitional expansion of `addLeftRegHom`. -/
theorem addLeftRegHom_def (B : Type*) [AddGroup B] (x : Multiplicative B) :
    addLeftRegHom B x = Equiv.addLeft x.toAdd := rfl

@[simp, grind =]
theorem addLeftRegHom_apply {B : Type*} [AddGroup B] (x : Multiplicative B) (y : B) :
    addLeftRegHom B x y = x.toAdd + y := rfl

/-- `addLeftRegHom B` is injective. -/
theorem addLeftRegHom_injective (B : Type*) [AddGroup B] :
    Function.Injective (addLeftRegHom B) := fun _ _ h ↦
  Multiplicative.toAdd.injective (by simpa using Equiv.Perm.ext_iff.mp h 0)

/-- The additive left-regular subgroup $\lambda_+(B) \le \mathrm{Perm}(B)$. -/
def addLeftRegSubgroup (B : Type*) [AddGroup B] : Subgroup (Equiv.Perm B) :=
  (addLeftRegHom B).range

/-- Definitional expansion of `addLeftRegSubgroup`. -/
theorem addLeftRegSubgroup_def (B : Type*) [AddGroup B] :
    addLeftRegSubgroup B = (addLeftRegHom B).range := rfl

@[simp, grind =]
theorem mem_addLeftRegSubgroup_iff {B : Type*} [AddGroup B] (π : Equiv.Perm B) :
    π ∈ addLeftRegSubgroup B ↔ ∃ x : B, Equiv.addLeft x = π :=
  Multiplicative.ofAdd.surjective.exists

/-- The multiplicative left-regular permutation representation
$\lambda_\circ : (B, \cdot) \to \mathrm{Perm}(B)$ sending $x \mapsto (y \mapsto x \cdot y)$. -/
def mulLeftRegHom (B : Type*) [Group B] : B →* Equiv.Perm B where
  toFun x := Equiv.mulLeft x
  map_one' := by ext y; simp
  map_mul' x₁ x₂ := by ext y; simp

/-- Definitional expansion of `mulLeftRegHom`. -/
theorem mulLeftRegHom_def (B : Type*) [Group B] (x : B) :
    mulLeftRegHom B x = Equiv.mulLeft x := rfl

@[simp, grind =]
theorem mulLeftRegHom_apply {B : Type*} [Group B] (x y : B) :
    mulLeftRegHom B x y = x * y := rfl

/-- `mulLeftRegHom B` is injective. -/
theorem mulLeftRegHom_injective (B : Type*) [Group B] :
    Function.Injective (mulLeftRegHom B) := fun _ _ h ↦
  by simpa using Equiv.Perm.ext_iff.mp h 1

/-- The multiplicative left-regular subgroup $\lambda_\circ(B) \le \mathrm{Perm}(B)$. -/
def mulLeftRegSubgroup (B : Type*) [Group B] : Subgroup (Equiv.Perm B) :=
  (mulLeftRegHom B).range

/-- Definitional expansion of `mulLeftRegSubgroup`. -/
theorem mulLeftRegSubgroup_def (B : Type*) [Group B] :
    mulLeftRegSubgroup B = (mulLeftRegHom B).range := rfl

@[simp, grind =]
theorem mem_mulLeftRegSubgroup_iff {B : Type*} [Group B] (π : Equiv.Perm B) :
    π ∈ mulLeftRegSubgroup B ↔ ∃ x : B, Equiv.mulLeft x = π := Iff.rfl

private theorem mulLeftReg_conj_addLeft {B : Type*} [SkewLeftBrace B] (a b : B) :
    mulLeftRegHom B a * Equiv.addLeft b * (mulLeftRegHom B a)⁻¹ =
      Equiv.addLeft (a * b - a) := by
  ext y
  change a * (b + a⁻¹ * y) = a * b - a + y
  rw [SkewLeftBrace.mul_add, mul_inv_cancel_left]

/-- In any skew left brace $B$, the multiplicative left-regular subgroup $\lambda_\circ(B)$
normalizes the additive left-regular subgroup $\lambda_+(B)$ inside $\mathrm{Perm}(B)$. -/
theorem mulLeftRegSubgroup_le_normalizer_addLeftRegSubgroup {B : Type*} [SkewLeftBrace B] :
    mulLeftRegSubgroup B ≤ Subgroup.normalizer (addLeftRegSubgroup B : Set (Equiv.Perm B)) := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro π
  constructor
  · rintro ⟨b, rfl⟩
    exact (mem_addLeftRegSubgroup_iff _).mpr
      ⟨a * b.toAdd - a, (mulLeftReg_conj_addLeft a b.toAdd).symm⟩
  · intro hconj
    rcases (mem_addLeftRegSubgroup_iff _).mp hconj with ⟨c, hc⟩
    have hinv := mulLeftReg_conj_addLeft a⁻¹ c
    rw [map_inv, inv_inv] at hinv
    refine (mem_addLeftRegSubgroup_iff _).mpr ⟨a⁻¹ * c - a⁻¹, ?_⟩
    calc
      Equiv.addLeft (a⁻¹ * c - a⁻¹)
          = (mulLeftRegHom B a)⁻¹ * Equiv.addLeft c * mulLeftRegHom B a := hinv.symm
      _ = (mulLeftRegHom B a)⁻¹ * (mulLeftRegHom B a * π * (mulLeftRegHom B a)⁻¹) *
            mulLeftRegHom B a := by rw [hc]
      _ = π := by group

/-- Characterization of biskew braces via normalization in $\mathrm{Perm}(B)$: a skew left brace $B$
is biskew if and only if $\lambda_+(B)$ normalizes $\lambda_\circ(B)$ in $\mathrm{Perm}(B)$. -/
theorem isBiSkewBrace_iff_addLeftRegSubgroup_le_normalizer {B : Type*} [SkewLeftBrace B] :
    IsBiSkewBrace B ↔
      addLeftRegSubgroup B ≤ Subgroup.normalizer (mulLeftRegSubgroup B : Set (Equiv.Perm B)) := by
  rw [isBiSkewBrace_iff]
  constructor
  · intro h
    rintro _ ⟨a, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro π
    have hconj_eq : ∀ u b : B,
        Equiv.addLeft u * Equiv.mulLeft b * (Equiv.addLeft u)⁻¹ =
          Equiv.mulLeft ((u + b) * u⁻¹) := fun u b ↦ by
      ext c
      change u + b * (-u + c) = (u + b) * u⁻¹ * c
      have hc := h u b (-u + c)
      rwa [add_neg_cancel_left] at hc
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(a.toAdd + b) * a.toAdd⁻¹, (hconj_eq a.toAdd b).symm⟩
    · intro hmem
      rcases hmem with ⟨d, hd⟩
      have hback := hconj_eq (-a.toAdd) d
      have hinv : (Equiv.addLeft a.toAdd)⁻¹ = Equiv.addLeft (-a.toAdd) := by ext x; simp
      refine ⟨(-a.toAdd + d) * (-a.toAdd)⁻¹, ?_⟩
      calc
        Equiv.mulLeft ((-a.toAdd + d) * (-a.toAdd)⁻¹)
            = (Equiv.addLeft a.toAdd)⁻¹ * Equiv.mulLeft d * Equiv.addLeft a.toAdd := by
                rw [hinv]; simpa using hback.symm
        _ = (addLeftRegHom B a)⁻¹ * (addLeftRegHom B a * π * (addLeftRegHom B a)⁻¹) *
              addLeftRegHom B a := by rw [← hd]; rfl
        _ = π := by group
  · intro hnorm a b c
    have ha : addLeftRegHom B (Multiplicative.ofAdd a) ∈
        Subgroup.normalizer (mulLeftRegSubgroup B : Set (Equiv.Perm B)) :=
      hnorm ⟨Multiplicative.ofAdd a, rfl⟩
    have hmem :
        addLeftRegHom B (Multiplicative.ofAdd a) * mulLeftRegHom B b *
          (addLeftRegHom B (Multiplicative.ofAdd a))⁻¹ ∈ mulLeftRegSubgroup B :=
      (Subgroup.mem_normalizer_iff.mp ha (mulLeftRegHom B b)).mp ⟨b, rfl⟩
    rcases hmem with ⟨d, hd⟩
    have hd_eval : ∀ x : B, d * x = a + b * (-a + x) := fun x ↦ by
      have hx := Equiv.Perm.ext_iff.mp hd x
      simpa [addLeftRegHom_def, mulLeftRegHom_def, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        using hx
    have hd_val : d = (a + b) * a⁻¹ := by
      have h1 := hd_eval a
      rw [neg_add_cancel, SkewLeftBrace.mul_zero] at h1
      exact eq_mul_inv_of_mul_eq h1
    have hc := hd_eval (a + c)
    rw [neg_add_cancel_left, hd_val] at hc
    exact hc.symm

/-- Mutual-normalization characterization: a skew left brace $B$ is a biskew brace if and only if
$\lambda_\circ(B)$ and $\lambda_+(B)$ mutually normalize one another in $\mathrm{Perm}(B)$. -/
theorem isBiSkewBrace_iff_mutual_normalizer {B : Type*} [SkewLeftBrace B] :
    IsBiSkewBrace B ↔
      mulLeftRegSubgroup B ≤ Subgroup.normalizer (addLeftRegSubgroup B : Set (Equiv.Perm B)) ∧
        addLeftRegSubgroup B ≤ Subgroup.normalizer (mulLeftRegSubgroup B : Set (Equiv.Perm B)) := by
  rw [isBiSkewBrace_iff_addLeftRegSubgroup_le_normalizer]
  exact ⟨fun h ↦ ⟨mulLeftRegSubgroup_le_normalizer_addLeftRegSubgroup, h⟩, fun h ↦ h.2⟩

/-- Holomorph normalizer characterization: a skew left brace $B$ is a biskew brace if and only if
the left-translation subgroup `Holomorph.translationSubgroup (Multiplicative B)` normalizes
`SkewLeftBrace.regularSubgroup B` inside `Holomorph (Multiplicative B)`. -/
theorem isBiSkewBrace_iff_translationSubgroup_le_normalizer {B : Type*} [SkewLeftBrace B] :
    IsBiSkewBrace B ↔
      Holomorph.translationSubgroup (Multiplicative B) ≤
        Subgroup.normalizer
          (SkewLeftBrace.regularSubgroup B : Set (Holomorph (Multiplicative B))) := by
  let e : Equiv.Perm (Multiplicative B) ≃* Equiv.Perm B :=
    Multiplicative.toAdd.permCongrHom
  let f : Holomorph (Multiplicative B) →* Equiv.Perm B :=
    e.toMonoidHom.comp Holomorph.toPerm
  have hf_inj : Function.Injective f := e.injective.comp Holomorph.toPerm_injective
  have hf_inl : ∀ a : Multiplicative B, f (SemidirectProduct.inl a) = addLeftRegHom B a := by
    intro a; ext y
    change (Holomorph.toPerm (SemidirectProduct.inl a : Holomorph (Multiplicative B))
      (Multiplicative.ofAdd y)).toAdd = a.toAdd + y
    rw [Holomorph.toPerm_inl]; rfl
  have hf_toHol : ∀ b : B, f (SkewLeftBrace.toHolomorphHom B b) = mulLeftRegHom B b := by
    intro b; ext y
    change (Holomorph.toPerm (SkewLeftBrace.toHolomorphHom B b)
      (Multiplicative.ofAdd y)).toAdd = b * y
    rw [Holomorph.toPerm_apply, SkewLeftBrace.toHolomorphHom_left,
      SkewLeftBrace.toHolomorphHom_right, SkewLeftBrace.lambdaMulAut_apply]
    exact (SkewLeftBrace.mul_eq_add_lambdaFun b y).symm
  have hmap_trans : (Holomorph.translationSubgroup (Multiplicative B)).map f =
      addLeftRegSubgroup B := by
    ext π
    simp only [Subgroup.mem_map, Holomorph.translationSubgroup_def, addLeftRegSubgroup_def,
      MonoidHom.mem_range]
    exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (hf_inl a).symm⟩,
      by rintro ⟨a, rfl⟩; exact ⟨SemidirectProduct.inl a, ⟨a, rfl⟩, hf_inl a⟩⟩
  have hmap_reg : (SkewLeftBrace.regularSubgroup B).map f = mulLeftRegSubgroup B := by
    ext π
    simp only [Subgroup.mem_map, SkewLeftBrace.mem_regularSubgroup_iff, mulLeftRegSubgroup_def,
      MonoidHom.mem_range]
    exact ⟨by rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨b, (hf_toHol b).symm⟩,
      by rintro ⟨b, rfl⟩; exact ⟨SkewLeftBrace.toHolomorphHom B b, ⟨b, rfl⟩, hf_toHol b⟩⟩
  rw [isBiSkewBrace_iff_addLeftRegSubgroup_le_normalizer, ← hmap_trans, ← hmap_reg]
  have hmem_map : ∀ {S : Subgroup (Holomorph (Multiplicative B))} {x},
      f x ∈ S.map f ↔ x ∈ S := fun {S x} ↦
    ⟨fun ⟨y, hy, hfy⟩ ↦ hf_inj hfy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  constructor
  · intro hle z hz
    have hfz := hle ⟨z, hz, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro w
    simpa only [← hmem_map, map_mul, map_inv] using Subgroup.mem_normalizer_iff.mp hfz (f w)
  · intro hle π
    rintro ⟨z, hz, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨z * w * z⁻¹, (Subgroup.mem_normalizer_iff.mp (hle hz) w).mp hw, by simp⟩
    · rintro ⟨u, hu, hfu⟩
      have hconj := (Subgroup.normalizer (SkewLeftBrace.regularSubgroup B :
        Set (Holomorph (Multiplicative B)))).inv_mem (hle hz)
      exact ⟨z⁻¹ * u * z, by simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hconj u).mp hu,
        by rw [map_mul, map_mul, map_inv, hfu]; group⟩

end LeftRegularAndNormalizer

/-! ### 3. Internal Direct Product & Sylow Decomposition -/

section InternalDirectProductAndSylow

/-- Every subgroup of a group satisfying `IsMulCommutative` is normal. -/
theorem subgroup_normal_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    (H : Subgroup G) : H.Normal where
  conj_mem x hx g := by
    have hc : g * x = x * g := mul_comm' g x
    rwa [hc, mul_assoc, mul_inv_cancel, mul_one]

/-- If $A$ and $A'$ are ideals of a skew left brace $B$ with trivial intersection $A \sqcap A' =
\bot$, then elements $x \in A$ and $x' \in A'$ satisfy $x \cdot x' = x + x'$. -/
theorem mul_eq_add_of_mem_compl_ideals {B : Type*} [SkewLeftBrace B]
    {A A' : SkewLeftBrace.Ideal B} (h_inf : A ⊓ A' = ⊥) {x x' : B}
    (hx : x ∈ A) (hx' : x' ∈ A') : x * x' = x + x' :=
  (SkewLeftBrace.disjoint_ideals_commute (disjoint_iff.mpr h_inf) hx hx').2.1

/-- **Internal Direct Product of Complementary Ideals**: if $B$ is a skew left brace with
commutative additive and multiplicative groups and $A, A'$ are ideals of $B$ with
$A \sqcap A' = \bot$ and $A_+ \sqcup A'_+ = \top$, then $B \simeq A \times A'$ as skew left braces
via the inverse of $(x, x') \mapsto x + x'$. -/
noncomputable def internalDirectProductEquiv {B : Type*} [SkewLeftBrace B]
    [IsAddCommutative B] [IsMulCommutative B]
    {A A' : SkewLeftBrace.Ideal B} (h_inf : A ⊓ A' = ⊥)
    (h_sup : A.toAddSubgroup ⊔ A'.toAddSubgroup = ⊤) :
    SkewLeftBraceEquiv B (A × A') := by
  let _ : AddCommGroup B := { toAddGroup := inferInstance, add_comm := add_comm' }
  let sumHom : SkewLeftBraceHom (A × A') B :=
    { toFun := fun p ↦ (p.1 : B) + (p.2 : B)
      map_zero' := add_zero 0
      map_add' := fun p q ↦ by
        change ((p.1 : B) + q.1) + ((p.2 : B) + q.2) = ((p.1 : B) + p.2) + ((q.1 : B) + q.2)
        abel
      map_one' := by
        change ((1 : A) : B) + ((1 : A') : B) = 1
        simp [SkewLeftBrace.one_eq_zero]
      map_mul' := fun p q ↦ by
        change ((p.1 : B) * q.1) + ((p.2 : B) * q.2) = ((p.1 : B) + p.2) * ((q.1 : B) + q.2)
        rw [← mul_eq_add_of_mem_compl_ideals h_inf p.1.2 p.2.2,
          ← mul_eq_add_of_mem_compl_ideals h_inf q.1.2 q.2.2,
          ← mul_eq_add_of_mem_compl_ideals h_inf (A.mul_mem' p.1.2 q.1.2)
            (A'.mul_mem' p.2.2 q.2.2),
          mul_assoc, mul_assoc, ← mul_assoc (q.1 : B), mul_comm' (q.1 : B) (p.2 : B), mul_assoc] }
  have hbij : Function.Bijective sumHom := by
    refine ⟨fun p q hpq ↦ ?_, fun b ↦ ?_⟩
    · have h1 : (p.1 : B) + p.2 = (q.1 : B) + q.2 := hpq
      have hdiff : (p.1 : B) - q.1 = (q.2 : B) - p.2 := by
        calc
          (p.1 : B) - q.1 = ((p.1 : B) + p.2) - p.2 - q.1 := by abel
          _ = ((q.1 : B) + q.2) - p.2 - q.1 := by rw [h1]
          _ = (q.2 : B) - p.2 := by abel
      have h0_1 : (p.1 : B) - q.1 = 0 :=
        SkewLeftBrace.Ideal.mem_bot.mp (h_inf ▸ ⟨sub_mem p.1.2 q.1.2, hdiff ▸ sub_mem q.2.2 p.2.2⟩)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0_1))
        (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans h0_1)).symm)
    · obtain ⟨x, hx, x', hx', rfl⟩ :=
        (AddSubgroup.mem_sup_of_normal_right (s := A.toAddSubgroup)
          (t := A'.toAddSubgroup)).mp (h_sup.symm ▸ AddSubgroup.mem_top b)
      exact ⟨(⟨x, hx⟩, ⟨x', hx'⟩), rfl⟩
  exact (SkewLeftBraceEquiv.ofBijective sumHom hbij).symm

/-- The inverse of `internalDirectProductEquiv` sums the two ideal coordinates in $B$. -/
@[simp, grind =]
theorem internalDirectProductEquiv_symm_apply {B : Type*} [SkewLeftBrace B]
    [IsAddCommutative B] [IsMulCommutative B]
    {A A' : SkewLeftBrace.Ideal B} (h_inf : A ⊓ A' = ⊥)
    (h_sup : A.toAddSubgroup ⊔ A'.toAddSubgroup = ⊤) (p : A × A') :
    (internalDirectProductEquiv h_inf h_sup).symm p = (p.1 : B) + (p.2 : B) := rfl

/-- Evaluating `internalDirectProductEquiv` on `(x : B) + (x' : B)` recovers `(x, x')`. -/
@[simp, grind =]
theorem internalDirectProductEquiv_apply_add {B : Type*} [SkewLeftBrace B]
    [IsAddCommutative B] [IsMulCommutative B]
    {A A' : SkewLeftBrace.Ideal B} (h_inf : A ⊓ A' = ⊥)
    (h_sup : A.toAddSubgroup ⊔ A'.toAddSubgroup = ⊤) (x : A) (x' : A') :
    internalDirectProductEquiv h_inf h_sup ((x : B) + (x' : B)) = (x, x') := by
  simpa using (internalDirectProductEquiv h_inf h_sup).apply_symm_apply (x, x')

/-- Existence form of the internal direct product decomposition for complementary ideals. -/
theorem nonempty_skewLeftBraceEquiv_prod_of_ideals {B : Type*} [SkewLeftBrace B]
    [IsAddCommutative B] [IsMulCommutative B]
    {A A' : SkewLeftBrace.Ideal B} (h_inf : A ⊓ A' = ⊥)
    (h_sup : A.toAddSubgroup ⊔ A'.toAddSubgroup = ⊤) :
    Nonempty (SkewLeftBraceEquiv B (A × A')) :=
  ⟨internalDirectProductEquiv h_inf h_sup⟩

/-- For a skew left brace $B$ with commutative multiplicative group, the additive $p$-core
$O_p(B, +)$ (`SkewLeftBrace.nilpotentHallSubbrace {p} B`) is a two-sided ideal of $B$. -/
def sylowAddIdeal (p : ℕ) (B : Type*) [SkewLeftBrace B] [IsMulCommutative B] :
    SkewLeftBrace.Ideal B :=
  SkewLeftBrace.Ideal.ofSubbrace (SkewLeftBrace.nilpotentHallSubbrace {p} B)
    ⟨SkewLeftBrace.isStrongLeftIdeal_nilpotentHallSubbrace {p} B,
      subgroup_normal_of_isMulCommutative _⟩

/-- Definitional expansion of `sylowAddIdeal`. -/
theorem sylowAddIdeal_def (p : ℕ) (B : Type*) [SkewLeftBrace B] [IsMulCommutative B] :
    sylowAddIdeal p B =
      SkewLeftBrace.Ideal.ofSubbrace (SkewLeftBrace.nilpotentHallSubbrace {p} B)
        ⟨SkewLeftBrace.isStrongLeftIdeal_nilpotentHallSubbrace {p} B,
          subgroup_normal_of_isMulCommutative _⟩ :=
  rfl

@[simp, grind =]
theorem toSubbrace_sylowAddIdeal (p : ℕ) (B : Type*) [SkewLeftBrace B] [IsMulCommutative B] :
    (sylowAddIdeal p B).toSubbrace = SkewLeftBrace.nilpotentHallSubbrace {p} B := rfl

@[simp, grind =]
theorem toSubgroup_toAddSubgroup_sylowAddIdeal (p : ℕ) (B : Type*) [SkewLeftBrace B]
    [IsMulCommutative B] :
    (sylowAddIdeal p B).toAddSubgroup.toSubgroup = Subgroup.piCore {p} (Multiplicative B) :=
  SkewLeftBrace.toSubgroup_toAddSubgroup_nilpotentHallSubbrace {p} B

/-- In a finite additively commutative group $B$, `Multiplicative B` is commutative, so at any
prime $p$ there is a unique Sylow $p$-subgroup of $(B, +)$. -/
instance subsingleton_sylow_multiplicative (p : ℕ) [Fact p.Prime] (B : Type*) [AddGroup B]
    [Finite B] [IsAddCommutative B] : Subsingleton (Sylow p (Multiplicative B)) := by
  have hcomm : IsMulCommutative (Multiplicative B) :=
    ⟨⟨fun x y ↦ Multiplicative.toAdd.injective (add_comm' x.toAdd y.toAdd)⟩⟩
  have hnil : Group.IsNilpotent (Multiplicative B) := CommGroup.isNilpotent
  refine ⟨fun P Q ↦ Sylow.ext ?_⟩
  have hP : P.toSubgroup = Subgroup.piCore {p} (Multiplicative B) :=
    Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp
      (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩)
  have hQ : Q.toSubgroup = Subgroup.piCore {p} (Multiplicative B) :=
    Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp
      (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨Q, rfl⟩)
  exact hP.trans hQ.symm

/-- Every Sylow $p$-subgroup of $(B, +)$ coincides with the underlying additive subgroup of
`sylowAddIdeal p B`. -/
theorem toAddSubgroup_sylow_eq_sylowAddIdeal {p : ℕ} [Fact p.Prime] {B : Type*}
    [SkewLeftBrace B] [Finite B] [IsAddCommutative B] [IsMulCommutative B]
    (P : Sylow p (Multiplicative B)) :
    Subgroup.toAddSubgroup' P.toSubgroup = (sylowAddIdeal p B).toAddSubgroup := by
  have hcomm : IsMulCommutative (Multiplicative B) :=
    ⟨⟨fun x y ↦ Multiplicative.toAdd.injective (add_comm' x.toAdd y.toAdd)⟩⟩
  have hnil : Group.IsNilpotent (Multiplicative B) := CommGroup.isNilpotent
  apply AddSubgroup.toSubgroup.injective
  rw [toSubgroup_toAddSubgroup_sylowAddIdeal]
  change P.toSubgroup = Subgroup.piCore {p} (Multiplicative B)
  exact Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp
    (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩)

/-- The cardinality of `sylowAddIdeal p B` is $p^{v_p(|B|)}$ for every prime $p$. -/
theorem natCard_sylowAddIdeal {p : ℕ} [Fact p.Prime] (B : Type*) [SkewLeftBrace B] [Finite B]
    [IsAddCommutative B] [IsMulCommutative B] :
    Nat.card (sylowAddIdeal p B) = p ^ (Nat.card B).factorization p := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p (Multiplicative B)))
  have hcardB : Nat.card (Multiplicative B) = Nat.card B :=
    Nat.card_congr Multiplicative.toAdd
  have hadd : (sylowAddIdeal p B).toAddSubgroup = Subgroup.toAddSubgroup' P.toSubgroup :=
    (toAddSubgroup_sylow_eq_sylowAddIdeal P).symm
  have hcard : Nat.card (sylowAddIdeal p B) = Nat.card P := by
    change Nat.card (sylowAddIdeal p B).toAddSubgroup = Nat.card P.toSubgroup
    rw [hadd]
    exact Nat.card_congr Multiplicative.ofAdd
  rw [hcard, P.card_eq_multiplicity, hcardB]

/-- The additive group of `sylowAddIdeal p B` is a $p$-group. -/
theorem isPGroup_multiplicative_sylowAddIdeal {p : ℕ} [Fact p.Prime] (B : Type*)
    [SkewLeftBrace B] [Finite B] [IsAddCommutative B] [IsMulCommutative B] :
    IsPGroup p (Multiplicative (sylowAddIdeal p B)) := by
  rw [IsPGroup.iff_card, Nat.card_congr Multiplicative.toAdd]
  exact ⟨(Nat.card B).factorization p, natCard_sylowAddIdeal B⟩

/-- **Sylow Decomposition of Finite Abelian-Type Skew Braces**: if $B$ is a finite skew left brace
with commutative additive and multiplicative groups, then $B$ is canonically isomorphic as a skew
left brace to $\prod_{p \mid |B|} P_p$, where $P_p = \mathrm{sylowAddIdeal}\; p\; B$ is the unique
Sylow $p$-subgroup of $(B, +)$. -/
noncomputable def sylowDecompositionEquiv (B : Type*) [SkewLeftBrace B] [Finite B]
    [IsAddCommutative B] [IsMulCommutative B] :
    SkewLeftBraceEquiv B (∀ p : (Nat.card B).primeFactors, sylowAddIdeal p.1 B) := by
  classical
  let ps := (Nat.card B).primeFactors
  let I : ps → SkewLeftBrace.Ideal B := fun p ↦ sylowAddIdeal p.1 B
  have hp_prime : ∀ p : ps, p.1.Prime := fun p ↦ Nat.prime_of_mem_primeFactors p.2
  have hI_add_p : ∀ p : ps, IsPGroup p.1 (I p).toAddSubgroup.toSubgroup := fun p ↦ by
    have : Fact p.1.Prime := ⟨hp_prime p⟩
    rw [toSubgroup_toAddSubgroup_sylowAddIdeal]
    exact isPiGroup_singleton_iff_isPGroup.mp
      (Subgroup.isPiGroup_piCore {p.1} (Multiplicative B))
  have hdisj_finset : ∀ (s : Finset ps) {q : ps}, q ∉ s → Disjoint (I q) (s.sup I) := by
    intro s
    induction s using Finset.induction with
    | empty => intro _ _; simp
    | insert r s hr ih =>
      intro q hq
      rw [Finset.mem_insert, not_or] at hq
      rw [Finset.sup_insert]
      intro K hKq hKrs x hx
      have : Fact q.1.Prime := ⟨hp_prime q⟩
      have : Fact r.1.Prime := ⟨hp_prime r⟩
      have hsup_le : I r ⊔ s.sup I ≤
          SkewLeftBrace.Ideal.ofSubbrace
            (SkewLeftBrace.nilpotentHallSubbrace ({q.1}ᶜ : Set ℕ) B)
            ⟨SkewLeftBrace.isStrongLeftIdeal_nilpotentHallSubbrace _ B,
              subgroup_normal_of_isMulCommutative _⟩ := by
        rw [← Finset.sup_insert]
        refine Finset.sup_le fun t ht y hy ↦ ?_
        have htq : t.1 ≠ q.1 := by
          rcases Finset.mem_insert.mp ht with rfl | hts
          · exact Subtype.coe_ne_coe.mpr (Ne.symm hq.1)
          · exact fun heq ↦ hq.2 (Subtype.ext heq ▸ hts)
        have hsub : ({t.1} : Set ℕ) ⊆ ({q.1}ᶜ : Set ℕ) :=
          Set.singleton_subset_iff.mpr (Set.mem_compl_singleton_iff.mpr htq)
        have hy_core : Multiplicative.ofAdd y ∈ Subgroup.piCore {t.1} (Multiplicative B) :=
          toSubgroup_toAddSubgroup_sylowAddIdeal t.1 B ▸ hy
        exact Subgroup.le_piCore_of_isPiGroup
          ((Subgroup.isPiGroup_piCore {t.1} (Multiplicative B)).mono hsub) hy_core
      have hxq : Multiplicative.ofAdd x ∈ (I q).toAddSubgroup.toSubgroup := hKq hx
      have hxc : Multiplicative.ofAdd x ∈ Subgroup.piCore ({q.1}ᶜ : Set ℕ) (Multiplicative B) :=
        hsup_le (hKrs hx)
      obtain ⟨k, hk⟩ := hI_add_p q ⟨Multiplicative.ofAdd x, hxq⟩
      have hord_dvd : orderOf (Multiplicative.ofAdd x) ∣ q.1 ^ k :=
        orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val hk)
      have hord_not_q : ∀ pr : ℕ, pr.Prime → pr ∣ orderOf (Multiplicative.ofAdd x) → pr ≠ q.1 := by
        intro pr hpr hdvd
        have hord_sub : orderOf (⟨Multiplicative.ofAdd x, hxc⟩ :
            Subgroup.piCore ({q.1}ᶜ : Set ℕ) (Multiplicative B)) =
            orderOf (Multiplicative.ofAdd x) :=
          Subgroup.orderOf_mk _ _
        exact ((Subgroup.isPiGroup_piCore ({q.1}ᶜ : Set ℕ) (Multiplicative B)
          ⟨Multiplicative.ofAdd x, hxc⟩).2 pr hpr (hord_sub ▸ hdvd))
      have hord1 : orderOf (Multiplicative.ofAdd x) = 1 := by
        by_contra hne1
        obtain ⟨pr, hpr, hdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hpr_dvd_q : pr ∣ q.1 := hpr.dvd_of_dvd_pow (hdvd.trans hord_dvd)
        have hpr_eq : pr = q.1 :=
          ((Nat.dvd_prime (hp_prime q)).mp hpr_dvd_q).resolve_left hpr.ne_one
        exact hord_not_q pr hpr hdvd hpr_eq
      exact SkewLeftBrace.Ideal.mem_bot.mpr
        (Multiplicative.ofAdd.injective (orderOf_eq_one_iff.mp hord1))
  have hprod_mem : ∀ (s : Finset ps) (g : ∀ p : ps, I p),
      (∏ p ∈ s, ((g p : I p) : B)) ∈ s.sup I := by
    intro s g
    induction s using Finset.induction with
    | empty => simp [SkewLeftBrace.one_eq_zero]
    | insert q s hq ih =>
      rw [Finset.prod_insert hq, Finset.sup_insert]
      exact mul_mem (le_sup_left (a := I q) (g q).2) (le_sup_right (b := s.sup I) ih)
  have hprod_add : ∀ (s : Finset ps) (f g : ∀ p : ps, I p),
      (∏ p ∈ s, ((f p + g p : I p) : B)) =
        (∏ p ∈ s, ((f p : I p) : B)) + (∏ p ∈ s, ((g p : I p) : B)) := by
    intro s f g
    induction s using Finset.induction with
    | empty => simp [SkewLeftBrace.one_eq_zero]
    | insert q s hq ih =>
      rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.prod_insert hq]
      have hd := hdisj_finset s hq
      have hf_mem := hprod_mem s f
      have hg_mem := hprod_mem s g
      have hfg_mem : (∏ p ∈ s, ((f p : I p) : B)) + (∏ p ∈ s, ((g p : I p) : B)) ∈ s.sup I :=
        add_mem hf_mem hg_mem
      have hcoe_add : ((f q + g q : I q) : B) = (f q : B) + (g q : B) := rfl
      rw [ih, hcoe_add,
        mul_eq_add_of_mem_compl_ideals hd.eq_bot (add_mem (f q).2 (g q).2) hfg_mem,
        mul_eq_add_of_mem_compl_ideals hd.eq_bot (f q).2 hf_mem,
        mul_eq_add_of_mem_compl_ideals hd.eq_bot (g q).2 hg_mem]
      rw [add_assoc, add_assoc, ← add_assoc (g q : B),
        add_comm' (g q : B) (∏ p ∈ s, (f p : B)), add_assoc]
  let prodHom : SkewLeftBraceHom (∀ p : ps, I p) B :=
    { toFun := fun f ↦ ∏ p : ps, ((f p : I p) : B)
      map_zero' := by
        have h01 : ∀ p : ps, (((0 : I p) : B)) = 1 := fun _ ↦ SkewLeftBrace.one_eq_zero.symm
        change (∏ p : ps, (((0 : I p) : B))) = 0
        rw [Finset.prod_congr rfl fun p _ ↦ h01 p, Finset.prod_const_one, SkewLeftBrace.one_eq_zero]
      map_add' := fun f g ↦ hprod_add Finset.univ f g
      map_one' := Finset.prod_const_one
      map_mul' := fun f g ↦ Finset.prod_mul_distrib }
  have hinj : Function.Injective prodHom := by
    intro f g hfg
    have h1 : ∏ p : ps, (((f * g⁻¹) p : I p) : B) = 1 := by
      have hdiv : prodHom (f * g⁻¹) = 1 := by
        rw [prodHom.map_mul, prodHom.map_inv, hfg, mul_inv_cancel]
      exact hdiv
    suffices hall : ∀ p : ps, (f * g⁻¹) p = 1 by
      ext p
      exact mul_inv_eq_one.mp (congrArg Subtype.val (hall p))
    intro q
    let h : ps → B := fun p ↦ (((f * g⁻¹) p : I p) : B)
    have hsplit : h q * ∏ p ∈ Finset.univ.erase q, h p = 1 := by
      rwa [Finset.mul_prod_erase Finset.univ h (Finset.mem_univ q)]
    have hinv_eq : h q = (∏ p ∈ Finset.univ.erase q, h p)⁻¹ :=
      eq_inv_of_mul_eq_one_left hsplit
    have hmem_erase : h q ∈ (Finset.univ.erase q).sup I :=
      hinv_eq ▸ inv_mem (hprod_mem (Finset.univ.erase q) (f * g⁻¹))
    have hd := hdisj_finset (Finset.univ.erase q) (Finset.notMem_erase q Finset.univ)
    have hzero : h q = 0 :=
      SkewLeftBrace.Ideal.mem_bot.mp (hd.eq_bot ▸ ⟨((f * g⁻¹) q).2, hmem_erase⟩)
    exact Subtype.ext (hzero.trans SkewLeftBrace.one_eq_zero.symm)
  have hbij : Function.Bijective prodHom := by
    have : Fintype B := Fintype.ofFinite B
    have hcard_eq : Nat.card (∀ p : ps, I p) = Nat.card B := by
      rw [Nat.card_pi]
      have hcard_p : ∀ p : ps, Nat.card (I p) = p.1 ^ (Nat.card B).factorization p.1 := fun p ↦ by
        have : Fact p.1.Prime := ⟨hp_prime p⟩
        exact natCard_sylowAddIdeal B
      simp_rw [hcard_p, Finset.univ_eq_attach]
      rw [Finset.prod_attach ps fun p ↦ p ^ (Nat.card B).factorization p]
      exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
    have : Fintype (∀ p : ps, I p) := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card prodHom).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_eq]⟩
  exact (SkewLeftBraceEquiv.ofBijective prodHom hbij).symm

/-- The inverse of `sylowDecompositionEquiv B` multiplies (equivalently sums) the prime-power
ideal components in $B$. -/
@[simp, grind =]
theorem sylowDecompositionEquiv_symm_apply (B : Type*) [SkewLeftBrace B] [Finite B]
    [IsAddCommutative B] [IsMulCommutative B]
    (f : ∀ p : (Nat.card B).primeFactors, sylowAddIdeal p.1 B) :
    (sylowDecompositionEquiv B).symm f =
      ∏ p : (Nat.card B).primeFactors, ((f p : sylowAddIdeal p.1 B) : B) := rfl

/-- Existence form of the Sylow decomposition for finite skew left braces with abelian additive and
multiplicative groups. -/
theorem nonempty_skewLeftBraceEquiv_pi_sylowAddIdeal (B : Type*) [SkewLeftBrace B] [Finite B]
    [IsAddCommutative B] [IsMulCommutative B] :
    Nonempty (SkewLeftBraceEquiv B (∀ p : (Nat.card B).primeFactors, sylowAddIdeal p.1 B)) :=
  ⟨sylowDecompositionEquiv B⟩

/-- Coprime binary product characterization of `IsBicyclicBrace`: for skew left braces $A$ and $B$
with coprime `Nat.card`, $A \times B$ is bicyclic if and only if both $A$ and $B$ are bicyclic. -/
theorem isBicyclicBrace_prod_iff_of_coprime {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    IsBicyclicBrace (A × B) ↔ IsBicyclicBrace A ∧ IsBicyclicBrace B := by
  rw [isBicyclicBrace_iff, isBicyclicBrace_iff, isBicyclicBrace_iff, AddGroup.isAddCyclic_prod_iff,
    Group.isCyclic_prod_iff]
  refine ⟨fun ⟨⟨hA1, hB1, _⟩, ⟨hA2, hB2, _⟩⟩ ↦ ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩,
    fun ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ ↦ ⟨⟨hA1, hB1, hcop⟩, ⟨hA2, hB2, hcop⟩⟩⟩

private theorem isCyclic_pi_iff_of_pairwise_coprime {ι : Type*} [Finite ι] {K : ι → Type*}
    [∀ i, Group (K i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (K i)) (Nat.card (K j))) :
    IsCyclic (∀ i, K i) ↔ ∀ i, IsCyclic (K i) := by
  classical
  refine ⟨fun h i ↦ isCyclic_of_surjective (Pi.evalMonoidHom K i) (Function.surjective_eval i),
    fun hK ↦ ?_⟩
  have : Fintype ι := Fintype.ofFinite ι
  suffices hfin : ∀ s : Finset ι, IsCyclic (∀ i : s, K i.1) ∧
      Nat.card (∀ i : s, K i.1) = ∏ i ∈ s, Nat.card (K i) by
    let e : (∀ i : (Finset.univ : Finset ι), K i.1) ≃* (∀ i : ι, K i) :=
      ⟨⟨fun f i ↦ f ⟨i, Finset.mem_univ i⟩, fun g i ↦ g i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun _ _ ↦ rfl⟩
    exact e.isCyclic.mp (hfin Finset.univ).1
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨isCyclic_of_subsingleton, by simp⟩
  | insert a s ha ih =>
    let e : (∀ i : (insert a s : Finset ι), K i.1) ≃* K a × (∀ i : s, K i.1) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun j ↦ f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        invFun := fun p i ↦
          if hia : i.1 = a then cast (congrArg K hia.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
        left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [hja])
        map_mul' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    have hcop_as : (Nat.card (K a)).Coprime (Nat.card (∀ i : s, K i.1)) := by
      rw [ih.2]
      exact Nat.coprime_prod_right_iff.mpr fun b hb ↦ hcop fun hab ↦ ha (hab ▸ hb)
    exact ⟨e.isCyclic.mpr (Group.isCyclic_prod_iff.mpr ⟨hK a, ih.1, hcop_as⟩),
      by rw [Nat.card_congr e.toEquiv, Nat.card_prod, ih.2, Finset.prod_insert ha]⟩

/-- Pairwise-coprime indexed product characterization of `IsBicyclicBrace`: for a finite family of
skew left braces $(K_i)_{i \in \iota}$ of pairwise coprime `Nat.card`, $\prod_i K_i$ is bicyclic if
and only if every factor $K_i$ is bicyclic. -/
theorem isBicyclicBrace_pi_iff_of_pairwise_coprime {ι : Type*} [Finite ι] {K : ι → Type*}
    [∀ i, SkewLeftBrace (K i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (K i)) (Nat.card (K j))) :
    IsBicyclicBrace (∀ i, K i) ↔ ∀ i, IsBicyclicBrace (K i) := by
  have hcop_mul : Pairwise fun i j ↦
      Nat.Coprime (Nat.card (Multiplicative (K i))) (Nat.card (Multiplicative (K j))) := by
    intro i j hij
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd]
    exact hcop hij
  have hadd : IsAddCyclic (∀ i, K i) ↔ ∀ i, IsAddCyclic (K i) := by
    rw [← isCyclic_multiplicative_iff, (MulEquiv.piMultiplicative K).isCyclic,
      isCyclic_pi_iff_of_pairwise_coprime hcop_mul]
    exact forall_congr' fun i ↦ isCyclic_multiplicative_iff
  rw [isBicyclicBrace_iff, hadd, isCyclic_pi_iff_of_pairwise_coprime hcop]
  exact ⟨fun ⟨h1, h2⟩ i ↦ isBicyclicBrace_iff.mpr ⟨h1 i, h2 i⟩,
    fun h ↦ ⟨fun i ↦ (h i).isAddCyclic, fun i ↦ (h i).isCyclic⟩⟩

/-- Every Sylow additive ideal `sylowAddIdeal p B` of a bicyclic skew left brace $B$ is itself
bicyclic. -/
instance instIsBicyclicBraceSylowAddIdeal (p : ℕ) (B : Type*) [SkewLeftBrace B]
    [IsBicyclicBrace B] : IsBicyclicBrace (sylowAddIdeal p B) where
  isAddCyclic := AddSubgroup.isAddCyclic (sylowAddIdeal p B).toAddSubgroup
  isCyclic := Subgroup.isCyclic (sylowAddIdeal p B).toSubgroup

end InternalDirectProductAndSylow

/-! ### 4. Shared `Holomorph (Multiplicative (ZMod n))`, `BicyclicBraceIsoClass n`, and
  `ZModCircleBrace` APIs -/

section HolomorphZMod

/-- Canonical group isomorphism $(\mathbb{Z}/n\mathbb{Z})^\times \simeq_*
\mathrm{Aut}(\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z}))$ sending a unit $t$ to scalar
multiplication $x \mapsto t \cdot x$ on $\mathbb{Z}/n\mathbb{Z}$. -/
def unitsMulEquivMulAut (n : ℕ) : (ZMod n)ˣ ≃* MulAut (Multiplicative (ZMod n)) :=
  (MulEquiv.multiplicativeAdditive (ZMod n)ˣ).symm.trans
    ((ZMod.AddAutEquivUnits n).symm.toMultiplicative.trans (MulAutMultiplicative (ZMod n)).symm)

/-- Action of `unitsMulEquivMulAut n t` on `Multiplicative.ofAdd x` multiplies $x$ by $t$ in
`ZMod n`. -/
@[simp, grind =]
theorem unitsMulEquivMulAut_apply {n : ℕ} (t : (ZMod n)ˣ) (x : ZMod n) :
    (unitsMulEquivMulAut n t (Multiplicative.ofAdd x)).toAdd = (t : ZMod n) * x := rfl

/-- Construct an element $(r, t)$ of $\mathrm{Hol}(\mathbb{Z}/n\mathbb{Z})$ from
$r \in \mathbb{Z}/n\mathbb{Z}$ and $t \in (\mathbb{Z}/n\mathbb{Z})^\times$. -/
def holMk {n : ℕ} (r : ZMod n) (t : (ZMod n)ˣ) : Holomorph (Multiplicative (ZMod n)) :=
  SemidirectProduct.mk (Multiplicative.ofAdd r) (unitsMulEquivMulAut n t)

/-- Definitional expansion of `holMk`. -/
theorem holMk_def {n : ℕ} (r : ZMod n) (t : (ZMod n)ˣ) :
    holMk r t = SemidirectProduct.mk (Multiplicative.ofAdd r) (unitsMulEquivMulAut n t) := rfl

@[simp, grind =] theorem holMk_left {n : ℕ} (r : ZMod n) (t : (ZMod n)ˣ) :
    (holMk r t).left = Multiplicative.ofAdd r := rfl
@[simp, grind =] theorem holMk_right {n : ℕ} (r : ZMod n) (t : (ZMod n)ˣ) :
    (holMk r t).right = unitsMulEquivMulAut n t := rfl

/-- Coordinatewise injectivity of `holMk`. -/
@[simp, grind =]
theorem holMk_inj {n : ℕ} {r r' : ZMod n} {t t' : (ZMod n)ˣ} :
    holMk r t = holMk r' t' ↔ r = r' ∧ t = t' := by
  rw [SemidirectProduct.ext_iff, holMk_left, holMk_left, holMk_right, holMk_right,
    Multiplicative.ofAdd.injective.eq_iff, (unitsMulEquivMulAut n).injective.eq_iff]

/-- Every element of `Holomorph (Multiplicative (ZMod n))` has the form `holMk r t`. -/
theorem exists_holMk {n : ℕ} (z : Holomorph (Multiplicative (ZMod n))) :
    ∃ (r : ZMod n) (t : (ZMod n)ˣ), holMk r t = z :=
  ⟨z.left.toAdd, (unitsMulEquivMulAut n).symm z.right,
    SemidirectProduct.ext rfl ((unitsMulEquivMulAut n).apply_symm_apply z.right)⟩

@[simp, grind =] theorem holMk_one {n : ℕ} : holMk (0 : ZMod n) 1 = 1 :=
  SemidirectProduct.ext rfl (map_one (unitsMulEquivMulAut n))

/-- Semidirect multiplication law $(r, t)(r', t') = (r + t r', t t')$ in
`Holomorph (Multiplicative (ZMod n))`. -/
@[simp, grind =]
theorem holMk_mul {n : ℕ} (r r' : ZMod n) (t t' : (ZMod n)ˣ) :
    holMk r t * holMk r' t' = holMk (r + (t : ZMod n) * r') (t * t') := by
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
    ((map_mul (unitsMulEquivMulAut n) t t').symm)
  change r + (unitsMulEquivMulAut n t (Multiplicative.ofAdd r')).toAdd = r + (t : ZMod n) * r'
  rw [unitsMulEquivMulAut_apply]

/-- Iterated power formula $(r, t)^c = (r \sum_{k=0}^{c-1} t^k, t^c)$ in
`Holomorph (Multiplicative (ZMod n))`. -/
@[simp, grind =]
theorem holMk_pow {n : ℕ} (r : ZMod n) (t : (ZMod n)ˣ) (c : ℕ) :
    (holMk r t) ^ c = holMk (r * ∑ k ∈ Finset.range c, (t : ZMod n) ^ k) (t ^ c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, ih, holMk_mul, Finset.sum_range_succ, pow_succ]
    congr 1; rw [Units.val_pow_eq_pow_val]; ring

/-- Cayley-affine action `(holMk r t • Multiplicative.ofAdd x).toAdd = r + t * x`. -/
@[simp, grind =]
theorem holMk_smul {n : ℕ} (r : ZMod n) (t : (ZMod n)ˣ) (x : ZMod n) :
    (holMk r t • Multiplicative.ofAdd x).toAdd = r + (t : ZMod n) * x := rfl

/-- `holMk 0 t` coincides with `SemidirectProduct.inr (unitsMulEquivMulAut n t)`. -/
@[grind =]
theorem holMk_zero_eq_inr {n : ℕ} (t : (ZMod n)ˣ) :
    holMk (0 : ZMod n) t = SemidirectProduct.inr (unitsMulEquivMulAut n t) :=
  SemidirectProduct.ext rfl rfl

/-- Conjugating `(r, t)` by `(0, h)` in `Holomorph (Multiplicative (ZMod n))` scales the translation
coordinate by $h$ and fixes $t$: $(0, h)(r, t)(0, h)^{-1} = (h r, t)$. -/
@[grind =]
theorem conj_holMk_zero {n : ℕ} (h : (ZMod n)ˣ) (r : ZMod n) (t : (ZMod n)ˣ) :
    MulAut.conj (holMk (0 : ZMod n) h) (holMk r t) = holMk ((h : ZMod n) * r) t := by
  have hinv : (holMk (0 : ZMod n) h)⁻¹ = holMk 0 h⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [holMk_mul, mul_zero, add_zero, mul_inv_cancel, holMk_one])
  rw [MulAut.conj_apply, hinv, holMk_mul, holMk_mul, zero_add, mul_zero, add_zero,
    mul_assoc h t h⁻¹, mul_comm t h⁻¹, ← mul_assoc h h⁻¹ t, mul_inv_cancel, one_mul]

/-- For an abelian group $G$ and a regular subgroup $H \le \mathrm{Hol}(G, +)$, the reconstructed
left brace `SkewLeftBrace.RegularSubgroupBrace H hH` is bicyclic if and only if $(G, +)$ and $H$
are both cyclic. -/
@[grind =]
theorem isBicyclicBrace_regularSubgroupBrace_iff {G : Type*} [AddCommGroup G]
    {H : Subgroup (Holomorph (Multiplicative G))} (hH : Holomorph.IsRegularSubgroup H) :
    IsBicyclicBrace (SkewLeftBrace.RegularSubgroupBrace H hH) ↔ IsAddCyclic G ∧ IsCyclic H := by
  rw [isBicyclicBrace_iff,
    (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H) (hH := hH)).isAddCyclic,
    (SkewLeftBrace.RegularSubgroupBrace.mulEquiv (H := H) (hH := hH)).isCyclic]

/-- Conjugacy of subgroups of `Holomorph (Multiplicative (ZMod n))` by `MulAut` coincides with
conjugacy by elements of the form `holMk 0 h` for $h \in (\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem exists_mulAut_conj_iff_exists_holMk_zero_conj {n : ℕ}
    (H₁ H₂ : Subgroup (Holomorph (Multiplicative (ZMod n)))) :
    (∃ β : MulAut (Multiplicative (ZMod n)),
      H₁.map (MulAut.conj (SemidirectProduct.inr β :
        Holomorph (Multiplicative (ZMod n)))).toMonoidHom = H₂) ↔
      ∃ h : (ZMod n)ˣ, H₁.map (MulAut.conj (holMk (0 : ZMod n) h)).toMonoidHom = H₂ :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨(unitsMulEquivMulAut n).symm β,
      by rwa [holMk_zero_eq_inr, (unitsMulEquivMulAut n).apply_symm_apply]⟩,
    fun ⟨h, hh⟩ ↦ ⟨unitsMulEquivMulAut n h, by rwa [← holMk_zero_eq_inr]⟩⟩

end HolomorphZMod

section BicyclicIsoClass

/-- Lift of `IsBicyclicBrace` to isomorphism classes `LeftBraceIsoClass G` on an abelian group
$G$. -/
def isBicyclicIsoClass {G : Type*} [AddCommGroup G] : LeftBraceIsoClass G → Prop :=
  Quotient.lift (fun B : LeftBraceOn G ↦ IsBicyclicBrace B.Carrier)
    (fun _ _ ⟨e⟩ ↦ propext (isBicyclicBrace_iff_of_leftBraceEquiv e))

/-- Lift of `IsBiSkewBrace` to isomorphism classes `LeftBraceIsoClass G` on an abelian group $G$. -/
def isBiSkewIsoClass {G : Type*} [AddCommGroup G] : LeftBraceIsoClass G → Prop :=
  Quotient.lift (fun B : LeftBraceOn G ↦ IsBiSkewBrace B.Carrier)
    (fun _ _ ⟨e⟩ ↦ propext (isBiSkewBrace_iff_of_leftBraceEquiv e))

@[simp, grind =]
theorem isBicyclicIsoClass_ofAddEquiv {G A : Type*} [AddCommGroup G] [LeftBrace A] (e : A ≃+ G) :
    isBicyclicIsoClass (LeftBraceIsoClass.ofAddEquiv e) ↔ IsBicyclicBrace A :=
  (isBicyclicBrace_iff_of_leftBraceEquiv (LeftBraceOn.equivOfAddEquiv e)).symm

@[simp, grind =]
theorem isBiSkewIsoClass_ofAddEquiv {G A : Type*} [AddCommGroup G] [LeftBrace A] (e : A ≃+ G) :
    isBiSkewIsoClass (LeftBraceIsoClass.ofAddEquiv e) ↔ IsBiSkewBrace A :=
  (isBiSkewBrace_iff_of_leftBraceEquiv (LeftBraceOn.equivOfAddEquiv e)).symm

/-- Canonical type of isomorphism classes of bicyclic braces of order $n$ (modeled on
`LeftBraceIsoClass (ZMod n)`). -/
abbrev BicyclicBraceIsoClass (n : ℕ) : Type :=
  { c : LeftBraceIsoClass (ZMod n) // isBicyclicIsoClass c }

/-- Canonical type of isomorphism classes of bicyclic biskew braces of order $n$. -/
abbrev BicyclicBiSkewBraceIsoClass (n : ℕ) : Type :=
  { c : LeftBraceIsoClass (ZMod n) // isBicyclicIsoClass c ∧ isBiSkewIsoClass c }

/-- Assign to any bicyclic skew left brace $B$ with `Nat.card B = n` its canonical isomorphism class
in `BicyclicBraceIsoClass n`. -/
noncomputable def bicyclicIsoClassOfCard {n : ℕ} (B : Type*) [SkewLeftBrace B]
    [IsBicyclicBrace B] (hcard : Nat.card B = n) : BicyclicBraceIsoClass n :=
  let _ : LeftBrace B := IsBicyclicBrace.toLeftBrace B
  let e : B ≃+ ZMod n :=
    (zmodAddCyclicAddEquiv IsBicyclicBrace.isAddCyclic).symm.trans
      (ZMod.ringEquivCongr hcard).toAddEquiv
  ⟨LeftBraceIsoClass.ofAddEquiv e,
    (isBicyclicIsoClass_ofAddEquiv (A := B) e).mpr ⟨IsBicyclicBrace.isAddCyclic,
      IsBicyclicBrace.isCyclic⟩⟩

/-- Universe-polymorphic isomorphism criterion: two bicyclic skew left braces $B_1, B_2$ with
`Nat.card` equal to $n$ determine the same class in `BicyclicBraceIsoClass n` if and only if they
are isomorphic as skew left braces. -/
theorem bicyclicIsoClassOfCard_eq_iff {n : ℕ} {B₁ : Type*} {B₂ : Type*}
    [SkewLeftBrace B₁] [IsBicyclicBrace B₁]
    [SkewLeftBrace B₂] [IsBicyclicBrace B₂]
    (h₁ : Nat.card B₁ = n) (h₂ : Nat.card B₂ = n) :
    bicyclicIsoClassOfCard B₁ h₁ = bicyclicIsoClassOfCard B₂ h₂ ↔
      Nonempty (SkewLeftBraceEquiv B₁ B₂) := by
  let _ : LeftBrace B₁ := IsBicyclicBrace.toLeftBrace B₁
  let _ : LeftBrace B₂ := IsBicyclicBrace.toLeftBrace B₂
  let e₁ : B₁ ≃+ ZMod n :=
    (zmodAddCyclicAddEquiv IsBicyclicBrace.isAddCyclic).symm.trans
      (ZMod.ringEquivCongr h₁).toAddEquiv
  let e₂ : B₂ ≃+ ZMod n :=
    (zmodAddCyclicAddEquiv IsBicyclicBrace.isAddCyclic).symm.trans
      (ZMod.ringEquivCongr h₂).toAddEquiv
  rw [Subtype.ext_iff]
  change LeftBraceIsoClass.ofAddEquiv e₁ = LeftBraceIsoClass.ofAddEquiv e₂ ↔ _
  rw [LeftBraceIsoClass.ofAddEquiv_eq_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨{ toAddEquiv := e.toAddEquiv, map_mul' := e.map_mul' }⟩,
    fun ⟨e⟩ ↦ ⟨{ toAddEquiv := e.toAddEquiv, map_mul' := e.map_mul' }⟩⟩

/-- For $n \ne 0$ (`[NeZero n]`), every class in `BicyclicBraceIsoClass n` arises from a concrete
finite `Type` carrier of cardinality $n$ via `bicyclicIsoClassOfCard`. -/
theorem bicyclicIsoClassOfCard_surjective (n : ℕ) [NeZero n] (c : BicyclicBraceIsoClass n) :
    ∃ (B : Type) (inst : SkewLeftBrace B) (_ : Finite B) (hbic : @IsBicyclicBrace B inst)
      (hcard : Nat.card B = n),
      @bicyclicIsoClassOfCard n B inst hbic hcard = c := by
  rcases c with ⟨q, hq⟩
  induction q using Quotient.inductionOn with | h B₀ =>
  have hbic₀ : IsBicyclicBrace B₀.Carrier := hq
  let e₀ : B₀.Carrier ≃+ ZMod n :=
    ⟨⟨LeftBraceOn.Carrier.toAdd, LeftBraceOn.Carrier.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  have hfin₀ : Finite B₀.Carrier := Finite.of_equiv (ZMod n) e₀.symm.toEquiv
  have hcard₀ : Nat.card B₀.Carrier = n := by rw [Nat.card_congr e₀.toEquiv, Nat.card_zmod]
  refine ⟨B₀.Carrier, inferInstance, hfin₀, hbic₀, hcard₀, Subtype.ext ?_⟩
  let lb' : LeftBrace B₀.Carrier := IsBicyclicBrace.toLeftBrace B₀.Carrier
  let e : B₀.Carrier ≃+ ZMod n :=
    (zmodAddCyclicAddEquiv hbic₀.isAddCyclic).symm.trans
      (ZMod.ringEquivCongr hcard₀).toAddEquiv
  have heq₀ : @LeftBraceIsoClass.ofAddEquiv (ZMod n) B₀.Carrier _
      (LeftBraceOn.Carrier.instLeftBrace B₀) e₀ =
      Quotient.mk (LeftBraceOn.isoSetoid (ZMod n)) B₀ :=
    Quotient.sound ⟨{
      toFun := fun x ↦ ⟨x.toAdd⟩
      invFun := fun y ↦ ⟨y.toAdd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }⟩
  change @LeftBraceIsoClass.ofAddEquiv (ZMod n) B₀.Carrier _ lb' e =
    Quotient.mk (LeftBraceOn.isoSetoid (ZMod n)) B₀
  rw [← heq₀, @LeftBraceIsoClass.ofAddEquiv_eq_iff (ZMod n) B₀.Carrier B₀.Carrier _ lb'
    (LeftBraceOn.Carrier.instLeftBrace B₀)]
  exact ⟨{ toAddEquiv := AddEquiv.refl B₀.Carrier, map_mul' := fun _ _ ↦ rfl }⟩

/-- `bicyclicIsoClassOfCard B hcard` satisfies `isBiSkewIsoClass` if and only if `IsBiSkewBrace B`
holds. -/
@[simp, grind =]
theorem isBiSkewIsoClass_bicyclicIsoClassOfCard_iff {n : ℕ} (B : Type*) [SkewLeftBrace B]
    [IsBicyclicBrace B] (hcard : Nat.card B = n) :
    isBiSkewIsoClass (bicyclicIsoClassOfCard B hcard).1 ↔ IsBiSkewBrace B := by
  let _ : LeftBrace B := IsBicyclicBrace.toLeftBrace B
  exact isBiSkewIsoClass_ofAddEquiv
    ((zmodAddCyclicAddEquiv IsBicyclicBrace.isAddCyclic).symm.trans
      (ZMod.ringEquivCongr hcard).toAddEquiv)

/-- Predicate on `Holomorph.RegularSubgroupConjClass G` selecting conjugacy classes of cyclic
regular subgroups of `Holomorph (Multiplicative G)`. -/
def isCyclicRegularConjClass {G : Type*} [AddGroup G] :
    Holomorph.RegularSubgroupConjClass G → Prop :=
  Quotient.lift (fun H : Holomorph.RegularSubgroup G ↦ IsCyclic H.1)
    (fun H₁ H₂ ⟨z, hz⟩ ↦ propext <| by
      rw [← hz]; exact ((MulAut.conj z).subgroupMap H₁.1).isCyclic)

@[simp, grind =]
theorem isCyclicRegularConjClass_mk {G : Type*} [AddGroup G] (H : Holomorph.RegularSubgroup G) :
    isCyclicRegularConjClass (Quotient.mk (Holomorph.regularSubgroupConjSetoid G) H) ↔
      IsCyclic H.1 :=
  Iff.rfl

/-- Canonical bijection between isomorphism classes of bicyclic braces of order $n$
(`BicyclicBraceIsoClass n`) and conjugacy classes of cyclic regular subgroups of
`Holomorph (Multiplicative (ZMod n))`. -/
noncomputable def bicyclicIsoClassEquivCyclicRegularConjClass (n : ℕ) :
    BicyclicBraceIsoClass n ≃
      { c : Holomorph.RegularSubgroupConjClass (ZMod n) // isCyclicRegularConjClass c } :=
  Equiv.subtypeEquiv (LeftBrace.isoClassEquivRegularSubgroupConjClass (ZMod n)).symm fun c ↦ by
    obtain ⟨q, rfl⟩ := (LeftBrace.isoClassEquivRegularSubgroupConjClass (ZMod n)).surjective c
    rw [(LeftBrace.isoClassEquivRegularSubgroupConjClass (ZMod n)).symm_apply_apply]
    induction q using Quotient.inductionOn with | h H =>
    change isBicyclicIsoClass
        (LeftBraceIsoClass.ofAddEquiv
          (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H.1) (hH := H.2))) ↔
      IsCyclic H.1
    rw [isBicyclicIsoClass_ofAddEquiv, isBicyclicBrace_regularSubgroupBrace_iff]
    exact and_iff_right (ZMod.instIsAddCyclic n)

end BicyclicIsoClass

section ZModCircleBrace

/-- Explicit circle binary operation $x \circ_w y = x + y + w x y$ on $\mathbb{Z}/n\mathbb{Z}$. -/
def circleOp (n : ℕ) (w x y : ZMod n) : ZMod n := x + y + w * x * y

/-- Definitional expansion of `circleOp`. -/
theorem circleOp_def (n : ℕ) (w x y : ZMod n) : circleOp n w x y = x + y + w * x * y := rfl

@[simp, grind =]
theorem circleOp_apply (n : ℕ) (w x y : ZMod n) : circleOp n w x y = x + y + w * x * y := rfl

/-- Carrier of the circle left brace $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ for a parameter
$w \in \mathbb{Z}/n\mathbb{Z}$ such that $1 + w x \in (\mathbb{Z}/n\mathbb{Z})^\times$ for every
$x \in \mathbb{Z}/n\mathbb{Z}$. -/
structure ZModCircleBrace (n : ℕ) (w : ZMod n) (hw : ∀ x : ZMod n, IsUnit (1 + w * x)) where
  /-- Construct an element of `ZModCircleBrace n w hw` from a residue in `ZMod n`. -/
  mk ::
  /-- Underlying residue in `ZMod n`. -/
  val : ZMod n

namespace ZModCircleBrace

/-- Extensionality for `ZModCircleBrace n w hw`. -/
@[ext]
theorem ext {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)}
    {x y : ZModCircleBrace n w hw} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance instDecidableEq {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    DecidableEq (ZModCircleBrace n w hw) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨ext, congrArg val⟩

/-- Underlying equivalence `ZModCircleBrace n w hw ≃ ZMod n`. -/
def equiv {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    ZModCircleBrace n w hw ≃ ZMod n := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)}
    (x : ZModCircleBrace n w hw) : equiv x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply {n : ℕ} {w : ZMod n}
    {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} (z : ZMod n) :
    (equiv (n := n) (w := w) (hw := hw)).symm z = mk z := rfl

instance instAddCommGroup {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    AddCommGroup (ZModCircleBrace n w hw) where
  zero := mk 0
  add x y := mk (x.val + y.val)
  neg x := mk (-x.val)
  sub x y := mk (x.val - y.val)
  nsmul k x := mk (k • x.val)
  zsmul k x := mk (k • x.val)
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ k x := ext (succ_nsmul x.val k)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.val)
  add_comm x y := ext (add_comm x.val y.val)

noncomputable instance instGroup {n : ℕ} {w : ZMod n} (hw : ∀ x : ZMod n, IsUnit (1 + w * x)) :
    Group (ZModCircleBrace n w hw) where
  one := mk 0
  mul x y := mk (circleOp n w x.val y.val)
  inv x := mk (-x.val * ↑(hw x.val).unit⁻¹)
  mul_assoc x y z := ext <| by
    change circleOp n w (circleOp n w x.val y.val) z.val =
      circleOp n w x.val (circleOp n w y.val z.val)
    simp only [circleOp_apply]; ring
  one_mul x := ext <| by change circleOp n w 0 x.val = x.val; simp
  mul_one x := ext <| by change circleOp n w x.val 0 = x.val; simp
  inv_mul_cancel x := ext <| by
    change circleOp n w (-x.val * ↑(hw x.val).unit⁻¹) x.val = 0
    rw [circleOp_apply]
    set u : (ZMod n)ˣ := (hw x.val).unit
    have hu : (u : ZMod n) = 1 + w * x.val := (hw x.val).unit_spec
    calc
      -x.val * ↑u⁻¹ + x.val + w * (-x.val * ↑u⁻¹) * x.val
          = x.val - x.val * ((1 + w * x.val) * ↑u⁻¹) := by ring
      _ = x.val - x.val * ((u : ZMod n) * ↑u⁻¹) := by rw [← hu]
      _ = x.val - x.val * 1 := by rw [Units.mul_inv u]
      _ = 0 := by ring

@[simp, grind =] theorem val_zero {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    (0 : ZModCircleBrace n w hw).val = 0 := rfl
@[simp, grind =] theorem val_one {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    (1 : ZModCircleBrace n w hw).val = 0 := rfl
@[simp, grind =] theorem val_add {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)}
    (x y : ZModCircleBrace n w hw) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)}
    (x : ZModCircleBrace n w hw) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)}
    (x y : ZModCircleBrace n w hw) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_mul {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)}
    (x y : ZModCircleBrace n w hw) : (x * y).val = circleOp n w x.val y.val := rfl
@[simp, grind =] theorem val_inv {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)}
    (x : ZModCircleBrace n w hw) : x⁻¹.val = -x.val * ↑(hw x.val).unit⁻¹ := rfl

noncomputable instance instLeftBrace {n : ℕ} {w : ZMod n} (hw : ∀ x : ZMod n, IsUnit (1 + w * x)) :
    LeftBrace (ZModCircleBrace n w hw) where
  mul_add_add_self a b c := ext <| by simp only [val_add, val_mul, circleOp_apply]; ring

/-- Canonical additive group isomorphism `ZModCircleBrace n w hw ≃+ ZMod n`. -/
def addEquiv {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    ZModCircleBrace n w hw ≃+ ZMod n := ⟨equiv, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem addEquiv_apply {n : ℕ} {w : ZMod n}
    {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} (x : ZModCircleBrace n w hw) : addEquiv x = x.val := rfl
@[simp, grind =] theorem addEquiv_symm_apply {n : ℕ} {w : ZMod n}
    {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} (z : ZMod n) :
    (addEquiv (n := n) (w := w) (hw := hw)).symm z = mk z := rfl

instance instFintype {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} [NeZero n] :
    Fintype (ZModCircleBrace n w hw) := Fintype.ofEquiv (ZMod n) equiv.symm

instance instFinite {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} [NeZero n] :
    Finite (ZModCircleBrace n w hw) := Finite.of_equiv (ZMod n) equiv.symm

instance instIsAddCyclic {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    IsAddCyclic (ZModCircleBrace n w hw) :=
  (addEquiv (n := n) (w := w) (hw := hw)).isAddCyclic.mpr (ZMod.instIsAddCyclic n)

instance instIsMulCommutative {n : ℕ} {w : ZMod n} {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    IsMulCommutative (ZModCircleBrace n w hw) where
  is_comm.comm x y := ext <| by simp only [val_mul, circleOp_apply]; ring

@[simp, grind =] theorem natCard_zmodCircleBrace {n : ℕ} {w : ZMod n}
    {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} :
    Nat.card (ZModCircleBrace n w hw) = n := by rw [Nat.card_congr equiv, Nat.card_zmod]

@[simp, grind =] theorem card_zmodCircleBrace {n : ℕ} {w : ZMod n}
    {hw : ∀ x : ZMod n, IsUnit (1 + w * x)} [NeZero n] :
    Fintype.card (ZModCircleBrace n w hw) = n := by rw [Fintype.card_congr equiv, ZMod.card]

end ZModCircleBrace

/-- Prime-radical unit criterion: if $n \ne 0$ (`[NeZero n]`) and every prime divisor of $n$ divides
$w$, then $1 + w x$ is a unit in `ZMod n` for every $x \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem for_all_isUnit_one_add_mul_of_prime_dvd {n w : ℕ} [NeZero n]
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ w) :
    ∀ x : ZMod n, IsUnit (1 + (w : ZMod n) * x) := by
  intro x
  have heq : (1 + (w : ZMod n) * x) = ((1 + w * x.val : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [heq, ZMod.isUnit_iff_coprime]
  by_contra hncop
  obtain ⟨p, hp, hp1, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (hprime p hp hpn) x.val)).mpr
    hp1)

private lemma sub_one_mul_geom_sum {R : Type*} [CommRing R] (a : R) (c : ℕ) :
    (a - 1) * ∑ k ∈ Finset.range c, a ^ k = a ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- If `Subgroup.zpowers (holMk 1 t)` is a regular subgroup of
`Holomorph (Multiplicative (ZMod n))` for `[NeZero n]`, then $1 + (t - 1) x$ is a unit in `ZMod n`
for every $x \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem isUnit_one_add_sub_one_mul_of_isRegularSubgroup_zpowers {n : ℕ} [NeZero n]
    {t : (ZMod n)ˣ} (hreg : Holomorph.IsRegularSubgroup (Subgroup.zpowers (holMk 1 t)))
    (x : ZMod n) : IsUnit (1 + ((t : ZMod n) - 1) * x) := by
  have : Finite (Holomorph (Multiplicative (ZMod n))) := inferInstance
  obtain ⟨c, hc⟩ := mem_powers_iff_mem_zpowers.mpr (hreg.mk_lambda_mem (Multiplicative.ofAdd x))
  dsimp only at hc
  rw [holMk_pow, one_mul] at hc
  have hx : ∑ k ∈ Finset.range c, (t : ZMod n) ^ k = x :=
    Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left hc)
  have hgeom : 1 + ((t : ZMod n) - 1) * x = ((t ^ c : (ZMod n)ˣ) : ZMod n) := by
    rw [← hx, Units.val_pow_eq_pow_val, sub_one_mul_geom_sum]; ring
  exact hgeom ▸ (t ^ c).isUnit

/-- Canonical left brace isomorphism between `SkewLeftBrace.RegularSubgroupBrace` of a regular
cyclic subgroup $\langle (1, t) \rangle \le \mathrm{Hol}(\mathbb{Z}/n\mathbb{Z})$ and
`ZModCircleBrace n ((t : ZMod n) - 1) _`. -/
noncomputable def regularSubgroupBraceZPowersEquivZModCircleBrace {n : ℕ} [NeZero n]
    {t : (ZMod n)ˣ} (hreg : Holomorph.IsRegularSubgroup (Subgroup.zpowers (holMk 1 t)))
    (hw : ∀ x : ZMod n, IsUnit (1 + ((t : ZMod n) - 1) * x) :=
      isUnit_one_add_sub_one_mul_of_isRegularSubgroup_zpowers hreg) :
    LeftBraceEquiv (SkewLeftBrace.RegularSubgroupBrace (Subgroup.zpowers (holMk 1 t)) hreg)
      (ZModCircleBrace n ((t : ZMod n) - 1) hw) where
  toFun x := ZModCircleBrace.mk x.toAdd
  invFun y := SkewLeftBrace.RegularSubgroupBrace.ofAdd y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := ZModCircleBrace.ext <| by
    have : Finite (Holomorph (Multiplicative (ZMod n))) := inferInstance
    change (x * y).toAdd = circleOp n ((t : ZMod n) - 1) x.toAdd y.toAdd
    rw [SkewLeftBrace.RegularSubgroupBrace.toAdd_mul]
    obtain ⟨c, hc⟩ :=
      mem_powers_iff_mem_zpowers.mpr (hreg.mk_lambda_mem (Multiplicative.ofAdd x.toAdd))
    dsimp only at hc
    rw [holMk_pow, one_mul] at hc
    have hx : ∑ k ∈ Finset.range c, (t : ZMod n) ^ k = x.toAdd :=
      Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left hc)
    have hlam : hreg.lambda (Multiplicative.ofAdd x.toAdd) = unitsMulEquivMulAut n (t ^ c) :=
      (congrArg SemidirectProduct.right hc).symm
    rw [hlam, unitsMulEquivMulAut_apply, Units.val_pow_eq_pow_val]
    have htc : (t : ZMod n) ^ c = 1 + ((t : ZMod n) - 1) * x.toAdd := by
      rw [← hx, sub_one_mul_geom_sum]; ring
    rw [htc, circleOp_apply]; ring

/-- Restriction of the circle unit condition from `ZMod (m₁ * m₂)` to `ZMod m₁`. -/
theorem isUnit_one_add_mul_left_of_mul {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {w : ℕ}
    (hw : ∀ x : ZMod (m₁ * m₂), IsUnit (1 + (w : ZMod (m₁ * m₂)) * x)) :
    ∀ x : ZMod m₁, IsUnit (1 + (w : ZMod m₁) * x) := by
  intro x
  let crt := ZMod.chineseRemainder hcop
  let y : ZMod (m₁ * m₂) := crt.symm (x, 0)
  have hy : (crt y).1 = x := by rw [crt.apply_symm_apply]
  have hu : IsUnit (crt (1 + (w : ZMod (m₁ * m₂)) * y)).1 :=
    ((hw y).map crt.toRingHom).map (RingHom.fst (ZMod m₁) (ZMod m₂))
  simpa [map_add, map_one, map_mul, map_natCast, hy] using hu

/-- Restriction of the circle unit condition from `ZMod (m₁ * m₂)` to `ZMod m₂`. -/
theorem isUnit_one_add_mul_right_of_mul {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {w : ℕ}
    (hw : ∀ x : ZMod (m₁ * m₂), IsUnit (1 + (w : ZMod (m₁ * m₂)) * x)) :
    ∀ x : ZMod m₂, IsUnit (1 + (w : ZMod m₂) * x) := by
  intro x
  let crt := ZMod.chineseRemainder hcop
  let y : ZMod (m₁ * m₂) := crt.symm (0, x)
  have hy : (crt y).2 = x := by rw [crt.apply_symm_apply]
  have hu : IsUnit (crt (1 + (w : ZMod (m₁ * m₂)) * y)).2 :=
    ((hw y).map crt.toRingHom).map (RingHom.snd (ZMod m₁) (ZMod m₂))
  simpa [map_add, map_one, map_mul, map_natCast, hy] using hu

instance instLeftBraceProd {A B : Type*} [LeftBrace A] [LeftBrace B] : LeftBrace (A × B) where
  mul_add_add_self x y z :=
    Prod.ext (LeftBrace.mul_add_add_self x.1 y.1 z.1) (LeftBrace.mul_add_add_self x.2 y.2 z.2)

/-- **Chinese Remainder Theorem Splitting for `ZModCircleBrace`**: when $\gcd(m_1, m_2) = 1$, the
circle brace on `ZMod (m₁ * m₂)` with natural-number parameter $w$ splits canonically via
`ZMod.chineseRemainder` as the direct product of the circle braces on `ZMod m₁` and `ZMod m₂`. -/
noncomputable def zmodCircleBraceProdEquiv {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {w : ℕ}
    (hw : ∀ x : ZMod (m₁ * m₂), IsUnit (1 + (w : ZMod (m₁ * m₂)) * x))
    (hw₁ : ∀ x : ZMod m₁, IsUnit (1 + (w : ZMod m₁) * x) :=
      isUnit_one_add_mul_left_of_mul hcop hw)
    (hw₂ : ∀ x : ZMod m₂, IsUnit (1 + (w : ZMod m₂) * x) :=
      isUnit_one_add_mul_right_of_mul hcop hw) :
    LeftBraceEquiv (ZModCircleBrace (m₁ * m₂) (w : ZMod (m₁ * m₂)) hw)
      (ZModCircleBrace m₁ (w : ZMod m₁) hw₁ × ZModCircleBrace m₂ (w : ZMod m₂) hw₂) where
  toFun x :=
    (ZModCircleBrace.mk (ZMod.chineseRemainder hcop x.val).1,
      ZModCircleBrace.mk (ZMod.chineseRemainder hcop x.val).2)
  invFun p := ZModCircleBrace.mk ((ZMod.chineseRemainder hcop).symm (p.1.val, p.2.val))
  left_inv _ := ZModCircleBrace.ext <| by simp
  right_inv _ := Prod.ext (ZModCircleBrace.ext <| by simp) (ZModCircleBrace.ext <| by simp)
  map_add' x y := Prod.ext
    (ZModCircleBrace.ext <| congrArg Prod.fst (map_add (ZMod.chineseRemainder hcop) x.val y.val))
    (ZModCircleBrace.ext <| congrArg Prod.snd (map_add (ZMod.chineseRemainder hcop) x.val y.val))
  map_mul' x y := by
    let crt := ZMod.chineseRemainder hcop
    have hmap : crt (circleOp (m₁ * m₂) (w : ZMod (m₁ * m₂)) x.val y.val) =
        (circleOp m₁ (w : ZMod m₁) (crt x.val).1 (crt y.val).1,
          circleOp m₂ (w : ZMod m₂) (crt x.val).2 (crt y.val).2) := by
      simp only [circleOp_apply, map_add, map_mul, map_natCast]; rfl
    exact Prod.ext
      (ZModCircleBrace.ext (congrArg Prod.fst hmap))
      (ZModCircleBrace.ext (congrArg Prod.snd hmap))

@[simp, grind =]
theorem zmodCircleBraceProdEquiv_fst_val {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {w : ℕ}
    (hw : ∀ x : ZMod (m₁ * m₂), IsUnit (1 + (w : ZMod (m₁ * m₂)) * x))
    (hw₁ : ∀ x : ZMod m₁, IsUnit (1 + (w : ZMod m₁) * x))
    (hw₂ : ∀ x : ZMod m₂, IsUnit (1 + (w : ZMod m₂) * x))
    (x : ZModCircleBrace (m₁ * m₂) (w : ZMod (m₁ * m₂)) hw) :
    (zmodCircleBraceProdEquiv hcop hw hw₁ hw₂ x).1.val =
      (ZMod.chineseRemainder hcop x.val).1 := rfl

@[simp, grind =]
theorem zmodCircleBraceProdEquiv_snd_val {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {w : ℕ}
    (hw : ∀ x : ZMod (m₁ * m₂), IsUnit (1 + (w : ZMod (m₁ * m₂)) * x))
    (hw₁ : ∀ x : ZMod m₁, IsUnit (1 + (w : ZMod m₁) * x))
    (hw₂ : ∀ x : ZMod m₂, IsUnit (1 + (w : ZMod m₂) * x))
    (x : ZModCircleBrace (m₁ * m₂) (w : ZMod (m₁ * m₂)) hw) :
    (zmodCircleBraceProdEquiv hcop hw hw₁ hw₂ x).2.val =
      (ZMod.chineseRemainder hcop x.val).2 := rfl

end ZModCircleBrace

end Papers.arxiv_2606_23004
