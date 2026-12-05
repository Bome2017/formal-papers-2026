module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.CircularExtension.DynamicRealisation
public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Topology.Order.MonotoneContinuity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Partial Bi-Orders, Sikora Topology, Dynamical Realizations, and Ping-Pong

This file formalizes Section 2 of Alonso–Rivas (`arXiv:2606.13838`) under standard Lean axioms:

1. **Partial bi-orders, bi-orders, and positive cones**: bi-invariant partial orders on a group `G`,
   conjugation-invariant strict subsemigroup cones `IsPartialBiPositiveCone`, equivalence with total
   bi-positive cones (`Group.IsBiPositiveCone`), and `partialBiOrderEquivCone`.
2. **Compactness of the space of partial bi-orders and bi-orders**: indicator-set embeddings into
   the Cantor cube `G → Bool`, closedness and compactness of `pboIndicatorSet` and `boIndicatorSet`,
   and the induced Sikora topologies on `PartialBiOrderSpace G` and `BiOrderSpace G`.
3. **Left-orderings and dynamical realizations**: absence of extrema on nontrivial left-ordered
   groups, tight ("well-behaved") embeddings `G → ℝ` for arbitrary countable nontrivial
   left-ordered groups, `dynamicalRealization G : G →* (ℝ ≃o ℝ)` and `dynamicalReferencePoint G`,
   topological conjugacy implementing ordered group automorphisms, empty interior of fixed-point
   sets of nontrivial elements, and global nonnegativity `x ≤ ρ(g)(x)` for positive elements of
   bi-ordered groups.
4. **Free products and ping-pong configurations**: binary-to-indexed free-product equivalence
   `coprodEquivCoprodIBool`, injectivity of `Monoid.Coprod.map` for injective factor maps,
   ping-pong configurations `IsPingPongConfiguration`, faithfulness and free-orbit theorems on
   `↥(A.map φ ⊔ B.map φ) ≃* ↥A ∗ ↥B` and directly on `A ∗ B`.

## Main declarations

- `IsPartialBiOrder`, `IsPartialBiPositiveCone`, `isBiPositiveCone_iff_isPartialBiPositiveCone`,
  `partialBiOrderOfCone`, `partialBiOrderEquivCone`.
- `coneToIndicator`, `pboIndicatorSet`, `boIndicatorSet`, `isClosed_pboIndicatorSet`,
  `isCompact_pboIndicatorSet`, `isClosed_boIndicatorSet`, `isCompact_boIndicatorSet`,
  `PartialBiOrderSpace`, `BiOrderSpace`.
- `noMaxOrder_of_nontrivial_leftOrdered`, `noMinOrder_of_nontrivial_leftOrdered`,
  `iooZeroOneOrderIsoReal`, `wellBehavedEmbedding`, `isTightEmbedding_wellBehavedEmbedding`,
  `exists_isTightEmbedding`, `dynamicalRealization`, `dynamicalReferencePoint`,
  `dynamicalRealization_injective`, `one_lt_iff_dynamicalReferencePoint_lt`,
  `dynamicalRealizationConj`, `exists_orderIso_conj_dynamicalRealization`,
  `exists_homeomorph_conj_dynamicalRealization`,
  `interior_fixedPoints_dynamicalRealization_eq_empty`, `le_dynamicalRealization_of_one_lt`.
- `coprodEquivCoprodIBool`, `coprodMap_injective`, `IsPingPongConfiguration`,
  `IsPingPongConfiguration.apply_mem_union`, `IsPingPongConfiguration.lift_injective`,
  `IsPingPongConfiguration.mulEquiv`, `IsPingPongConfiguration.free_orbit`,
  `coprodLift_injective_of_pingPong`, `coprodLift_free_orbit_of_pingPong`.

## Source correspondence

Corresponds to `Biorders_V6.tex` (`\label{preliminars}`,
lines 303–421):
- §2.1 (lines 314–351): `IsPartialBiOrder`, `IsPartialBiPositiveCone`,
  `isBiPositiveCone_iff_isPartialBiPositiveCone`, `partialBiOrderOfCone`,
  `partialBiOrderEquivCone`.
- §2.2 (`\label{sec PBO}`, lines 353–367): `coneToIndicator`, `pboIndicatorSet`,
  `boIndicatorSet`, `isClosed_pboIndicatorSet`, `isCompact_pboIndicatorSet`,
  `isClosed_boIndicatorSet`, `isCompact_boIndicatorSet`, `PartialBiOrderSpace`, `BiOrderSpace`.
- §2.3 (`\label{sec dynamical realization}`, lines 370–385): `wellBehavedEmbedding`,
  `isTightEmbedding_wellBehavedEmbedding`, `dynamicalRealization`, `dynamicalReferencePoint`,
  `dynamicalRealization_injective`, `one_lt_iff_dynamicalReferencePoint_lt`.
- Proposition 2.1 (`\label{prop auto es conjugar}`, lines 386–390): `dynamicalRealizationConj`,
  `exists_orderIso_conj_dynamicalRealization`, `exists_homeomorph_conj_dynamicalRealization`.
- Remark 2.2 (`\label{rem free dynamical real}`, lines 394–397):
  `interior_fixedPoints_dynamicalRealization_eq_empty`.
- Remark 2.3 (`\label{rem dynamical real for bi-orders}`, lines 402–405):
  `le_dynamicalRealization_of_one_lt`, `dynamicalRealization_le_of_lt_one`.
- §2.4 and Lemma 2.4 (`\label{sec ping pong}`, lines 408–421):
  `IsPingPongConfiguration`, `IsPingPongConfiguration.apply_mem_union`,
  `IsPingPongConfiguration.lift_injective`, `IsPingPongConfiguration.mulEquiv`,
  `IsPingPongConfiguration.free_orbit`, `coprodLift_injective_of_pingPong`,
  `coprodLift_free_orbit_of_pingPong`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Monoid.Coprod Pointwise Topology

namespace Papers.arxiv_2606_13838

/-! ### Partial bi-orders, bi-orders, and positive cones -/

section PartialBiOrders

private lemma partialOrder_ext {α : Type*} :
    ∀ {p₁ p₂ : PartialOrder α}, (∀ a b : α, p₁.le a b ↔ p₂.le a b) → p₁ = p₂
  | { toPreorder := { toLE := ⟨f₁⟩, toLT := ⟨g₁⟩, lt_iff_le_not_ge := hlt₁, .. }, .. },
    { toPreorder := { toLE := ⟨f₂⟩, toLT := ⟨g₂⟩, lt_iff_le_not_ge := hlt₂, .. }, .. }, hle => by
    have hf : f₁ = f₂ := funext fun a ↦ funext fun b ↦ propext (hle a b)
    subst hf
    have hg : g₁ = g₂ := funext fun a ↦ funext fun b ↦ propext ((hlt₁ a b).trans (hlt₂ a b).symm)
    subst hg; rfl

/-- A partial order `p` on a group `G` is a **partial bi-ordering** if strict inequality is
invariant under both left and right multiplication. -/
def IsPartialBiOrder {G : Type*} [Group G] (p : PartialOrder G) : Prop :=
  @MulLeftStrictMono G _ p.toLT ∧ @MulRightStrictMono G _ p.toLT
/-- Definitional unfolding of `IsPartialBiOrder`. -/
theorem isPartialBiOrder_def {G : Type*} [Group G] (p : PartialOrder G) :
    IsPartialBiOrder p = (@MulLeftStrictMono G _ p.toLT ∧ @MulRightStrictMono G _ p.toLT) := rfl

/-- Pointwise characterization of `IsPartialBiOrder`. -/
@[simp, grind =]
theorem isPartialBiOrder_iff {G : Type*} [Group G] {p : PartialOrder G} :
    IsPartialBiOrder p ↔
      ∀ g₁ g₂ g₃ : G, p.lt g₁ g₂ → p.lt (g₃ * g₁) (g₃ * g₂) ∧ p.lt (g₁ * g₃) (g₂ * g₃) :=
  ⟨fun ⟨hL, hR⟩ _ _ g₃ hlt ↦ ⟨hL.elim g₃ hlt, hR.elim g₃ hlt⟩,
    fun h ↦ ⟨⟨fun g₃ g₁ g₂ hlt ↦ (h g₁ g₂ g₃ hlt).1⟩, ⟨fun g₃ g₁ g₂ hlt ↦ (h g₁ g₂ g₃ hlt).2⟩⟩⟩

/-- Left-multiplication strict monotonicity projection from `IsPartialBiOrder`. -/
theorem IsPartialBiOrder.mulLeftStrictMono {G : Type*} [Group G] {p : PartialOrder G}
    (hp : IsPartialBiOrder p) : @MulLeftStrictMono G _ p.toLT := hp.1
/-- Right-multiplication strict monotonicity projection from `IsPartialBiOrder`. -/
theorem IsPartialBiOrder.mulRightStrictMono {G : Type*} [Group G] {p : PartialOrder G}
    (hp : IsPartialBiOrder p) : @MulRightStrictMono G _ p.toLT := hp.2

/-- A subset `P` of a group `G` is a **partial bi-positive cone** if it is closed under
multiplication, closed under conjugation, and disjoint from `P⁻¹`. -/
def IsPartialBiPositiveCone {G : Type*} [Group G] (P : Set G) : Prop :=
  (∀ ⦃a b : G⦄, a ∈ P → b ∈ P → a * b ∈ P) ∧
    (∀ (g : G) ⦃a : G⦄, a ∈ P → g * a * g⁻¹ ∈ P) ∧ Disjoint P P⁻¹
/-- Definitional unfolding of `IsPartialBiPositiveCone`. -/
theorem isPartialBiPositiveCone_def {G : Type*} [Group G] (P : Set G) :
    IsPartialBiPositiveCone P =
      ((∀ ⦃a b : G⦄, a ∈ P → b ∈ P → a * b ∈ P) ∧
        (∀ (g : G) ⦃a : G⦄, a ∈ P → g * a * g⁻¹ ∈ P) ∧ Disjoint P P⁻¹) := rfl
/-- Unfolding characterization of `IsPartialBiPositiveCone`. -/
@[simp, grind =]
theorem isPartialBiPositiveCone_iff {G : Type*} [Group G] {P : Set G} :
    IsPartialBiPositiveCone P ↔
      (∀ ⦃a b : G⦄, a ∈ P → b ∈ P → a * b ∈ P) ∧
        (∀ (g : G) ⦃a : G⦄, a ∈ P → g * a * g⁻¹ ∈ P) ∧ Disjoint P P⁻¹ := Iff.rfl

/-- A partial bi-positive cone is closed under multiplication. -/
theorem IsPartialBiPositiveCone.mul_mem {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) {a b : G} (ha : a ∈ P) (hb : b ∈ P) : a * b ∈ P := hP.1 ha hb
/-- A partial bi-positive cone is closed under conjugation. -/
theorem IsPartialBiPositiveCone.conj_mem {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) (g : G) {a : G} (ha : a ∈ P) : g * a * g⁻¹ ∈ P := hP.2.1 g ha
/-- A partial bi-positive cone is disjoint from its pointwise inverse. -/
theorem IsPartialBiPositiveCone.disjoint_inv {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) : Disjoint P P⁻¹ := hP.2.2
/-- If `g` belongs to a partial bi-positive cone `P`, then `g⁻¹ ∉ P`. -/
theorem IsPartialBiPositiveCone.inv_notMem {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) {g : G} (hg : g ∈ P) : g⁻¹ ∉ P := fun hinv ↦
  Set.disjoint_left.mp hP.2.2 hg (Set.mem_inv.mpr hinv)
/-- No partial bi-positive cone contains the group identity `1`. -/
theorem IsPartialBiPositiveCone.one_notMem {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) : (1 : G) ∉ P := fun h1 ↦ hP.inv_notMem h1 (by simpa using h1)
/-- The empty set is a partial bi-positive cone on any group. -/
theorem IsPartialBiPositiveCone.empty (G : Type*) [Group G] :
    IsPartialBiPositiveCone (∅ : Set G) :=
  ⟨fun _ _ ha ↦ False.elim ha, fun _ _ ha ↦ False.elim ha,
    Set.disjoint_left.mpr fun _ h ↦ False.elim h⟩

/-- Pointwise set-algebraic characterization of `IsPartialBiPositiveCone` via `P * P ⊆ P`,
conjugation invariance, and `P ∩ P⁻¹ = ∅`. -/
theorem isPartialBiPositiveCone_iff_pointwise {G : Type*} [Group G] {P : Set G} :
    IsPartialBiPositiveCone P ↔
      P * P ⊆ P ∧ (∀ g : G, (fun a ↦ g * a * g⁻¹) '' P = P) ∧ P ∩ P⁻¹ = ∅ := by
  refine ⟨fun hP ↦ ⟨Set.mul_subset_iff.mpr fun _ ha _ hb ↦ hP.mul_mem ha hb, fun g ↦ ?_,
      hP.disjoint_inv.inter_eq⟩, fun ⟨hmul, hconj, hdisj⟩ ↦
    ⟨fun a b ha hb ↦ hmul (Set.mul_mem_mul ha hb), fun g a ha ↦ hconj g ▸ ⟨a, ha, rfl⟩,
      Set.disjoint_iff_inter_eq_empty.mpr hdisj⟩⟩
  refine Set.Subset.antisymm ?_ fun a ha ↦ ⟨g⁻¹ * a * g, ?_, by group⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hP.conj_mem g ha
  · simpa [mul_assoc] using hP.conj_mem g⁻¹ ha

/-- Every total bi-positive cone is a partial bi-positive cone. -/
theorem isPartialBiPositiveCone_of_isBiPositiveCone {G : Type*} [Group G] {P : Set G}
    (hP : Group.IsBiPositiveCone P) : IsPartialBiPositiveCone P :=
  ⟨fun _ _ ha hb ↦ hP.isLeftPositiveCone.mul_mem ha hb, fun g _ ha ↦ hP.conj_mem g ha,
    Set.disjoint_left.mpr fun _ hg hginv ↦ hP.isLeftPositiveCone.inv_notMem hg
      (Set.mem_inv.mp hginv)⟩

/-- Characterization of total bi-positive cones as partial bi-positive cones satisfying
totality `G = P ∪ P⁻¹ ∪ {1}`. -/
theorem isBiPositiveCone_iff_isPartialBiPositiveCone {G : Type*} [Group G] {P : Set G} :
    Group.IsBiPositiveCone P ↔
      IsPartialBiPositiveCone P ∧ ∀ g : G, g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P :=
  ⟨fun hP ↦ ⟨isPartialBiPositiveCone_of_isBiPositiveCone hP, hP.isLeftPositiveCone.trichotomy⟩,
    fun ⟨hP, htri⟩ ↦ Group.isBiPositiveCone_iff.mpr
      ⟨Group.isLeftPositiveCone_iff.mpr ⟨hP.1, hP.one_notMem, htri⟩, hP.2.1⟩⟩

/-- Canonical partial order on `G` determined by a partial bi-positive cone `P`, with `f < g` iff
`f⁻¹ * g ∈ P` and `f ≤ g` iff `f = g ∨ f⁻¹ * g ∈ P`. -/
@[instance_reducible]
def partialBiOrderOfCone {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) : PartialOrder G where
  le f g := f = g ∨ f⁻¹ * g ∈ P
  lt f g := f⁻¹ * g ∈ P
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr ((by group : (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c) ▸ hP.mul_mem hab hbc)
  lt_iff_le_not_ge a b := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩,
      fun ⟨hab, hba⟩ ↦ hab.resolve_left fun h1 ↦ hba (Or.inl h1.symm)⟩
    rintro (rfl | hba)
    · rw [inv_mul_cancel] at h; exact hP.one_notMem h
    · exact hP.inv_notMem h ((by group : (a⁻¹ * b)⁻¹ = b⁻¹ * a) ▸ hba)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact False.elim (hP.inv_notMem hab ((by group : (a⁻¹ * b)⁻¹ = b⁻¹ * a) ▸ hba))

/-- Unfolding `≤` for `partialBiOrderOfCone hP`. -/
theorem partialBiOrderOfCone_le_iff {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) (f g : G) :
    (partialBiOrderOfCone hP).le f g ↔ f = g ∨ f⁻¹ * g ∈ P := Iff.rfl
/-- Unfolding `<` for `partialBiOrderOfCone hP`. -/
theorem partialBiOrderOfCone_lt_iff {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) (f g : G) :
    (partialBiOrderOfCone hP).lt f g ↔ f⁻¹ * g ∈ P := Iff.rfl

/-- The partial order induced by a partial bi-positive cone is a partial bi-ordering. -/
theorem isPartialBiOrder_partialBiOrderOfCone {G : Type*} [Group G] {P : Set G}
    (hP : IsPartialBiPositiveCone P) : IsPartialBiOrder (partialBiOrderOfCone hP) := by
  rw [isPartialBiOrder_iff]
  intro g₁ g₂ g₃ hlt
  rw [partialBiOrderOfCone_lt_iff] at hlt
  rw [partialBiOrderOfCone_lt_iff, partialBiOrderOfCone_lt_iff]
  exact ⟨(by group : (g₃ * g₁)⁻¹ * (g₃ * g₂) = g₁⁻¹ * g₂) ▸ hlt,
    (by group : g₃⁻¹ * (g₁⁻¹ * g₂) * (g₃⁻¹)⁻¹ = (g₁ * g₃)⁻¹ * (g₂ * g₃)) ▸ hP.conj_mem g₃⁻¹ hlt⟩

/-- For any partial bi-ordering `p` on `G`, `{g : G | p.lt 1 g}` is a partial bi-positive cone. -/
theorem isPartialBiPositiveCone_Ioi_one {G : Type*} [Group G] (p : PartialOrder G)
    (hp : IsPartialBiOrder p) : IsPartialBiPositiveCone {g : G | p.lt 1 g} := by
  let _ : PartialOrder G := p
  have _ : MulLeftStrictMono G := hp.1
  have _ : MulRightStrictMono G := hp.2
  refine ⟨fun a b ha hb ↦ ?_, fun g a ha ↦ ?_, Set.disjoint_left.mpr fun g hg hginv ↦ ?_⟩
  · change 1 < a at ha; change 1 < b at hb; change 1 < a * b
    exact ha.trans (by simpa using mul_lt_mul_right hb a)
  · change 1 < a at ha; change 1 < g * a * g⁻¹
    have h1 : g < g * a := by simpa using mul_lt_mul_right ha g
    simpa using mul_lt_mul_left h1 g⁻¹
  · change 1 < g at hg
    have hinv : 1 < g⁻¹ := Set.mem_inv.mp hginv
    exact lt_asymm hg (by simpa using mul_lt_mul_right hinv g)

/-- Canonical bijection between partial bi-orderings on `G` and partial bi-positive cones on `G`. -/
def partialBiOrderEquivCone (G : Type*) [Group G] :
    {p : PartialOrder G // IsPartialBiOrder p} ≃ {P : Set G // IsPartialBiPositiveCone P} where
  toFun p := ⟨{g : G | p.1.lt 1 g}, isPartialBiPositiveCone_Ioi_one p.1 p.2⟩
  invFun P := ⟨partialBiOrderOfCone P.2, isPartialBiOrder_partialBiOrderOfCone P.2⟩
  left_inv p := by
    refine Subtype.ext (partialOrder_ext fun f g ↦ ?_)
    let _ : PartialOrder G := p.1
    have _ : MulLeftStrictMono G := p.2.1
    change (f = g ∨ 1 < f⁻¹ * g) ↔ f ≤ g
    have hlt : 1 < f⁻¹ * g ↔ f < g :=
      ⟨fun h ↦ by simpa [mul_assoc] using mul_lt_mul_right h f,
        fun h ↦ by simpa using mul_lt_mul_right h f⁻¹⟩
    rw [hlt, le_iff_eq_or_lt]
  right_inv P := by
    exact Subtype.ext (Set.ext fun g ↦ by change 1⁻¹ * g ∈ P.1 ↔ g ∈ P.1; simp)

/-- Forward evaluation of `partialBiOrderEquivCone`. -/
@[simp, grind =]
theorem coe_partialBiOrderEquivCone_apply {G : Type*} [Group G]
    (p : {p : PartialOrder G // IsPartialBiOrder p}) :
    ((partialBiOrderEquivCone G p : {P : Set G // IsPartialBiPositiveCone P}) : Set G) =
      {g : G | p.1.lt 1 g} := rfl
/-- Inverse evaluation of `partialBiOrderEquivCone`. -/
@[simp, grind =]
theorem coe_partialBiOrderEquivCone_symm_apply {G : Type*} [Group G]
    (P : {P : Set G // IsPartialBiPositiveCone P}) :
    (((partialBiOrderEquivCone G).symm P :
      {p : PartialOrder G // IsPartialBiOrder p}) : PartialOrder G) =
      partialBiOrderOfCone P.2 := rfl

end PartialBiOrders

/-! ### Compactness of the Sikora space of partial bi-orders and bi-orders -/

section SikoraSpace

/-- Characteristic indicator map `P ↦ χ_P` sending a subset `P : Set G` to `G → Bool`. -/
noncomputable def coneToIndicator {G : Type*} (P : Set G) (g : G) : Bool :=
  let _ : Decidable (g ∈ P) := Classical.dec _
  decide (g ∈ P)
/-- Definitional unfolding of `coneToIndicator`. -/
theorem coneToIndicator_def {G : Type*} (P : Set G) (g : G) :
    coneToIndicator P g = @decide (g ∈ P) (Classical.dec _) := rfl
/-- `coneToIndicator P g = true` holds if and only if `g ∈ P`. -/
@[simp, grind =]
theorem coneToIndicator_apply_eq_true_iff {G : Type*} {P : Set G} {g : G} :
    coneToIndicator P g = true ↔ g ∈ P := by
  rw [coneToIndicator_def]; exact @decide_eq_true_iff _ (Classical.dec _)
/-- `coneToIndicator P g = false` holds if and only if `g ∉ P`. -/
@[simp, grind =]
theorem coneToIndicator_apply_eq_false_iff {G : Type*} {P : Set G} {g : G} :
    coneToIndicator P g = false ↔ g ∉ P := by
  rw [← Bool.not_eq_true, coneToIndicator_apply_eq_true_iff]
/-- Recovering `P` as `{g : G | coneToIndicator P g = true}`. -/
theorem setOf_coneToIndicator_eq_true {G : Type*} (P : Set G) :
    {g : G | coneToIndicator P g = true} = P :=
  Set.ext fun _ ↦ coneToIndicator_apply_eq_true_iff
/-- `coneToIndicator` is injective. -/
theorem coneToIndicator_injective (G : Type*) : Function.Injective (coneToIndicator (G := G)) :=
  fun P₁ P₂ h ↦ by rw [← setOf_coneToIndicator_eq_true P₁, ← setOf_coneToIndicator_eq_true P₂, h]

/-- Subset of `G → Bool` consisting of indicator functions of partial bi-positive cones on `G`. -/
def pboIndicatorSet (G : Type*) [Group G] : Set (G → Bool) :=
  {χ | IsPartialBiPositiveCone {g : G | χ g = true}}
/-- Definitional unfolding of `pboIndicatorSet`. -/
theorem pboIndicatorSet_def (G : Type*) [Group G] :
    pboIndicatorSet G = {χ | IsPartialBiPositiveCone {g : G | χ g = true}} := rfl
/-- Membership characterization for `pboIndicatorSet G`. -/
@[simp, grind =]
theorem mem_pboIndicatorSet_iff {G : Type*} [Group G] {χ : G → Bool} :
    χ ∈ pboIndicatorSet G ↔ IsPartialBiPositiveCone {g : G | χ g = true} := Iff.rfl

/-- Subset of `G → Bool` consisting of indicator functions of total bi-positive cones on `G`. -/
def boIndicatorSet (G : Type*) [Group G] : Set (G → Bool) :=
  {χ | Group.IsBiPositiveCone {g : G | χ g = true}}
/-- Definitional unfolding of `boIndicatorSet`. -/
theorem boIndicatorSet_def (G : Type*) [Group G] :
    boIndicatorSet G = {χ | Group.IsBiPositiveCone {g : G | χ g = true}} := rfl
/-- Membership characterization for `boIndicatorSet G`. -/
@[simp, grind =]
theorem mem_boIndicatorSet_iff {G : Type*} [Group G] {χ : G → Bool} :
    χ ∈ boIndicatorSet G ↔ Group.IsBiPositiveCone {g : G | χ g = true} := Iff.rfl

/-- Every total bi-order indicator belongs to `pboIndicatorSet G`. -/
theorem boIndicatorSet_subset_pboIndicatorSet (G : Type*) [Group G] :
    boIndicatorSet G ⊆ pboIndicatorSet G :=
  fun _ hχ ↦ isPartialBiPositiveCone_of_isBiPositiveCone hχ

/-- The Cantor cube `G → Bool` is Hausdorff, totally disconnected, and compact. -/
theorem cantorCube_t2_totallyDisconnected_compact (G : Type*) :
    T2Space (G → Bool) ∧ TotallyDisconnectedSpace (G → Bool) ∧ CompactSpace (G → Bool) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The indicator set of partial bi-orderings on `G` is closed in `G → Bool`. -/
theorem isClosed_pboIndicatorSet (G : Type*) [Group G] : IsClosed (pboIndicatorSet G) := by
  have heq : pboIndicatorSet G =
      (⋂ (a : G) (b : G), {χ : G → Bool | χ a = true}ᶜ ∪
          ({χ | χ b = true}ᶜ ∪ {χ | χ (a * b) = true})) ∩
      (⋂ (g : G) (a : G), {χ : G → Bool | χ a = true}ᶜ ∪ {χ | χ (g * a * g⁻¹) = true}) ∩
      (⋂ (a : G), {χ : G → Bool | χ a = true}ᶜ ∪ {χ | χ a⁻¹ = true}ᶜ) := by
    ext χ
    simp only [mem_pboIndicatorSet_iff, isPartialBiPositiveCone_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.disjoint_left,
      Set.mem_inv]
    refine ⟨fun ⟨hmul, hconj, hdisj⟩ ↦ ⟨⟨fun a b ↦ ?_, fun g a ↦ ?_⟩, fun a ↦ ?_⟩,
      fun ⟨⟨hmul, hconj⟩, hdisj⟩ ↦ ⟨fun a b ha hb ↦ ?_, fun g a ha ↦ ?_, fun a ha hainv ↦ ?_⟩⟩
    · exact imp_iff_not_or.mp fun ha ↦ imp_iff_not_or.mp fun hb ↦ hmul ha hb
    · exact imp_iff_not_or.mp fun ha ↦ hconj g ha
    · exact not_and_or.mp fun ⟨ha, hainv⟩ ↦ hdisj ha hainv
    · exact (imp_iff_not_or.mpr (hmul a b) ha |> imp_iff_not_or.mpr) hb
    · exact imp_iff_not_or.mpr (hconj g a) ha
    · exact (not_and_or.mpr (hdisj a)) ⟨ha, hainv⟩
  have hcl_not : ∀ x : G, IsClosed {χ : G → Bool | χ x = true}ᶜ := fun x ↦ by
    have hset : {χ : G → Bool | χ x = true}ᶜ = {χ : G → Bool | χ x = false} := by ext χ; simp
    rw [hset]; exact isClosed_eq (continuous_apply x) continuous_const
  have hcl_yes : ∀ x : G, IsClosed {χ : G → Bool | χ x = true} := fun x ↦
    isClosed_eq (continuous_apply x) continuous_const
  rw [heq]
  exact ((isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      (hcl_not a).union ((hcl_not b).union (hcl_yes (a * b)))).inter
    (isClosed_iInter fun g ↦ isClosed_iInter fun a ↦
      (hcl_not a).union (hcl_yes (g * a * g⁻¹)))).inter
    (isClosed_iInter fun a ↦ (hcl_not a).union (hcl_not a⁻¹))

/-- The indicator set of partial bi-orderings on `G` is compact in `G → Bool`. -/
theorem isCompact_pboIndicatorSet (G : Type*) [Group G] : IsCompact (pboIndicatorSet G) :=
  (isClosed_pboIndicatorSet G).isCompact

/-- The indicator set of total bi-orderings on `G` is closed in `G → Bool`. -/
theorem isClosed_boIndicatorSet (G : Type*) [Group G] : IsClosed (boIndicatorSet G) := by
  have heq : boIndicatorSet G =
      pboIndicatorSet G ∩
        ⋂ g : G, {χ : G → Bool | g = 1} ∪ {χ | χ g = true} ∪ {χ | χ g⁻¹ = true} := by
    ext χ
    simp only [mem_boIndicatorSet_iff, isBiPositiveCone_iff_isPartialBiPositiveCone,
      mem_pboIndicatorSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq,
      or_assoc]
  rw [heq]
  refine (isClosed_pboIndicatorSet G).inter (isClosed_iInter fun g ↦ ?_)
  exact (isClosed_const.union (isClosed_eq (continuous_apply g) continuous_const)).union
    (isClosed_eq (continuous_apply g⁻¹) continuous_const)

/-- The indicator set of total bi-orderings on `G` is compact in `G → Bool`. -/
theorem isCompact_boIndicatorSet (G : Type*) [Group G] : IsCompact (boIndicatorSet G) :=
  (isClosed_boIndicatorSet G).isCompact

/-- Sikora's topological space `𝒫ℬ𝒪(G)` of partial bi-orderings on `G`, represented by partial
bi-positive cones with the subspace topology induced from `G → Bool`. -/
def PartialBiOrderSpace (G : Type*) [Group G] : Type _ := {P : Set G // IsPartialBiPositiveCone P}
/-- Underlying partial bi-positive cone of a point in `PartialBiOrderSpace G`. -/
def PartialBiOrderSpace.cone {G : Type*} [Group G] (P : PartialBiOrderSpace G) : Set G := P.1
/-- Proof that `P.cone` is a partial bi-positive cone. -/
theorem PartialBiOrderSpace.isPartialBiPositiveCone {G : Type*} [Group G]
    (P : PartialBiOrderSpace G) : IsPartialBiPositiveCone P.cone := P.2
/-- Extensionality for `PartialBiOrderSpace G`. -/
@[ext]
theorem PartialBiOrderSpace.ext {G : Type*} [Group G] {P₁ P₂ : PartialBiOrderSpace G}
    (h : P₁.cone = P₂.cone) : P₁ = P₂ := Subtype.ext h
/-- Indicator map embedding `PartialBiOrderSpace G` into `G → Bool`. -/
noncomputable def PartialBiOrderSpace.toIndicator {G : Type*} [Group G]
    (P : PartialBiOrderSpace G) : G → Bool := coneToIndicator P.cone

/-- Induced Sikora topology on `PartialBiOrderSpace G` from `G → Bool`. -/
noncomputable instance instTopologicalSpacePartialBiOrderSpace (G : Type*) [Group G] :
    TopologicalSpace (PartialBiOrderSpace G) :=
  TopologicalSpace.induced PartialBiOrderSpace.toIndicator inferInstance
/-- `PartialBiOrderSpace G` is always inhabited by the empty partial bi-positive cone. -/
instance instInhabitedPartialBiOrderSpace (G : Type*) [Group G] :
    Inhabited (PartialBiOrderSpace G) := ⟨Subtype.mk ∅ (IsPartialBiPositiveCone.empty G)⟩

/-- Range of `PartialBiOrderSpace.toIndicator` equals `pboIndicatorSet G`. -/
@[simp]
theorem range_partialBiOrderSpace_toIndicator (G : Type*) [Group G] :
    Set.range (PartialBiOrderSpace.toIndicator (G := G)) = pboIndicatorSet G := by
  ext χ
  refine ⟨?_, fun hχ ↦ ⟨Subtype.mk {g : G | χ g = true} hχ, funext fun g ↦ ?_⟩⟩
  · rintro ⟨P, rfl⟩
    change IsPartialBiPositiveCone {g : G | coneToIndicator P.cone g = true}
    rw [setOf_coneToIndicator_eq_true]; exact P.isPartialBiPositiveCone
  · change coneToIndicator {x : G | χ x = true} g = χ g
    cases h : χ g
    · exact coneToIndicator_apply_eq_false_iff.mpr (by simp [h])
    · exact coneToIndicator_apply_eq_true_iff.mpr h

/-- `PartialBiOrderSpace.toIndicator` is a closed topological embedding into `G → Bool`. -/
theorem isClosedEmbedding_partialBiOrderSpace_toIndicator (G : Type*) [Group G] :
    Topology.IsClosedEmbedding (PartialBiOrderSpace.toIndicator (G := G)) := by
  refine ⟨⟨⟨rfl⟩, fun P₁ P₂ h ↦ PartialBiOrderSpace.ext (coneToIndicator_injective G h)⟩, ?_⟩
  rw [range_partialBiOrderSpace_toIndicator]; exact isClosed_pboIndicatorSet G

instance instT2SpacePartialBiOrderSpace (G : Type*) [Group G] : T2Space (PartialBiOrderSpace G) :=
  (isClosedEmbedding_partialBiOrderSpace_toIndicator G).toIsEmbedding.t2Space
instance instTotallyDisconnectedSpacePartialBiOrderSpace (G : Type*) [Group G] :
    TotallyDisconnectedSpace (PartialBiOrderSpace G) :=
  (isClosedEmbedding_partialBiOrderSpace_toIndicator G).toIsEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
instance instCompactSpacePartialBiOrderSpace (G : Type*) [Group G] :
    CompactSpace (PartialBiOrderSpace G) :=
  isCompact_univ_iff.mp <|
    (isClosedEmbedding_partialBiOrderSpace_toIndicator G).toIsEmbedding.isInducing.isCompact_iff.mpr
      (by simpa [Set.image_univ, range_partialBiOrderSpace_toIndicator] using
        isCompact_pboIndicatorSet G)

/-- Sikora's topological space `ℬ𝒪(G)` of total bi-orderings on `G`, represented by bi-positive
cones with the subspace topology induced from `G → Bool`. -/
def BiOrderSpace (G : Type*) [Group G] : Type _ := {P : Set G // Group.IsBiPositiveCone P}
/-- Underlying bi-positive cone of a point in `BiOrderSpace G`. -/
def BiOrderSpace.cone {G : Type*} [Group G] (P : BiOrderSpace G) : Set G := P.1
/-- Proof that `P.cone` is a bi-positive cone. -/
theorem BiOrderSpace.isBiPositiveCone {G : Type*} [Group G]
    (P : BiOrderSpace G) : Group.IsBiPositiveCone P.cone := P.2
/-- Extensionality for `BiOrderSpace G`. -/
@[ext]
theorem BiOrderSpace.ext {G : Type*} [Group G] {P₁ P₂ : BiOrderSpace G}
    (h : P₁.cone = P₂.cone) : P₁ = P₂ := Subtype.ext h
/-- Indicator map embedding `BiOrderSpace G` into `G → Bool`. -/
noncomputable def BiOrderSpace.toIndicator {G : Type*} [Group G]
    (P : BiOrderSpace G) : G → Bool := coneToIndicator P.cone
/-- Canonical inclusion of `BiOrderSpace G` into `PartialBiOrderSpace G`. -/
def BiOrderSpace.toPartialBiOrderSpace {G : Type*} [Group G]
    (P : BiOrderSpace G) : PartialBiOrderSpace G :=
  Subtype.mk P.cone (isPartialBiPositiveCone_of_isBiPositiveCone P.isBiPositiveCone)

/-- Induced Sikora topology on `BiOrderSpace G` from `G → Bool`. -/
noncomputable instance instTopologicalSpaceBiOrderSpace (G : Type*) [Group G] :
    TopologicalSpace (BiOrderSpace G) :=
  TopologicalSpace.induced BiOrderSpace.toIndicator inferInstance

/-- Range of `BiOrderSpace.toIndicator` equals `boIndicatorSet G`. -/
@[simp]
theorem range_biOrderSpace_toIndicator (G : Type*) [Group G] :
    Set.range (BiOrderSpace.toIndicator (G := G)) = boIndicatorSet G := by
  ext χ
  refine ⟨?_, fun hχ ↦ ⟨Subtype.mk {g : G | χ g = true} hχ, funext fun g ↦ ?_⟩⟩
  · rintro ⟨P, rfl⟩
    change Group.IsBiPositiveCone {g : G | coneToIndicator P.cone g = true}
    rw [setOf_coneToIndicator_eq_true]; exact P.isBiPositiveCone
  · change coneToIndicator {x : G | χ x = true} g = χ g
    cases h : χ g
    · exact coneToIndicator_apply_eq_false_iff.mpr (by simp [h])
    · exact coneToIndicator_apply_eq_true_iff.mpr h

/-- `BiOrderSpace.toIndicator` is a closed topological embedding into `G → Bool`. -/
theorem isClosedEmbedding_biOrderSpace_toIndicator (G : Type*) [Group G] :
    Topology.IsClosedEmbedding (BiOrderSpace.toIndicator (G := G)) := by
  refine ⟨⟨⟨rfl⟩, fun P₁ P₂ h ↦ BiOrderSpace.ext (coneToIndicator_injective G h)⟩, ?_⟩
  rw [range_biOrderSpace_toIndicator]; exact isClosed_boIndicatorSet G

/-- `BiOrderSpace.toPartialBiOrderSpace` is a closed topological embedding into
`PartialBiOrderSpace G`. -/
theorem isClosedEmbedding_toPartialBiOrderSpace (G : Type*) [Group G] :
    Topology.IsClosedEmbedding (BiOrderSpace.toPartialBiOrderSpace (G := G)) := by
  have hcomp : PartialBiOrderSpace.toIndicator ∘
      BiOrderSpace.toPartialBiOrderSpace (G := G) = BiOrderSpace.toIndicator := rfl
  have hind : Topology.IsInducing (BiOrderSpace.toPartialBiOrderSpace (G := G)) :=
    (isClosedEmbedding_partialBiOrderSpace_toIndicator G).toIsEmbedding.isInducing.of_comp_iff.mp
      (hcomp ▸ (isClosedEmbedding_biOrderSpace_toIndicator G).toIsEmbedding.isInducing)
  refine ⟨⟨hind, fun P₁ P₂ h ↦ BiOrderSpace.ext (congrArg PartialBiOrderSpace.cone h)⟩, ?_⟩
  have hpre : PartialBiOrderSpace.toIndicator ⁻¹' boIndicatorSet G =
      Set.range (BiOrderSpace.toPartialBiOrderSpace (G := G)) := by
    ext P
    refine ⟨fun hP ↦ ⟨Subtype.mk P.cone ?_, rfl⟩, ?_⟩
    · change Group.IsBiPositiveCone {g : G | coneToIndicator P.cone g = true} at hP
      rwa [setOf_coneToIndicator_eq_true] at hP
    · rintro ⟨Q, rfl⟩
      change Group.IsBiPositiveCone {g : G | coneToIndicator Q.cone g = true}
      rw [setOf_coneToIndicator_eq_true]; exact Q.isBiPositiveCone
  rw [← hpre]
  exact (isClosed_boIndicatorSet G).preimage
    (isClosedEmbedding_partialBiOrderSpace_toIndicator G).continuous

instance instT2SpaceBiOrderSpace (G : Type*) [Group G] : T2Space (BiOrderSpace G) :=
  (isClosedEmbedding_biOrderSpace_toIndicator G).toIsEmbedding.t2Space
instance instTotallyDisconnectedSpaceBiOrderSpace (G : Type*) [Group G] :
    TotallyDisconnectedSpace (BiOrderSpace G) :=
  (isClosedEmbedding_biOrderSpace_toIndicator G).toIsEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
instance instCompactSpaceBiOrderSpace (G : Type*) [Group G] : CompactSpace (BiOrderSpace G) :=
  isCompact_univ_iff.mp <|
    (isClosedEmbedding_biOrderSpace_toIndicator G).toIsEmbedding.isInducing.isCompact_iff.mpr
      (by simpa [Set.image_univ, range_biOrderSpace_toIndicator] using isCompact_boIndicatorSet G)

end SikoraSpace

/-! ### Left-orderings and dynamical realization -/

section DynamicalRealization

/-- Every nontrivial left-ordered group has no maximum element. -/
theorem noMaxOrder_of_nontrivial_leftOrdered (G : Type*) [Group G] [LinearOrder G]
    [MulLeftStrictMono G] [Nontrivial G] : NoMaxOrder G := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · have hpos : 1 < g⁻¹ := by simpa using mul_lt_mul_right hlt g⁻¹
    exact ⟨a * g⁻¹, by simpa using mul_lt_mul_right hpos a⟩
  · exact ⟨a * g, by simpa using mul_lt_mul_right hgt a⟩

/-- Every nontrivial left-ordered group has no minimum element. -/
theorem noMinOrder_of_nontrivial_leftOrdered (G : Type*) [Group G] [LinearOrder G]
    [MulLeftStrictMono G] [Nontrivial G] : NoMinOrder G := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · exact ⟨a * g, by simpa using mul_lt_mul_right hlt a⟩
  · have hneg : g⁻¹ < 1 := by simpa using mul_lt_mul_right hgt g⁻¹
    exact ⟨a * g⁻¹, by simpa using mul_lt_mul_right hneg a⟩

/-- Explicit piecewise-rational order isomorphism `Set.Ioo (0 : ℝ) 1 ≃o ℝ` sending `y ≤ 1 / 2`
to `2 - 1 / y` and `y > 1 / 2` to `1 / (1 - y) - 2`. -/
noncomputable def iooZeroOneOrderIsoReal : Set.Ioo (0 : ℝ) 1 ≃o ℝ where
  toFun y := if (y : ℝ) ≤ 1 / 2 then 2 - 1 / (y : ℝ) else 1 / (1 - (y : ℝ)) - 2
  invFun x :=
    if hx : x ≤ 0 then
      ⟨1 / (2 - x), div_pos one_pos (by linarith), by rw [div_lt_iff₀ (by linarith)]; linarith⟩
    else
      ⟨1 - 1 / (x + 2), by
        have hlt : 1 / (x + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith,
        by have hpos : 0 < 1 / (x + 2) := div_pos one_pos (by linarith); linarith⟩
  left_inv y := by
    ext; rcases y with ⟨y, hy0, hy1⟩; dsimp only
    by_cases hy : y ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      have hle0 : 2 - 1 / y ≤ 0 := by
        have h2 : 2 ≤ 1 / y := (le_div_iff₀ hy0).mpr (by linarith)
        linarith
      split_ifs; dsimp only; field_simp; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      have hgt0 : ¬ (1 / (1 - y) - 2 ≤ 0) := by
        have h2 : 2 < 1 / (1 - y) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
        linarith
      split_ifs; dsimp only; field_simp; ring
  right_inv x := by
    dsimp only
    by_cases hx : x ≤ 0
    · have hle : 1 / (2 - x) ≤ (1 : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hne : 2 - x ≠ 0 := by linarith
      split_ifs; field_simp; ring
    · have hnotle : ¬ (1 - 1 / (x + 2) ≤ (1 : ℝ) / 2) := by
        have hlt : 1 / (x + 2) < (1 : ℝ) / 2 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hne : x + 2 ≠ 0 := by linarith
      split_ifs; field_simp; ring
  map_rel_iff' := by
    have hstrict : StrictMono (fun y : Set.Ioo (0 : ℝ) 1 ↦
        if (y : ℝ) ≤ 1 / 2 then 2 - 1 / (y : ℝ) else 1 / (1 - (y : ℝ)) - 2) := by
      rintro ⟨y₁, hy₁0, hy₁1⟩ ⟨y₂, hy₂0, hy₂1⟩ hlt
      change y₁ < y₂ at hlt; dsimp only
      by_cases h₁ : y₁ ≤ 1 / 2 <;> by_cases h₂ : y₂ ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h₁ h, ite_eq_left_iff.mpr fun h ↦ absurd h₂ h]
        linarith [one_div_lt_one_div_of_lt hy₁0 hlt]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h₁ h, ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
        have h2a : 2 ≤ 1 / y₁ := (le_div_iff₀ hy₁0).mpr (by linarith)
        have h2b : 2 < 1 / (1 - y₂) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
        linarith
      · exact absurd (hlt.trans_le h₂).le h₁
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h₁, ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
        linarith [one_div_lt_one_div_of_lt (by linarith : 0 < 1 - y₂)
          (by linarith : 1 - y₂ < 1 - y₁)]
    intro a b; exact hstrict.le_iff_le

/-- Forward evaluation of `iooZeroOneOrderIsoReal`. -/
@[simp, grind =]
theorem iooZeroOneOrderIsoReal_apply (y : Set.Ioo (0 : ℝ) 1) :
    iooZeroOneOrderIsoReal y =
      if (y : ℝ) ≤ 1 / 2 then 2 - 1 / (y : ℝ) else 1 / (1 - (y : ℝ)) - 2 := rfl

private lemma countable_lexIntProd (G : Type*) [Countable G] :
    Countable (Multiplicative ℤ ×ₗ G) := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  exact ofLex.injective.countable

private lemma lexGen_zpow {G : Type*} [Group G] (k : ℤ) :
    (toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G)) : Multiplicative ℤ ×ₗ G) ^ k =
      toLex (Multiplicative.ofAdd k, 1) := by
  let e : Multiplicative ℤ × G ≃* Multiplicative ℤ ×ₗ G :=
    { toFun := toLex, invFun := ofLex, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl }
  change (e (Multiplicative.ofAdd 1, 1)) ^ k = e (Multiplicative.ofAdd k, 1)
  rw [← map_zpow]; congr 1; ext
  · change (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  · exact one_zpow k

private lemma lexGen_one_lt (G : Type*) [Group G] [LinearOrder G] :
    (1 : Multiplicative ℤ ×ₗ G) < toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G)) :=
  Prod.Lex.lt_iff.mpr (Or.inl (Multiplicative.ofAdd_lt.mpr zero_lt_one))

private lemma lexGen_isCofinal (G : Type*) [Group G] [LinearOrder G] :
    Group.IsCofinal (toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G)) : Multiplicative ℤ ×ₗ G) := by
  intro x
  set z : Multiplicative ℤ ×ₗ G := toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G))
  set m := Multiplicative.toAdd (ofLex x).1
  refine ⟨z ^ (m - 1), ⟨m - 1, rfl⟩, z ^ (m + 1), ⟨m + 1, rfl⟩, ?_, ?_⟩
  · rw [lexGen_zpow]; refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
    change Multiplicative.ofAdd (m - 1) < (ofLex x).1
    rw [← ofAdd_toAdd (ofLex x).1, Multiplicative.ofAdd_lt]; omega
  · rw [lexGen_zpow]; refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
    change (ofLex x).1 < Multiplicative.ofAdd (m + 1)
    rw [← ofAdd_toAdd (ofLex x).1, Multiplicative.ofAdd_lt]; omega

/-- Bounded tight embedding of `G` into `(-1, 1)` obtained by restricting the normalized tight
embedding of `Multiplicative ℤ ×ₗ G` to `{1} × G`. -/
noncomputable def lexBoundedEmbedding (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] (g : G) : ℝ :=
  let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
  let _ : Countable (Multiplicative ℤ ×ₗ G) := by exact countable_lexIntProd G
  Group.tightEmbedding (toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G)))
    (by exact lexGen_one_lt G) (by exact lexGen_isCofinal G) (toLex (1, g))

private lemma lexBoundedEmbedding_strictMono (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] : StrictMono (lexBoundedEmbedding G) := by
  let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
  let _ : Countable (Multiplicative ℤ ×ₗ G) := countable_lexIntProd G
  have ht := Group.isTightEmbedding_tightEmbedding
    (toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G))) (lexGen_one_lt G) (lexGen_isCofinal G)
  exact fun _ _ hlt ↦ ht.1 (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hlt⟩))

private lemma lexBoundedEmbedding_bounds (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] (g : G) :
    -1 < lexBoundedEmbedding G g ∧ lexBoundedEmbedding G g < 1 := by
  let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
  let _ : Countable (Multiplicative ℤ ×ₗ G) := countable_lexIntProd G
  set z : Multiplicative ℤ ×ₗ G := toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G))
  have ht := Group.isTightEmbedding_tightEmbedding z (lexGen_one_lt G) (lexGen_isCofinal G)
  have hlo : z ^ (-1 : ℤ) < toLex (1, g) := by
    rw [lexGen_zpow]
    exact Prod.Lex.lt_iff.mpr (Or.inl (Multiplicative.ofAdd_lt.mpr (by omega : (-1 : ℤ) < 0)))
  have hhi : (toLex (1, g) : Multiplicative ℤ ×ₗ G) < z ^ (1 : ℤ) := by
    rw [lexGen_zpow]; exact Prod.Lex.lt_iff.mpr (Or.inl (Multiplicative.ofAdd_lt.mpr zero_lt_one))
  have hlo' := ht.1 hlo; have hhi' := ht.1 hhi
  rw [Group.tightEmbedding_zpow] at hlo' hhi'
  exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩

private lemma lexBoundedEmbedding_bddBelow (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] : BddBelow (Set.range (lexBoundedEmbedding G)) :=
  ⟨-1, fun _ ⟨g, hg⟩ ↦ hg ▸ (lexBoundedEmbedding_bounds G g).1.le⟩
private lemma lexBoundedEmbedding_bddAbove (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] : BddAbove (Set.range (lexBoundedEmbedding G)) :=
  ⟨1, fun _ ⟨g, hg⟩ ↦ hg ▸ (lexBoundedEmbedding_bounds G g).2.le⟩

private lemma lexBoundedEmbedding_strict_btwn (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [Nontrivial G] (g : G) :
    sInf (Set.range (lexBoundedEmbedding G)) < lexBoundedEmbedding G g ∧
      lexBoundedEmbedding G g < sSup (Set.range (lexBoundedEmbedding G)) := by
  have _ : NoMinOrder G := noMinOrder_of_nontrivial_leftOrdered G
  have _ : NoMaxOrder G := noMaxOrder_of_nontrivial_leftOrdered G
  obtain ⟨g₁, hg₁⟩ := exists_lt g; obtain ⟨g₂, hg₂⟩ := exists_gt g
  exact ⟨(csInf_le (lexBoundedEmbedding_bddBelow G) ⟨g₁, rfl⟩).trans_lt
      (lexBoundedEmbedding_strictMono G hg₁),
    (lexBoundedEmbedding_strictMono G hg₂).trans_le
      (le_csSup (lexBoundedEmbedding_bddAbove G) ⟨g₂, rfl⟩)⟩

private lemma lexNormalized_mem_Ioo (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [Nontrivial G] (g : G) :
    (lexBoundedEmbedding G g - sInf (Set.range (lexBoundedEmbedding G))) /
      (sSup (Set.range (lexBoundedEmbedding G)) - sInf (Set.range (lexBoundedEmbedding G))) ∈
      Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := lexBoundedEmbedding_strict_btwn G g
  exact ⟨div_pos (sub_pos.mpr hlo) (sub_pos.mpr (hlo.trans hhi)),
    (div_lt_one (sub_pos.mpr (hlo.trans hhi))).mpr (by linarith)⟩

/-- Canonical tight ("well-behaved") order-preserving embedding `G → ℝ` for any countable
nontrivial left-ordered group `G`. -/
noncomputable def wellBehavedEmbedding (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [Nontrivial G] (g : G) : ℝ :=
  iooZeroOneOrderIsoReal
    ⟨(lexBoundedEmbedding G g - sInf (Set.range (lexBoundedEmbedding G))) /
      (sSup (Set.range (lexBoundedEmbedding G)) - sInf (Set.range (lexBoundedEmbedding G))),
      by exact lexNormalized_mem_Ioo G g⟩

/-- `wellBehavedEmbedding G` is a tight embedding into `ℝ`. -/
theorem isTightEmbedding_wellBehavedEmbedding (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [Nontrivial G] : Group.IsTightEmbedding (wellBehavedEmbedding G) := by
  let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
  let _ : Countable (Multiplicative ℤ ×ₗ G) := countable_lexIntProd G
  set z : Multiplicative ℤ ×ₗ G := toLex (Multiplicative.ofAdd (1 : ℤ), (1 : G))
  set tH := Group.tightEmbedding z (lexGen_one_lt G) (lexGen_isCofinal G)
  have htH := Group.isTightEmbedding_tightEmbedding z (lexGen_one_lt G) (lexGen_isCofinal G)
  set a := sInf (Set.range (lexBoundedEmbedding G))
  set b := sSup (Set.range (lexBoundedEmbedding G))
  have hR_ne : (Set.range (lexBoundedEmbedding G)).Nonempty := ⟨lexBoundedEmbedding G 1, 1, rfl⟩
  have hab : a < b :=
    (lexBoundedEmbedding_strict_btwn G 1).1.trans (lexBoundedEmbedding_strict_btwn G 1).2
  have hab_pos : 0 < b - a := sub_pos.mpr hab
  have hconv : ∀ x : Multiplicative ℤ ×ₗ G, a < tH x → tH x < b →
      ∃ g : G, x = toLex (1, g) := fun x hax hxb ↦ by
    obtain ⟨_, ⟨g₁, rfl⟩, hg₁⟩ := exists_lt_of_csInf_lt hR_ne hax
    obtain ⟨_, ⟨g₂, rfl⟩, hg₂⟩ := exists_lt_of_lt_csSup hR_ne hxb
    have hlt₁ : (toLex (1, g₁) : Multiplicative ℤ ×ₗ G) < x := htH.1.lt_iff_lt.mp hg₁
    have hlt₂ : x < (toLex (1, g₂) : Multiplicative ℤ ×ₗ G) := htH.1.lt_iff_lt.mp hg₂
    have hle₁ : (1 : Multiplicative ℤ) ≤ (ofLex x).1 :=
      (Prod.Lex.lt_iff.mp hlt₁).elim le_of_lt fun h ↦ h.1.le
    have hle₂ : (ofLex x).1 ≤ (1 : Multiplicative ℤ) :=
      (Prod.Lex.lt_iff.mp hlt₂).elim le_of_lt fun h ↦ h.1.le
    exact ⟨(ofLex x).2, ofLex.injective (Prod.ext (le_antisymm hle₂ hle₁) rfl)⟩
  have ht_strict : StrictMono (wellBehavedEmbedding G) := fun g₁ g₂ hlt ↦
    iooZeroOneOrderIsoReal.strictMono (Subtype.coe_lt_coe.mp <|
      div_lt_div_of_pos_right (sub_lt_sub_right (lexBoundedEmbedding_strictMono G hlt) a) hab_pos)
  refine ⟨ht_strict, fun y ↦ ?_, fun x ↦ ?_, fun u v huv hu hv hdisj ↦ ?_⟩
  · set w := iooZeroOneOrderIsoReal.symm y
    obtain ⟨_, ⟨g, rfl⟩, hwg⟩ := exists_lt_of_lt_csSup hR_ne
      (by nlinarith [w.2.2, hab_pos] : a + (b - a) * (w : ℝ) < b)
    refine ⟨g, ?_⟩; rw [← iooZeroOneOrderIsoReal.apply_symm_apply y]
    refine iooZeroOneOrderIsoReal.strictMono (Subtype.coe_lt_coe.mp ?_)
    change (w : ℝ) < (lexBoundedEmbedding G g - a) / (b - a)
    exact (lt_div_iff₀ hab_pos).mpr (by linarith)
  · set w := iooZeroOneOrderIsoReal.symm x
    obtain ⟨_, ⟨g, rfl⟩, hgw⟩ := exists_lt_of_csInf_lt hR_ne
      (by nlinarith [w.2.1, hab_pos] : a < a + (b - a) * (w : ℝ))
    refine ⟨g, ?_⟩; rw [← iooZeroOneOrderIsoReal.apply_symm_apply x]
    refine iooZeroOneOrderIsoReal.strictMono (Subtype.coe_lt_coe.mp ?_)
    change (lexBoundedEmbedding G g - a) / (b - a) < (w : ℝ)
    exact (div_lt_iff₀ hab_pos).mpr (by linarith)
  · set u' := iooZeroOneOrderIsoReal.symm u; set v' := iooZeroOneOrderIsoReal.symm v
    have huv' : (u' : ℝ) < (v' : ℝ) :=
      Subtype.coe_lt_coe.mpr (iooZeroOneOrderIsoReal.symm.strictMono huv)
    set u₀ : ℝ := a + (b - a) * (u' : ℝ); set v₀ : ℝ := a + (b - a) * (v' : ℝ)
    have hau₀ : a < u₀ := by nlinarith [u'.2.1, hab_pos]
    have hu₀v₀ : u₀ < v₀ := by nlinarith [huv', hab_pos]
    have hv₀b : v₀ < b := by nlinarith [v'.2.2, hab_pos]
    have hcl_pull : ∀ q : ℝ, q ∈ closure (Set.range (wellBehavedEmbedding G)) →
        a + (b - a) * (iooZeroOneOrderIsoReal.symm q : ℝ) ∈ closure (Set.range tH) :=
      fun q hq ↦ by
        set q' := iooZeroOneOrderIsoReal.symm q
        rw [Metric.mem_closure_iff]; intro ε hε
        set δ := min (ε / (2 * (b - a))) (min ((q' : ℝ) / 2) ((1 - (q' : ℝ)) / 2))
        have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith))
          (lt_min (by linarith [q'.2.1]) (by linarith [q'.2.2]))
        have hp_mem : (q' : ℝ) - δ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by have := min_le_left ((q' : ℝ) / 2) ((1 - (q' : ℝ)) / 2)
              have := min_le_right (ε / (2 * (b - a))) (min ((q' : ℝ) / 2) ((1 - (q' : ℝ)) / 2))
              linarith [q'.2.1], by linarith [q'.2.2]⟩
        have hr_mem : (q' : ℝ) + δ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by linarith [q'.2.1],
           by have := min_le_right ((q' : ℝ) / 2) ((1 - (q' : ℝ)) / 2)
              have := min_le_right (ε / (2 * (b - a))) (min ((q' : ℝ) / 2) ((1 - (q' : ℝ)) / 2))
              linarith [q'.2.2]⟩
        set p := iooZeroOneOrderIsoReal ⟨(q' : ℝ) - δ, hp_mem⟩
        set r := iooZeroOneOrderIsoReal ⟨(q' : ℝ) + δ, hr_mem⟩
        have hpq : p < q := by
          rw [← iooZeroOneOrderIsoReal.apply_symm_apply q]
          refine iooZeroOneOrderIsoReal.strictMono (Subtype.coe_lt_coe.mp ?_)
          change (q' : ℝ) - δ < (q' : ℝ); linarith
        have hqr : q < r := by
          rw [← iooZeroOneOrderIsoReal.apply_symm_apply q]
          refine iooZeroOneOrderIsoReal.strictMono (Subtype.coe_lt_coe.mp ?_)
          change (q' : ℝ) < (q' : ℝ) + δ; linarith
        obtain ⟨_, ⟨hopen_mem, g, rfl⟩⟩ :=
          mem_closure_iff.mp hq (Set.Ioo p r) isOpen_Ioo ⟨hpq, hqr⟩
        refine ⟨lexBoundedEmbedding G g, ⟨toLex (1, g), rfl⟩, ?_⟩
        have hlo' : ((q' : ℝ) - δ) * (b - a) < lexBoundedEmbedding G g - a :=
          (lt_div_iff₀ hab_pos).mp
            (Subtype.coe_lt_coe.mpr (iooZeroOneOrderIsoReal.lt_iff_lt.mp hopen_mem.1))
        have hhi' : lexBoundedEmbedding G g - a < ((q' : ℝ) + δ) * (b - a) :=
          (div_lt_iff₀ hab_pos).mp
            (Subtype.coe_lt_coe.mpr (iooZeroOneOrderIsoReal.lt_iff_lt.mp hopen_mem.2))
        have hδ_le : δ * (b - a) ≤ ε / 2 := by
          have hmul := mul_le_mul_of_nonneg_right (min_le_left _ _ : δ ≤ _) hab_pos.le
          have hne : b - a ≠ 0 := hab_pos.ne'
          have hsimp : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
          linarith
        rw [Real.dist_eq, abs_lt]; exact ⟨by nlinarith, by nlinarith⟩
    have hdisj' : Set.Ioo u₀ v₀ ∩ Set.range tH = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨h1, h2⟩, x, rfl⟩
      obtain ⟨g, rfl⟩ := hconv x (hau₀.trans h1) (h2.trans hv₀b)
      have hgx : tH (toLex (1, g)) = lexBoundedEmbedding G g := rfl
      rw [hgx] at h1 h2
      have hug : u < wellBehavedEmbedding G g := by
        rw [← iooZeroOneOrderIsoReal.apply_symm_apply u]
        refine iooZeroOneOrderIsoReal.strictMono (Subtype.coe_lt_coe.mp ?_)
        change (u' : ℝ) < (lexBoundedEmbedding G g - a) / (b - a)
        exact (lt_div_iff₀ hab_pos).mpr (by linarith)
      have hgv : wellBehavedEmbedding G g < v := by
        rw [← iooZeroOneOrderIsoReal.apply_symm_apply v]
        refine iooZeroOneOrderIsoReal.strictMono (Subtype.coe_lt_coe.mp ?_)
        change (lexBoundedEmbedding G g - a) / (b - a) < (v' : ℝ)
        exact (div_lt_iff₀ hab_pos).mpr (by linarith)
      exact Set.eq_empty_iff_forall_notMem.mp hdisj (wellBehavedEmbedding G g)
        ⟨⟨hug, hgv⟩, g, rfl⟩
    obtain ⟨α, β, hadj, hu_eq, hv_eq⟩ :=
      htH.2.2.2 u₀ v₀ hu₀v₀ (hcl_pull u hu) (hcl_pull v hv) hdisj'
    have hα_lo : a < tH α := by dsimp only [tH]; linarith
    have hα_hi : tH α < b := by dsimp only [tH]; linarith
    have hβ_lo : a < tH β := by dsimp only [tH]; linarith
    have hβ_hi : tH β < b := by dsimp only [tH]; linarith
    obtain ⟨g₁, rfl⟩ := hconv α hα_lo hα_hi
    obtain ⟨g₂, rfl⟩ := hconv β hβ_lo hβ_hi
    refine ⟨g₁, g₂, ⟨(Prod.Lex.lt_iff.mp hadj.1).elim (fun h ↦ absurd h (lt_irrefl _)) And.right,
        fun c ⟨hc₁, hc₂⟩ ↦ hadj.2 (toLex (1, c))
          ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hc₁⟩),
            Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hc₂⟩)⟩⟩, ?_, ?_⟩
    · rw [← iooZeroOneOrderIsoReal.apply_symm_apply u]; congr 1; apply Subtype.ext
      change (u' : ℝ) = (lexBoundedEmbedding G g₁ - a) / (b - a)
      have hval : a + (b - a) * (u' : ℝ) = lexBoundedEmbedding G g₁ := hu_eq
      have hne : b - a ≠ 0 := hab_pos.ne'
      field_simp; linarith
    · rw [← iooZeroOneOrderIsoReal.apply_symm_apply v]; congr 1; apply Subtype.ext
      change (v' : ℝ) = (lexBoundedEmbedding G g₂ - a) / (b - a)
      have hval : a + (b - a) * (v' : ℝ) = lexBoundedEmbedding G g₂ := hv_eq
      have hne : b - a ≠ 0 := hab_pos.ne'
      field_simp; linarith

/-- Every countable nontrivial left-ordered group admits a tight embedding into `ℝ`. -/
theorem exists_isTightEmbedding (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [Nontrivial G] : ∃ t : G → ℝ, Group.IsTightEmbedding t :=
  ⟨wellBehavedEmbedding G, isTightEmbedding_wellBehavedEmbedding G⟩

/-- Dynamical realization `G →* (ℝ ≃o ℝ)` of any countable left-ordered group `G`. -/
noncomputable def dynamicalRealization (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] : G →* (ℝ ≃o ℝ) :=
  let _ : Decidable (Nontrivial G) := Classical.dec _
  if h : Nontrivial G then
    let _ : Nontrivial G := h
    let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
    Group.linearDynamicRealisationOfTight (isTightEmbedding_wellBehavedEmbedding G)
  else 1

/-- Reference point `x₀ : ℝ` associated to `dynamicalRealization G`. -/
noncomputable def dynamicalReferencePoint (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] : ℝ :=
  let _ : Decidable (Nontrivial G) := Classical.dec _
  if h : Nontrivial G then
    let _ : Nontrivial G := h
    wellBehavedEmbedding G 1
  else 0

/-- Definitional unfolding of `dynamicalRealization` when `G` is nontrivial. -/
theorem dynamicalRealization_of_nontrivial (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [h : Nontrivial G] :
    dynamicalRealization G =
      (let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
       Group.linearDynamicRealisationOfTight (isTightEmbedding_wellBehavedEmbedding G)) := by
  dsimp only [dynamicalRealization]; split_ifs; rfl

/-- Definitional unfolding of `dynamicalReferencePoint` when `G` is nontrivial. -/
theorem dynamicalReferencePoint_of_nontrivial (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [h : Nontrivial G] :
    dynamicalReferencePoint G = wellBehavedEmbedding G 1 := by
  dsimp only [dynamicalReferencePoint]; split_ifs; rfl

/-- Action of `dynamicalRealization G` on embedded group elements when `G` is nontrivial. -/
@[simp]
theorem dynamicalRealization_apply_wellBehavedEmbedding {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftStrictMono G] [Nontrivial G] (g γ : G) :
    dynamicalRealization G g (wellBehavedEmbedding G γ) = wellBehavedEmbedding G (g * γ) := by
  let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
  rw [dynamicalRealization_of_nontrivial]
  exact Group.linearDynamicRealisationOfTight_apply_emb
    (isTightEmbedding_wellBehavedEmbedding G) g γ

/-- Faithfulness of `dynamicalRealization G` for every countable left-ordered group `G`. -/
theorem dynamicalRealization_injective (G : Type*) [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] : Function.Injective (dynamicalRealization G) := by
  by_cases h : Nontrivial G
  · let _ : Nontrivial G := h
    let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
    rw [dynamicalRealization_of_nontrivial]
    exact Group.linearDynamicRealisationOfTight_injective (isTightEmbedding_wellBehavedEmbedding G)
  · have _ : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    intro g₁ g₂ _; exact Subsingleton.elim g₁ g₂

/-- Reference-point characterization: `1 < g` holds if and only if
`dynamicalReferencePoint G < dynamicalRealization G g (dynamicalReferencePoint G)`. -/
theorem one_lt_iff_dynamicalReferencePoint_lt {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] (g : G) :
    1 < g ↔ dynamicalReferencePoint G < dynamicalRealization G g (dynamicalReferencePoint G) := by
  by_cases h : Nontrivial G
  · let _ : Nontrivial G := h
    rw [dynamicalReferencePoint_of_nontrivial, dynamicalRealization_apply_wellBehavedEmbedding,
      mul_one]
    exact (isTightEmbedding_wellBehavedEmbedding G).1.lt_iff_lt.symm
  · have _ : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    have hg1 : g = 1 := Subsingleton.elim g 1
    subst hg1; simp [map_one]

private lemma exists_adjacent_gap_of_notMem_closure {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : Group.IsTightEmbedding t) {x : ℝ} (hx : x ∉ closure (Set.range t)) :
    ∃ α β : G, Group.IsAdjacent α β ∧ t α < x ∧ x < t β := by
  set L : Set ℝ := closure (Set.range t) ∩ Set.Iic x
  set U : Set ℝ := closure (Set.range t) ∩ Set.Ici x
  obtain ⟨g₀, hg₀⟩ := ht.2.2.1 x; obtain ⟨g₁, hg₁⟩ := ht.2.1 x
  have hL_ne : L.Nonempty := ⟨t g₀, subset_closure ⟨g₀, rfl⟩, hg₀.le⟩
  have hU_ne : U.Nonempty := ⟨t g₁, subset_closure ⟨g₁, rfl⟩, hg₁.le⟩
  have hL_bdd : BddAbove L := ⟨x, fun _ h ↦ h.2⟩; have hU_bdd : BddBelow U := ⟨x, fun _ h ↦ h.2⟩
  have hu_mem : sSup L ∈ L := (isClosed_closure.inter isClosed_Iic).csSup_mem hL_ne hL_bdd
  have hv_mem : sInf U ∈ U := (isClosed_closure.inter isClosed_Ici).csInf_mem hU_ne hU_bdd
  have hux : sSup L < x := lt_of_le_of_ne hu_mem.2 fun h ↦ hx (h ▸ hu_mem.1)
  have hxv : x < sInf U := lt_of_le_of_ne hv_mem.2 fun h ↦ hx (h ▸ hv_mem.1)
  have hdisj : Set.Ioo (sSup L) (sInf U) ∩ Set.range t = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨⟨h1, h2⟩, γ, rfl⟩
    rcases le_or_gt (t γ) x with hle | hgt
    · exact h1.not_ge (le_csSup hL_bdd ⟨subset_closure ⟨γ, rfl⟩, hle⟩)
    · exact h2.not_ge (csInf_le hU_bdd ⟨subset_closure ⟨γ, rfl⟩, hgt.le⟩)
  obtain ⟨α, β, hadj, hu_eq, hv_eq⟩ :=
    ht.2.2.2 (sSup L) (sInf U) (hux.trans hxv) hu_mem.1 hv_mem.1 hdisj
  exact ⟨α, β, hadj, hu_eq ▸ hux, hv_eq ▸ hxv⟩

private lemma extendTightOrderIso_apply_emb {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : Group.IsTightEmbedding t) (σ : G ≃o G) (γ : G) :
    Group.extendTightOrderIso ht σ (t γ) = t (σ γ) := by
  have hnogap : ¬ ∃ p : G × G, Group.IsAdjacent p.1 p.2 ∧ t p.1 < t γ ∧ t γ < t p.2 := by
    rintro ⟨⟨α, β⟩, hadj, ha, hb⟩; exact hadj.2 γ ⟨ht.1.lt_iff_lt.mp ha, ht.1.lt_iff_lt.mp hb⟩
  change (let _ := Classical.propDecidable
    if hgap : ∃ p : G × G, Group.IsAdjacent p.1 p.2 ∧ t p.1 < t γ ∧ t γ < t p.2 then
      t (σ hgap.choose.1) + ((t γ - t hgap.choose.1) / (t hgap.choose.2 - t hgap.choose.1)) *
        (t (σ hgap.choose.2) - t (σ hgap.choose.1))
    else sSup {y : ℝ | ∃ η : G, t η ≤ t γ ∧ y = t (σ η)}) = t (σ γ)
  dsimp only; split_ifs
  have hbdd : BddAbove {y : ℝ | ∃ η : G, t η ≤ t γ ∧ y = t (σ η)} :=
    ⟨t (σ γ), fun _ ⟨_, hη, hy⟩ ↦ hy ▸ ht.1.monotone (σ.monotone (ht.1.le_iff_le.mp hη))⟩
  exact le_antisymm (csSup_le ⟨t (σ γ), ⟨γ, le_rfl, rfl⟩⟩ fun _ ⟨_, hη, hy⟩ ↦
      hy ▸ ht.1.monotone (σ.monotone (ht.1.le_iff_le.mp hη))) (le_csSup hbdd ⟨γ, le_rfl, rfl⟩)

private lemma extendTightOrderIso_eq_of_strict_gap {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : Group.IsTightEmbedding t) (σ : G ≃o G) {α β : G} (hadj : Group.IsAdjacent α β)
    {x : ℝ} (hax : t α < x) (hxb : x < t β) :
    Group.extendTightOrderIso ht σ x =
      t (σ α) + ((x - t α) / (t β - t α)) * (t (σ β) - t (σ α)) := by
  have hgap : ∃ p : G × G, Group.IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2 :=
    ⟨⟨α, β⟩, hadj, hax, hxb⟩
  change (let _ := Classical.propDecidable
    if h : ∃ p : G × G, Group.IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2 then
      t (σ h.choose.1) + ((x - t h.choose.1) / (t h.choose.2 - t h.choose.1)) *
        (t (σ h.choose.2) - t (σ h.choose.1))
    else sSup {y : ℝ | ∃ η : G, t η ≤ x ∧ y = t (σ η)}) = _
  dsimp only; split_ifs
  obtain ⟨hadj', hax', hxb'⟩ := hgap.choose_spec
  have hα_eq : hgap.choose.1 = α := by
    rcases lt_trichotomy hgap.choose.1 α with hlt | heq | hgt
    · exact False.elim (hadj'.2 α ⟨hlt, ht.1.lt_iff_lt.mp (hax.trans hxb')⟩)
    · exact heq
    · exact False.elim (hadj.2 hgap.choose.1 ⟨hgt, ht.1.lt_iff_lt.mp (hax'.trans hxb)⟩)
  have hβ_eq : hgap.choose.2 = β := by
    rcases lt_trichotomy hgap.choose.2 β with hlt | heq | hgt
    · exact False.elim (hadj.2 hgap.choose.2 ⟨ht.1.lt_iff_lt.mp (hax.trans hxb'), hlt⟩)
    · exact heq
    · exact False.elim (hadj'.2 β ⟨ht.1.lt_iff_lt.mp (hax'.trans hxb), hgt⟩)
  rw [hα_eq, hβ_eq]

private lemma extendTightOrderIso_comp {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : Group.IsTightEmbedding t) (σ₁ σ₂ : G ≃o G) (x : ℝ) :
    Group.extendTightOrderIso ht σ₁ (Group.extendTightOrderIso ht σ₂ x) =
      Group.extendTightOrderIso ht (σ₂.trans σ₁) x := by
  by_cases hx : x ∈ closure (Set.range t)
  · refine closure_minimal ?_ (isClosed_eq
      ((Group.extendTightOrderIso ht σ₁).continuous.comp
        (Group.extendTightOrderIso ht σ₂).continuous)
      (Group.extendTightOrderIso ht (σ₂.trans σ₁)).continuous) hx
    rintro _ ⟨γ, rfl⟩
    simp only [Set.mem_ofPred_eq, Function.comp_apply, extendTightOrderIso_apply_emb,
      OrderIso.trans_apply]
  · obtain ⟨α, β, hadj, hax, hxb⟩ := exists_adjacent_gap_of_notMem_closure ht hx
    have hadj' : Group.IsAdjacent (σ₂ α) (σ₂ β) :=
      ⟨σ₂.strictMono hadj.1, fun γ ⟨h1, h2⟩ ↦ hadj.2 (σ₂.symm γ)
        ⟨by simpa using σ₂.symm.strictMono h1, by simpa using σ₂.symm.strictMono h2⟩⟩
    have hax' : t (σ₂ α) < Group.extendTightOrderIso ht σ₂ x := by
      simpa [extendTightOrderIso_apply_emb] using (Group.extendTightOrderIso ht σ₂).strictMono hax
    have hxb' : Group.extendTightOrderIso ht σ₂ x < t (σ₂ β) := by
      simpa [extendTightOrderIso_apply_emb] using (Group.extendTightOrderIso ht σ₂).strictMono hxb
    rw [extendTightOrderIso_eq_of_strict_gap ht σ₁ hadj' hax' hxb',
      extendTightOrderIso_eq_of_strict_gap ht σ₂ hadj hax hxb,
      extendTightOrderIso_eq_of_strict_gap ht (σ₂.trans σ₁) hadj hax hxb]
    have h1 : t β - t α ≠ 0 := sub_ne_zero.mpr (ht.1 hadj.1).ne'
    have h2 : t (σ₂ β) - t (σ₂ α) ≠ 0 := sub_ne_zero.mpr (ht.1 hadj'.1).ne'
    simp only [OrderIso.trans_apply]; field_simp; ring

/-- Canonical order-automorphism `ℝ ≃o ℝ` conjugating `dynamicalRealization G` to
`dynamicalRealization G ∘ φ` for an ordered group automorphism `φ : G ≃*o G`. -/
noncomputable def dynamicalRealizationConj {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] (φ : G ≃*o G) : ℝ ≃o ℝ :=
  let _ : Decidable (Nontrivial G) := Classical.dec _
  if h : Nontrivial G then
    let _ : Nontrivial G := h
    Group.extendTightOrderIso (isTightEmbedding_wellBehavedEmbedding G) φ.toOrderIso
  else OrderIso.refl ℝ

/-- `dynamicalRealizationConj φ` conjugates `dynamicalRealization G g` to
`dynamicalRealization G (φ g)`. -/
theorem dynamicalRealizationConj_conj {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] (φ : G ≃*o G) (g : G) (x : ℝ) :
    dynamicalRealizationConj φ (dynamicalRealization G g ((dynamicalRealizationConj φ).symm x)) =
      dynamicalRealization G (φ g) x := by
  by_cases h : Nontrivial G
  · let _ : Nontrivial G := h; let _ : MulLeftMono G := mulLeftMono_of_mulLeftStrictMono G
    have hconj : dynamicalRealizationConj φ =
        Group.extendTightOrderIso (isTightEmbedding_wellBehavedEmbedding G) φ.toOrderIso := by
      dsimp only [dynamicalRealizationConj]; split_ifs; rfl
    rw [hconj, dynamicalRealization_of_nontrivial]
    set ht := isTightEmbedding_wellBehavedEmbedding G
    set y := (Group.extendTightOrderIso ht φ.toOrderIso).symm x
    rw [((Group.extendTightOrderIso ht φ.toOrderIso).apply_symm_apply x).symm]
    change Group.extendTightOrderIso ht φ.toOrderIso
        (Group.extendTightOrderIso ht (OrderIso.mulLeft g) y) =
      Group.extendTightOrderIso ht (OrderIso.mulLeft (φ g))
        (Group.extendTightOrderIso ht φ.toOrderIso y)
    rw [extendTightOrderIso_comp, extendTightOrderIso_comp]
    have hiso : (OrderIso.mulLeft g).trans φ.toOrderIso =
        φ.toOrderIso.trans (OrderIso.mulLeft (φ g)) := by
      ext γ; change φ (g * γ) = φ g * φ γ; exact map_mul φ g γ
    rw [hiso]
  · have _ : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim g 1]; simp [map_one]

/-- `dynamicalRealizationConj φ` fixes `dynamicalReferencePoint G`. -/
@[simp]
theorem dynamicalRealizationConj_referencePoint {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] (φ : G ≃*o G) :
    dynamicalRealizationConj φ (dynamicalReferencePoint G) = dynamicalReferencePoint G := by
  by_cases h : Nontrivial G
  · let _ : Nontrivial G := h
    have hconj : dynamicalRealizationConj φ =
        Group.extendTightOrderIso (isTightEmbedding_wellBehavedEmbedding G) φ.toOrderIso := by
      dsimp only [dynamicalRealizationConj]; split_ifs; rfl
    rw [hconj, dynamicalReferencePoint_of_nontrivial, extendTightOrderIso_apply_emb]
    change wellBehavedEmbedding G (φ 1) = wellBehavedEmbedding G 1; rw [map_one]
  · have hconj : dynamicalRealizationConj φ = OrderIso.refl ℝ := by
      dsimp only [dynamicalRealizationConj]; split_ifs; rfl
    rw [hconj]; rfl

/-- Every order-preserving automorphism `φ : G ≃*o G` of a countable left-ordered group is
implemented on `dynamicalRealization G` by conjugation with an order isomorphism `h : ℝ ≃o ℝ`. -/
theorem exists_orderIso_conj_dynamicalRealization {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftStrictMono G] (φ : G ≃*o G) :
    ∃ h : ℝ ≃o ℝ, ∀ (g : G) (x : ℝ),
      h (dynamicalRealization G g (h.symm x)) = dynamicalRealization G (φ g) x :=
  ⟨dynamicalRealizationConj φ, dynamicalRealizationConj_conj φ⟩

/-- Homeomorphism formulation of automorphism conjugacy: every `φ : G ≃*o G` is implemented on
`dynamicalRealization G` by conjugation with a strictly increasing homeomorphism `h : ℝ ≃ₜ ℝ`. -/
theorem exists_homeomorph_conj_dynamicalRealization {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftStrictMono G] (φ : G ≃*o G) :
    ∃ h : ℝ ≃ₜ ℝ, StrictMono h ∧ ∀ (g : G) (x : ℝ),
      h (dynamicalRealization G g (h.symm x)) = dynamicalRealization G (φ g) x :=
  ⟨(dynamicalRealizationConj φ).toHomeomorph, (dynamicalRealizationConj φ).strictMono,
    dynamicalRealizationConj_conj φ⟩

/-- For any nontrivial element `g ≠ 1` of a countable left-ordered group `G`, the fixed-point set
of `dynamicalRealization G g` in `ℝ` has empty interior. -/
theorem interior_fixedPoints_dynamicalRealization_eq_empty {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftStrictMono G] {g : G} (hg : g ≠ 1) :
    interior {x : ℝ | dynamicalRealization G g x = x} = ∅ := by
  let _ : Nontrivial G := ⟨⟨g, 1, hg⟩⟩
  have ht := isTightEmbedding_wellBehavedEmbedding G
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx; obtain ⟨ε, hε, hball⟩ := hx
  by_cases hmem : x ∈ closure (Set.range (wellBehavedEmbedding G))
  · obtain ⟨_, ⟨hball_y, γ, rfl⟩⟩ :=
      mem_closure_iff.mp hmem (Metric.ball x ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    have hfix := hball hball_y
    rw [Set.mem_ofPred_eq, dynamicalRealization_apply_wellBehavedEmbedding] at hfix
    exact hg (mul_right_cancel ((ht.1.injective hfix).trans (one_mul γ).symm))
  · obtain ⟨α, β, hadj, hax, hxb⟩ := exists_adjacent_gap_of_notMem_closure ht hmem
    have hfix : dynamicalRealization G g x = x := hball (Metric.mem_ball_self hε)
    have hga_ne : g * α ≠ α := fun h ↦ hg (mul_right_cancel (h.trans (one_mul α).symm))
    rcases lt_or_gt_of_ne hga_ne with hlt | hgt
    · have hadj_g : Group.IsAdjacent (g * α) (g * β) := ⟨mul_lt_mul_right hadj.1 g,
        fun δ ⟨h1, h2⟩ ↦ hadj.2 (g⁻¹ * δ) ⟨by simpa using mul_lt_mul_right h1 g⁻¹,
          by simpa using mul_lt_mul_right h2 g⁻¹⟩⟩
      have hgb_le : g * β ≤ α := not_lt.mp fun hgt' ↦ hadj_g.2 α ⟨hlt, hgt'⟩
      have hlt_x := (dynamicalRealization G g).strictMono hxb
      rw [hfix, dynamicalRealization_apply_wellBehavedEmbedding] at hlt_x
      exact (hlt_x.trans_le (ht.1.monotone hgb_le)).not_gt hax
    · have hb_le : β ≤ g * α := not_lt.mp fun hlt' ↦ hadj.2 (g * α) ⟨hgt, hlt'⟩
      have hlt_x := (dynamicalRealization G g).strictMono hax
      rw [hfix, dynamicalRealization_apply_wellBehavedEmbedding] at hlt_x
      exact ((ht.1.monotone hb_le).trans_lt hlt_x).not_gt hxb

/-- In a countable bi-ordered group `G`, every strictly positive element `1 < g` moves every point
`x : ℝ` to the right (`x ≤ dynamicalRealization G g x`). -/
theorem le_dynamicalRealization_of_one_lt {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [MulRightStrictMono G] {g : G} (hg : 1 < g) (x : ℝ) :
    x ≤ dynamicalRealization G g x := by
  let _ : Nontrivial G := ⟨⟨1, g, hg.ne⟩⟩
  have ht := isTightEmbedding_wellBehavedEmbedding G
  by_cases hmem : x ∈ closure (Set.range (wellBehavedEmbedding G))
  · refine closure_minimal ?_ (isClosed_le continuous_id (dynamicalRealization G g).continuous) hmem
    rintro _ ⟨γ, rfl⟩
    rw [Set.mem_ofPred_eq, dynamicalRealization_apply_wellBehavedEmbedding]
    exact (ht.1 (by simpa only [one_mul] using mul_lt_mul_left hg γ)).le
  · obtain ⟨α, β, hadj, hax, hxb⟩ := exists_adjacent_gap_of_notMem_closure ht hmem
    have hgt : α < g * α := by simpa only [one_mul] using mul_lt_mul_left hg α
    have hb_le : β ≤ g * α := not_lt.mp fun hlt ↦ hadj.2 (g * α) ⟨hgt, hlt⟩
    have hlt_x := (dynamicalRealization G g).strictMono hax
    rw [dynamicalRealization_apply_wellBehavedEmbedding] at hlt_x
    exact (hxb.trans_le ((ht.1.monotone hb_le).trans hlt_x.le)).le

/-- In a countable bi-ordered group `G`, every strictly negative element `g < 1` moves every point
`x : ℝ` to the left (`dynamicalRealization G g x ≤ x`). -/
theorem dynamicalRealization_le_of_lt_one {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftStrictMono G] [MulRightStrictMono G] {g : G} (hg : g < 1) (x : ℝ) :
    dynamicalRealization G g x ≤ x := by
  have hinv : 1 < g⁻¹ := by simpa using mul_lt_mul_right hg g⁻¹
  simpa [← RelIso.mul_apply, ← map_mul] using
    le_dynamicalRealization_of_one_lt hinv (dynamicalRealization G g x)

end DynamicalRealization

/-! ### Free products and ping-pong configurations -/

section PingPong

universe u u₁ u₂ u₃ u₄

/-- Group structure on each summand of the two-element indexed family `Bool.rec A B`. -/
scoped instance instGroupBoolRec {A B : Type u} [Group A] [Group B] (b : Bool) :
    Group (Bool.rec A B b) := by cases b <;> infer_instance

/-- Binary-to-indexed free product isomorphism `A ∗ B ≃* Monoid.CoprodI (Bool.rec A B)`. -/
def coprodEquivCoprodIBool (A B : Type u) [Group A] [Group B] :
    A ∗ B ≃* Monoid.CoprodI (fun b : Bool ↦ Bool.rec A B b) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec A B b) (i := false))
      (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec A B b) (i := true)))
    (Monoid.CoprodI.lift fun b ↦
      Bool.rec (motive := fun b ↦ Bool.rec A B b →* A ∗ B) Monoid.Coprod.inl Monoid.Coprod.inr b)
    (by ext <;> simp) (by ext b x; cases b <;> simp)

/-- Evaluation of `coprodEquivCoprodIBool` on `Monoid.Coprod.inl a`. -/
@[simp, grind =]
theorem coprodEquivCoprodIBool_apply_inl {A B : Type u} [Group A] [Group B] (a : A) :
    coprodEquivCoprodIBool A B (Monoid.Coprod.inl a) =
      Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec A B b) (i := false) a := rfl
/-- Evaluation of `coprodEquivCoprodIBool` on `Monoid.Coprod.inr b`. -/
@[simp, grind =]
theorem coprodEquivCoprodIBool_apply_inr {A B : Type u} [Group A] [Group B] (b : B) :
    coprodEquivCoprodIBool A B (Monoid.Coprod.inr b) =
      Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec A B b) (i := true) b := rfl
/-- Evaluation of `(coprodEquivCoprodIBool A B).symm` on `of (i := false) a`. -/
@[simp, grind =]
theorem coprodEquivCoprodIBool_symm_apply_of_false {A B : Type u} [Group A] [Group B] (a : A) :
    (coprodEquivCoprodIBool A B).symm
      (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec A B b) (i := false) a) =
      Monoid.Coprod.inl a := by simp [coprodEquivCoprodIBool]
/-- Evaluation of `(coprodEquivCoprodIBool A B).symm` on `of (i := true) b`. -/
@[simp, grind =]
theorem coprodEquivCoprodIBool_symm_apply_of_true {A B : Type u} [Group A] [Group B] (b : B) :
    (coprodEquivCoprodIBool A B).symm
      (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec A B b) (i := true) b) =
      Monoid.Coprod.inr b := by simp [coprodEquivCoprodIBool]

private lemma coprodIMap_injective {ι : Type*} {F G : ι → Type*} [∀ i, Group (F i)]
    [∀ i, Group (G i)] {φ : ∀ i, F i →* G i} (hφ : ∀ i, Function.Injective (φ i)) :
    Function.Injective (Monoid.CoprodI.lift fun i ↦ Monoid.CoprodI.of.comp (φ i)) := by
  classical
  set Φ := Monoid.CoprodI.lift fun i ↦ (Monoid.CoprodI.of (M := G)).comp (φ i)
  refine (injective_iff_map_eq_one Φ).mpr fun x hx ↦ ?_
  set w : Monoid.CoprodI.Word F := Monoid.CoprodI.Word.equiv x
  have hw_prod : w.prod = x := Monoid.CoprodI.Word.equiv.symm_apply_apply x
  let mapLetter : (Σ i, F i) → (Σ i, G i) := fun l ↦ ⟨l.1, φ l.1 l.2⟩
  let w' : Monoid.CoprodI.Word G :=
    { toList := w.toList.map mapLetter
      ne_one := fun l' hl' ↦ by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        exact fun h1 ↦ w.ne_one l hl ((injective_iff_map_eq_one (φ l.1)).mp (hφ l.1) l.2 h1)
      chain_ne := List.isChain_map_of_isChain mapLetter (fun _ _ h ↦ h) w.chain_ne }
  have hmap_prod : ∀ ls : List (Σ i, F i), Φ (List.prod (ls.map fun l ↦ Monoid.CoprodI.of l.2)) =
      List.prod ((ls.map mapLetter).map fun l ↦ Monoid.CoprodI.of l.2) := fun ls ↦ by
    induction ls with
    | nil => simp
    | cons hd tl ih => simp [Φ, mapLetter, ih]
  have hw'_prod : w'.prod = 1 := by
    change List.prod (w'.toList.map fun l ↦ Monoid.CoprodI.of l.2) = 1
    rw [← hmap_prod w.toList,
      ← show w.prod = List.prod (w.toList.map fun l ↦ Monoid.CoprodI.of l.2) from rfl, hw_prod, hx]
  have hw'_empty : w' = Monoid.CoprodI.Word.empty :=
    Monoid.CoprodI.Word.equiv.symm.injective (hw'_prod.trans Monoid.CoprodI.Word.prod_empty.symm)
  have hw_empty : w = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext <|
    List.map_eq_nil_iff.mp (congrArg Monoid.CoprodI.Word.toList hw'_empty)
  rw [← hw_prod, hw_empty, Monoid.CoprodI.Word.prod_empty]

/-- If `f : A →* A'` and `g : B →* B'` are injective group homomorphisms, then the induced free
product homomorphism `Monoid.Coprod.map f g : A ∗ B →* A' ∗ B'` is injective. -/
theorem coprodMap_injective {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
    [Group A] [Group B] [Group A'] [Group B'] {f : A →* A'} {g : B →* B'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Monoid.Coprod.map f g) := by
  let fU : ULift.{u₂} A →* ULift.{u₄} A' :=
    MulEquiv.ulift.symm.toMonoidHom.comp (f.comp MulEquiv.ulift.toMonoidHom)
  let gU : ULift.{u₁} B →* ULift.{u₃} B' :=
    MulEquiv.ulift.symm.toMonoidHom.comp (g.comp MulEquiv.ulift.toMonoidHom)
  let φBool : ∀ b : Bool,
      Bool.rec (ULift.{u₂} A) (ULift.{u₁} B) b →* Bool.rec (ULift.{u₄} A') (ULift.{u₃} B') b
    | false => fU | true => gU
  have hφBool : ∀ b : Bool, Function.Injective (φBool b)
    | false => MulEquiv.ulift.symm.injective.comp (hf.comp MulEquiv.ulift.injective)
    | true => MulEquiv.ulift.symm.injective.comp (hg.comp MulEquiv.ulift.injective)
  let eDom := (MulEquiv.coprodCongr MulEquiv.ulift.symm MulEquiv.ulift.symm).trans
    (coprodEquivCoprodIBool (ULift.{u₂} A) (ULift.{u₁} B))
  let eCod := (MulEquiv.coprodCongr MulEquiv.ulift.symm MulEquiv.ulift.symm).trans
    (coprodEquivCoprodIBool (ULift.{u₄} A') (ULift.{u₃} B'))
  have hcomm : eCod.toMonoidHom.comp (Monoid.Coprod.map f g) =
      (Monoid.CoprodI.lift fun b ↦ Monoid.CoprodI.of.comp (φBool b)).comp eDom.toMonoidHom := by
    ext x <;> simp [eDom, eCod, φBool, fU, gU]
  intro w₁ w₂ hw
  have h1 := congrArg eCod hw
  change (eCod.toMonoidHom.comp (Monoid.Coprod.map f g)) w₁ =
    (eCod.toMonoidHom.comp (Monoid.Coprod.map f g)) w₂ at h1
  rw [hcomm] at h1; exact eDom.injective (coprodIMap_injective hφBool h1)

/-- A **ping-pong configuration** for subgroups `A` and `B` of `G` under a permutation action
`φ : G →* Equiv.Perm X` consists of disjoint subsets `X_A, X_B ⊆ X` with `(X_A ∪ X_B)ᶜ` nonempty
such that nontrivial elements of `A` map `X_Aᶜ` into `X_A` and nontrivial elements of `B` map
`X_Bᶜ` into `X_B`. -/
def IsPingPongConfiguration {G X : Type*} [Group G] (φ : G →* Equiv.Perm X)
    (A B : Subgroup G) (X_A X_B : Set X) : Prop :=
  Disjoint X_A X_B ∧ (X_A ∪ X_B)ᶜ.Nonempty ∧
    (∀ a ∈ A, a ≠ 1 → (φ a) '' X_Aᶜ ⊆ X_A) ∧ (∀ b ∈ B, b ≠ 1 → (φ b) '' X_Bᶜ ⊆ X_B)
/-- Definitional unfolding of `IsPingPongConfiguration`. -/
theorem isPingPongConfiguration_def {G X : Type*} [Group G] (φ : G →* Equiv.Perm X)
    (A B : Subgroup G) (X_A X_B : Set X) :
    IsPingPongConfiguration φ A B X_A X_B =
      (Disjoint X_A X_B ∧ (X_A ∪ X_B)ᶜ.Nonempty ∧
        (∀ a ∈ A, a ≠ 1 → (φ a) '' X_Aᶜ ⊆ X_A) ∧
        (∀ b ∈ B, b ≠ 1 → (φ b) '' X_Bᶜ ⊆ X_B)) := rfl
/-- Unfolding characterization of `IsPingPongConfiguration`. -/
@[simp, grind =]
theorem isPingPongConfiguration_iff {G X : Type*} [Group G] {φ : G →* Equiv.Perm X}
    {A B : Subgroup G} {X_A X_B : Set X} :
    IsPingPongConfiguration φ A B X_A X_B ↔
      Disjoint X_A X_B ∧ (X_A ∪ X_B)ᶜ.Nonempty ∧
        (∀ a ∈ A, a ≠ 1 → (φ a) '' X_Aᶜ ⊆ X_A) ∧
        (∀ b ∈ B, b ≠ 1 → (φ b) '' X_Bᶜ ⊆ X_B) := Iff.rfl

/-- Action of a nonempty reduced word `w : NeWord (Bool.rec ↥A ↥B) i j` on a point outside the
rightmost ping-pong set lands inside the leftmost ping-pong set. -/
theorem IsPingPongConfiguration.neWord_apply_mem {G : Type u} {X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) {i j : Bool}
    (w : Monoid.CoprodI.NeWord (fun b : Bool ↦ Bool.rec ↥A ↥B b) i j)
    {x : X} (hx : x ∉ (Bool.rec X_A X_B j : Set X)) :
    φ (Monoid.Coprod.lift A.subtype B.subtype ((coprodEquivCoprodIBool ↥A ↥B).symm w.prod)) x ∈
      (Bool.rec X_A X_B i : Set X) := by
  induction w generalizing x with
  | @singleton b m hm1 =>
    cases b
    · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodEquivCoprodIBool_symm_apply_of_false,
        Monoid.Coprod.lift_apply_inl]
      exact hPP.2.2.1 m m.2 (fun h ↦ hm1 (Subtype.ext h)) ⟨x, hx, rfl⟩
    · rw [Monoid.CoprodI.NeWord.prod_singleton, coprodEquivCoprodIBool_symm_apply_of_true,
        Monoid.Coprod.lift_apply_inr]
      exact hPP.2.2.2 m m.2 (fun h ↦ hm1 (Subtype.ext h)) ⟨x, hx, rfl⟩
  | @append i' j' k' l' w₁ hjk w₂ ih₁ ih₂ =>
    rw [Monoid.CoprodI.NeWord.append_prod, map_mul, map_mul, map_mul, Equiv.Perm.mul_apply]
    have hy := ih₂ hx
    refine ih₁ ?_
    cases j' <;> cases k'
    · exact absurd rfl hjk
    · exact Set.disjoint_right.mp hPP.1 hy
    · exact Set.disjoint_left.mp hPP.1 hy
    · exact absurd rfl hjk

/-- For any nontrivial `w : ↥A ∗ ↥B` and any `x ∈ (X_A ∪ X_B)ᶜ`, the image of `x` under `w` lies
in `X_A ∪ X_B`. -/
theorem IsPingPongConfiguration.apply_mem_union {G : Type u} {X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) {x : X} (hx : x ∈ (X_A ∪ X_B)ᶜ)
    {w : ↥A ∗ ↥B} (hw : w ≠ 1) :
    φ (Monoid.Coprod.lift A.subtype B.subtype w) x ∈ X_A ∪ X_B := by
  classical
  set wI := coprodEquivCoprodIBool ↥A ↥B w; set wr := Monoid.CoprodI.Word.equiv wI
  have hwr_ne : wr ≠ Monoid.CoprodI.Word.empty := fun heq ↦ hw <|
    (coprodEquivCoprodIBool ↥A ↥B).map_eq_one_iff.mp <| by
      change wI = 1; rw [← Monoid.CoprodI.Word.equiv.symm_apply_apply wI]
      change Monoid.CoprodI.Word.equiv.symm wr = 1; rw [heq]; rfl
  obtain ⟨i, j, nw, hnw⟩ := Monoid.CoprodI.NeWord.of_word wr hwr_ne
  have hw_eq : (coprodEquivCoprodIBool ↥A ↥B).symm nw.prod = w := by
    change (coprodEquivCoprodIBool ↥A ↥B).symm nw.toWord.prod = w; rw [hnw]
    change (coprodEquivCoprodIBool ↥A ↥B).symm (Monoid.CoprodI.Word.equiv.symm wr) = w
    rw [Monoid.CoprodI.Word.equiv.symm_apply_apply wI]
    exact (coprodEquivCoprodIBool ↥A ↥B).symm_apply_apply w
  have hxj : x ∉ (Bool.rec X_A X_B j : Set X) := by
    cases j
    · exact fun h ↦ hx (Or.inl h)
    · exact fun h ↦ hx (Or.inr h)
  have hmem := hPP.neWord_apply_mem nw hxj; rw [hw_eq] at hmem
  cases i
  · exact Or.inl hmem
  · exact Or.inr hmem

/-- **Ping-Pong Faithfulness**: in a ping-pong configuration, the induced homomorphism
`↥A ∗ ↥B →* Equiv.Perm X` is injective. -/
theorem IsPingPongConfiguration.lift_injective {G X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) :
    Function.Injective (φ.comp (Monoid.Coprod.lift A.subtype B.subtype)) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  by_contra hne; obtain ⟨x, hx⟩ := id hPP.2.1
  have hfix : φ (Monoid.Coprod.lift A.subtype B.subtype w) x = x := by
    simpa using DFunLike.congr_fun hw x
  exact hx (hfix ▸ hPP.apply_mem_union hx hne)

/-- **Ping-Pong Isomorphism**: the subgroup `A.map φ ⊔ B.map φ ≤ Equiv.Perm X` generated by
`φ(A)` and `φ(B)` is isomorphic to the free product `↥A ∗ ↥B`. -/
noncomputable def IsPingPongConfiguration.mulEquiv {G X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) :
    ↥A ∗ ↥B ≃* ↥(A.map φ ⊔ B.map φ) :=
  (MulEquiv.ofBijective (φ.comp (Monoid.Coprod.lift A.subtype B.subtype)).rangeRestrict
    (by exact ⟨fun _ _ h ↦ hPP.lift_injective (congrArg Subtype.val h),
      (φ.comp (Monoid.Coprod.lift A.subtype B.subtype)).rangeRestrict_surjective⟩)).trans
    (MulEquiv.subgroupCongr (by
      have hcomp := Monoid.Coprod.comp_lift φ A.subtype B.subtype
      have hA : (φ.comp A.subtype).range = A.map φ := by ext g; simp [Subgroup.mem_map]
      have hB : (φ.comp B.subtype).range = B.map φ := by ext g; simp [Subgroup.mem_map]
      rw [hcomp, Monoid.Coprod.range_lift, hA, hB]))

/-- Evaluation of `IsPingPongConfiguration.mulEquiv` coerced to `Equiv.Perm X`. -/
@[simp, grind =]
theorem IsPingPongConfiguration.coe_mulEquiv_apply {G X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) (w : ↥A ∗ ↥B) :
    (hPP.mulEquiv w : Equiv.Perm X) = φ (Monoid.Coprod.lift A.subtype B.subtype w) := rfl
/-- Evaluation of `IsPingPongConfiguration.mulEquiv` on `Monoid.Coprod.inl a`. -/
@[simp, grind =]
theorem IsPingPongConfiguration.coe_mulEquiv_apply_inl {G X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) (a : ↥A) :
    (hPP.mulEquiv (Monoid.Coprod.inl a) : Equiv.Perm X) = φ a := by simp
/-- Evaluation of `IsPingPongConfiguration.mulEquiv` on `Monoid.Coprod.inr b`. -/
@[simp, grind =]
theorem IsPingPongConfiguration.coe_mulEquiv_apply_inr {G X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) (b : ↥B) :
    (hPP.mulEquiv (Monoid.Coprod.inr b) : Equiv.Perm X) = φ b := by simp

/-- **Ping-Pong Free Orbit**: every point `x ∈ (X_A ∪ X_B)ᶜ` has free orbit under the subgroup
`A.map φ ⊔ B.map φ` generated by `φ(A)` and `φ(B)`. -/
theorem IsPingPongConfiguration.free_orbit {G X : Type*} [Group G]
    {φ : G →* Equiv.Perm X} {A B : Subgroup G} {X_A X_B : Set X}
    (hPP : IsPingPongConfiguration φ A B X_A X_B) {x : X} (hx : x ∈ (X_A ∪ X_B)ᶜ) :
    Function.Injective (fun g : ↥(A.map φ ⊔ B.map φ) ↦ (g : Equiv.Perm X) x) := by
  intro g₁ g₂ h; dsimp only at h; by_contra hne
  have hmul_ne : g₁⁻¹ * g₂ ≠ 1 := inv_mul_eq_one.not.mpr hne
  set w : ↥A ∗ ↥B := hPP.mulEquiv.symm (g₁⁻¹ * g₂)
  have hw_ne : w ≠ 1 := fun hw1 ↦ hmul_ne (by simpa [w] using congrArg hPP.mulEquiv hw1)
  have hval : φ (Monoid.Coprod.lift A.subtype B.subtype w) x = x := by
    have heq : (hPP.mulEquiv w : Equiv.Perm X) = (g₁⁻¹ * g₂ : ↥(A.map φ ⊔ B.map φ)) := by simp [w]
    rw [← hPP.coe_mulEquiv_apply, heq, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
    change (g₁ : Equiv.Perm X).symm ((g₂ : Equiv.Perm X) x) = x
    rw [← h]; exact (g₁ : Equiv.Perm X).symm_apply_apply x
  exact hx (hval ▸ hPP.apply_mem_union hx hw_ne)

private lemma isPingPongConfiguration_coprodLift {A B X : Type*} [Group A] [Group B]
    {φ_A : A →* Equiv.Perm X} {φ_B : B →* Equiv.Perm X} {X_A X_B : Set X}
    (hdisj : Disjoint X_A X_B) (hcompl : (X_A ∪ X_B)ᶜ.Nonempty)
    (hA : ∀ a : A, a ≠ 1 → (φ_A a) '' X_Aᶜ ⊆ X_A)
    (hB : ∀ b : B, b ≠ 1 → (φ_B b) '' X_Bᶜ ⊆ X_B) :
    IsPingPongConfiguration (Monoid.Coprod.lift φ_A φ_B)
      (Monoid.Coprod.inl (M := A) (N := B)).range
      (Monoid.Coprod.inr (M := A) (N := B)).range X_A X_B :=
  ⟨hdisj, hcompl, fun _ ⟨a, ha⟩ hne ↦ by subst ha; simpa using hA a fun h1 ↦ hne (by simp [h1]),
    fun _ ⟨b, hb⟩ hne ↦ by subst hb; simpa using hB b fun h1 ↦ hne (by simp [h1])⟩

/-- Direct coproduct ping-pong inclusion: every nontrivial `w : A ∗ B` sends `(X_A ∪ X_B)ᶜ` into
`X_A ∪ X_B`. -/
theorem coprodLift_apply_mem_union {A B X : Type*} [Group A] [Group B]
    {φ_A : A →* Equiv.Perm X} {φ_B : B →* Equiv.Perm X} {X_A X_B : Set X}
    (hdisj : Disjoint X_A X_B) (hcompl : (X_A ∪ X_B)ᶜ.Nonempty)
    (hA : ∀ a : A, a ≠ 1 → (φ_A a) '' X_Aᶜ ⊆ X_A)
    (hB : ∀ b : B, b ≠ 1 → (φ_B b) '' X_Bᶜ ⊆ X_B)
    {x : X} (hx : x ∈ (X_A ∪ X_B)ᶜ) {w : A ∗ B} (hw : w ≠ 1) :
    Monoid.Coprod.lift φ_A φ_B w x ∈ X_A ∪ X_B := by
  have hPP := isPingPongConfiguration_coprodLift hdisj hcompl hA hB
  set inlAB := Monoid.Coprod.inl (M := A) (N := B)
  set inrAB := Monoid.Coprod.inr (M := A) (N := B)
  let eA : A ≃* ↥inlAB.range := MulEquiv.ofBijective inlAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inl_injective (congrArg Subtype.val h),
      inlAB.rangeRestrict_surjective⟩
  let eB : B ≃* ↥inrAB.range := MulEquiv.ofBijective inrAB.rangeRestrict
    ⟨fun _ _ h ↦ Monoid.Coprod.inr_injective (congrArg Subtype.val h),
      inrAB.rangeRestrict_surjective⟩
  let eAB := MulEquiv.coprodCongr eA eB
  have hne' : eAB w ≠ 1 := fun h1 ↦ hw (eAB.injective (h1.trans (map_one eAB).symm))
  have hlift : Monoid.Coprod.lift inlAB.range.subtype inrAB.range.subtype (eAB w) = w := by
    have hhom : (Monoid.Coprod.lift inlAB.range.subtype inrAB.range.subtype).comp
        eAB.toMonoidHom = MonoidHom.id (A ∗ B) := by ext y <;> rfl
    exact DFunLike.congr_fun hhom w
  simpa [hlift] using hPP.apply_mem_union hx hne'

/-- Direct coproduct ping-pong faithfulness: `Monoid.Coprod.lift φ_A φ_B : A ∗ B →* Equiv.Perm X`
is injective whenever `φ_A` and `φ_B` satisfy ping-pong on `X_A, X_B`. -/
theorem coprodLift_injective_of_pingPong {A B X : Type*} [Group A] [Group B]
    {φ_A : A →* Equiv.Perm X} {φ_B : B →* Equiv.Perm X} {X_A X_B : Set X}
    (hdisj : Disjoint X_A X_B) (hcompl : (X_A ∪ X_B)ᶜ.Nonempty)
    (hA : ∀ a : A, a ≠ 1 → (φ_A a) '' X_Aᶜ ⊆ X_A)
    (hB : ∀ b : B, b ≠ 1 → (φ_B b) '' X_Bᶜ ⊆ X_B) :
    Function.Injective (Monoid.Coprod.lift φ_A φ_B) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  by_contra hne; obtain ⟨x, hx⟩ := id hcompl
  have hfix : Monoid.Coprod.lift φ_A φ_B w x = x := by simpa using DFunLike.congr_fun hw x
  exact hx (hfix ▸ coprodLift_apply_mem_union hdisj hcompl hA hB hx hne)

/-- Direct coproduct ping-pong free orbit: every `x ∈ (X_A ∪ X_B)ᶜ` has free orbit under
`Monoid.Coprod.lift φ_A φ_B : A ∗ B →* Equiv.Perm X`. -/
theorem coprodLift_free_orbit_of_pingPong {A B X : Type*} [Group A] [Group B]
    {φ_A : A →* Equiv.Perm X} {φ_B : B →* Equiv.Perm X} {X_A X_B : Set X}
    (hdisj : Disjoint X_A X_B) (hcompl : (X_A ∪ X_B)ᶜ.Nonempty)
    (hA : ∀ a : A, a ≠ 1 → (φ_A a) '' X_Aᶜ ⊆ X_A)
    (hB : ∀ b : B, b ≠ 1 → (φ_B b) '' X_Bᶜ ⊆ X_B)
    {x : X} (hx : x ∈ (X_A ∪ X_B)ᶜ) :
    Function.Injective (fun w : A ∗ B ↦ Monoid.Coprod.lift φ_A φ_B w x) := by
  intro w₁ w₂ h; dsimp only at h; by_contra hne
  have hmul_ne : w₁⁻¹ * w₂ ≠ 1 := inv_mul_eq_one.not.mpr hne
  have hfix : Monoid.Coprod.lift φ_A φ_B (w₁⁻¹ * w₂) x = x := by
    rw [map_mul, map_inv, Equiv.Perm.mul_apply]
    change (Monoid.Coprod.lift φ_A φ_B w₁).symm (Monoid.Coprod.lift φ_A φ_B w₂ x) = x
    rw [← h]; exact (Monoid.Coprod.lift φ_A φ_B w₁).symm_apply_apply x
  exact hx (hfix ▸ coprodLift_apply_mem_union hdisj hcompl hA hB hx hmul_ne)

end PingPong

end Papers.arxiv_2606_13838
