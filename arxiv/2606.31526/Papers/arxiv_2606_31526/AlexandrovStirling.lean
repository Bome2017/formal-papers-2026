module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Ayala, "The number of labeled
   partial orders and topologies on 19 points", arXiv:2606.31526 (v1),
   https://arxiv.org/abs/2606.31526v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31526.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Order.UpperLowerSetTopology

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Specialization

/-!
# Alexandrov Correspondence, Stirling Transform, and Automorphism-Weighted Moments

This module formalizes the foundational structural identities from Sections 1 and 2.1 of Rafael
Ayala's *"The number of labeled partial orders and topologies on 19 points"* (`arXiv:2606.31526v1`):

1. **Alexandrov correspondence**: bijections between `Preorder α` and `TopologicalSpace α`, and
   between `PartialOrder α` and `T₀` topologies on any finite type `α`, yielding
   `posetCount n = t0TopologyCount n` and `topologyCount n = Nat.card (Preorder (Fin n))`.
2. **Stirling transform (`eq:stirling`)**: decomposition of preorders into an equivalence-class
   partition together with a partial order on its blocks, proving
   `T(n) = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * P(k)`.
3. **Ideals, antichains, and ideal lattice**: `idealCount Q = antichainCount Q` and the
   distributive lattice structure on `LowerSet Q`.
4. **Automorphism-weighted moment (`eq:moment`)**: the relabeling action `perm_smul_le_iff` of
   `Equiv.Perm (Fin m)` on `PartialOrder (Fin m)`, orbit-stabilizer identity `|Aut Q| ∣ m!`, and
   `G(m, k) = ∑ C : PosetClass m, classWeight C * classIdealCount C ^ k`.
5. **Exact small values**: verification of `P(0..3) = 1, 1, 3, 19`, `T(0..3) = 1, 1, 4, 29`,
   `G(0, k) = 1`, and `G(1, k) = 2 ^ k`.
-/

namespace Papers.arxiv_2606_31526

public section

@[instance_reducible]
private def mkPreorder {α : Type*} (r : α → α → Prop) (refl : ∀ a, r a a)
    (trans : ∀ a b c, r a b → r b c → r a c) : Preorder α :=
  @Preorder.mk α ⟨r⟩ ⟨fun a b => r a b ∧ ¬ r b a⟩ refl trans (fun _ _ => Iff.rfl)

@[instance_reducible]
private def mkPartialOrder {α : Type*} (r : α → α → Prop) (refl : ∀ a, r a a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (antisymm : ∀ a b, r a b → r b a → a = b) : PartialOrder α :=
  @PartialOrder.mk α (mkPreorder r refl trans) antisymm

private lemma mkPartialOrder_le {α : Type*} (r : α → α → Prop) (refl : ∀ a, r a a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (antisymm : ∀ a b, r a b → r b a → a = b) (x y : α) :
    @LE.le α (mkPartialOrder r refl trans antisymm).toLE x y ↔ r x y :=
  Iff.rfl

/-! ### Alexandrov Correspondence on Finite Types -/

section Alexandrov

/-- On a finite type `α`, `Preorder α` is in bijection with `TopologicalSpace α` via the upper-set
topology and the specialization preorder. -/
noncomputable def preorderEquivTopologicalSpace (α : Type*) [Finite α] :
    Preorder α ≃ TopologicalSpace α where
  toFun P := @Topology.upperSet α P
  invFun t := @specializationPreorder α t
  left_inv P := by
    refine Preorder.ext fun x y => ?_
    let _ : Preorder α := P
    let _ : TopologicalSpace α := @Topology.upperSet α P
    exact Topology.IsUpperSet.specializes_iff_le
  right_inv t := by
    refine TopologicalSpace.ext (funext fun s => propext ?_)
    let _ : TopologicalSpace α := t
    have hAlex : AlexandrovDiscrete α := Finite.toAlexandrovDiscrete
    have hspec : @IsOpen α t s ↔ ∀ x y : α, @Specializes α t x y → y ∈ s → x ∈ s :=
      @isOpen_iff_forall_specializes α t hAlex s
    exact (forall_comm).trans hspec.symm

@[simp]
theorem preorderEquivTopologicalSpace_apply (α : Type*) [Finite α] (P : Preorder α) :
    preorderEquivTopologicalSpace α P = @Topology.upperSet α P := by
  rfl

@[simp]
theorem preorderEquivTopologicalSpace_symm_apply (α : Type*) [Finite α]
    (t : TopologicalSpace α) :
    (preorderEquivTopologicalSpace α).symm t = @specializationPreorder α t := by
  rfl

/-- On a finite type `α`, `PartialOrder α` is in bijection with `T₀` topologies on `α`. -/
noncomputable def partialOrderEquivT0TopologicalSpace (α : Type*) [Finite α] :
    PartialOrder α ≃ { t : TopologicalSpace α // @T0Space α t } where
  toFun P := ⟨@Topology.upperSet α P.toPreorder, by
    let _ : Preorder α := P.toPreorder
    let _ : TopologicalSpace α := @Topology.upperSet α P.toPreorder
    rw [t0Space_iff_inseparable]
    intro x y hxy
    have h1 : y ≤ x := Topology.IsUpperSet.specializes_iff_le.mp hxy.specializes
    have h2 : x ≤ y := Topology.IsUpperSet.specializes_iff_le.mp hxy.symm.specializes
    exact P.le_antisymm x y h2 h1⟩
  invFun t := @specializationOrder α t.1 t.2
  left_inv P := by
    refine PartialOrder.ext fun x y => ?_
    let _ : Preorder α := P.toPreorder
    let _ : TopologicalSpace α := @Topology.upperSet α P.toPreorder
    exact Topology.IsUpperSet.specializes_iff_le
  right_inv t := by
    refine Subtype.ext (TopologicalSpace.ext (funext fun s => propext ?_))
    let _ : TopologicalSpace α := t.1
    have hAlex : AlexandrovDiscrete α := Finite.toAlexandrovDiscrete
    have hspec : @IsOpen α t.1 s ↔ ∀ x y : α, @Specializes α t.1 x y → y ∈ s → x ∈ s :=
      @isOpen_iff_forall_specializes α t.1 hAlex s
    exact (forall_comm).trans hspec.symm

@[simp]
theorem partialOrderEquivT0TopologicalSpace_apply_val (α : Type*) [Finite α]
    (P : PartialOrder α) :
    (partialOrderEquivT0TopologicalSpace α P).1 = @Topology.upperSet α P.toPreorder := by
  rfl

@[simp]
theorem partialOrderEquivT0TopologicalSpace_symm_apply (α : Type*) [Finite α]
    (t : { t : TopologicalSpace α // @T0Space α t }) :
    (partialOrderEquivT0TopologicalSpace α).symm t = @specializationOrder α t.1 t.2 := by
  rfl

/-- By the Alexandrov correspondence, `P(n)` equals the number of labeled `T₀` topologies on
`Fin n`. -/
theorem posetCount_eq_t0TopologyCount (n : ℕ) : posetCount n = t0TopologyCount n := by
  rw [posetCount_def, t0TopologyCount_def]
  exact Nat.card_congr (partialOrderEquivT0TopologicalSpace (Fin n))

/-- The number of labeled topologies on `Fin n` equals the number of preorders on `Fin n`. -/
theorem topologyCount_eq_natCard_preorder (n : ℕ) :
    topologyCount n = Nat.card (Preorder (Fin n)) := by
  rw [topologyCount_def]
  exact (Nat.card_congr (preorderEquivTopologicalSpace (Fin n))).symm

end Alexandrov

/-! ### Stirling Transform (`eq:stirling`) -/

section StirlingTransform

private def preorderSetoid {n : ℕ} (Q : Preorder (Fin n)) : Setoid (Fin n) where
  r x y := Q.le x y ∧ Q.le y x
  iseqv :=
    { refl := fun x => ⟨Q.le_refl x, Q.le_refl x⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h₁ h₂ => ⟨Q.le_trans _ _ _ h₁.1 h₂.1, Q.le_trans _ _ _ h₂.2 h₁.2⟩ }

private lemma mem_part_preorderFinpartition {n : ℕ} (Q : Preorder (Fin n))
    [DecidableRel (preorderSetoid Q).r] (a b : Fin n) :
    b ∈ (Finpartition.ofSetoid (preorderSetoid Q)).part a ↔ Q.le a b ∧ Q.le b a :=
  Finpartition.mem_part_ofSetoid_iff_rel

private lemma le_of_mem_same_part {n : ℕ} (Q : Preorder (Fin n))
    [DecidableRel (preorderSetoid Q).r] {A : Finset (Fin n)}
    (hA : A ∈ (Finpartition.ofSetoid (preorderSetoid Q)).parts)
    {a₁ a₂ : Fin n} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) : Q.le a₁ a₂ := by
  let P := Finpartition.ofSetoid (preorderSetoid Q)
  have hP₁ : P.part a₁ = A := P.part_eq_of_mem hA ha₁
  have ha₂' : a₂ ∈ P.part a₁ := hP₁ ▸ ha₂
  exact ((mem_part_preorderFinpartition Q a₁ a₂).mp ha₂').1

private lemma finpartition_ext_of_part {α : Type*} [DecidableEq α] {s : Finset α}
    {P₁ P₂ : Finpartition s} (h : ∀ a ∈ s, P₁.part a = P₂.part a) : P₁ = P₂ := by
  refine Finpartition.ext (Finset.ext fun A => ?_)
  constructor
  · intro hA
    obtain ⟨a, ha⟩ := P₁.nonempty_of_mem_parts hA
    have has : a ∈ s := P₁.le hA ha
    have hPa : P₁.part a = A := P₁.part_eq_of_mem hA ha
    rw [← hPa, h a has]
    exact P₂.part_mem.2 has
  · intro hA
    obtain ⟨a, ha⟩ := P₂.nonempty_of_mem_parts hA
    have has : a ∈ s := P₂.le hA ha
    have hPa : P₂.part a = A := P₂.part_eq_of_mem hA ha
    rw [← hPa, ← h a has]
    exact P₁.part_mem.2 has

private lemma sigma_finpartition_ext {n : ℕ} {s : Finset (Fin n)}
    {P₁ P₂ : Finpartition s} {O₁ : PartialOrder P₁.parts} {O₂ : PartialOrder P₂.parts}
    (hP : P₁ = P₂)
    (hO : ∀ A B : P₂.parts, O₁.le ⟨A.1, hP ▸ A.2⟩ ⟨B.1, hP ▸ B.2⟩ ↔ O₂.le A B) :
    (⟨P₁, O₁⟩ : Σ P : Finpartition s, PartialOrder P.parts) = ⟨P₂, O₂⟩ := by
  subst hP
  congr 1
  exact PartialOrder.ext hO

/-- Decomposition of a preorder on `Fin n` into its partition of indifference classes and the
induced partial order on the blocks. -/
noncomputable def preorderEquivSigmaFinpartitionPartialOrder (n : ℕ) :
    Preorder (Fin n) ≃
      Σ P : Finpartition (Finset.univ : Finset (Fin n)), PartialOrder P.parts := by
  classical
  refine
    { toFun := fun Q =>
        let P := Finpartition.ofSetoid (preorderSetoid Q)
        let O : PartialOrder P.parts := mkPartialOrder
          (fun A B => ∀ a ∈ A.1, ∀ b ∈ B.1, Q.le a b)
          (fun A a ha b hb => le_of_mem_same_part Q A.2 ha hb)
          (fun A B C hAB hBC a ha c hc => by
            obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts B.2
            exact Q.le_trans a b c (hAB a ha b hb) (hBC b hb c hc))
          (fun A B hAB hBA => by
            obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts A.2
            obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts B.2
            have hab : Q.le a b := hAB a ha b hb
            have hba : Q.le b a := hBA b hb a ha
            have hbPa : b ∈ P.part a := (mem_part_preorderFinpartition Q a b).mpr ⟨hab, hba⟩
            have hbA : b ∈ A.1 := (P.part_eq_of_mem A.2 ha) ▸ hbPa
            exact Subtype.ext (P.eq_of_mem_parts A.2 B.2 hbA hb))
        ⟨P, O⟩
      invFun := fun ⟨P, O⟩ => mkPreorder
        (fun x y =>
          O.le ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
            ⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩)
        (fun x => O.le_refl _)
        (fun _ _ _ hxy hyz => O.le_trans _ _ _ hxy hyz)
      left_inv := fun Q => by
        refine Preorder.ext fun x y => ?_
        let P := Finpartition.ofSetoid (preorderSetoid Q)
        refine ⟨fun h => h x (P.mem_part (Finset.mem_univ x)) y (P.mem_part (Finset.mem_univ y)),
          fun hxy a ha b hb => ?_⟩
        have hax : Q.le a x := ((mem_part_preorderFinpartition Q x a).mp ha).2
        have hyb : Q.le y b := ((mem_part_preorderFinpartition Q y b).mp hb).1
        exact Q.le_trans a x b hax (Q.le_trans x y b hxy hyb)
      right_inv := fun ⟨P, O⟩ => by
        let Q : Preorder (Fin n) := mkPreorder
          (fun x y =>
            O.le ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
              ⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩)
          (fun x => O.le_refl _)
          (fun _ _ _ hxy hyz => O.le_trans _ _ _ hxy hyz)
        let P' := Finpartition.ofSetoid (preorderSetoid Q)
        have hP : P' = P := finpartition_ext_of_part fun a _ => Finset.ext fun y => by
          rw [mem_part_preorderFinpartition]
          rw [P.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ a)]
          refine ⟨fun ⟨hay, hya⟩ => ?_, fun hya => ?_⟩
          · have heq := O.le_antisymm _ _ hay hya
            exact (congrArg Subtype.val heq).symm
          · have heq : (⟨P.part a, P.part_mem.2 (Finset.mem_univ a)⟩ : P.parts) =
                ⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩ := Subtype.ext hya.symm
            change O.le _ _ ∧ O.le _ _
            rw [heq]
            exact ⟨O.le_refl _, O.le_refl _⟩
        refine sigma_finpartition_ext hP fun A B => ?_
        refine ⟨fun h => ?_, fun h a ha b hb => ?_⟩
        · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts A.2
          obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts B.2
          have hPa : P.part a = A.1 := P.part_eq_of_mem A.2 ha
          have hPb : P.part b = B.1 := P.part_eq_of_mem B.2 hb
          have hAB := h a ha b hb
          change O.le ⟨P.part a, _⟩ ⟨P.part b, _⟩ at hAB
          have hA : (⟨P.part a, P.part_mem.2 (Finset.mem_univ a)⟩ : P.parts) = A :=
            Subtype.ext hPa
          have hB : (⟨P.part b, P.part_mem.2 (Finset.mem_univ b)⟩ : P.parts) = B :=
            Subtype.ext hPb
          rwa [hA, hB] at hAB
        · have hPa : P.part a = A.1 := P.part_eq_of_mem A.2 ha
          have hPb : P.part b = B.1 := P.part_eq_of_mem B.2 hb
          change O.le ⟨P.part a, _⟩ ⟨P.part b, _⟩
          have hA : (⟨P.part a, P.part_mem.2 (Finset.mem_univ a)⟩ : P.parts) = A :=
            Subtype.ext hPa
          have hB : (⟨P.part b, P.part_mem.2 (Finset.mem_univ b)⟩ : P.parts) = B :=
            Subtype.ext hPb
          rwa [hA, hB] }

private noncomputable def partialOrderEquivOfEquiv {α β : Type*} (e : α ≃ β) :
    PartialOrder α ≃ PartialOrder β where
  toFun O := @PartialOrder.lift β α O e.symm e.symm.injective
  invFun O' := @PartialOrder.lift α β O' e e.injective
  left_inv O := PartialOrder.ext fun x y => by
    change O.le (e.symm (e x)) (e.symm (e y)) ↔ O.le x y
    simp
  right_inv O' := PartialOrder.ext fun a b => by
    change O'.le (e (e.symm a)) (e (e.symm b)) ↔ O'.le a b
    simp

/-- The Stirling transform (`eq:stirling`):
`T(n) = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * P(k)`. -/
theorem topologyCount_eq_sum_stirlingSecond (n : ℕ) :
    topologyCount n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * posetCount k := by
  classical
  rw [topologyCount_eq_natCard_preorder]
  rw [Nat.card_congr (preorderEquivSigmaFinpartitionPartialOrder n)]
  have _ : ∀ P : Finpartition (Finset.univ : Finset (Fin n)), Fintype (PartialOrder P.parts) :=
    fun P => instFintypePartialOrder P.parts
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hpartCard (P : Finpartition (Finset.univ : Finset (Fin n))) :
      Fintype.card (PartialOrder P.parts) = posetCount P.parts.card := by
    have hcard : Fintype.card P.parts = P.parts.card := Fintype.card_coe P.parts
    let e : P.parts ≃ Fin P.parts.card := Fintype.equivFinOfCardEq hcard
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (partialOrderEquivOfEquiv e), ← posetCount_def]
  simp_rw [hpartCard]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))),
      P.parts.card ∈ Finset.range (n + 1) := fun P _ => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.1 hP).2]), Finset.sum_const,
    smul_eq_mul, Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]

end StirlingTransform

/-! ### Order Ideals, Antichains, and the Ideal Lattice -/

section IdealsAndAntichains

/-- For any finite poset `Q`, the number of order ideals equals the number of antichains. -/
theorem idealCount_eq_antichainCount (Q : Type*) [PartialOrder Q] [Finite Q] :
    idealCount Q = antichainCount Q := by
  rw [idealCount_def, antichainCount_def]
  exact (Order.Antichain.natCard_eq_natCard_lowerSet Q).symm

/-- The order ideals of a poset `Q`, ordered by inclusion, form a distributive lattice. -/
@[instance_reducible]
noncomputable def idealLattice_distribLattice (Q : Type*) [PartialOrder Q] :
    DistribLattice (LowerSet Q) :=
  inferInstance

end IdealsAndAntichains

/-! ### Permutation Action and Automorphism-Weighted Moments (`eq:moment`) -/

section AutomorphismMoments

/-- Relabeling action of `Equiv.Perm (Fin m)` on labeled partial orders `PartialOrder (Fin m)`. -/
scoped instance instMulActionPermPartialOrder (m : ℕ) :
    MulAction (Equiv.Perm (Fin m)) (PartialOrder (Fin m)) where
  smul σ Q := @PartialOrder.lift (Fin m) (Fin m) Q σ.symm σ.symm.injective
  one_smul Q := PartialOrder.ext fun x y => by exact Iff.rfl
  mul_smul σ τ Q := PartialOrder.ext fun x y => by exact Iff.rfl

/-- Characterization of `≤` in the relabeled partial order `σ • Q`. -/
theorem perm_smul_le_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (Q : PartialOrder (Fin m))
    (x y : Fin m) :
    @LE.le (Fin m) (σ • Q).toLE x y ↔ @LE.le (Fin m) Q.toLE (σ.symm x) (σ.symm y) := by
  rfl

/-- The poset isomorphism setoid coincides with the orbit equivalence relation of `Equiv.Perm`. -/
theorem posetIsoSetoid_rel_iff_orbitRel (m : ℕ) (Q₁ Q₂ : PartialOrder (Fin m)) :
    (posetIsoSetoid m).r Q₁ Q₂ ↔
      (MulAction.orbitRel (Equiv.Perm (Fin m)) (PartialOrder (Fin m))).r Q₁ Q₂ := by
  rw [posetIsoSetoid_rel_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toEquiv.symm, PartialOrder.ext fun x y => ?_⟩
    rw [perm_smul_le_iff]
    exact e.map_rel_iff'
  · rintro ⟨σ, hσ⟩
    refine ⟨{ toEquiv := σ.symm, map_rel_iff' := ?_ }⟩
    intro x y
    have h := congr_arg (fun Q : PartialOrder (Fin m) => @LE.le (Fin m) Q.toLE x y) hσ
    change (@LE.le (Fin m) (σ • Q₂).toLE x y) = (@LE.le (Fin m) Q₁.toLE x y) at h
    rw [perm_smul_le_iff] at h
    exact eq_iff_iff.mp h

/-- The stabilizer of `Q` under `Equiv.Perm (Fin m)` is in bijection with `Aut Q`. -/
def stabilizerEquivOrderIso (m : ℕ) (Q : PartialOrder (Fin m)) :
    MulAction.stabilizer (Equiv.Perm (Fin m)) Q ≃ @OrderIso (Fin m) (Fin m) Q.toLE Q.toLE where
  toFun σ :=
    { toEquiv := σ.1
      map_rel_iff' := fun {a b} => by
        have h := congr_arg
          (fun P : PartialOrder (Fin m) => @LE.le (Fin m) P.toLE (σ.1 a) (σ.1 b)) σ.2
        change @LE.le (Fin m) (σ.1 • Q).toLE (σ.1 a) (σ.1 b) =
          @LE.le (Fin m) Q.toLE (σ.1 a) (σ.1 b) at h
        rw [perm_smul_le_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
        exact (eq_iff_iff.mp h).symm }
  invFun e := ⟨e.toEquiv, PartialOrder.ext fun x y => by
    rw [perm_smul_le_iff]
    have hrel : Q.le (e.toEquiv.symm x) (e.toEquiv.symm y) ↔
        Q.le (e (e.toEquiv.symm x)) (e (e.toEquiv.symm y)) :=
      (e.map_rel_iff' (a := e.toEquiv.symm x) (b := e.toEquiv.symm y)).symm
    change Q.le (e.toEquiv.symm x) (e.toEquiv.symm y) ↔
        Q.le (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) at hrel
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at hrel
    exact hrel⟩
  left_inv σ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv e := RelIso.ext fun _ => rfl

/-- The cardinality of the stabilizer of `Q` equals `autOrder m Q`. -/
theorem card_stabilizer_eq_autOrder (m : ℕ) (Q : PartialOrder (Fin m)) :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin m)) Q) = autOrder m Q := by
  rw [autOrder_def]
  exact Nat.card_congr (stabilizerEquivOrderIso m Q)

private theorem card_orbit_mul_autOrder (m : ℕ) (Q : PartialOrder (Fin m)) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin m)) Q) * autOrder m Q = m.factorial := by
  classical
  have _ : Finite (PartialOrder (Fin m)) := finite_partialOrder (Fin m)
  have _ : Fintype (MulAction.orbit (Equiv.Perm (Fin m)) Q) := Fintype.ofFinite _
  have _ : Fintype (MulAction.stabilizer (Equiv.Perm (Fin m)) Q) := Fintype.ofFinite _
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := Equiv.Perm (Fin m)) Q
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card, ← card_stabilizer_eq_autOrder m Q, Nat.card_eq_fintype_card]
  exact h

/-- `|Aut Q|` divides `m!`. -/
theorem autOrder_dvd_factorial (m : ℕ) (Q : PartialOrder (Fin m)) :
    autOrder m Q ∣ m.factorial :=
  ⟨Nat.card (MulAction.orbit (Equiv.Perm (Fin m)) Q),
    ((mul_comm _ _).trans (card_orbit_mul_autOrder m Q)).symm⟩

/-- The cardinality of the relabeling orbit of `Q` equals `labelingWeight m Q = m! / |Aut Q|`. -/
theorem card_orbit_eq_labelingWeight (m : ℕ) (Q : PartialOrder (Fin m)) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin m)) Q) = labelingWeight m Q := by
  rw [labelingWeight_def, ← card_orbit_mul_autOrder m Q,
    Nat.mul_div_cancel _ (autOrder_pos m Q)]

/-- Orbit-stabilizer product identity: `(m! / |Aut Q|) * |Aut Q| = m!`. -/
theorem labelingWeight_mul_autOrder (m : ℕ) (Q : PartialOrder (Fin m)) :
    labelingWeight m Q * autOrder m Q = m.factorial := by
  rw [← card_orbit_eq_labelingWeight m Q]
  exact card_orbit_mul_autOrder m Q

/-- Moment identity (`eq:moment`): grouping labeled posets by isomorphism class gives
`G(m, k) = ∑ C : PosetClass m, classWeight C * classIdealCount C ^ k`. -/
theorem moment_eq_sum_posetClass (m k : ℕ) [Fintype (PosetClass m)] :
    moment m k = ∑ C : PosetClass m, classWeight C * classIdealCount C ^ k := by
  classical
  rw [moment_eq_sum m k]
  let q : PartialOrder (Fin m) → PosetClass m := Quotient.mk (posetIsoSetoid m)
  have hmaps : ∀ Q ∈ (Finset.univ : Finset (PartialOrder (Fin m))),
      q Q ∈ (Finset.univ : Finset (PosetClass m)) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hconst : ∑ Q ∈ Finset.univ.filter (fun Q => q Q = C), @idealCount (Fin m) Q ^ k =
      ∑ _ ∈ Finset.univ.filter (fun Q => q Q = C), classIdealCount C ^ k :=
    Finset.sum_congr rfl fun Q hQ => by
      have hq : q Q = C := (Finset.mem_filter.1 hQ).2
      rw [← hq, classIdealCount_mk]
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  let Q₀ : PartialOrder (Fin m) := Quotient.out C
  have hQ₀ : q Q₀ = C := Quotient.out_eq C
  have heq : { Q : PartialOrder (Fin m) // q Q = C } ≃
      MulAction.orbit (Equiv.Perm (Fin m)) Q₀ :=
    { toFun := fun ⟨Q, hQ⟩ => ⟨Q, by
        have hrel : (posetIsoSetoid m).r Q Q₀ := Quotient.exact (hQ.trans hQ₀.symm)
        rw [posetIsoSetoid_rel_iff_orbitRel, MulAction.orbitRel_apply] at hrel
        exact hrel⟩
      invFun := fun ⟨Q, hQ⟩ => ⟨Q, by
        have hrel : (posetIsoSetoid m).r Q Q₀ :=
          (posetIsoSetoid_rel_iff_orbitRel m Q Q₀).mpr hQ
        exact (Quotient.sound hrel).trans hQ₀⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcard : (Finset.univ.filter fun Q => q Q = C).card =
      Nat.card (MulAction.orbit (Equiv.Perm (Fin m)) Q₀) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr heq]
  rw [hcard, card_orbit_eq_labelingWeight m Q₀, ← classWeight_mk Q₀]
  change classWeight (q Q₀) = classWeight C
  rw [hQ₀]

/-- At `k = 0`, the moment `G(m, 0)` equals the labeled partial order count `P(m)`. -/
theorem moment_right_zero (m : ℕ) : moment m 0 = posetCount m := by
  classical
  simp [moment_eq_sum, posetCount_def]

/-- Weight checksum (`p19.tex`, Section 3.2): summing `m! / |Aut Q|` over all unlabeled
isomorphism classes `PosetClass m` equals `P(m)`. -/
theorem sum_posetClass_classWeight (m : ℕ) [Fintype (PosetClass m)] :
    ∑ C : PosetClass m, classWeight C = posetCount m := by
  have hm := moment_eq_sum_posetClass m 0
  simp only [pow_zero, mul_one] at hm
  exact hm.symm.trans (moment_right_zero m)

end AutomorphismMoments

/-! ### Exact Small Values -/

section SmallValues

@[instance_reducible]
private noncomputable def uniquePOFin0 : Unique (PartialOrder (Fin 0)) where
  default := Fin.instPartialOrder
  uniq _ := PartialOrder.ext fun x _ => Fin.elim0 x

@[instance_reducible]
private noncomputable def uniquePOFin1 : Unique (PartialOrder (Fin 1)) where
  default := Fin.instPartialOrder
  uniq Q := PartialOrder.ext fun x y => by
    rw [Fin.eq_zero x, Fin.eq_zero y]
    exact ⟨fun _ => Fin.instPartialOrder.le_refl 0, fun _ => Q.le_refl 0⟩

/-- On `Fin 0`, there is a unique partial order: `P(0) = 1`. -/
theorem posetCount_zero : posetCount 0 = 1 := by
  let _ := uniquePOFin0
  rw [posetCount_def, Nat.card_unique]

/-- On `Fin 1`, there is a unique partial order: `P(1) = 1`. -/
theorem posetCount_one : posetCount 1 = 1 := by
  let _ := uniquePOFin1
  rw [posetCount_def, Nat.card_unique]

private lemma decide_eq_bool (b : Bool) [Decidable (b = true)] : decide (b = true) = b := by
  cases b
  · exact decide_eq_false Bool.false_ne_true
  · exact decide_eq_true rfl

private lemma decide_mkPartialOrder_eq_bool {n : ℕ} (r : Fin n → Fin n → Bool)
    (refl : ∀ a, r a a = true)
    (trans : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (antisymm : ∀ a b, r a b = true → r b a = true → a = b) (x y : Fin n)
    [Decidable (@LE.le (Fin n)
      (mkPartialOrder (fun a b => r a b = true) refl trans antisymm).toLE x y)] :
    decide (@LE.le (Fin n)
      (mkPartialOrder (fun a b => r a b = true) refl trans antisymm).toLE x y) = r x y :=
  decide_eq_bool (r x y)

private def rel2 (p : Bool × Bool) (x y : Fin 2) : Bool :=
  match x, y with | 0, 0 => true | 1, 1 => true | 0, 1 => p.1 | 1, 0 => p.2

private lemma rel2_refl : ∀ p : Bool × Bool, ∀ x : Fin 2, rel2 p x x = true := by decide
private lemma rel2_trans : ∀ p : Bool × Bool, !(p.1 && p.2) = true →
    ∀ x y z : Fin 2, rel2 p x y = true → rel2 p y z = true → rel2 p x z = true := by decide
private lemma rel2_antisymm : ∀ p : Bool × Bool, !(p.1 && p.2) = true →
    ∀ x y : Fin 2, rel2 p x y = true → rel2 p y x = true → x = y := by decide

/-- On `Fin 2`, there are exactly `3` labeled partial orders (`P(2) = 3`). -/
theorem posetCount_two : posetCount 2 = 3 := by
  classical
  let e : PartialOrder (Fin 2) ≃ { p : Bool × Bool // !(p.1 && p.2) = true } :=
    { toFun := fun Q => ⟨(decide (Q.le 0 1), decide (Q.le 1 0)), by
        by_cases h01 : Q.le 0 1 <;> by_cases h10 : Q.le 1 0
        · exact absurd (Q.le_antisymm 0 1 h01 h10) (by decide)
        · rw [decide_eq_true h01, decide_eq_false h10]; rfl
        · rw [decide_eq_false h01]; rfl
        · rw [decide_eq_false h01]; rfl⟩
      invFun := fun p => mkPartialOrder (fun x y => rel2 p.1 x y = true)
        (rel2_refl p.1) (rel2_trans p.1 p.2) (rel2_antisymm p.1 p.2)
      left_inv := fun Q => PartialOrder.ext fun x y => by
        rw [mkPartialOrder_le]
        fin_cases x <;> fin_cases y <;> dsimp only [rel2] <;>
          first | exact ⟨fun _ => Q.le_refl _, fun _ => rfl⟩ | exact decide_eq_true_iff
      right_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext <| Prod.ext
        (decide_mkPartialOrder_eq_bool _ _ _ _ 0 1)
        (decide_mkPartialOrder_eq_bool _ _ _ _ 1 0) }
  have hcard : Fintype.card { p : Bool × Bool // !(p.1 && p.2) = true } = 3 := by decide
  rw [posetCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, hcard]

private abbrev BoolSix : Type := Bool × Bool × Bool × Bool × Bool × Bool

private def rel3 (p : BoolSix) (x y : Fin 3) : Bool :=
  match x, y with
  | 0, 0 => true | 1, 1 => true | 2, 2 => true
  | 0, 1 => p.1 | 1, 0 => p.2.1 | 0, 2 => p.2.2.1
  | 2, 0 => p.2.2.2.1 | 1, 2 => p.2.2.2.2.1 | 2, 1 => p.2.2.2.2.2

private def isPO3 (p : BoolSix) : Bool :=
  !(p.1 && p.2.1) && !(p.2.2.1 && p.2.2.2.1) && !(p.2.2.2.2.1 && p.2.2.2.2.2) &&
    (!p.1 || !p.2.2.2.2.1 || p.2.2.1) && (!p.2.2.1 || !p.2.2.2.2.2 || p.1) &&
    (!p.2.1 || !p.2.2.1 || p.2.2.2.2.1) && (!p.2.2.2.2.1 || !p.2.2.2.1 || p.2.1) &&
    (!p.2.2.2.1 || !p.1 || p.2.2.2.2.2) && (!p.2.2.2.2.2 || !p.2.1 || p.2.2.2.1)

private lemma rel3_refl : ∀ p : BoolSix, ∀ x : Fin 3, rel3 p x x = true := by decide
private lemma rel3_trans : ∀ p : BoolSix, isPO3 p = true →
    ∀ x y z : Fin 3, rel3 p x y = true → rel3 p y z = true → rel3 p x z = true := by decide
private lemma rel3_antisymm : ∀ p : BoolSix, isPO3 p = true →
    ∀ x y : Fin 3, rel3 p x y = true → rel3 p y x = true → x = y := by decide

private lemma isPO3_of_po (Q : PartialOrder (Fin 3)) [DecidableRel Q.le] :
    isPO3 (decide (Q.le 0 1), decide (Q.le 1 0), decide (Q.le 0 2),
      decide (Q.le 2 0), decide (Q.le 1 2), decide (Q.le 2 1)) = true := by
  dsimp [isPO3]
  have hanti {a b : Fin 3} (hne : a ≠ b) :
      (!(decide (Q.le a b) && decide (Q.le b a))) = true := by
    by_cases hab : Q.le a b <;> by_cases hba : Q.le b a
    · exact absurd (Q.le_antisymm a b hab hba) hne
    · rw [decide_eq_true hab, decide_eq_false hba]; rfl
    all_goals rw [decide_eq_false hab]; rfl
  have htrans {a b c : Fin 3} :
      ((!decide (Q.le a b)) || (!decide (Q.le b c)) || decide (Q.le a c)) = true := by
    by_cases h1 : Q.le a b <;> by_cases h2 : Q.le b c
    · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true (Q.le_trans a b c h1 h2)]; rfl
    · rw [decide_eq_true h1, decide_eq_false h2]; rfl
    all_goals rw [decide_eq_false h1]; rfl
  rw [hanti (a := 0) (b := 1) (by decide), hanti (a := 0) (b := 2) (by decide),
    hanti (a := 1) (b := 2) (by decide), htrans (a := 0) (b := 1) (c := 2),
    htrans (a := 0) (b := 2) (c := 1), htrans (a := 1) (b := 0) (c := 2),
    htrans (a := 1) (b := 2) (c := 0), htrans (a := 2) (b := 0) (c := 1),
    htrans (a := 2) (b := 1) (c := 0)]
  rfl

/-- On `Fin 3`, there are exactly `19` labeled partial orders (`P(3) = 19`). -/
theorem posetCount_three : posetCount 3 = 19 := by
  classical
  let e : PartialOrder (Fin 3) ≃ { p : BoolSix // isPO3 p = true } :=
    { toFun := fun Q =>
        ⟨(decide (Q.le 0 1), decide (Q.le 1 0), decide (Q.le 0 2),
          decide (Q.le 2 0), decide (Q.le 1 2), decide (Q.le 2 1)), isPO3_of_po Q⟩
      invFun := fun p => mkPartialOrder (fun x y => rel3 p.1 x y = true)
        (rel3_refl p.1) (rel3_trans p.1 p.2) (rel3_antisymm p.1 p.2)
      left_inv := fun Q => PartialOrder.ext fun x y => by
        rw [mkPartialOrder_le]
        fin_cases x <;> fin_cases y <;> dsimp only [rel3] <;>
          first | exact ⟨fun _ => Q.le_refl _, fun _ => rfl⟩ | exact decide_eq_true_iff
      right_inv := fun ⟨⟨_, _, _, _, _, _⟩, _⟩ => Subtype.ext <|
        Prod.ext (decide_mkPartialOrder_eq_bool _ _ _ _ 0 1) <|
        Prod.ext (decide_mkPartialOrder_eq_bool _ _ _ _ 1 0) <|
        Prod.ext (decide_mkPartialOrder_eq_bool _ _ _ _ 0 2) <|
        Prod.ext (decide_mkPartialOrder_eq_bool _ _ _ _ 2 0) <|
        Prod.ext (decide_mkPartialOrder_eq_bool _ _ _ _ 1 2)
          (decide_mkPartialOrder_eq_bool _ _ _ _ 2 1) }
  have hcard : Fintype.card { p : BoolSix // isPO3 p = true } = 19 := by decide
  rw [posetCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, hcard]

/-- `T(0) = 1`. -/
theorem topologyCount_zero : topologyCount 0 = 1 := by
  rw [topologyCount_eq_sum_stirlingSecond, Finset.sum_range_one, Nat.stirlingSecond_zero,
    posetCount_zero]

/-- `T(1) = 1`. -/
theorem topologyCount_one : topologyCount 1 = 1 := by
  rw [topologyCount_eq_sum_stirlingSecond, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self, posetCount_one]
  norm_num

/-- `T(2) = 4`. -/
theorem topologyCount_two : topologyCount 2 = 4 := by
  rw [topologyCount_eq_sum_stirlingSecond, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_one_right,
    Nat.stirlingSecond_self, posetCount_one, posetCount_two]
  norm_num

/-- `T(3) = 29`. -/
theorem topologyCount_three : topologyCount 3 = 29 := by
  rw [topologyCount_eq_sum_stirlingSecond, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.stirlingSecond_succ_zero,
    Nat.stirlingSecond_one_right, Nat.stirlingSecond_succ_self_left, Nat.stirlingSecond_self,
    posetCount_one, posetCount_two, posetCount_three]
  norm_num

/-- `G(0, k) = 1` for every `k : ℕ`. -/
theorem moment_zero (k : ℕ) : moment 0 k = 1 := by
  classical
  let _ := uniquePOFin0
  rw [moment_eq_sum, Finset.univ_unique, Finset.sum_singleton]
  let Q₀ : PartialOrder (Fin 0) := default
  have _ : Nonempty (@LowerSet (Fin 0) Q₀.toLE) := ⟨⊥⟩
  have _ : Subsingleton (@LowerSet (Fin 0) Q₀.toLE) :=
    ⟨fun _ _ => SetLike.coe_injective
      ((Set.eq_empty_of_forall_notMem fun x _ => Fin.elim0 x).trans
        (Set.eq_empty_of_forall_notMem fun x _ => Fin.elim0 x).symm)⟩
  change @idealCount (Fin 0) Q₀ ^ k = 1
  rw [idealCount_def, Nat.card_unique, one_pow]

/-- `G(1, k) = 2 ^ k` for every `k : ℕ`. -/
theorem moment_one (k : ℕ) : moment 1 k = 2 ^ k := by
  classical
  let _ := uniquePOFin1
  rw [moment_eq_sum, Finset.univ_unique, Finset.sum_singleton]
  let Q₀ : PartialOrder (Fin 1) := default
  let e : @LowerSet (Fin 1) Q₀.toLE ≃ Bool :=
    { toFun := fun I => decide ((0 : Fin 1) ∈ (I : Set (Fin 1)))
      invFun := fun b => if b then ⊤ else ⊥
      left_inv := fun I => SetLike.coe_injective <| Set.ext fun x => by
        rw [Fin.eq_zero x]
        by_cases h : (0 : Fin 1) ∈ (I : Set (Fin 1)) <;> simp [h]
      right_inv := fun b => by cases b <;> simp }
  change @idealCount (Fin 1) Q₀ ^ k = 2 ^ k
  rw [idealCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

end SmallValues

end

end Papers.arxiv_2606_31526
