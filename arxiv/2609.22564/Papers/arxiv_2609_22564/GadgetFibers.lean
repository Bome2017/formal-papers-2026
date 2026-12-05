module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, "Generating Dicke State
   Graphs", arXiv:2609.22564 (v1), https://arxiv.org/abs/2609.22564. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.DickeState
public import Papers.arxiv_2609_22564.CoreGadget
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Coincidence Fibers, Excitation Weight Conservation, and Coincidence Counting

This module establishes the fiber equivalences and weight/count theorems for the
$\texttt{G}(a, b, \sigma)$ gadget family:
1. Sink and source fiber equivalences (`gadgetSinkFiberEquiv`, `gadgetSourceFiberEquiv`)
   identifying all coincidences of `dickeGadgetGraph A B σ` registering a fixed signal subset
   `S_sig : Finset A`.
2. Excitation weight and spectator vacuum theorem (`dickeGadgetGraph_ncard_registeredSet_eq`,
   `dickeGadgetGraph_bitWeight_registeredWord_eq`, `dickeGadgetGraph_postSelectedState_support`,
   `dickeGadgetGraph_postSelectedState_eq_sum_weight`): every coincidence registers
   `targetWeight a b σ` excitations on the signal paths and vacuum on all spectator paths.
3. Coincidence count formula `M(a, b) = a! / ((a - b) / 2)!` (`card_gadgetCoincidence`,
   `card_gadgetCoincidence_eq_div`), independent of `σ`.

## Main declarations

- `Papers.arxiv_2609_22564.gadgetSinkFiberEquiv`,
  `Papers.arxiv_2609_22564.gadgetSourceFiberEquiv`: canonical bijections classifying all
  coincidences realizing a given excited signal subset `S_sig` in `sink` and `source` modes.
- `Papers.arxiv_2609_22564.dickeGadgetGraph_registeredSet_subset_inl`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_ncard_registeredSet_eq`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_bitWeight_registeredWord_eq`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_postSelectedState_support`,
  `Papers.arxiv_2609_22564.dickeGadgetGraph_postSelectedState_eq_sum_weight`: excitation
  weight conservation and spectator vacuum support characterization.
- `Papers.arxiv_2609_22564.card_gadgetCoincidence`,
  `Papers.arxiv_2609_22564.card_gadgetCoincidence_eq_div`: total coincidence count of
  `dickeGadgetGraph A B σ`.

## Source correspondence

- `main.tex` (`arXiv:2609.22564v1`, Sections 3--4):
  - : `dickeGadgetGraph_registeredSet_subset_inl`,
    `dickeGadgetGraph_ncard_registeredSet_eq`, `dickeGadgetGraph_bitWeight_registeredWord_eq`,
    `dickeGadgetGraph_postSelectedState_support`, `dickeGadgetGraph_postSelectedState_eq_sum_weight`
  -  (fiber equivalences): `gadgetSinkFiberEquiv`, `gadgetSourceFiberEquiv`
  -  (first equality): `card_gadgetCoincidence`, `card_gadgetCoincidence_eq_div`

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2609_22564

/-! ### Coincidence Fibers at Fixed Signal Excitation Pattern -/

private def conjEquiv {α₁ α₂ β₁ β₂ : Type*} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    (α₁ ≃ β₁) ≃ (α₂ ≃ β₂) where
  toFun f := e₁.symm.trans (f.trans e₂)
  invFun g := e₁.trans (g.trans e₂.symm)
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp

private noncomputable def nestedSubtypeEquiv {A : Type*} {P₁ : A → Prop}
    {P₂ : {a : A // P₁ a} → Prop} {Q : A → Prop}
    (h : ∀ a : A, (∃ h₁ : P₁ a, P₂ ⟨a, h₁⟩) ↔ Q a) :
    {x : {a : A // P₁ a} // P₂ x} ≃ {a : A // Q a} where
  toFun x := ⟨x.1.1, (h x.1.1).mp ⟨x.1.2, x.2⟩⟩
  invFun y := ⟨⟨y.1, ((h y.1).mpr y.2).choose⟩, ((h y.1).mpr y.2).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sigma_canonical_ext {A B : Type*} {φ₁ φ₂ : B ↪ A} (hφ : φ₁ = φ₂)
    {S₁ : Finset {i : A // i ∉ Set.range φ₁}} {S₂ : Finset {i : A // i ∉ Set.range φ₂}}
    (hS : Subtype.val '' (S₁ : Set {i : A // i ∉ Set.range φ₁}) =
      Subtype.val '' (S₂ : Set {i : A // i ∉ Set.range φ₂}))
    (f₁ : S₁ ≃ {x : {i : A // i ∉ Set.range φ₁} // x ∉ S₁})
    (f₂ : S₂ ≃ {x : {i : A // i ∉ Set.range φ₂} // x ∉ S₂})
    (hf : ∀ u : S₁, (f₁ u).1.1 =
      (f₂ ⟨⟨u.1.1, hφ ▸ u.1.2⟩, by
        rcases (hS ▸ ⟨u.1, u.2, rfl⟩ :
          u.1.1 ∈ Subtype.val '' (S₂ : Set {i : A // i ∉ Set.range φ₂})) with ⟨x, hx, hxu⟩
        exact (Subtype.ext hxu.symm :
          (⟨u.1.1, hφ ▸ u.1.2⟩ : {i : A // i ∉ Set.range φ₂}) = x) ▸ hx⟩).1.1) :
    (⟨φ₁, S₁, f₁⟩ : Σ φ : B ↪ A, Σ S : Finset {i : A // i ∉ Set.range φ},
      (S ≃ {x : {i : A // i ∉ Set.range φ} // x ∉ S})) = ⟨φ₂, S₂, f₂⟩ := by
  subst hφ
  have hS' : S₁ = S₂ := by
    ext ⟨a, ha⟩
    have hmem := Set.ext_iff.mp hS a
    simp only [Set.mem_image, Finset.mem_coe, Subtype.exists, exists_and_right,
      exists_eq_right] at hmem
    exact ⟨fun h ↦ (hmem.mp ⟨ha, h⟩).2, fun h ↦ (hmem.mpr ⟨ha, h⟩).2⟩
  subst hS'; congr 1; congr 1; ext u; exact hf u

private noncomputable def fiberOfCanonicalEquiv {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (σ : GadgetMode) (S_sig : Finset A) :
    {M : (dickeGadgetGraph A B σ).Coincidence //
      (dickeGadgetGraph A B σ).registeredSet M = Sum.inl '' (S_sig : Set A)} ≃
      {p : Σ φ : B ↪ A, Σ S : Finset {i : A // i ∉ Set.range φ},
          (S ≃ {x : {i : A // i ∉ Set.range φ} // x ∉ S}) //
        (match σ with
        | .sink => Subtype.val '' (p.2.1 : Set {i : A // i ∉ Set.range p.1})
        | .source => Set.range p.1 ∪
            Subtype.val '' (p.2.1 : Set {i : A // i ∉ Set.range p.1})) = (S_sig : Set A)} :=
  Equiv.subtypeEquiv (gadgetCanonicalEquiv A B σ) fun M ↦ by
    obtain ⟨p, rfl⟩ := (gadgetCanonicalEquiv A B σ).symm.surjective M
    rw [Equiv.apply_symm_apply, registeredSet_gadgetCanonicalEquiv_symm]
    cases σ <;> exact (Set.image_injective.mpr Sum.inl_injective).eq_iff

private noncomputable def sinkFiberEquivOfPred {A B : Type*} (S_sig : Finset A)
    (φ : B ↪ A) (S : Finset {i : A // i ∉ Set.range φ})
    (hmemS : ∀ a : A, (∃ h : a ∉ Set.range φ, ⟨a, h⟩ ∈ S) ↔ a ∈ S_sig) :
    Σ ψ : B ↪ {i : A // i ∉ S_sig},
      (S ≃ {x : {i : A // i ∉ Set.range φ} // x ∉ S}) ≃
        (S_sig ≃ {x : {i : A // i ∉ S_sig} // x ∉ Set.range ψ}) :=
  let ψ : B ↪ {i : A // i ∉ S_sig} :=
    ⟨fun v ↦ ⟨φ v, fun hv ↦ ((hmemS (φ v)).mpr hv).1 ⟨v, rfl⟩⟩,
      fun _ _ h ↦ φ.injective (Subtype.mk.inj h)⟩
  let eT₁ : {x : {i : A // i ∉ Set.range φ} // x ∉ S} ≃
      {a : A // a ∉ Set.range φ ∧ a ∉ S_sig} :=
    nestedSubtypeEquiv (Q := fun a ↦ a ∉ Set.range φ ∧ a ∉ S_sig) fun a ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ha ↦ h2 ((hmemS a).mpr ha).2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h1, fun ha ↦ h2 ((hmemS a).mp ⟨h1, ha⟩)⟩⟩
  let eT₂ : {x : {i : A // i ∉ S_sig} // x ∉ Set.range ψ} ≃
      {a : A // a ∉ Set.range φ ∧ a ∉ S_sig} :=
    nestedSubtypeEquiv (P₁ := fun a ↦ a ∉ S_sig) (P₂ := fun x ↦ x ∉ Set.range ψ)
      (Q := fun a ↦ a ∉ Set.range φ ∧ a ∉ S_sig) fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨fun ⟨v, hv⟩ ↦ h2 ⟨v, Subtype.ext hv⟩, h1⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h2, fun ⟨v, hv⟩ ↦ h1 ⟨v, congrArg Subtype.val hv⟩⟩⟩
  ⟨ψ, conjEquiv (nestedSubtypeEquiv hmemS) (eT₁.trans eT₂.symm)⟩

private def sinkInvS {A B : Type*} (S_sig : Finset A) (ψ : B ↪ {i : A // i ∉ S_sig}) :
    Finset {i : A // i ∉ Set.range (ψ.trans (Function.Embedding.subtype _))} :=
  (Finset.univ : Finset S_sig).map
    ⟨fun i : S_sig ↦ ⟨i.1, fun ⟨v, hv⟩ ↦ (ψ v).2 (by
      change (ψ v).1 = i.1 at hv
      exact hv ▸ i.2)⟩,
     fun (i₁ i₂ : S_sig) h ↦ by
       have hval : i₁.1 = i₂.1 := congrArg
         (Subtype.val : {a : A // a ∉ Set.range (ψ.trans (Function.Embedding.subtype _))} → A) h
       exact Subtype.ext hval⟩

private lemma mem_sinkInvS_iff {A B : Type*} (S_sig : Finset A)
    (ψ : B ↪ {i : A // i ∉ S_sig}) (a : A) :
    (∃ h : a ∉ Set.range (ψ.trans (Function.Embedding.subtype _)),
      ⟨a, h⟩ ∈ sinkInvS S_sig ψ) ↔ a ∈ S_sig := by
  dsimp only [sinkInvS]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hia : i.1 = a := congrArg Subtype.val hi
    exact hia ▸ i.2
  · intro ha
    refine ⟨fun ⟨v, hv⟩ ↦ (ψ v).2 (by change (ψ v).1 = a at hv; exact hv ▸ ha), ?_⟩
    exact Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩

private lemma val_image_sinkInvS {A B : Type*} (S_sig : Finset A)
    (ψ : B ↪ {i : A // i ∉ S_sig}) :
    Subtype.val '' (sinkInvS S_sig ψ :
      Set {i : A // i ∉ Set.range (ψ.trans (Function.Embedding.subtype _))}) =
      (S_sig : Set A) := by
  ext a
  simpa only [Set.mem_image, Finset.mem_coe, Subtype.exists, exists_and_right,
    exists_eq_right] using mem_sinkInvS_iff S_sig ψ a

/-- Fiber equivalence in `sink` mode: coincidences of `dickeGadgetGraph A B .sink` registering
excited signal set `Sum.inl '' (S_sig : Set A)` correspond bijectively to pairs `⟨ψ, g⟩` where
`ψ : B ↪ {i : A // i ∉ S_sig}` assigns spectators to unexcited signal paths and
`g : S_sig ≃ {x : {i : A // i ∉ S_sig} // x ∉ Set.range ψ}` pairs excited signal paths with the
remaining unexcited signal paths. -/
noncomputable def gadgetSinkFiberEquiv (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] (S_sig : Finset A) :
    {M : (dickeGadgetGraph A B .sink).Coincidence //
      (dickeGadgetGraph A B .sink).registeredSet M = Sum.inl '' (S_sig : Set A)} ≃
      Σ ψ : B ↪ {i : A // i ∉ S_sig},
        (S_sig ≃ {x : {i : A // i ∉ S_sig} // x ∉ Set.range ψ}) :=
  (fiberOfCanonicalEquiv .sink S_sig).trans
  { toFun := fun ⟨⟨φ, S, f⟩, hp⟩ ↦
      let res := sinkFiberEquivOfPred S_sig φ S fun a ↦ by
        rw [← Finset.mem_coe, ← hp]; simp [Set.mem_image]
      ⟨res.1, res.2 f⟩
    invFun := fun ⟨ψ, g⟩ ↦
      let φ : B ↪ A := ψ.trans (Function.Embedding.subtype _)
      let S := sinkInvS S_sig ψ
      let res := sinkFiberEquivOfPred S_sig φ S (mem_sinkInvS_iff S_sig ψ)
      ⟨⟨φ, S, res.2.symm ((rfl : res.1 = ψ) ▸ g)⟩, val_image_sinkInvS S_sig ψ⟩
    left_inv := fun ⟨⟨φ, S, f⟩, hp⟩ ↦ by
      dsimp only
      have hφ : (sinkFiberEquivOfPred S_sig φ S (fun a ↦ by
          rw [← Finset.mem_coe, ← hp]; simp [Set.mem_image])).1.trans
          (Function.Embedding.subtype _) = φ := by
        ext v; rfl
      refine Subtype.ext (sigma_canonical_ext hφ ?_ _ f fun _ ↦ rfl)
      dsimp only at hp
      exact (val_image_sinkInvS S_sig _).trans hp.symm
    right_inv := fun ⟨ψ, g⟩ ↦ by
      refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun _ ↦ ?_))
      exact Subtype.ext (Subtype.ext rfl) }

private noncomputable def sourceFiberEquivOfPred {A B : Type*} (S_sig : Finset A)
    (φ : B ↪ A) (S : Finset {i : A // i ∉ Set.range φ})
    (hmemSig : ∀ a : A,
      a ∈ Set.range φ ∨ (∃ h : a ∉ Set.range φ, ⟨a, h⟩ ∈ S) ↔ a ∈ S_sig) :
    Σ ψ : B ↪ S_sig,
      (S ≃ {x : {i : A // i ∉ Set.range φ} // x ∉ S}) ≃
        ({x : S_sig // x ∉ Set.range ψ} ≃ {i : A // i ∉ S_sig}) :=
  let ψ : B ↪ S_sig :=
    ⟨fun v ↦ ⟨φ v, (hmemSig (φ v)).mp (Or.inl ⟨v, rfl⟩)⟩,
      fun _ _ h ↦ φ.injective (Subtype.mk.inj h)⟩
  let eS₁ : S ≃ {a : A // a ∈ S_sig ∧ a ∉ Set.range φ} :=
    nestedSubtypeEquiv (Q := fun a ↦ a ∈ S_sig ∧ a ∉ Set.range φ) fun a ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨(hmemSig a).mp (Or.inr ⟨h1, h2⟩), h1⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h2, by
         rcases (hmemSig a).mpr h1 with h | ⟨_, h⟩
         · exact False.elim (h2 h)
         · exact h⟩⟩
  let eS₂ : {x : S_sig // x ∉ Set.range ψ} ≃ {a : A // a ∈ S_sig ∧ a ∉ Set.range φ} :=
    nestedSubtypeEquiv (P₁ := fun a ↦ a ∈ S_sig) (P₂ := fun x ↦ x ∉ Set.range ψ)
      (Q := fun a ↦ a ∈ S_sig ∧ a ∉ Set.range φ) fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨v, hv⟩ ↦ h2 ⟨v, Subtype.ext hv⟩⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨v, hv⟩ ↦ h2 ⟨v, congrArg Subtype.val hv⟩⟩⟩
  let eT : {x : {i : A // i ∉ Set.range φ} // x ∉ S} ≃ {i : A // i ∉ S_sig} :=
    nestedSubtypeEquiv fun a ↦
      ⟨fun ⟨h1, h2⟩ ha ↦ by
        rcases (hmemSig a).mpr ha with h | ⟨_, h⟩ <;> [exact h1 h; exact h2 h],
       fun ha ↦ ⟨fun h ↦ ha ((hmemSig a).mp (Or.inl h)),
         fun h ↦ ha ((hmemSig a).mp (Or.inr ⟨_, h⟩))⟩⟩
  ⟨ψ, conjEquiv (eS₁.trans eS₂.symm) eT⟩

private noncomputable def sourceInvS {A B : Type*} (S_sig : Finset A)
    (ψ : B ↪ S_sig) :
    Finset {i : A // i ∉ Set.range (ψ.trans (Function.Embedding.subtype _))} := by
  classical
  let φ : B ↪ A := ψ.trans (Function.Embedding.subtype _)
  let U : Finset S_sig := Finset.univ.filter fun x : S_sig ↦ x ∉ Set.range ψ
  exact U.attach.map
    ⟨fun x : {y : S_sig // y ∈ U} ↦ ⟨x.1.1, fun ⟨v, hv⟩ ↦ by
      change (ψ v).1 = x.1.1 at hv
      exact (Finset.mem_filter.mp x.2).2 ⟨v, Subtype.ext hv⟩⟩,
     fun (x₁ x₂ : {y : S_sig // y ∈ U}) h ↦ by
       have hval : x₁.1.1 = x₂.1.1 := congrArg
         (Subtype.val : {i : A // i ∉ Set.range φ} → A) h
       exact Subtype.ext (Subtype.ext hval)⟩

private lemma mem_sourceInvS_iff {A B : Type*} (S_sig : Finset A) (ψ : B ↪ S_sig) (a : A) :
    (∃ h : a ∉ Set.range (ψ.trans (Function.Embedding.subtype _)),
      ⟨a, h⟩ ∈ sourceInvS S_sig ψ) ↔
      a ∉ Set.range (ψ.trans (Function.Embedding.subtype _)) ∧ a ∈ S_sig := by
  classical
  dsimp only [sourceInvS]
  constructor
  · rintro ⟨haφ, hmem⟩
    obtain ⟨x, _, hxa⟩ := Finset.mem_map.mp hmem
    have hxa' : x.1.1 = a := congrArg Subtype.val hxa
    exact ⟨haφ, hxa' ▸ x.1.2⟩
  · rintro ⟨haφ, haSig⟩
    refine ⟨haφ, Finset.mem_map.mpr
      ⟨⟨⟨a, haSig⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun ⟨v, hv⟩ ↦ haφ ⟨v, congrArg Subtype.val hv⟩⟩⟩,
       Finset.mem_attach _ _, rfl⟩⟩

private lemma mem_range_or_sourceInvS_iff {A B : Type*} (S_sig : Finset A) (ψ : B ↪ S_sig)
    (a : A) :
    a ∈ Set.range (ψ.trans (Function.Embedding.subtype _)) ∨
      (∃ h : a ∉ Set.range (ψ.trans (Function.Embedding.subtype _)),
        ⟨a, h⟩ ∈ sourceInvS S_sig ψ) ↔ a ∈ S_sig := by
  rw [mem_sourceInvS_iff]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨_, ha⟩)
    · exact (ψ v).2
    · exact ha
  · intro ha
    by_cases h : a ∈ Set.range (ψ.trans (Function.Embedding.subtype _))
    · exact Or.inl h
    · exact Or.inr ⟨h, ha⟩

private lemma union_val_image_sourceInvS {A B : Type*} (S_sig : Finset A) (ψ : B ↪ S_sig) :
    Set.range (ψ.trans (Function.Embedding.subtype _)) ∪
      Subtype.val '' (sourceInvS S_sig ψ :
        Set {i : A // i ∉ Set.range (ψ.trans (Function.Embedding.subtype _))}) =
      (S_sig : Set A) := by
  ext a
  simpa only [Set.mem_union, Set.mem_image, Finset.mem_coe, Subtype.exists, exists_and_right,
    exists_eq_right] using mem_range_or_sourceInvS_iff S_sig ψ a

/-- Fiber equivalence in `source` mode: coincidences of `dickeGadgetGraph A B .source` registering
excited signal set `Sum.inl '' (S_sig : Set A)` correspond bijectively to pairs `⟨ψ, g⟩` where
`ψ : B ↪ S_sig` assigns spectators to excited signal paths and
`g : {x : S_sig // x ∉ Set.range ψ} ≃ {i : A // i ∉ S_sig}` pairs the remaining excited signal
paths with the unexcited signal paths. -/
noncomputable def gadgetSourceFiberEquiv (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] (S_sig : Finset A) :
    {M : (dickeGadgetGraph A B .source).Coincidence //
      (dickeGadgetGraph A B .source).registeredSet M = Sum.inl '' (S_sig : Set A)} ≃
      Σ ψ : B ↪ S_sig, ({x : S_sig // x ∉ Set.range ψ} ≃ {i : A // i ∉ S_sig}) :=
  (fiberOfCanonicalEquiv .source S_sig).trans
  { toFun := fun ⟨⟨φ, S, f⟩, hp⟩ ↦
      let res := sourceFiberEquivOfPred S_sig φ S fun a ↦ by
        rw [← Finset.mem_coe, ← hp]; simp [Set.mem_image]
      ⟨res.1, res.2 f⟩
    invFun := fun ⟨ψ, g⟩ ↦
      let φ : B ↪ A := ψ.trans (Function.Embedding.subtype _)
      let S := sourceInvS S_sig ψ
      let res := sourceFiberEquivOfPred S_sig φ S (mem_range_or_sourceInvS_iff S_sig ψ)
      ⟨⟨φ, S, res.2.symm ((rfl : res.1 = ψ) ▸ g)⟩, union_val_image_sourceInvS S_sig ψ⟩
    left_inv := fun ⟨⟨φ, S, f⟩, hp⟩ ↦ by
      dsimp only
      have hφ : (sourceFiberEquivOfPred S_sig φ S (fun a ↦ by
          rw [← Finset.mem_coe, ← hp]; simp [Set.mem_image])).1.trans
          (Function.Embedding.subtype _) = φ := by
        ext v; rfl
      refine Subtype.ext (sigma_canonical_ext hφ ?_ _ f fun _ ↦ rfl)
      ext a
      simp only [Set.mem_image, Finset.mem_coe, Subtype.exists, exists_and_right,
        exists_eq_right]
      rw [mem_sourceInvS_iff, hφ]
      dsimp only at hp
      have h1 := Set.ext_iff.mp hp a
      simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Subtype.exists,
        exists_and_right, exists_eq_right] at h1
      exact ⟨fun ⟨h1a, h2a⟩ ↦ (h1.mpr h2a).elim (fun h ↦ False.elim (h1a h)) id,
        fun ⟨h1a, h2a⟩ ↦ ⟨h1a, h1.mp (Or.inr ⟨h1a, h2a⟩)⟩⟩
    right_inv := fun ⟨ψ, g⟩ ↦ by
      refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun _ ↦ ?_))
      exact Subtype.ext rfl }

/-! ### Excitation Weight and Spectator Vacuum Theorem -/

/-- Every registered excitation of `dickeGadgetGraph A B σ` lies in the signal block `A`. -/
theorem dickeGadgetGraph_registeredSet_subset_inl (A B : Type*) (σ : GadgetMode)
    (M : (dickeGadgetGraph A B σ).Coincidence) :
    (dickeGadgetGraph A B σ).registeredSet M ⊆ Sum.inl '' Set.univ := by
  rintro (i | v) hv
  · exact ⟨i, Set.mem_univ i, rfl⟩
  · exact False.elim (dickeGadgetGraph_spectator_notMem_registeredSet A B σ M v hv)

/-- Excitation weight conservation: when `|A| = a`, `|B| = b`, `b ≤ a`, and `a ≡ b [MOD 2]`,
every coincidence `M` of `dickeGadgetGraph A B σ` registers `targetWeight a b σ` excitations. -/
theorem dickeGadgetGraph_ncard_registeredSet_eq (A B : Type*) [Fintype A] [Fintype B]
    (σ : GadgetMode) {a b : ℕ} (hA : Fintype.card A = a) (hB : Fintype.card B = b)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) (M : (dickeGadgetGraph A B σ).Coincidence) :
    ((dickeGadgetGraph A B σ).registeredSet M).ncard = targetWeight a b σ := by
  classical
  have hmod : a % 2 = b % 2 := hab
  obtain ⟨⟨φ, S, f⟩, rfl⟩ := (gadgetCanonicalEquiv A B σ).symm.surjective M
  have hrange_card : (Set.range φ).ncard = b := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ φ.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, hB]
  have hrem_card : Fintype.card {i : A // i ∉ Set.range φ} = a - b := by
    rw [Fintype.card_subtype_compl, hA, Set.card_range_of_injective φ.injective, hB]
  have hS_eq : S.card = Fintype.card {i : A // i ∉ Set.range φ} - S.card := by
    simpa [Fintype.card_coe, Fintype.card_subtype_compl] using Fintype.card_congr f
  have hS_le : S.card ≤ a - b := hrem_card ▸ S.card_le_univ
  have hS_card : S.card = (a - b) / 2 := by omega
  have hS_ncard : (Subtype.val '' (S : Set {i : A // i ∉ Set.range φ})).ncard = S.card := by
    rw [Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_coe_finset]
  rw [registeredSet_gadgetCanonicalEquiv_symm]
  cases σ
  · rw [Set.ncard_image_of_injective _ Sum.inl_injective, hS_ncard, hS_card, targetWeight_sink]
  · have hdisj : Disjoint (Set.range φ) (Subtype.val '' (S : Set {i : A // i ∉ Set.range φ})) :=
      Set.disjoint_left.mpr fun _ ⟨v, hv⟩ ⟨x, _, hx⟩ ↦ x.2 ⟨v, hv.trans hx.symm⟩
    rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hrange_card, hS_ncard, hS_card,
      targetWeight_source]
    omega

/-- Bitstring weight conservation: when `|A| = a`, `|B| = b`, `b ≤ a`, and `a ≡ b [MOD 2]`,
every coincidence `M` of `dickeGadgetGraph A B σ` produces a bitstring of Hamming weight
`targetWeight a b σ`. -/
theorem dickeGadgetGraph_bitWeight_registeredWord_eq (A B : Type*) [Fintype A] [Fintype B]
    (σ : GadgetMode) {a b n : ℕ} (hA : Fintype.card A = a) (hB : Fintype.card B = b)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2])
    (eV : V((dickeGadgetGraph A B σ).graph) ≃ Fin n)
    (M : (dickeGadgetGraph A B σ).Coincidence) :
    QuantumInformation.bitWeight ((dickeGadgetGraph A B σ).registeredWord eV M) =
      targetWeight a b σ := by
  classical
  rw [QuantumInformation.bitWeight_def,
    (dickeGadgetGraph A B σ).wordWeight_registeredWord_eq_sum_excitationYield eV M,
    ← (dickeGadgetGraph A B σ).ncard_registeredSet_eq_sum_excitationYield M]
  exact dickeGadgetGraph_ncard_registeredSet_eq A B σ hA hB hb hab M

/-- Support characterization for the post-selected state of `dickeGadgetGraph (Fin a) (Fin b) σ`:
every computational basis bitstring `z : Fin (a + b) → Bool` with nonzero amplitude has Hamming
weight `targetWeight a b σ` on the `a` signal bits and `false` (vacuum) on all `b` spectator
bits. -/
theorem dickeGadgetGraph_postSelectedState_support (a b : ℕ) (σ : GadgetMode)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) (z : Fin (a + b) → Bool)
    (hz : ((dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState
      (gadgetVertexEquiv a b)).ofLp z ≠ 0) :
    QuantumInformation.bitWeight (fun i : Fin a ↦ z (Fin.castAdd b i)) = targetWeight a b σ ∧
      ∀ j : Fin b, z (Fin.natAdd a j) = false := by
  rw [ExperimentGraph.postSelectedState_apply, Nat.cast_ne_zero,
    ExperimentGraph.multiplicity_def, ← Nat.pos_iff_ne_zero, Finset.card_pos] at hz
  obtain ⟨M, hM⟩ := hz
  rcases Finset.mem_filter.mp hM with ⟨_, rfl⟩
  have hspec : ∀ j : Fin b,
      (dickeGadgetGraph (Fin a) (Fin b) σ).registeredWord (gadgetVertexEquiv a b) M
        (Fin.natAdd a j) = false := fun j ↦ by
    rw [ExperimentGraph.registeredWord_apply, gadgetVertexEquiv_symm_natAdd,
      ExperimentGraph.registeredBits_eq_false_iff]
    exact dickeGadgetGraph_spectator_notMem_registeredSet (Fin a) (Fin b) σ M j
  refine ⟨?_, hspec⟩
  have hwt := dickeGadgetGraph_bitWeight_registeredWord_eq (Fin a) (Fin b) σ
    (Fintype.card_fin a) (Fintype.card_fin b) hb hab (gadgetVertexEquiv a b) M
  rw [QuantumInformation.bitWeight_eq_add_castAdd_natAdd] at hwt
  rw [show (fun j : Fin b ↦ (dickeGadgetGraph (Fin a) (Fin b) σ).registeredWord
    (gadgetVertexEquiv a b) M (Fin.natAdd a j)) = fun _ ↦ false from funext hspec,
    QuantumInformation.bitWeight_zero, add_zero] at hwt
  exact hwt

/-- State-sum support expansion for `dickeGadgetGraph (Fin a) (Fin b) σ`: the post-selected
state is supported exclusively on the `targetWeight a b σ` excitation sector of the `a` signal
qubits tensored with the `b`-qubit spectator vacuum state $|0\rangle^{\otimes b}$. -/
theorem dickeGadgetGraph_postSelectedState_eq_sum_weight (a b : ℕ) (σ : GadgetMode)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    (dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState (gadgetVertexEquiv a b) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin a → Bool ↦
          QuantumInformation.bitWeight x = targetWeight a b σ),
        ((dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b)
            (Fin.append x (fun _ : Fin b ↦ false)) : ℂ) •
          QuantumInformation.qubitTensor (QuantumInformation.ket x)
            (QuantumInformation.ket (fun _ : Fin b ↦ false)) := by
  classical
  let eApp : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) :=
    ⟨fun p ↦ Fin.append p.1 p.2,
     fun z ↦ (fun i ↦ z (Fin.castAdd b i), fun j ↦ z (Fin.natAdd a j)),
     fun ⟨x, y⟩ ↦ Prod.ext (funext (Fin.append_left x y)) (funext (Fin.append_right x y)),
     fun z ↦ funext (Fin.addCases (fun i ↦ Fin.append_left _ _ i)
       (fun j ↦ Fin.append_right _ _ j))⟩
  rw [ExperimentGraph.postSelectedState_eq_sum_multiplicity,
    ← Fintype.sum_equiv eApp
      (fun p : (Fin a → Bool) × (Fin b → Bool) ↦
        ((dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b)
          (Fin.append p.1 p.2) : ℂ) •
          QuantumInformation.ket (Fin.append p.1 p.2))
      (fun z : Fin (a + b) → Bool ↦
        ((dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b) z : ℂ) •
          QuantumInformation.ket z)
      (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hinner : ∀ x : Fin a → Bool,
      (∑ y : Fin b → Bool,
        ((dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b)
          (Fin.append x y) : ℂ) • QuantumInformation.ket (Fin.append x y)) =
      ((dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b)
          (Fin.append x (fun _ : Fin b ↦ false)) : ℂ) •
        QuantumInformation.ket (Fin.append x (fun _ : Fin b ↦ false)) := fun x ↦
    Fintype.sum_eq_single (fun _ : Fin b ↦ false) fun y hy ↦ by
      have hzero : ((dickeGadgetGraph (Fin a) (Fin b) σ).multiplicity (gadgetVertexEquiv a b)
          (Fin.append x y) : ℂ) = 0 := by
        by_contra hne
        have hspec := (dickeGadgetGraph_postSelectedState_support a b σ hb hab
          (Fin.append x y) (by rw [ExperimentGraph.postSelectedState_apply]; exact hne)).2
        exact hy (funext fun j ↦ by simpa using hspec j)
      rw [hzero, zero_smul]
  simp_rw [hinner, QuantumInformation.qubitTensor_ket]
  refine (Finset.sum_filter_of_ne fun x _ hx ↦ ?_).symm
  have hne : ((dickeGadgetGraph (Fin a) (Fin b) σ).postSelectedState
      (gadgetVertexEquiv a b)).ofLp (Fin.append x (fun _ : Fin b ↦ false)) ≠ 0 := by
    rw [ExperimentGraph.postSelectedState_apply]
    intro h0
    exact hx (by rw [h0, zero_smul])
  have hwt := (dickeGadgetGraph_postSelectedState_support a b σ hb hab _ hne).1
  simpa [Fin.append_left] using hwt

section GadgetEnumeration

open scoped Nat

/-- Product decomposition of the coincidence count of `dickeGadgetGraph A B σ` when `|A| = a`,
`|B| = b`, `b ≤ a`, and `a ≡ b [MOD 2]`: equals
`a.descFactorial b * ((a - b)! / ((a - b) / 2)!)`. -/
theorem card_gadgetCoincidence (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] (σ : GadgetMode) {a b : ℕ}
    (hA : Fintype.card A = a) (hB : Fintype.card B = b)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    Fintype.card (dickeGadgetGraph A B σ).Coincidence =
      a.descFactorial b * ((a - b)! / ((a - b) / 2)!) := by
  classical
  have hmod : a % 2 = b % 2 := hab
  rw [Fintype.card_congr (gadgetCoincidenceEquiv A B σ), Fintype.card_sigma]
  have hterm : ∀ f : B ↪ A,
      Fintype.card (doubledCoreGraph {i : A // i ∉ Set.range f}).Coincidence =
        (a - b)! / ((a - b) / 2)! := fun f ↦ by
    have hrem : Fintype.card {i : A // i ∉ Set.range f} = 2 * ((a - b) / 2) := by
      rw [Fintype.card_subtype_compl, hA, Set.card_range_of_injective f.injective, hB]; omega
    rw [card_coreCoincidence_eq_div _ hrem, show 2 * ((a - b) / 2) = a - b by omega]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, hA, hB,
    smul_eq_mul]

/-- Total coincidence count of `dickeGadgetGraph A B σ` when `|A| = a`, `|B| = b`, `b ≤ a`, and
`a ≡ b [MOD 2]`: equals `a ! / ((a - b) / 2)!`. -/
theorem card_gadgetCoincidence_eq_div (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] (σ : GadgetMode) {a b : ℕ}
    (hA : Fintype.card A = a) (hB : Fintype.card B = b)
    (hb : b ≤ a) (hab : a ≡ b [MOD 2]) :
    Fintype.card (dickeGadgetGraph A B σ).Coincidence = a ! / ((a - b) / 2)! := by
  rw [card_gadgetCoincidence A B σ hA hB hb hab,
    ← Nat.mul_div_assoc (a.descFactorial b) (Nat.factorial_dvd_factorial (by omega)),
    mul_comm (a.descFactorial b), Nat.factorial_mul_descFactorial hb]

end GadgetEnumeration

end Papers.arxiv_2609_22564
