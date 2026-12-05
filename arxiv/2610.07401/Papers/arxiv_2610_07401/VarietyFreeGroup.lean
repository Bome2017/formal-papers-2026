module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Evgenii Reznichenko, and
   Ol'ga Sipacheva, "$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological
   groups", arXiv:2610.07401, https://arxiv.org/abs/2610.07401 (2026). Original paper copyright
   (c) 2026 Arkady Leiderman, Evgenii Reznichenko, and Ol'ga Sipacheva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.GroupTheory.Subgroup.Variety.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The $\Delta$-System Lemma and Free Groups in Varieties of Abstract Groups

This module formalizes the infinite $\Delta$-system (sunflower) lemma for families of bounded
finite sets together with the algebraic construction and universal property of free groups
$F^{\mathscr{V}}(X)$ in varieties $\mathscr{V}$ of abstract groups, relative word length,
functoriality, and generator separation in nontrivial varieties under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_07401.exists_infinite_deltaSystem`: every infinite family of finite sets of
  cardinality at most `n` contains an infinite uniform-cardinality $\Delta$-system with root `R`
  and nonempty petals `A \ R`.
* `Papers.arxiv_2610_07401.IsNontrivialVariety`: typeclass asserting that a group variety `V`
  contains at least one nontrivial group, instantiated on `Group.Variety.top`,
  `Group.Variety.abelian`, and `Group.Variety.exponent 2`.
* `Papers.arxiv_2610_07401.relWordLength`,
  `Papers.arxiv_2610_07401.relWordLength_mul_le`: minimum word length of an element of
  `Subgroup.closure S` relative to a subset `S` of an arbitrary group `G` and subadditivity.
* `Papers.arxiv_2610_07401.varietyVerbalSubgroup`,
  `Papers.arxiv_2610_07401.VarietyFreeGroup`: the verbal subgroup of `FreeGroup X` cut out by
  `V.laws` and the quotient free group $F^{\mathscr{V}}(X)$ in `V`, with universal property
  `VarietyFreeGroup.mem_variety`, `VarietyFreeGroup.closure_range_of`, `VarietyFreeGroup.lift`,
  `VarietyFreeGroup.liftEquiv`, functoriality `VarietyFreeGroup.map`, injectivity preservation
  `VarietyFreeGroup.map_injective_of_injective`, and generator separation
  `VarietyFreeGroup.of_injective` and `VarietyFreeGroup.of_ne_one`.

## Source correspondence

* `GR-ArX.tex` (`arXiv:2610.07401`):
  - Section 1 (`\label{prop:Delta-system}`, Proposition 1.1): `exists_infinite_deltaSystem`.
  - Section 4:
    * Lines 417–434 (varieties and nontrivial varieties): `IsNontrivialVariety`,
      `instIsNontrivialVarietyTop`, `instIsNontrivialVarietyAbelian`,
      `instIsNontrivialVarietyExponentTwo`, `not_isNontrivialVariety_bot`.
    * Lines 436–446 (relative word length in $\langle S \rangle_G$): `relWordLength`,
      `relWordLength_mul_le`.
    * Lines 448–465 (free group $F^{\mathscr{V}}(X)$,
      conditions $(\mathscr{F}_1)$–$(\mathscr{F}_3)$, functoriality, and generator separation):
      `varietyVerbalSubgroup`, `VarietyFreeGroup`,
      `VarietyFreeGroup.mem_variety`, `VarietyFreeGroup.closure_range_of`, `VarietyFreeGroup.lift`,
      `VarietyFreeGroup.liftEquiv`, `VarietyFreeGroup.map`,
      `VarietyFreeGroup.map_injective_of_injective`, `VarietyFreeGroup.of_injective`,
      `VarietyFreeGroup.of_ne_one`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2610_07401

open PaperLib

/-! ### Infinite $\Delta$-System Lemma -/

section DeltaSystem

private lemma exists_disjoint_seq_of_forall_point_finite {α : Type*} {𝒞 : Set (Set α)}
    (h𝒞 : 𝒞.Infinite) (hfin : ∀ M ∈ 𝒞, M.Finite)
    (hall : ∀ x : α, {M ∈ 𝒞 | x ∈ M}.Finite) :
    ∃ f : ℕ → Set α, (∀ k, f k ∈ 𝒞) ∧ Function.Injective f ∧
      ∀ i j, i ≠ j → f i ∩ f j = ∅ := by
  let unionOfList : List (Set α) → Set α := fun L ↦
    ⋃ A ∈ {A : Set α | A ∈ L ∧ A.Finite}, A
  have hstep : ∀ L : List (Set α),
      ∃ M ∈ 𝒞, M ∉ L ∧ Disjoint M (unionOfList L) := by
    intro L
    let bad : Set (Set α) :=
      {A : Set α | A ∈ L} ∪ ⋃ x ∈ unionOfList L, {M ∈ 𝒞 | x ∈ M}
    have hLfin : {A : Set α | A ∈ L}.Finite := List.finite_toSet L
    have hUfin : (unionOfList L).Finite :=
      (hLfin.subset fun _ h ↦ (Set.mem_ofPred_eq.mp h).1).biUnion fun _ h ↦
        (Set.mem_ofPred_eq.mp h).2
    have hbad : bad.Finite :=
      hLfin.union (hUfin.biUnion fun x _ ↦ hall x)
    obtain ⟨M, hM𝒞, hMnot⟩ := (h𝒞.sdiff hbad).nonempty
    refine ⟨M, hM𝒞, fun hML ↦ hMnot (Or.inl hML), Set.disjoint_left.mpr ?_⟩
    intro x hxM hxU
    exact hMnot (Or.inr (Set.mem_biUnion hxU ⟨hM𝒞, hxM⟩))
  choose next hnext_mem hnext_notMem hnext_disj using hstep
  let build : ℕ → List (Set α) := Nat.rec [] fun _ acc ↦ next acc :: acc
  let f : ℕ → Set α := fun k ↦ next (build k)
  have hmem_build : ∀ {i k : ℕ}, i < k → f i ∈ build k := by
    intro i k hik
    induction k with
    | zero => exact absurd hik (Nat.not_lt_zero i)
    | succ k ih =>
      change f i ∈ next (build k) :: build k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  have hlt_rel : ∀ {i k : ℕ}, i < k → f i ≠ f k ∧ f i ∩ f k = ∅ := by
    intro i k hik
    have hfi : f i ∈ build k := hmem_build hik
    have hne : f i ≠ f k := by
      intro heq
      apply hnext_notMem (build k)
      change f k ∈ build k
      rw [← heq]
      exact hfi
    have hmem_set : f i ∈ {A : Set α | A ∈ build k ∧ A.Finite} :=
      ⟨hfi, hfin (f i) (hnext_mem (build i))⟩
    have hsub : f i ⊆ unionOfList (build k) :=
      Set.subset_biUnion_of_mem (u := fun A ↦ A) hmem_set
    have hdisj : Disjoint (f k) (f i) :=
      (hnext_disj (build k)).mono_right hsub
    exact ⟨hne, Set.inter_comm (f i) (f k) ▸ hdisj.eq_bot⟩
  refine ⟨f, fun k ↦ hnext_mem (build k), ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_rel hlt).1 hij
    · exact (hlt_rel hgt).1 hij.symm
  · intro i j hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_rel hlt).2
    · rw [Set.inter_comm]
      exact (hlt_rel hgt).2

private lemma exists_infinite_sunflower_of_ncard_eq {α : Type*} :
    ∀ (m : ℕ) {𝒞 : Set (Set α)},
      𝒞.Infinite → (∀ M ∈ 𝒞, M.Finite ∧ M.ncard = m) →
      ∃ (R : Set α) (ℬ : Set (Set α)),
        ℬ ⊆ 𝒞 ∧ ℬ.Infinite ∧ ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → A ∩ B = R
  | 0, 𝒞, h𝒞, hm => by
    exfalso
    have hsub : 𝒞 ⊆ {∅} := by
      intro M hM
      exact Set.mem_singleton_iff.mpr ((Set.ncard_eq_zero (hm M hM).1).mp (hm M hM).2)
    exact h𝒞 ((Set.finite_singleton ∅).subset hsub)
  | m + 1, 𝒞, h𝒞, hm => by
    by_cases hall : ∀ x : α, {M ∈ 𝒞 | x ∈ M}.Finite
    · obtain ⟨f, hf_mem, hf_inj, hf_disj⟩ :=
        exists_disjoint_seq_of_forall_point_finite h𝒞 (fun M hM ↦ (hm M hM).1) hall
      refine ⟨∅, Set.range f, ?_, Set.infinite_range_of_injective hf_inj, ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact hf_mem k
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact hf_disj i j (fun hij ↦ hne (congrArg f hij))
    · push Not at hall
      obtain ⟨x₀, hx₀_not_fin⟩ := hall
      let 𝒞₀ : Set (Set α) := {M ∈ 𝒞 | x₀ ∈ M}
      have h𝒞₀_inf : 𝒞₀.Infinite := Set.not_finite.mp hx₀_not_fin
      have hinj_erase : Set.InjOn (fun M : Set α ↦ M \ {x₀}) 𝒞₀ := by
        intro M₁ hM₁ M₂ hM₂ heq
        have h₁ : insert x₀ (M₁ \ {x₀}) = M₁ :=
          (Set.insert_sdiff_singleton).trans (Set.insert_eq_of_mem hM₁.2)
        have h₂ : insert x₀ (M₂ \ {x₀}) = M₂ :=
          (Set.insert_sdiff_singleton).trans (Set.insert_eq_of_mem hM₂.2)
        rw [← h₁, ← h₂]
        exact congrArg (insert x₀) heq
      let 𝒞' : Set (Set α) := (fun M : Set α ↦ M \ {x₀}) '' 𝒞₀
      have h𝒞'_inf : 𝒞'.Infinite := h𝒞₀_inf.image hinj_erase
      have h𝒞'_card : ∀ M' ∈ 𝒞', M'.Finite ∧ M'.ncard = m := by
        rintro _ ⟨M, ⟨hM𝒞, hx₀M⟩, rfl⟩
        have hMfin : M.Finite := (hm M hM𝒞).1
        refine ⟨hMfin.sdiff, ?_⟩
        have hadd := Set.ncard_sdiff_singleton_add_one hx₀M hMfin
        rw [(hm M hM𝒞).2] at hadd
        exact Nat.succ.inj hadd
      obtain ⟨R', ℬ', hℬ'_sub, hℬ'_inf, hℬ'_inter⟩ :=
        exists_infinite_sunflower_of_ncard_eq m h𝒞'_inf h𝒞'_card
      have hnotMem : ∀ A' ∈ ℬ', x₀ ∉ A' := by
        intro A' hA'
        rcases hℬ'_sub hA' with ⟨M, _, rfl⟩
        simp
      have hinj_ins : Set.InjOn (insert x₀) ℬ' := by
        intro A' hA' B' hB' heq
        ext y
        by_cases hy : y = x₀
        · subst hy
          exact iff_of_false (hnotMem A' hA') (hnotMem B' hB')
        · have hmem := Set.ext_iff.mp heq y
          simpa [Set.mem_insert_iff, hy] using hmem
      refine ⟨insert x₀ R', insert x₀ '' ℬ', ?_, hℬ'_inf.image hinj_ins, ?_⟩
      · rintro _ ⟨A', hA', rfl⟩
        rcases hℬ'_sub hA' with ⟨M, ⟨hM𝒞, hx₀M⟩, rfl⟩
        have hins : insert x₀ (M \ {x₀}) = M :=
          (Set.insert_sdiff_singleton).trans (Set.insert_eq_of_mem hx₀M)
        rwa [hins]
      · rintro _ ⟨A', hA', rfl⟩ _ ⟨B', hB', rfl⟩ hne
        have hne' : A' ≠ B' := fun h ↦ hne (congrArg (insert x₀) h)
        rw [← Set.insert_inter_distrib, hℬ'_inter A' hA' B' hB' hne']

/-- Every infinite family `𝒜` of finite sets of cardinality at most `n` contains an infinite
subfamily `ℬ ⊆ 𝒜` of sets of common cardinality `m` whose pairwise intersections all equal a fixed
root `R`, with nonempty petals `A \ R` for all `A ∈ ℬ`. -/
theorem exists_infinite_deltaSystem {α : Type*} (n : ℕ) {𝒜 : Set (Set α)}
    (h𝒜 : 𝒜.Infinite) (hcard : ∀ M ∈ 𝒜, M.Finite ∧ M.ncard ≤ n) :
    ∃ (R : Set α) (ℬ : Set (Set α)) (m : ℕ),
      ℬ ⊆ 𝒜 ∧ ℬ.Infinite ∧ (∀ A ∈ ℬ, A.ncard = m) ∧
      (∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → A ∩ B = R) ∧
      (∀ A ∈ ℬ, (A \ R).Nonempty) := by
  have hex_m : ∃ m ≤ n, {M ∈ 𝒜 | M.ncard = m}.Infinite := by
    by_contra h
    push Not at h
    have huniv : 𝒜 ⊆ ⋃ i : Fin (n + 1), {M ∈ 𝒜 | M.ncard = i.val} := by
      intro M hM
      exact Set.mem_iUnion.mpr ⟨⟨M.ncard, Nat.lt_succ_of_le (hcard M hM).2⟩, hM, rfl⟩
    have hfin : (⋃ i : Fin (n + 1), {M ∈ 𝒜 | M.ncard = i.val}).Finite :=
      Set.finite_iUnion fun i ↦ h i.val (Nat.le_of_lt_succ i.isLt)
    exact h𝒜 (hfin.subset huniv)
  obtain ⟨m, _, hm_inf⟩ := hex_m
  let 𝒜' : Set (Set α) := {M ∈ 𝒜 | M.ncard = m}
  obtain ⟨R, ℬ, hℬ_sub', hℬ_inf, hℬ_inter⟩ :=
    exists_infinite_sunflower_of_ncard_eq m hm_inf fun M hM ↦ ⟨(hcard M hM.1).1, hM.2⟩
  have hℬ_sub : ℬ ⊆ 𝒜 := fun M hM ↦ (hℬ_sub' hM).1
  have hℬ_card : ∀ A ∈ ℬ, A.ncard = m := fun A hA ↦ (hℬ_sub' hA).2
  refine ⟨R, ℬ, m, hℬ_sub, hℬ_inf, hℬ_card, hℬ_inter, ?_⟩
  intro A hA
  obtain ⟨B, hB, hBA⟩ := (hℬ_inf.sdiff (Set.finite_singleton A)).nonempty
  have hAB : A ≠ B := fun h ↦ hBA (Set.mem_singleton_iff.mpr h.symm)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  have hsubAB : A ⊆ B :=
    hemp.trans ((hℬ_inter A hA B hB hAB).symm.trans_subset Set.inter_subset_right)
  have hBfin : B.Finite := (hcard B (hℬ_sub hB)).1
  have hle : B.ncard ≤ A.ncard := by rw [hℬ_card A hA, hℬ_card B hB]
  exact hAB (Set.eq_of_subset_of_ncard_le hsubAB hle hBfin)

end DeltaSystem

/-! ### Nontrivial Varieties of Groups -/

section NontrivialVariety

/-- A variety `V` of groups is nontrivial if it contains at least one nontrivial group. -/
class IsNontrivialVariety (V : Group.Variety) : Prop where
  /-- Existence of a nontrivial group belonging to `V`. -/
  exists_nontrivial_mem : ∃ (G : Type) (_ : Group G), Nontrivial G ∧ V.Mem G

/-- Definitional characterization of `IsNontrivialVariety`. -/
theorem isNontrivialVariety_def (V : Group.Variety) :
    IsNontrivialVariety V ↔ ∃ (G : Type) (_ : Group G), Nontrivial G ∧ V.Mem G :=
  ⟨fun h ↦ h.exists_nontrivial_mem, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `IsNontrivialVariety`. -/
@[simp, grind =]
theorem isNontrivialVariety_iff {V : Group.Variety} :
    IsNontrivialVariety V ↔ ∃ (G : Type) (_ : Group G), Nontrivial G ∧ V.Mem G :=
  isNontrivialVariety_def V

/-- Universe-polymorphic witness extraction: any nontrivial variety `V` contains a nontrivial group
in every universe `Type u`. -/
theorem IsNontrivialVariety.exists_nontrivial_mem_universe (V : Group.Variety)
    [IsNontrivialVariety V] :
    ∃ (G : Type u) (_ : Group G), Nontrivial G ∧ V.Mem G := by
  obtain ⟨G₀, hGrp, hNontriv, hMem⟩ := IsNontrivialVariety.exists_nontrivial_mem (V := V)
  let _ : Group G₀ := hGrp
  have : Nontrivial G₀ := hNontriv
  refine ⟨ULift.{u, 0} G₀, inferInstance, Equiv.ulift.nontrivial, ?_⟩
  exact (Group.Variety.Mem.iff_of_mulEquiv MulEquiv.ulift).mpr hMem

/-- The variety `Group.Variety.top` of all groups is nontrivial. -/
instance instIsNontrivialVarietyTop : IsNontrivialVariety Group.Variety.top where
  exists_nontrivial_mem :=
    ⟨Multiplicative ℤ, inferInstance, inferInstance, Group.Variety.mem_top _⟩

/-- The variety `Group.Variety.abelian` of abelian groups is nontrivial. -/
instance instIsNontrivialVarietyAbelian : IsNontrivialVariety Group.Variety.abelian where
  exists_nontrivial_mem :=
    ⟨Multiplicative ℤ, inferInstance, Group.Variety.mem_abelian_multiplicative_int⟩

/-- The variety `Group.Variety.exponent 2` of Boolean groups is nontrivial, witnessed by
`Multiplicative (ZMod 2)`. -/
instance instIsNontrivialVarietyExponentTwo :
    IsNontrivialVariety (Group.Variety.exponent 2) where
  exists_nontrivial_mem := by
    refine ⟨Multiplicative (ZMod 2), inferInstance, ?_, ?_⟩
    · refine ⟨Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
      intro h
      have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h
      exact absurd h01 (by decide)
    · rw [Group.Variety.mem_exponent_iff]
      intro x
      obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
      rcases y with ⟨val, hlt⟩
      cases val with
      | zero => rfl
      | succ n =>
        cases n with
        | zero =>
          have hy : (⟨0 + 1, hlt⟩ : ZMod 2) = 1 := rfl
          rw [hy]
          exact Multiplicative.ofAdd.injective.eq_iff.mpr (by decide)
        | succ m =>
          exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

/-- The trivial variety `Group.Variety.bot` is not nontrivial. -/
theorem not_isNontrivialVariety_bot : ¬ IsNontrivialVariety Group.Variety.bot := by
  rw [isNontrivialVariety_iff]
  rintro ⟨G, hGrp, hNontriv, hMem⟩
  let _ : Group G := hGrp
  have : Subsingleton G := (Group.Variety.mem_bot_iff G).mp hMem
  exact not_subsingleton G this

end NontrivialVariety

/-! ### Relative Word Length in Subgroups Generated by a Set -/

section RelWordLength

private lemma prod_map_not_eq_inv {G : Type*} [Group G] (S : Set G) :
    ∀ L : List (↥S × Bool),
      (L.map fun p ↦ if p.2 = false then (p.1 : G) else (p.1 : G)⁻¹).reverse.prod =
        (L.map fun p ↦ if p.2 = true then (p.1 : G) else (p.1 : G)⁻¹).prod⁻¹
  | [] => by simp
  | (s, b) :: tl => by
    cases b <;> simp [prod_map_not_eq_inv S tl]

private lemma exists_signedList_closure {G : Type*} [Group G] (S : Set G)
    {g : G} (hg : g ∈ Subgroup.closure S) :
    ∃ L : List (↥S × Bool),
      (L.map fun p ↦ if p.2 then (p.1 : G) else (p.1 : G)⁻¹).prod = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨[(⟨x, hx⟩, true)], by simp⟩
  | one =>
    exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨L₁, rfl⟩
    rcases ihy with ⟨L₂, rfl⟩
    exact ⟨L₁ ++ L₂, by simp⟩
  | inv x hx ihx =>
    clear hx
    rcases ihx with ⟨L, rfl⟩
    refine ⟨(L.map fun p ↦ (p.1, !p.2)).reverse, ?_⟩
    rw [List.map_reverse, List.map_map]
    simpa [Function.comp_def] using prod_map_not_eq_inv S L

/-- Every element of `Subgroup.closure S` can be written as a product of `n` elements of `S` and
their inverses. -/
theorem exists_relWord_eq {G : Type*} [Group G] (S : Set G) (g : Subgroup.closure S) :
    ∃ n : ℕ, ∃ (x : Fin n → G) (ε : Fin n → Bool),
      (∀ i, x i ∈ S) ∧
      (List.ofFn fun i : Fin n ↦ if ε i then x i else (x i)⁻¹).prod = g.1 := by
  obtain ⟨L, hL⟩ := exists_signedList_closure S g.2
  refine ⟨L.length, fun i ↦ (L.get i).1.1, fun i ↦ (L.get i).2, fun i ↦ (L.get i).1.2, ?_⟩
  have hfn : (List.ofFn fun i : Fin L.length ↦
      if (L.get i).2 then ((L.get i).1 : G) else ((L.get i).1 : G)⁻¹) =
      L.map fun p ↦ if p.2 then (p.1 : G) else (p.1 : G)⁻¹ := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  rw [hfn, hL]

/-- Length of `g ∈ Subgroup.closure S` relative to `S`, defined as the minimum `n` such that `g` is
a product of `n` elements of `S` and their inverses. -/
noncomputable def relWordLength {G : Type*} [Group G] (S : Set G)
    (g : Subgroup.closure S) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_relWord_eq S g)

/-- Specification of `relWordLength`: every `g ∈ Subgroup.closure S` admits a representation of
length `relWordLength S g` over `S`. -/
theorem exists_ofFn_eq_relWordLength {G : Type*} [Group G] (S : Set G)
    (g : Subgroup.closure S) :
    ∃ (x : Fin (relWordLength S g) → G) (ε : Fin (relWordLength S g) → Bool),
      (∀ i, x i ∈ S) ∧
      (List.ofFn fun i ↦ if ε i then x i else (x i)⁻¹).prod = g.1 :=
  @Nat.find_spec _ (Classical.decPred _) (exists_relWord_eq S g)

/-- Minimality of `relWordLength`: any word over `S ∪ S⁻¹` representing `g` has length at least
`relWordLength S g`. -/
theorem relWordLength_le_of_ofFn {G : Type*} [Group G] {S : Set G}
    {g : Subgroup.closure S} {n : ℕ} (x : Fin n → G) (ε : Fin n → Bool)
    (hx : ∀ i, x i ∈ S)
    (heval : (List.ofFn fun i : Fin n ↦ if ε i then x i else (x i)⁻¹).prod = g.1) :
    relWordLength S g ≤ n :=
  @Nat.find_min' _ (Classical.decPred _) (exists_relWord_eq S g) n ⟨x, ε, hx, heval⟩

@[simp, grind =]
theorem relWordLength_one {G : Type*} [Group G] (S : Set G) :
    relWordLength S (1 : Subgroup.closure S) = 0 :=
  Nat.eq_zero_of_le_zero (relWordLength_le_of_ofFn Fin.elim0 Fin.elim0 (fun i ↦ i.elim0) rfl)

/-- Relative word length in `Subgroup.closure S` is subadditive under group multiplication. -/
theorem relWordLength_mul_le {G : Type*} [Group G] (S : Set G)
    (g h : Subgroup.closure S) :
    relWordLength S (g * h) ≤ relWordLength S g + relWordLength S h := by
  obtain ⟨x₁, ε₁, hx₁, he₁⟩ := exists_ofFn_eq_relWordLength S g
  obtain ⟨x₂, ε₂, hx₂, he₂⟩ := exists_ofFn_eq_relWordLength S h
  let L₁ : List (G × Bool) := List.ofFn fun i ↦ (x₁ i, ε₁ i)
  let L₂ : List (G × Bool) := List.ofFn fun i ↦ (x₂ i, ε₂ i)
  let L : List (G × Bool) := L₁ ++ L₂
  have hlen : L.length = relWordLength S g + relWordLength S h := by
    simp [L, L₁, L₂]
  have hmem : ∀ i : Fin L.length, (L.get i).1 ∈ S := by
    intro i
    have hi : L.get i ∈ L := List.get_mem L i
    simp only [L, L₁, L₂, List.mem_append, List.mem_ofFn] at hi
    rcases hi with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]
      exact hx₁ j
    · rw [← hj]
      exact hx₂ j
  have hprod : (List.ofFn fun i : Fin L.length ↦
      if (L.get i).2 then (L.get i).1 else ((L.get i).1)⁻¹).prod = (g * h).1 := by
    have hfn : (List.ofFn fun i : Fin L.length ↦
        if (L.get i).2 then (L.get i).1 else ((L.get i).1)⁻¹) =
        L.map fun p ↦ if p.2 then p.1 else p.1⁻¹ := by
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp
    rw [hfn]
    simp only [L, L₁, L₂, List.map_append, List.prod_append, List.map_ofFn]
    change (List.ofFn fun i ↦ if ε₁ i then x₁ i else (x₁ i)⁻¹).prod *
      (List.ofFn fun i ↦ if ε₂ i then x₂ i else (x₂ i)⁻¹).prod = g.1 * h.1
    rw [he₁, he₂]
  rw [← hlen]
  exact relWordLength_le_of_ofFn (fun i ↦ (L.get i).1) (fun i ↦ (L.get i).2) hmem hprod

end RelWordLength

/-! ### Abstract Free Groups in Varieties of Groups -/

/-- The verbal subgroup of `FreeGroup X` determined by a group variety `V`, defined as the normal
closure of all evaluations of laws in `V.laws` on `FreeGroup X`. -/
def varietyVerbalSubgroup (V : Group.Variety) (X : Type u) : Subgroup (FreeGroup X) :=
  Subgroup.normalClosure
    {u : FreeGroup X | ∃ w ∈ V.laws, ∃ g : Fin w.1 → FreeGroup X, FreeGroup.evalWord w.2 g = u}

/-- Definitional unfolding of `varietyVerbalSubgroup`. -/
theorem varietyVerbalSubgroup_def (V : Group.Variety) (X : Type u) :
    varietyVerbalSubgroup V X =
      Subgroup.normalClosure
        {u : FreeGroup X |
          ∃ w ∈ V.laws, ∃ g : Fin w.1 → FreeGroup X, FreeGroup.evalWord w.2 g = u} :=
  rfl

/-- `varietyVerbalSubgroup V X` is a normal subgroup of `FreeGroup X`. -/
instance instNormalVarietyVerbalSubgroup (V : Group.Variety) (X : Type u) :
    (varietyVerbalSubgroup V X).Normal := by
  rw [varietyVerbalSubgroup_def]
  infer_instance

/-- Every law evaluation in `V.laws` lies in `varietyVerbalSubgroup V X`. -/
theorem evalWord_mem_varietyVerbalSubgroup {V : Group.Variety} {X : Type u}
    {w : Σ m : ℕ, FreeGroup (Fin m)} (hw : w ∈ V.laws) (g : Fin w.1 → FreeGroup X) :
    FreeGroup.evalWord w.2 g ∈ varietyVerbalSubgroup V X :=
  Subgroup.subset_normalClosure ⟨w, hw, g, rfl⟩

/-- Every homomorphism from `FreeGroup X` into a group belonging to `V` vanishes on
`varietyVerbalSubgroup V X`. -/
theorem varietyVerbalSubgroup_le_ker {V : Group.Variety} {X : Type u} {G : Type v}
    [Group G] (hG : V.Mem G) (φ : FreeGroup X →* G) :
    varietyVerbalSubgroup V X ≤ φ.ker := by
  rw [varietyVerbalSubgroup_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro u ⟨w, hw, g, rfl⟩
  change φ (FreeGroup.evalWord w.2 g) = 1
  rw [FreeGroup.map_evalWord]
  exact Group.Variety.mem_iff.mp hG w hw (φ ∘ g)

/-- The abstract free group $F^{\mathscr{V}}(X)$ on a generating type `X` in a group variety `V`,
defined as the quotient of `FreeGroup X` by `varietyVerbalSubgroup V X`. -/
def VarietyFreeGroup (V : Group.Variety) (X : Type u) : Type u :=
  FreeGroup X ⧸ varietyVerbalSubgroup V X

namespace VarietyFreeGroup

/-! #### Group Structure and Universal Property $(\mathscr{F}_1)$–$(\mathscr{F}_3)$ -/

/-- Group structure on `VarietyFreeGroup V X`. -/
instance instGroup (V : Group.Variety) (X : Type u) : Group (VarietyFreeGroup V X) :=
  inferInstanceAs (Group (FreeGroup X ⧸ varietyVerbalSubgroup V X))

/-- Default identity element of `VarietyFreeGroup V X`. -/
instance instInhabited (V : Group.Variety) (X : Type u) : Inhabited (VarietyFreeGroup V X) :=
  ⟨1⟩

/-- Canonical quotient homomorphism from `FreeGroup X` onto `VarietyFreeGroup V X`. -/
def mkFree (V : Group.Variety) (X : Type u) : FreeGroup X →* VarietyFreeGroup V X :=
  QuotientGroup.mk' (varietyVerbalSubgroup V X)

/-- `mkFree V X` is surjective. -/
theorem mkFree_surjective (V : Group.Variety) (X : Type u) :
    Function.Surjective (mkFree V X) :=
  QuotientGroup.mk'_surjective (varietyVerbalSubgroup V X)

/-- The kernel of `mkFree V X` is `varietyVerbalSubgroup V X`. -/
theorem ker_mkFree (V : Group.Variety) (X : Type u) :
    (mkFree V X).ker = varietyVerbalSubgroup V X :=
  QuotientGroup.ker_mk' (varietyVerbalSubgroup V X)

/-- Over an empty generating type `X`, `VarietyFreeGroup V X` is a `Subsingleton`. -/
instance instSubsingletonOfIsEmpty (V : Group.Variety) (X : Type u) [IsEmpty X] :
    Subsingleton (VarietyFreeGroup V X) :=
  (mkFree_surjective V X).subsingleton

/-- Canonical generator map sending `x : X` to its image in `VarietyFreeGroup V X`. -/
def of (V : Group.Variety) {X : Type u} (x : X) : VarietyFreeGroup V X :=
  mkFree V X (FreeGroup.of x)

@[simp, grind =]
theorem mkFree_of (V : Group.Variety) {X : Type u} (x : X) :
    mkFree V X (FreeGroup.of x) = of V x :=
  rfl

/-- Defining property $(\mathscr{F}_1)$: the free group `VarietyFreeGroup V X` belongs to `V`. -/
theorem mem_variety (V : Group.Variety) (X : Type u) :
    V.Mem (VarietyFreeGroup V X) := by
  refine Group.Variety.mem_iff.mpr fun w hw g ↦ ?_
  choose g₀ hg₀ using fun i ↦ mkFree_surjective V X (g i)
  have hcomp : mkFree V X ∘ g₀ = g := funext hg₀
  rw [← hcomp, ← FreeGroup.map_evalWord, ← MonoidHom.mem_ker, ker_mkFree]
  exact evalWord_mem_varietyVerbalSubgroup hw g₀

/-- Defining property $(\mathscr{F}_2)$: the image of `of V : X → VarietyFreeGroup V X` generates
`VarietyFreeGroup V X`. -/
@[simp]
theorem closure_range_of (V : Group.Variety) (X : Type u) :
    Subgroup.closure (Set.range (of V : X → VarietyFreeGroup V X)) = ⊤ := by
  have hrange : Set.range (of V : X → VarietyFreeGroup V X) =
      mkFree V X '' Set.range (FreeGroup.of : X → FreeGroup X) :=
    Set.range_comp (mkFree V X) FreeGroup.of
  rw [hrange, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
    Subgroup.map_top_of_surjective _ (mkFree_surjective V X)]

/-- Two monoid homomorphisms out of `VarietyFreeGroup V X` agreeing on all generators `of V x` are
equal. -/
@[ext]
theorem hom_ext {V : Group.Variety} {X : Type u} {M : Type v} [Monoid M]
    {φ ψ : VarietyFreeGroup V X →* M} (h : ∀ x : X, φ (of V x) = ψ (of V x)) :
    φ = ψ := by
  have hcomp : φ.comp (mkFree V X) = ψ.comp (mkFree V X) :=
    FreeGroup.ext_hom _ _ fun x ↦ h x
  ext u
  obtain ⟨w, rfl⟩ := mkFree_surjective V X u
  exact DFunLike.congr_fun hcomp w

/-- Defining property $(\mathscr{F}_3)$: every map `f : X → G` into a group `G` belonging to `V`
extends to a group homomorphism `VarietyFreeGroup V X →* G`. -/
def lift {V : Group.Variety} {X : Type u} {G : Type v} [Group G]
    (hG : V.Mem G) (f : X → G) : VarietyFreeGroup V X →* G :=
  QuotientGroup.lift (varietyVerbalSubgroup V X) (FreeGroup.lift f) fun _ hu ↦
    varietyVerbalSubgroup_le_ker hG (FreeGroup.lift f) hu

@[simp, grind =]
theorem lift_mkFree {V : Group.Variety} {X : Type u} {G : Type v} [Group G]
    (hG : V.Mem G) (f : X → G) (w : FreeGroup X) :
    lift hG f (mkFree V X w) = FreeGroup.lift f w :=
  rfl

@[simp, grind =]
theorem lift_of {V : Group.Variety} {X : Type u} {G : Type v} [Group G]
    (hG : V.Mem G) (f : X → G) (x : X) :
    lift hG f (of V x) = f x := by
  rw [of, lift_mkFree, FreeGroup.lift_apply_of]

/-- Uniqueness of the universal homomorphism `lift hG f`. -/
theorem lift_unique {V : Group.Variety} {X : Type u} {G : Type v} [Group G]
    (hG : V.Mem G) {f : X → G} (φ : VarietyFreeGroup V X →* G)
    (hφ : ∀ x : X, φ (of V x) = f x) :
    φ = lift hG f :=
  hom_ext fun x ↦ by rw [hφ x, lift_of]

/-- Universal property of `VarietyFreeGroup V X` as a bijection between maps `X → G` and group
homomorphisms `VarietyFreeGroup V X →* G` for any group `G` in `V`. -/
def liftEquiv {V : Group.Variety} (X : Type u) {G : Type v} [Group G]
    (hG : V.Mem G) : (X → G) ≃ (VarietyFreeGroup V X →* G) where
  toFun := lift hG
  invFun φ x := φ (of V x)
  left_inv f := funext fun x ↦ lift_of hG f x
  right_inv φ := (lift_unique hG φ fun _ ↦ rfl).symm

@[simp]
theorem liftEquiv_apply {V : Group.Variety} (X : Type u) {G : Type v} [Group G]
    (hG : V.Mem G) (f : X → G) :
    liftEquiv X hG f = lift hG f :=
  rfl

@[simp]
theorem liftEquiv_symm_apply {V : Group.Variety} (X : Type u) {G : Type v} [Group G]
    (hG : V.Mem G) (φ : VarietyFreeGroup V X →* G) (x : X) :
    (liftEquiv X hG).symm φ x = φ (of V x) :=
  rfl

/-! #### Functoriality and Generator Separation -/

/-- Functorial action of `VarietyFreeGroup V` on maps `f : X → Y`. -/
def map (V : Group.Variety) {X : Type u} {Y : Type v} (f : X → Y) :
    VarietyFreeGroup V X →* VarietyFreeGroup V Y :=
  lift (mem_variety V Y) (of V ∘ f)

@[simp, grind =]
theorem map_of (V : Group.Variety) {X : Type u} {Y : Type v} (f : X → Y) (x : X) :
    map V f (of V x) = of V (f x) :=
  lift_of (mem_variety V Y) (of V ∘ f) x

@[simp]
theorem map_id (V : Group.Variety) (X : Type u) :
    map V (id : X → X) = MonoidHom.id (VarietyFreeGroup V X) :=
  hom_ext fun x ↦ by simp

/-- Functoriality of `VarietyFreeGroup.map` with respect to function composition. -/
theorem map_comp (V : Group.Variety) {X : Type u} {Y : Type v} {Z : Type w}
    (g : Y → Z) (f : X → Y) :
    map V (g ∘ f) = (map V g).comp (map V f) :=
  hom_ext fun x ↦ by simp

@[simp]
theorem map_comp_apply (V : Group.Variety) {X : Type u} {Y : Type v} {Z : Type w}
    (g : Y → Z) (f : X → Y) (u : VarietyFreeGroup V X) :
    map V g (map V f u) = map V (g ∘ f) u := by
  rw [map_comp]
  rfl

/-- An injective map of generating sets `f : X → Y` induces an injective group homomorphism
`map V f : VarietyFreeGroup V X →* VarietyFreeGroup V Y`. -/
theorem map_injective_of_injective (V : Group.Variety) {X : Type u} {Y : Type v}
    {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (map V f) := by
  by_cases hX : Nonempty X
  · classical
    let r : Y → X := Function.invFun f
    have hrf : r ∘ f = id := funext (Function.leftInverse_invFun hf)
    have hleft : Function.LeftInverse (map V r) (map V f) := by
      intro u
      rw [map_comp_apply, hrf, map_id, MonoidHom.id_apply]
    exact hleft.injective
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact Function.injective_of_subsingleton _

/-- In any nontrivial variety `V`, the canonical generator map `of V : X → VarietyFreeGroup V X` is
injective. -/
theorem of_injective (V : Group.Variety) [IsNontrivialVariety V] (X : Type u) :
    Function.Injective (of V : X → VarietyFreeGroup V X) := by
  intro x y hxy
  by_contra hne
  classical
  obtain ⟨G, hGrp, hNontriv, hMem⟩ := IsNontrivialVariety.exists_nontrivial_mem (V := V)
  let _ : Group G := hGrp
  obtain ⟨g, hg⟩ := @exists_ne G hNontriv 1
  let f : X → G := fun z ↦ if z = x then g else 1
  have heval := congrArg (lift hMem f) hxy
  simp only [lift_of, f, Ne.symm hne, ↓reduceIte] at heval
  exact hg heval

/-- In any nontrivial variety `V`, every generator `of V x` in `VarietyFreeGroup V X` is distinct
from the identity element `1`. -/
theorem of_ne_one (V : Group.Variety) [IsNontrivialVariety V] {X : Type u} (x : X) :
    of V x ≠ 1 := by
  intro hx
  obtain ⟨G, hGrp, hNontriv, hMem⟩ := IsNontrivialVariety.exists_nontrivial_mem (V := V)
  let _ : Group G := hGrp
  obtain ⟨g, hg⟩ := @exists_ne G hNontriv 1
  have heval := congrArg (lift hMem fun _ : X ↦ g) hx
  simp only [lift_of, map_one] at heval
  exact hg heval

/-- Over a nonempty generating type `X` in a nontrivial variety `V`, `VarietyFreeGroup V X` is
nontrivial. -/
instance instNontrivial (V : Group.Variety) (X : Type u)
    [IsNontrivialVariety V] [Nonempty X] :
    Nontrivial (VarietyFreeGroup V X) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨of V x₀, 1, of_ne_one V x₀⟩

end VarietyFreeGroup

end Papers.arxiv_2610_07401
