module

public import PaperLib.Algebra.Semiring.AddIdempotent
public import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.Algebra.Semiring.LimitVariety
public import PaperLib.Algebra.Semiring.TwoElementIdempotent
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Variety Joins, Finite-Sum Terms, and Zero-Extension Criteria

This module provides the shared algebraic and universal-algebraic foundations for `arXiv:2610.23478`
(Sections 1–2) on top of `PaperLib.Algebra.Semiring.LimitVariety`:

1. Infinite axiomatic rank (`HasInfiniteAxiomaticRank`) and variety joins (`varietyJoin`,
   `varietyiSup`).
2. `finsetToTerm` converting a finite nonempty finset of words into an additive `addIdempSemiring`
   term whose `wordSupport` equals the given finset.
3. Zero-adjunction `AddIdempSemiring.ZeroAdjunction S` (`S^0`) natural-order
   (`zeroAdjunction_natLE_zero`, `zeroAdjunction_natLE_of_iff`), word-evaluation, and
   absorption/identity criteria (`cor:absorption` and `lem:restriction`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Axiomatic Rank and Variety Joins -/

section VarietyPredicates

/-- A class `K` of bundled `addIdempSemiring`-structures has *infinite axiomatic rank* if its
equational theory admits no basis of uniformly bounded variable arity. -/
def HasInfiniteAxiomaticRank (K : Set (Bundled.{0} addIdempSemiring.Structure)) : Prop :=
  ¬ IsBoundedVarBased (finEquationalTheory K)

/-- Infinite axiomatic rank implies nonfinite basability. -/
theorem not_isFinitelyBasedClass_of_hasInfiniteAxiomaticRank
    {K : Set (Bundled.{0} addIdempSemiring.Structure)} (hK : IsEquationalVariety K)
    (hrank : HasInfiniteAxiomaticRank K) : ¬ IsFinitelyBasedClass K := by
  intro hfb
  obtain ⟨F, hKeq⟩ := isFinitelyBasedClass_iff_exists_finset.mp hfb
  have hcl := isEquationalVariety_iff_eq_classHSP.mp hK
  have hbasis : IsBasisFor (F : Set addIdempSemiring.FinEquation) (finEquationalTheory K) :=
    (isBasisFor_finEquationalTheory_iff_eq_classHSP.{0, 0, 0}).mpr (hKeq.symm.trans hcl)
  exact hrank (IsFinitelyBasedTheory.isBoundedVarBased ⟨F, hbasis⟩)

/-- Binary variety join `K₁ ∨ K₂ := HSP(K₁ ∪ K₂)`. -/
def varietyJoin (K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure)) :
    Set (Bundled.{0} addIdempSemiring.Structure) :=
  classHSP.{0, 0, 0} (K₁ ∪ K₂)

/-- Indexed variety join `⋁ i, K i := HSP(⋃ i, K i)`. -/
def varietyiSup {ι : Type*} (K : ι → Set (Bundled.{0} addIdempSemiring.Structure)) :
    Set (Bundled.{0} addIdempSemiring.Structure) :=
  classHSP.{0, 0, 0} (⋃ i, K i)

theorem isEquationalVariety_varietyJoin
    (K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure)) :
    IsEquationalVariety (varietyJoin K₁ K₂) :=
  isEquationalVariety_iff_eq_classHSP.mpr (classHSP_idem _).symm

theorem isEquationalVariety_varietyiSup {ι : Type*}
    (K : ι → Set (Bundled.{0} addIdempSemiring.Structure)) :
    IsEquationalVariety (varietyiSup K) :=
  isEquationalVariety_iff_eq_classHSP.mpr (classHSP_idem _).symm

theorem subset_varietyJoin_left (K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure)) :
    K₁ ⊆ varietyJoin K₁ K₂ :=
  Set.subset_union_left.trans (subset_classHSP _)

theorem subset_varietyJoin_right (K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure)) :
    K₂ ⊆ varietyJoin K₁ K₂ :=
  Set.subset_union_right.trans (subset_classHSP _)

theorem subset_varietyiSup {ι : Type*}
    (K : ι → Set (Bundled.{0} addIdempSemiring.Structure)) (i : ι) :
    K i ⊆ varietyiSup K :=
  (Set.subset_iUnion K i).trans (subset_classHSP _)

theorem varietyJoin_subset_iff {K₁ K₂ V : Set (Bundled.{0} addIdempSemiring.Structure)}
    (hV : IsEquationalVariety V) :
    varietyJoin K₁ K₂ ⊆ V ↔ K₁ ⊆ V ∧ K₂ ⊆ V := by
  have hcl := isEquationalVariety_iff_closed.mp hV
  rw [varietyJoin, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.union_subset_iff]

theorem varietyiSup_subset_iff {ι : Type*}
    {K : ι → Set (Bundled.{0} addIdempSemiring.Structure)}
    {V : Set (Bundled.{0} addIdempSemiring.Structure)} (hV : IsEquationalVariety V) :
    varietyiSup K ⊆ V ↔ ∀ i, K i ⊆ V := by
  have hcl := isEquationalVariety_iff_closed.mp hV
  rw [varietyiSup, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.iUnion_subset_iff]

theorem satisfiesEquation_varietyJoin_iff {K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure)}
    {n : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin n)} :
    (∀ A ∈ varietyJoin K₁ K₂, SatisfiesEquation A t₁ t₂) ↔
      (∀ A ∈ K₁, SatisfiesEquation A t₁ t₂) ∧ (∀ A ∈ K₂, SatisfiesEquation A t₁ t₂) := by
  constructor
  · intro h
    exact ⟨fun A hA ↦ h A (subset_varietyJoin_left K₁ K₂ hA),
      fun A hA ↦ h A (subset_varietyJoin_right K₁ K₂ hA)⟩
  · intro ⟨hK₁, hK₂⟩ A hA
    have heq : (⟨n, t₁, t₂⟩ : addIdempSemiring.FinEquation) ∈
        finEquationalTheory (K₁ ∪ K₂) := by
      intro B hB
      exact hB.elim (hK₁ B) (hK₂ B)
    have hmod := classHSP_subset_modelsFinEquations_finEquationalTheory (K₁ ∪ K₂) hA
    exact mem_modelsFinEquations_iff.mp hmod ⟨n, t₁, t₂⟩ heq

theorem satisfiesEquation_varietyiSup_iff {ι : Type*}
    {K : ι → Set (Bundled.{0} addIdempSemiring.Structure)}
    {n : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin n)} :
    (∀ A ∈ varietyiSup K, SatisfiesEquation A t₁ t₂) ↔
      ∀ i, ∀ A ∈ K i, SatisfiesEquation A t₁ t₂ := by
  constructor
  · intro h i A hA
    exact h A (subset_varietyiSup K i hA)
  · intro h A hA
    have heq : (⟨n, t₁, t₂⟩ : addIdempSemiring.FinEquation) ∈
        finEquationalTheory (⋃ i, K i) := by
      intro B hB
      rcases Set.mem_iUnion.mp hB with ⟨i, hi⟩
      exact h i B hi
    have hmod := classHSP_subset_modelsFinEquations_finEquationalTheory (⋃ i, K i) hA
    exact mem_modelsFinEquations_iff.mp hmod ⟨n, t₁, t₂⟩ heq

theorem mem_varietyJoin_iff {K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure)}
    {A : Bundled.{0} addIdempSemiring.Structure} :
    A ∈ varietyJoin K₁ K₂ ↔
      ∀ e : addIdempSemiring.FinEquation,
        e ∈ finEquationalTheory K₁ → e ∈ finEquationalTheory K₂ →
        SatisfiesEquation A e.2.1 e.2.2 := by
  rw [varietyJoin, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    finEquationalTheory_union, mem_modelsFinEquations_iff]
  simp only [Set.mem_inter_iff, and_imp]

theorem mem_varietyiSup_iff {ι : Type*}
    {K : ι → Set (Bundled.{0} addIdempSemiring.Structure)}
    {A : Bundled.{0} addIdempSemiring.Structure} :
    A ∈ varietyiSup K ↔
      ∀ e : addIdempSemiring.FinEquation,
        (∀ i, e ∈ finEquationalTheory (K i)) → SatisfiesEquation A e.2.1 e.2.2 := by
  rw [varietyiSup, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    mem_modelsFinEquations_iff]
  refine forall_congr' fun e ↦ imp_congr ?_ Iff.rfl
  simp only [mem_finEquationalTheory_iff, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h i B hB ↦ h B i hB, fun h B i hB ↦ h i B hB⟩

end VarietyPredicates

/-! ### Finite Sum Terms from Finite Nonempty Word Sets -/

section FinsetTerm

private lemma map_ne_nil_of_ne_nil {α β : Type*} {f : α → β} {l : List α} (hl : l ≠ []) :
    l.map f ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => exact List.cons_ne_nil _ _

private lemma finset_toList_ne_nil {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    s.toList ≠ [] := by
  intro h
  obtain ⟨x, hx⟩ := hs
  have h1 := Finset.mem_toList.mpr hx
  rw [h] at h1
  cases h1

/-- Convert a finite nonempty set of nonempty words into a constant-free ai-semiring term. -/
noncomputable def finsetToTerm {α : Type*} (s : Finset (FreeSemigroup α)) (hs : s.Nonempty) :
    addIdempSemiring.Term α :=
  termListSum (s.toList.map FreeSemigroup.toTerm) (by
    cases h : s.toList with
    | nil => exact False.elim (finset_toList_ne_nil hs h)
    | cons _ _ => simp)

@[simp] theorem realize_finsetToTerm {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    (s : Finset (FreeSemigroup α)) (hs : s.Nonempty) (v : α → S) :
    (finsetToTerm s hs).realize v = finsetSum s hs (FreeSemigroup.lift v) := by
  classical
  have hne : s.toList.map FreeSemigroup.toTerm ≠ [] :=
    map_ne_nil_of_ne_nil (finset_toList_ne_nil hs)
  have h1 : (finsetToTerm s hs).realize v =
      listSum ((s.toList.map FreeSemigroup.toTerm).map (Term.realize v))
        (map_ne_nil_of_ne_nil hne) := by
    rw [finsetToTerm, realize_termListSum]
  rw [h1]
  refine natLE_antisymm ?_ ?_
  · refine listSum_natLE_of_forall _ fun x hx ↦ ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨t, ht, rfl⟩
    rw [List.mem_map] at ht
    rcases ht with ⟨w, hw, rfl⟩
    rw [FreeSemigroup.realize_toTerm]
    exact natLE_finsetSum hs (FreeSemigroup.lift v) (Finset.mem_toList.mp hw)
  · rw [finsetSum_natLE_iff]
    intro w hw
    have hw_mem : FreeSemigroup.lift v w ∈
        ((s.toList.map FreeSemigroup.toTerm).map (Term.realize v)) := by
      rw [List.mem_map]
      refine ⟨w.toTerm, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩,
        FreeSemigroup.realize_toTerm w v⟩
    exact natLE_listSum_of_mem _ hw_mem

@[simp] theorem wordSupport_finsetToTerm {α : Type*} [DecidableEq α]
    (s : Finset (FreeSemigroup α)) (hs : s.Nonempty) :
    (finsetToTerm s hs).wordSupport = s := by
  rw [← Term.realize_nonemptyFinLang_single]
  have h := realize_finsetToTerm (S := NonemptyFinLang α) s hs NonemptyFinLang.single
  ext w
  rw [h]
  constructor
  · intro hw
    have hall : natLE (finsetSum s hs (FreeSemigroup.lift NonemptyFinLang.single))
        (⟨s, hs⟩ : NonemptyFinLang α) := by
      rw [finsetSum_natLE_iff]
      intro u hu
      rw [NonemptyFinLang.lift_single, natLE_iff]
      refine Subtype.ext (Finset.ext fun x ↦ ?_)
      simp only [NonemptyFinLang.coe_add, NonemptyFinLang.coe_singleWord, Finset.mem_union,
        Finset.mem_singleton]
      exact ⟨fun h1 ↦ h1.elim (fun h1 ↦ h1 ▸ hu) id, fun h1 ↦ Or.inr h1⟩
    have hsub : ((finsetSum s hs (FreeSemigroup.lift NonemptyFinLang.single)).1 ∪ s) = s := by
      have := natLE_iff.mp hall
      simpa using congrArg Subtype.val this
    rw [← hsub, Finset.mem_union]
    exact Or.inl hw
  · intro hw
    have hle := natLE_finsetSum hs (FreeSemigroup.lift NonemptyFinLang.single) hw
    rw [NonemptyFinLang.lift_single, natLE_iff] at hle
    have hmem : w ∈ ({w} ∪ (finsetSum s hs (FreeSemigroup.lift NonemptyFinLang.single)).1) :=
      Finset.mem_union_left _ (Finset.mem_singleton_self w)
    change w ∈ (NonemptyFinLang.singleWord w +
      finsetSum s hs (FreeSemigroup.lift NonemptyFinLang.single)).1 at hmem
    rw [hle] at hmem
    exact hmem

end FinsetTerm

/-! ### Additional API on `AddIdempSemiring.ZeroAdjunction` (`S^0`) -/

section ZeroAdjunctionExtra

theorem zeroAdjunction_of_injective {S : Type u} :
    Function.Injective (ZeroAdjunction.of : S → ZeroAdjunction S) :=
  fun _ _ h ↦ ZeroAdjunction.of_inj.mp h

@[simp] theorem zeroAdjunction_powSucc_zero {S : Type u} [Mul S] (n : ℕ) :
    powSucc (ZeroAdjunction.zero : ZeroAdjunction S) n = ZeroAdjunction.zero := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp] theorem zeroAdjunction_powSucc_of {S : Type u} [Mul S] (a : S) (n : ℕ) :
    powSucc (ZeroAdjunction.of a) n = ZeroAdjunction.of (powSucc a n) := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

/-- Every element `0` is least under the natural order `natLE` on `S^0`. -/
theorem zeroAdjunction_natLE_zero {S : Type u} [AddIdempSemiring S] (x : ZeroAdjunction S) :
    natLE ZeroAdjunction.zero x := by
  rw [natLE_iff, ZeroAdjunction.zero_add]

theorem zeroAdjunction_natLE_of_iff {S : Type u} [AddIdempSemiring S] {a b : S} :
    natLE (ZeroAdjunction.of a) (ZeroAdjunction.of b) ↔ natLE a b := by
  simp only [natLE_iff, ZeroAdjunction.of_add_of, ZeroAdjunction.of_inj]

theorem zeroAdjunction_natLE_of_zero_iff {S : Type u} [AddIdempSemiring S] (a : S) :
    ¬ natLE (ZeroAdjunction.of a) ZeroAdjunction.zero := by
  rw [natLE_iff, ZeroAdjunction.add_zero]
  exact ZeroAdjunction.of_ne_zero a

/-- Word evaluation in `ZeroAdjunction S` vanishes iff some letter evaluates to `0`. -/
theorem zeroAdjunction_lift_eq_zero_iff {S : Type u} [AddIdempSemiring S] {α : Type*}
    (v : α → ZeroAdjunction S) (w : FreeSemigroup α) :
    FreeSemigroup.lift v w = ZeroAdjunction.zero ↔ ∃ a ∈ w.toList, v a = ZeroAdjunction.zero := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.toList_of]
  | ih2 a w _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_of]
    cases ha : v a with
    | zero =>
      simp only [ZeroAdjunction.zero_mul, true_iff]
      exact ⟨a, by simp, ha⟩
    | of x =>
      cases hw : FreeSemigroup.lift v w with
      | zero =>
        simp only [ZeroAdjunction.mul_zero, true_iff]
        obtain ⟨b, hb, hbv⟩ := ih.mp hw
        exact ⟨b, List.mem_append.mpr (Or.inr hb), hbv⟩
      | of y =>
        rw [ZeroAdjunction.of_mul_of]
        refine iff_of_false (ZeroAdjunction.of_ne_zero _) ?_
        rintro ⟨b, hb, hbv⟩
        rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with rfl | hb
        · rw [ha] at hbv; cases hbv
        · have := ih.mpr ⟨b, hb, hbv⟩
          rw [hw] at this; cases this

/-- If every letter of `w` evaluates in `S`, then
`FreeSemigroup.lift v w = ZeroAdjunction.of (FreeSemigroup.lift g w)`. -/
theorem zeroAdjunction_lift_eq_of {S : Type u} [AddIdempSemiring S] {α : Type*}
    {v : α → ZeroAdjunction S} {w : FreeSemigroup α} {g : α → S}
    (hg : ∀ a ∈ w.toList, v a = ZeroAdjunction.of (g a)) :
    FreeSemigroup.lift v w = ZeroAdjunction.of (FreeSemigroup.lift g w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    simp only [FreeSemigroup.lift_of]
    exact hg a (by simp)
  | ih2 a w _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    have ha := hg a (by simp [FreeSemigroup.toList_mul])
    have hw := ih (fun b hb ↦ hg b (by simp [FreeSemigroup.toList_mul, hb]))
    rw [ha, hw, ZeroAdjunction.of_mul_of]

theorem zeroAdjunction_lift_of_comp {S : Type u} [AddIdempSemiring S] {α : Type*}
    (g : α → S) (w : FreeSemigroup α) :
    FreeSemigroup.lift (ZeroAdjunction.of ∘ g) w = ZeroAdjunction.of (FreeSemigroup.lift g w) :=
  zeroAdjunction_lift_eq_of fun _ _ ↦ rfl

theorem zeroAdjunction_realize_of_comp {S : Type u} [AddIdempSemiring S] {α : Type*}
    (g : α → S) (t : addIdempSemiring.Term α) :
    t.realize (ZeroAdjunction.of ∘ g) = ZeroAdjunction.of (t.realize g) := by
  have hcoe : (⇑(ZeroAdjunction.ofEmbedding S).toHom : S → ZeroAdjunction S) =
      ZeroAdjunction.of := funext ZeroAdjunction.ofEmbedding_apply
  simpa only [hcoe] using
    HomClass.realize_term (ZeroAdjunction.ofEmbedding S).toHom (v := g) (t := t)

end ZeroAdjunctionExtra

/-! ### Restriction `D_q(u)`, Proposition `cor:absorption`, and Lemma `lem:restriction` -/

section AbsorptionCriterion

private lemma of_finsetSum {S ι : Type*} [AddIdempSemiring S]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → S) :
    ZeroAdjunction.of (finsetSum s hs f) = finsetSum s hs (ZeroAdjunction.of ∘ f) := by
  classical
  induction s using Finset.induction with
  | empty => cases hs with | intro _ h => exact (Finset.notMem_empty _ h).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [finsetSum_insert hne, finsetSum_insert hne, ← ih hne, Function.comp_apply,
        ZeroAdjunction.of_add_of]

/-- Restricted word support `D_q(u) = {p ∈ u.wordSupport | p.vars ⊆ q.vars}`. -/
def restrictWord {α : Type*} [DecidableEq α] (q : FreeSemigroup α)
    (u : addIdempSemiring.Term α) : Finset (FreeSemigroup α) :=
  u.wordSupport.filter fun p ↦ p.vars ⊆ q.vars

@[simp] theorem mem_restrictWord {α : Type*} [DecidableEq α] {q p : FreeSemigroup α}
    {u : addIdempSemiring.Term α} :
    p ∈ restrictWord q u ↔ p ∈ u.wordSupport ∧ p.vars ⊆ q.vars :=
  Finset.mem_filter

/-- **Proposition `cor:absorption` (Zero-adjunction criterion)**: for a nonempty ai-semiring `S`,
`S^0 ⊨ q ⪯ u` iff `D_q(u) ≠ ∅` and `S ⊨ q ⪯ D_q(u)`. -/
theorem zeroAdjunction_satisfies_word_absorb_iff {S : Type u} [AddIdempSemiring S] [Nonempty S]
    {α : Type*} [DecidableEq α] (q : FreeSemigroup α) (u : addIdempSemiring.Term α) :
    SatisfiesEquation (ZeroAdjunction S) (addTerm q.toTerm u) u ↔
      ∃ hD : (restrictWord q u).Nonempty,
        SatisfiesEquation S (addTerm q.toTerm (finsetToTerm (restrictWord q u) hD))
          (finsetToTerm (restrictWord q u) hD) := by
  classical
  constructor
  · intro hsat
    have hDne : (restrictWord q u).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨s₀⟩ := ‹Nonempty S›
      let v : α → ZeroAdjunction S :=
        fun a ↦ if a ∈ q.vars then ZeroAdjunction.of s₀ else ZeroAdjunction.zero
      have hq : q.toTerm.realize v = ZeroAdjunction.of (FreeSemigroup.lift (fun _ ↦ s₀) q) := by
        rw [FreeSemigroup.realize_toTerm]
        exact zeroAdjunction_lift_eq_of fun a ha ↦ by simp [v, ha]
      have hu : u.realize v = ZeroAdjunction.zero := by
        rw [realize_eq_finsetSum_wordSupport]
        have hall : ∀ w ∈ u.wordSupport, FreeSemigroup.lift v w = ZeroAdjunction.zero :=
          fun w hw ↦ by
            have hnot : ¬ w.vars ⊆ q.vars := fun hsub ↦ by
              have hmem : w ∈ restrictWord q u := mem_restrictWord.mpr ⟨hw, hsub⟩
              rw [hemp] at hmem; exact Finset.notMem_empty w hmem
            rw [Finset.not_subset] at hnot
            obtain ⟨a, haw, haq⟩ := hnot
            refine (zeroAdjunction_lift_eq_zero_iff v w).mpr
              ⟨a, FreeSemigroup.mem_vars.mp haw, ?_⟩
            exact ite_eq_right_of_eq_false _ _ (eq_false haq)
        have hle : natLE (finsetSum u.wordSupport u.wordSupport_nonempty (FreeSemigroup.lift v))
            ZeroAdjunction.zero :=
          (finsetSum_natLE_iff _ _).mpr fun w hw ↦ by rw [hall w hw]
        exact natLE_antisymm hle (zeroAdjunction_natLE_zero _)
      have hv := hsat v
      rw [realize_addTerm, hq, hu, ZeroAdjunction.add_zero] at hv
      exact ZeroAdjunction.of_ne_zero _ hv
    refine ⟨hDne, fun g ↦ ?_⟩
    let v : α → ZeroAdjunction S :=
      fun a ↦ if a ∈ q.vars then ZeroAdjunction.of (g a) else ZeroAdjunction.zero
    have hv : (addTerm q.toTerm u).realize v = u.realize v := hsat v
    rw [realize_addTerm, FreeSemigroup.realize_toTerm] at hv
    have hq : FreeSemigroup.lift v q = ZeroAdjunction.of (FreeSemigroup.lift g q) :=
      zeroAdjunction_lift_eq_of fun a ha ↦ by simp [v, ha]
    have hu : u.realize v =
        ZeroAdjunction.of (finsetSum (restrictWord q u) hDne (FreeSemigroup.lift g)) := by
      rw [realize_eq_finsetSum_wordSupport]
      refine natLE_antisymm ?_ ?_
      · rw [finsetSum_natLE_iff]
        intro w hw
        by_cases hsub : w.vars ⊆ q.vars
        · have hwD : w ∈ restrictWord q u := mem_restrictWord.mpr ⟨hw, hsub⟩
          have hwl : FreeSemigroup.lift v w = ZeroAdjunction.of (FreeSemigroup.lift g w) :=
            zeroAdjunction_lift_eq_of fun a ha ↦ by
              have haq : a ∈ q.vars := hsub (FreeSemigroup.mem_vars.mpr ha)
              simp [v, FreeSemigroup.mem_vars.mp haq]
          rw [hwl, zeroAdjunction_natLE_of_iff]
          exact natLE_finsetSum hDne (FreeSemigroup.lift g) hwD
        · rw [Finset.not_subset] at hsub
          obtain ⟨a, haw, haq⟩ := hsub
          have hwl : FreeSemigroup.lift v w = ZeroAdjunction.zero :=
            (zeroAdjunction_lift_eq_zero_iff v w).mpr
              ⟨a, FreeSemigroup.mem_vars.mp haw, ite_eq_right_of_eq_false _ _ (eq_false haq)⟩
          rw [hwl]; exact zeroAdjunction_natLE_zero _
      · rw [of_finsetSum, finsetSum_natLE_iff]
        intro w' hw'
        have hwl : FreeSemigroup.lift v w' = ZeroAdjunction.of (FreeSemigroup.lift g w') :=
          zeroAdjunction_lift_eq_of fun a ha ↦ by
            have haq : a ∈ q.vars := (mem_restrictWord.mp hw').2 (FreeSemigroup.mem_vars.mpr ha)
            simp [v, FreeSemigroup.mem_vars.mp haq]
        change natLE (ZeroAdjunction.of (FreeSemigroup.lift g w')) _
        rw [← hwl]
        exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift v)
          (mem_restrictWord.mp hw').1
    rw [hq, hu, ZeroAdjunction.of_add_of, ZeroAdjunction.of_inj] at hv
    simpa only [realize_addTerm, FreeSemigroup.realize_toTerm, realize_finsetToTerm] using hv
  · rintro ⟨hDne, hSsat⟩ v
    rw [realize_addTerm, FreeSemigroup.realize_toTerm]
    by_cases hzero : ∃ a ∈ q.toList, v a = ZeroAdjunction.zero
    · have hqz : FreeSemigroup.lift v q = ZeroAdjunction.zero :=
        (zeroAdjunction_lift_eq_zero_iff v q).mpr hzero
      rw [hqz, ZeroAdjunction.zero_add]
    · push Not at hzero
      have hof : ∀ a ∈ q.vars, ∃ x : S, v a = ZeroAdjunction.of x := fun a ha ↦ by
        cases h : v a with
        | zero => exact False.elim (hzero a (FreeSemigroup.mem_vars.mp ha) h)
        | of x => exact ⟨x, rfl⟩
      obtain ⟨s₀⟩ := ‹Nonempty S›
      let g : α → S := fun a ↦
        match v a with
        | .zero => s₀
        | .of x => x
      have hg : ∀ a ∈ q.vars, v a = ZeroAdjunction.of (g a) := fun a ha ↦ by
        obtain ⟨x, hx⟩ := hof a ha
        simp [g, hx]
      have hq : FreeSemigroup.lift v q = ZeroAdjunction.of (FreeSemigroup.lift g q) :=
        zeroAdjunction_lift_eq_of fun a ha ↦ hg a (FreeSemigroup.mem_vars.mpr ha)
      have hS := hSsat g
      simp only [realize_addTerm, FreeSemigroup.realize_toTerm, realize_finsetToTerm] at hS
      have hD_le : natLE
          (ZeroAdjunction.of (finsetSum (restrictWord q u) hDne (FreeSemigroup.lift g)))
          (u.realize v) := by
        rw [realize_eq_finsetSum_wordSupport, of_finsetSum, finsetSum_natLE_iff]
        intro w hw
        have hw' := mem_restrictWord.mp hw
        have hwl : FreeSemigroup.lift v w = ZeroAdjunction.of (FreeSemigroup.lift g w) :=
          zeroAdjunction_lift_eq_of fun a ha ↦ hg a (hw'.2 (FreeSemigroup.mem_vars.mpr ha))
        change natLE (ZeroAdjunction.of (FreeSemigroup.lift g w)) _
        rw [← hwl]
        exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift v) hw'.1
      have hq_le_D : natLE (ZeroAdjunction.of (FreeSemigroup.lift g q))
          (ZeroAdjunction.of (finsetSum (restrictWord q u) hDne (FreeSemigroup.lift g))) := by
        rw [zeroAdjunction_natLE_of_iff, natLE_iff]; exact hS
      exact (natLE_iff.mp (natLE_trans (hq ▸ hq_le_D) hD_le))

/-- Pointwise semantic formulation of `cor:absorption`. -/
theorem zeroAdjunction_satisfies_word_absorb_iff_natLE {S : Type u} [AddIdempSemiring S]
    [Nonempty S] {α : Type*} [DecidableEq α] (q : FreeSemigroup α)
    (u : addIdempSemiring.Term α) :
    SatisfiesEquation (ZeroAdjunction S) (addTerm q.toTerm u) u ↔
      ∃ hD : (restrictWord q u).Nonempty,
        ∀ v : α → S, natLE (FreeSemigroup.lift v q)
          (finsetSum (restrictWord q u) hD (FreeSemigroup.lift v)) := by
  rw [zeroAdjunction_satisfies_word_absorb_iff]
  refine exists_congr fun hD ↦ ?_
  simp only [satisfiesEquation_iff, realize_addTerm, FreeSemigroup.realize_toTerm,
    realize_finsetToTerm, natLE_iff]

/-- **Lemma `lem:restriction` (Identity criterion for zero extensions)**: for a nonempty ai-semiring
`S`, `S^0 ⊨ u ≈ v` iff every word `p ∈ u` is absorbed by `D_p(v)` in `S` and every word `q ∈ v`
is absorbed by `D_q(u)` in `S`. -/
theorem zeroAdjunction_satisfiesEquation_iff {S : Type u} [AddIdempSemiring S] [Nonempty S]
    {α : Type*} [DecidableEq α] (u v : addIdempSemiring.Term α) :
    SatisfiesEquation (ZeroAdjunction S) u v ↔
      (∀ p ∈ u.wordSupport, ∃ hD : (restrictWord p v).Nonempty,
        SatisfiesEquation S (addTerm p.toTerm (finsetToTerm (restrictWord p v) hD))
          (finsetToTerm (restrictWord p v) hD)) ∧
      (∀ q ∈ v.wordSupport, ∃ hD : (restrictWord q u).Nonempty,
        SatisfiesEquation S (addTerm q.toTerm (finsetToTerm (restrictWord q u) hD))
          (finsetToTerm (restrictWord q u) hD)) := by
  rw [AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb]
  refine and_congr ?_ ?_
  · exact forall₂_congr fun p _ ↦ zeroAdjunction_satisfies_word_absorb_iff p v
  · exact forall₂_congr fun q _ ↦ zeroAdjunction_satisfies_word_absorb_iff q u

end AbsorptionCriterion

end Papers.arxiv_2610_23478
