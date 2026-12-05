module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2610_23478.MirrorWord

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
# Syntactic Quotients, Shifted Mirror Words, and Graph Semiring Membership (`§4.2`)

This module formalizes the syntactic-quotient machinery and graph-semiring membership proof from
Section 4.2 of `arXiv:2610.23478`:

1. **Syntactic quotients (`lem:syntactic-membership`)**: finiteness of `SyntacticQuotient P` over
   finite alphabets and languages (`finite_syntacticQuotient`) and the absorption membership
   criterion `syntacticQuotient_mem_variety`.
2. **Shifted mirror words**: the shifted mirror word `shiftMirrorWord n` (`w_n`), its codeword
   morphism `shiftCode` (`infix_shiftMirrorWordList_iff`), and the embedding
   `shiftMirrorWordEmbedding : S(w_n) ↪ A_{n+1}` yielding `V(S(w_n)) ⊆ W_{n+1}`
   (`variety_shiftMirrorWord_subset_varietyW_succ`).
3. **Graph semirings `T_{n,G}` (`lem:adjacent-graph`, membership part)**: the graph language
   `graphLang n G` (`P_{n,G}`), additive premise `graphTerm` (`u_{n,G}`), finite syntactic
   quotient `graphSemiring n G` (`T_{n,G}`), finiteness `graphSemiring_finite`, and the inclusion
   `graphSemiring_mem_varietyW_succ` (`T_{n,G} ∈ W_{n+1}` for every `n ≥ 1` and finite simple
   graph `G` with at least one edge).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Shared Algebraic & Word-Semiring Helpers -/

section Helpers

lemma satisfiesEquation_bundled_iff {S : Type*} [AddIdempSemiring S]
    [s : addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    {α : Type*} {t₁ t₂ : addIdempSemiring.Term α} :
    SatisfiesEquation (bundled S) t₁ t₂ ↔ SatisfiesEquation S t₁ t₂ :=
  satisfiesEquation_iff_of_compatible (s₁ := @toStructure S _) (s₂ := s)

lemma varietyV_def' (n : ℕ) :
    varietyV n = AddIdempSemiring.variety (MirrorWordFlatSemiring n) := rfl

lemma varietyW_def' (n : ℕ) :
    varietyW n = AddIdempSemiring.variety (HatMirrorWordSemiring n) := rfl

lemma bundled_mem_variety (S : Type u) [AddIdempSemiring S] :
    bundled S ∈ AddIdempSemiring.variety S := by
  rw [AddIdempSemiring.variety_def]
  exact subset_classHSP _ (Set.mem_singleton _)

lemma variety_subset_of_mem {S : Type u} [AddIdempSemiring S]
    {K : Set (Bundled.{u} addIdempSemiring.Structure)} (hK : IsEquationalVariety K)
    (hS : bundled S ∈ K) : AddIdempSemiring.variety S ⊆ K := by
  have hcl := isEquationalVariety_iff_closed.mp hK
  rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
    Set.singleton_subset_iff]
  exact hS

lemma satisfiesEquation_relabel_equiv {S : Type*} [addIdempSemiring.Structure S]
    {α β : Type*} (e : α ≃ β) {t₁ t₂ : addIdempSemiring.Term α} :
    SatisfiesEquation S (t₁.relabel e) (t₂.relabel e) ↔ SatisfiesEquation S t₁ t₂ := by
  refine ⟨fun h v ↦ ?_, fun h ↦ h.relabel e⟩
  have hv := h (v ∘ e.symm)
  simp only [Term.realize_relabel] at hv
  have hcomp : (v ∘ e.symm) ∘ e = v := funext fun a ↦ congrArg v (e.symm_apply_apply a)
  rwa [hcomp] at hv

private lemma finset_card_toList_eq {α : Type*} [DecidableEq α] {l : List α}
    (hlen : l.toFinset.card = l.length) : l.Nodup :=
  Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp hlen)

private lemma lift_flatWord_eq_word_of_mem {α β : Type*}
    (W : Set (FreeSemigroup β)) (f : α → β)
    (hf : ∀ a : α, FreeSemigroup.of (f a) ∈ wordSubwords W)
    (l : List α) (hl : l ≠ [])
    (hmem : FreeSemigroup.ofList (l.map f) (by simpa using hl) ∈ wordSubwords W) :
    FreeSemigroup.lift (fun a ↦ FlatWordSemiring.word (FreeSemigroup.of (f a)) (hf a))
        (FreeSemigroup.ofList l hl) =
      FlatWordSemiring.word (FreeSemigroup.ofList (l.map f) (by simpa using hl)) hmem := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      have hofa : FreeSemigroup.ofList [a] hl = FreeSemigroup.of a :=
        FreeSemigroup.toList_injective (by simp)
      rw [hofa, FreeSemigroup.lift_of, FlatWordSemiring.word_inj]
      exact FreeSemigroup.toList_injective (by simp)
    | cons b t' =>
      have hsub : FreeSemigroup.ofList ((b :: t').map f) (by simp) ∈ wordSubwords W := by
        rcases hmem with ⟨w, hw, hinf⟩
        refine ⟨w, hw, ?_⟩
        rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList] at hinf ⊢
        exact List.IsInfix.trans ⟨[f a], [], by simp⟩ hinf
      have hmul : FreeSemigroup.ofList (a :: b :: t') (List.cons_ne_nil a (b :: t')) =
          FreeSemigroup.of a * FreeSemigroup.ofList (b :: t') (List.cons_ne_nil b t') :=
        FreeSemigroup.toList_injective (by simp)
      rw [hmul, map_mul, FreeSemigroup.lift_of, ih (List.cons_ne_nil b t') hsub]
      have hml : FreeSemigroup.of (f a) * FreeSemigroup.ofList ((b :: t').map f) (by simp) =
          FreeSemigroup.ofList ((a :: b :: t').map f) (by simp) :=
        FreeSemigroup.toList_injective (by simp)
      have hm' : FreeSemigroup.of (f a) * FreeSemigroup.ofList ((b :: t').map f) (by simp) ∈
          wordSubwords W := hml ▸ hmem
      rw [FlatWordSemiring.mul_word_word_of_mem _ _ hm', FlatWordSemiring.word_inj]
      exact hml

private lemma lift_flatWord_of_letters {α β : Type*}
    (W : Set (FreeSemigroup β)) (f : α → β)
    (hf : ∀ a : α, FreeSemigroup.of (f a) ∈ wordSubwords W) (q : FreeSemigroup α) :
    (FreeSemigroup.lift (fun a ↦ FlatWordSemiring.word (FreeSemigroup.of (f a)) (hf a)) q =
        FlatWordSemiring.zero) ∨
      (∃ hq : FreeSemigroup.ofList (q.toList.map f) (by simp) ∈ wordSubwords W,
        FreeSemigroup.lift (fun a ↦ FlatWordSemiring.word (FreeSemigroup.of (f a)) (hf a)) q =
          FlatWordSemiring.word (FreeSemigroup.ofList (q.toList.map f) (by simp)) hq) := by
  classical
  by_cases hmem : FreeSemigroup.ofList (q.toList.map f) (by simp) ∈ wordSubwords W
  · right
    refine ⟨hmem, ?_⟩
    have h := lift_flatWord_eq_word_of_mem W f hf q.toList q.toList_ne_nil hmem
    rwa [FreeSemigroup.ofList_toList] at h
  · left
    induction q using FreeSemigroup.recOnMul with
    | ih1 a =>
      exfalso
      have heq : FreeSemigroup.ofList ((FreeSemigroup.of a).toList.map f) (by simp) =
          FreeSemigroup.of (f a) := FreeSemigroup.toList_injective (by simp)
      exact hmem (heq ▸ hf a)
    | @ih2 a q _ ih =>
      rw [map_mul, FreeSemigroup.lift_of]
      by_cases hq : FreeSemigroup.ofList (q.toList.map f) (by simp) ∈ wordSubwords W
      · have hq' := lift_flatWord_eq_word_of_mem W f hf q.toList q.toList_ne_nil hq
        rw [FreeSemigroup.ofList_toList] at hq'
        rw [hq']
        have hml : FreeSemigroup.of (f a) * FreeSemigroup.ofList (q.toList.map f) (by simp) =
            FreeSemigroup.ofList ((FreeSemigroup.of a * q).toList.map f) (by simp) :=
          FreeSemigroup.toList_injective (by simp)
        have hnot : FreeSemigroup.of (f a) * FreeSemigroup.ofList (q.toList.map f) (by simp) ∉
            wordSubwords W := hml ▸ hmem
        rw [FlatWordSemiring.mul_word_word_of_notMem _ _ hnot, FlatWordSemiring.zero_eq]
      · rw [ih hq, FlatWordSemiring.zero_eq, mul_zero]

lemma finsetSum_const_of_mem {S ι : Type*} [AddIdempSemiring S] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → S) (c : S) (hf : ∀ p ∈ s, f p = c) :
    finsetSum s hs f = c := by
  have ⟨p₀, hp₀⟩ := hs
  refine natLE_antisymm ((finsetSum_natLE_iff hs f).mpr fun p hp ↦ (hf p hp) ▸ natLE_refl _) ?_
  have hle := natLE_finsetSum hs f hp₀
  rwa [hf p₀ hp₀] at hle

lemma flatWord_eq_of_natLE_word {β : Type*} {W : Set (FreeSemigroup β)}
    {x : FlatWordSemiring W} {w : FreeSemigroup β} {hw : w ∈ wordSubwords W}
    (hle : natLE x (FlatWordSemiring.word w hw)) :
    x = FlatWordSemiring.word w hw := by
  by_contra hne
  rw [natLE_iff, FlatWordSemiring.add_eq_of_ne hne] at hle
  exact (FlatWordSemiring.word_ne_zero w hw) hle.symm

lemma zeroExtension_of_zero_add {S : Type*} [AddIdempSemiring S] [IsFlatSemiring S]
    {z : S} (hz : z = flatZero S) (y : ZeroAdjunction S) :
    ZeroAdjunction.of z + y = ZeroAdjunction.of z := by
  cases y with
  | zero => rw [ZeroAdjunction.add_zero]
  | of a => rw [ZeroAdjunction.of_add_of, hz, flatZero_add]

lemma zeroExtension_natLE_zero_iff {S : Type*} [AddIdempSemiring S] {x : ZeroAdjunction S} :
    natLE x ZeroAdjunction.zero ↔ x = ZeroAdjunction.zero := by
  cases x with
  | zero => exact iff_of_true (natLE_refl _) rfl
  | of a =>
    exact iff_of_false (zeroAdjunction_natLE_of_zero_iff a) (ZeroAdjunction.of_ne_zero a)

lemma hatMirrorWord_natLE_of_word {n : ℕ} {x : HatMirrorWordSemiring n}
    {w : FreeSemigroup ℕ} {hw : w ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))}
    (hle : natLE x (ZeroAdjunction.of (FlatWordSemiring.word w hw))) :
    x = ZeroAdjunction.zero ∨ x = ZeroAdjunction.of (FlatWordSemiring.word w hw) := by
  cases x with
  | zero => exact Or.inl rfl
  | of a =>
    rw [zeroAdjunction_natLE_of_iff] at hle
    exact Or.inr (congrArg ZeroAdjunction.of (flatWord_eq_of_natLE_word hle))

private lemma d2_absorb_vars_subset {α : Type*} [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (q : FreeSemigroup α)
    (hD2 : SatisfiesEquation D2 (addTerm q.toTerm (finsetToTerm P hP)) (finsetToTerm P hP)) :
    ∃ r ∈ P, r.vars ⊆ q.vars := by
  have h := ((satisfiesEquation_D2_iff_forall_vars _ _).mp hD2).1 q (by simp)
  simpa [wordSupport_finsetToTerm] using h

end Helpers

/-! ### Syntactic Quotients & `lem:syntactic-membership` -/

section SyntacticMembership

private def prependVal {S X : Type*} [Semigroup S] (v : X → S) : List X → S → S
  | [], x => x
  | a :: t, x => FreeSemigroup.lift v ⟨a, t⟩ * x

private def appendVal {S X : Type*} [Semigroup S] (v : X → S) (x : S) : List X → S
  | [] => x
  | a :: t => x * FreeSemigroup.lift v ⟨a, t⟩

private lemma wrapVal_lift {S X : Type*} [Semigroup S] (v : X → S) (l : List X)
    (w : FreeSemigroup X) (r : List X) :
    FreeSemigroup.lift v (FreeSemigroup.wrapList l w r) =
      appendVal v (prependVal v l (FreeSemigroup.lift v w)) r := by
  have hp : FreeSemigroup.lift v (FreeSemigroup.prependList l w) =
      prependVal v l (FreeSemigroup.lift v w) := by
    cases l with
    | nil => rfl
    | cons a t =>
      have heq : FreeSemigroup.prependList (a :: t) w = ⟨a, t⟩ * w :=
        FreeSemigroup.toList_injective (by
          rw [FreeSemigroup.toList_prependList, FreeSemigroup.toList_mul]; rfl)
      rw [heq, map_mul]; rfl
  have ha : ∀ u : FreeSemigroup X, FreeSemigroup.lift v (FreeSemigroup.appendList u r) =
      appendVal v (FreeSemigroup.lift v u) r := fun u ↦ by
    cases r with
    | nil =>
      have heq : FreeSemigroup.appendList u [] = u := FreeSemigroup.toList_injective (by simp)
      rw [heq]; rfl
    | cons a t =>
      have heq : FreeSemigroup.appendList u (a :: t) = u * ⟨a, t⟩ :=
        FreeSemigroup.toList_injective (by
          rw [FreeSemigroup.toList_appendList, FreeSemigroup.toList_mul]; rfl)
      rw [heq, map_mul]; rfl
  rw [FreeSemigroup.wrapList_def, ha, hp]

private lemma prependVal_mono {S X : Type*} [AddIdempSemiring S] (v : X → S) (l : List X)
    {x y : S} (h : natLE x y) : natLE (prependVal v l x) (prependVal v l y) := by
  cases l with | nil => exact h | cons _ _ => exact mul_natLE_mul_left _ h

private lemma appendVal_mono {S X : Type*} [AddIdempSemiring S] (v : X → S) {x y : S}
    (r : List X) (h : natLE x y) : natLE (appendVal v x r) (appendVal v y r) := by
  cases r with | nil => exact h | cons _ _ => exact mul_natLE_mul_right h _

private lemma prependVal_finsetSum {S X ι : Type*} [AddIdempSemiring S] (v : X → S)
    (l : List X) (s : Finset ι) (hs : s.Nonempty) (f : ι → S) :
    prependVal v l (finsetSum s hs f) = finsetSum s hs fun i ↦ prependVal v l (f i) := by
  cases l with | nil => rfl | cons _ _ => exact mul_finsetSum _ hs f

private lemma appendVal_finsetSum {S X ι : Type*} [AddIdempSemiring S] (v : X → S)
    (s : Finset ι) (hs : s.Nonempty) (f : ι → S) (r : List X) :
    appendVal v (finsetSum s hs f) r = finsetSum s hs fun i ↦ appendVal v (f i) r := by
  cases r with | nil => rfl | cons _ _ => exact finsetSum_mul hs _ _

/-- **Finiteness of syntactic quotients**: whenever `X` and `P` are finite, the syntactic
quotient `SyntacticQuotient P` (`D(P)`) is finite. -/
theorem finite_syntacticQuotient {X : Type*} [DecidableEq X] [Finite X]
    {P : Set (FreeSemigroup X)} (hP : P.Finite) : Finite (SyntacticQuotient P) := by
  classical
  let L : ℕ := hP.toFinset.sup fun p ↦ p.toList.length
  let BoundList := { l : List X // l.length ≤ L }
  have hfinBound : Finite BoundList := by
    let enc : BoundList → (Fin (L + 1) → Option X) := fun l i ↦ l.1[i.1]?
    refine Finite.of_injective enc fun a b hab ↦ Subtype.ext (List.ext_getElem? fun k ↦ ?_)
    by_cases hk : k < L + 1
    · exact congrFun hab ⟨k, hk⟩
    · have ha : a.1.length ≤ k := le_trans a.2 (by omega)
      have hb : b.1.length ≤ k := le_trans b.2 (by omega)
      rw [List.getElem?_eq_none ha, List.getElem?_eq_none hb]
  let Ctx := BoundList × BoundList
  let profile (F : NonemptyFinLang X) : Ctx → Prop :=
    fun c ↦ ∀ w ∈ F.1, FreeSemigroup.wrapList c.1.1 w c.2.1 ∈ P
  let toProf : SyntacticQuotient P → (Ctx → Prop) :=
    Quotient.lift profile fun F₁ F₂ h ↦ funext fun c ↦ propext (h c.1.1 c.2.1)
  have hnot_long : ∀ (F : NonemptyFinLang X) {l r : List X},
      (L < l.length ∨ L < r.length) →
      ¬ ∀ w ∈ F.1, FreeSemigroup.wrapList l w r ∈ P := fun F l r hlong hF ↦ by
    obtain ⟨w, hw⟩ := F.2
    have hle : (FreeSemigroup.wrapList l w r).toList.length ≤ L :=
      Finset.le_sup (f := fun p : FreeSemigroup X ↦ p.toList.length)
        (hP.mem_toFinset.mpr (hF w hw))
    rw [FreeSemigroup.toList_wrapList, List.length_append, List.length_append] at hle
    have hpos : 0 < w.toList.length := List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
    omega
  refine Finite.of_injective toProf fun q₁ q₂ hq ↦ ?_
  obtain ⟨F₁, rfl⟩ := SyntacticQuotient.mk_surjective P q₁
  obtain ⟨F₂, rfl⟩ := SyntacticQuotient.mk_surjective P q₂
  rw [SyntacticQuotient.mk_eq_iff, syntacticCongruence_rel]
  intro l r
  by_cases hctx : l.length ≤ L ∧ r.length ≤ L
  · exact eq_iff_iff.mp (congrFun hq (⟨l, hctx.1⟩, ⟨r, hctx.2⟩))
  · have hlong : L < l.length ∨ L < r.length := by omega
    exact iff_of_false (hnot_long F₁ hlong) (hnot_long F₂ hlong)

/-- **Proposition `lem:syntactic-membership`**: let `K` be an equational variety of ai-semirings
and let `P ⊆ X^+` be finite and nonempty with additive term `w`. If every word `q ∈ X^+`
satisfying `K ⊨ q ⪯ w` belongs to `P`, then `D(P) = SyntacticQuotient P ∈ K`. -/
theorem syntacticQuotient_mem_variety {X : Type u} [DecidableEq X]
    {K : Set (Bundled.{u} addIdempSemiring.Structure)} (hK : IsEquationalVariety K)
    (hKai : K ⊆ aiSemiringClass.{u}) (P : Finset (FreeSemigroup X)) (hP : P.Nonempty)
    (habs : ∀ q : FreeSemigroup X,
      (∀ A ∈ K, SatisfiesEquation A (addTerm q.toTerm (finsetToTerm P hP)) (finsetToTerm P hP)) →
        q ∈ P) :
    bundled (SyntacticQuotient (P : Set (FreeSemigroup X))) ∈ K := by
  rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hK,
    mem_modelsFinEquations_iff]
  rintro ⟨m, s, t⟩ hst
  rw [satisfiesEquation_bundled_iff]
  intro v
  choose σ hσ using fun i ↦ SyntacticQuotient.mk_surjective (P : Set (FreeSemigroup X)) (v i)
  have hv : SyntacticQuotient.mk (P : Set (FreeSemigroup X)) ∘ σ = v := funext hσ
  rw [← hv, HomClass.realize_term (SyntacticQuotient.mk _),
    HomClass.realize_term (SyntacticQuotient.mk _), SyntacticQuotient.mk_eq_iff,
    syntacticCongruence_rel]
  let F := s.realize σ
  let G := t.realize σ
  let τ : Fin m → addIdempSemiring.Term X := fun i ↦ finsetToTerm (σ i).1 (σ i).2
  have hsupp : ∀ u : addIdempSemiring.Term (Fin m), (u.subst τ).wordSupport = (u.realize σ).1 := by
    intro u
    rw [Term.wordSupport_subst]
    have hρ : (fun i ↦ (⟨(τ i).wordSupport, (τ i).wordSupport_nonempty⟩ :
        NonemptyFinLang X)) = σ :=
      funext fun i ↦ Subtype.ext (wordSupport_finsetToTerm _ _)
    rw [hρ]
  have himp : ∀ (s' t' : addIdempSemiring.Term (Fin m)) (F' G' : NonemptyFinLang X),
      F' = s'.realize σ → G' = t'.realize σ →
      (∀ A ∈ K, SatisfiesEquation A s' t') →
      ∀ l r : List X,
        (∀ w ∈ F'.1, FreeSemigroup.wrapList l w r ∈ (P : Set (FreeSemigroup X))) →
        ∀ g ∈ G'.1, FreeSemigroup.wrapList l g r ∈ (P : Set (FreeSemigroup X)) := by
    intro s' t' F' G' hF' hG' hKst' l r hFl g hg
    refine habs (FreeSemigroup.wrapList l g r) fun A hA ↦ ?_
    let instA : AddIdempSemiring A := ofMemAiSemiringClass (hKai hA)
    have hstr : @toStructure A instA = A.str := toStructure_ofMemAiSemiringClass (hKai hA)
    have hcomp : @CompatibleAddIdempSemiring A instA.toAdd instA.toMul A.str := by
      rw [← hstr]; exact instCompatibleToStructure
    have hsat_st : SatisfiesEquation A (s'.subst τ) (t'.subst τ) := (hKst' A hA).subst τ
    intro vA
    rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff (S := A)]
    have hFG : finsetSum F'.1 F'.2 (FreeSemigroup.lift vA) =
        finsetSum G'.1 G'.2 (FreeSemigroup.lift vA) := by
      have hsub := hsat_st vA
      rw [@realize_eq_finsetSum_wordSupport A X instA A.str hcomp _ (s'.subst τ) vA,
        @realize_eq_finsetSum_wordSupport A X instA A.str hcomp _ (t'.subst τ) vA] at hsub
      exact (finsetSum_congr _ _ (hF' ▸ (hsupp s').symm) fun _ _ ↦ rfl).trans
        (hsub.trans (finsetSum_congr _ _ (hG' ▸ hsupp t') fun _ _ ↦ rfl))
    have h1 : natLE (FreeSemigroup.lift vA (FreeSemigroup.wrapList l g r))
        (appendVal vA (prependVal vA l (finsetSum G'.1 G'.2 (FreeSemigroup.lift vA))) r) := by
      rw [wrapVal_lift]
      exact appendVal_mono vA r (prependVal_mono vA l (natLE_finsetSum G'.2 _ hg))
    have h2 : appendVal vA (prependVal vA l (finsetSum F'.1 F'.2 (FreeSemigroup.lift vA))) r =
        finsetSum F'.1 F'.2 (fun w ↦ FreeSemigroup.lift vA (FreeSemigroup.wrapList l w r)) := by
      rw [prependVal_finsetSum, appendVal_finsetSum]
      exact finsetSum_congr _ _ rfl fun w _ ↦ (wrapVal_lift vA l w r).symm
    have h3 : natLE (finsetSum F'.1 F'.2
          (fun w ↦ FreeSemigroup.lift vA (FreeSemigroup.wrapList l w r)))
        ((finsetToTerm P hP).realize vA) := by
      rw [@realize_finsetToTerm A X instA A.str hcomp P hP vA, finsetSum_natLE_iff]
      intro w hw
      exact natLE_finsetSum hP (FreeSemigroup.lift vA) (Finset.mem_coe.mp (hFl w hw))
    rw [← hFG, h2] at h1
    exact natLE_trans h1 h3
  intro l r
  exact ⟨fun hF g hg ↦ himp s t F G rfl rfl hst l r hF g hg,
    fun hG f hf ↦ himp t s G F rfl rfl (fun A hA ↦ (hst A hA).symm) l r hG f hf⟩

end SyntacticMembership

/-! ### Shifted Mirror Word Embedding `S(w_n) ↪ A_{n+1}` -/

section ShiftedMirrorWord

/-- Underlying letter list of the shifted mirror word `w_n = b_1 ... b_n b_n ... b_2 c`
(`n ≥ 2`), represented on letters `0, ..., n : ℕ`. -/
def shiftMirrorWordList (n : ℕ) : List ℕ :=
  List.range (max n 2) ++ (List.range' 1 (max n 2 - 1)).reverse ++ [max n 2]

theorem shiftMirrorWordList_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    shiftMirrorWordList n = List.range n ++ (List.range' 1 (n - 1)).reverse ++ [n] := by
  simp [shiftMirrorWordList, max_eq_left hn]

theorem shiftMirrorWordList_ne_nil (n : ℕ) : shiftMirrorWordList n ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp [shiftMirrorWordList] at hlen

/-- The shifted mirror word `w_n = b_1 ... b_n b_n ... b_2 c` in `FreeSemigroup ℕ`. -/
def shiftMirrorWord (n : ℕ) : FreeSemigroup ℕ :=
  FreeSemigroup.ofList (shiftMirrorWordList n) (shiftMirrorWordList_ne_nil n)

@[simp] theorem toList_shiftMirrorWord (n : ℕ) :
    (shiftMirrorWord n).toList = shiftMirrorWordList n :=
  FreeSemigroup.toList_ofList _ _

/-- Codeword morphism `φ` mapping `w_n` to `m_{n+1}` (`0 ↦ 0 1`, `n ↦ 1 0`, `j ↦ j + 1`). -/
def shiftCode (n : ℕ) (x : ℕ) : List ℕ :=
  if x = 0 then [0, 1] else if x = n then [1, 0] else [x + 1]

theorem shiftCode_ne_nil (n x : ℕ) : shiftCode n x ≠ [] := by
  dsimp only [shiftCode]
  split_ifs <;> simp

private lemma shiftCode_head_eq {n x : ℕ} (h : (shiftCode n x)[0]? = some 1) : x = n := by
  dsimp only [shiftCode] at h
  split_ifs at h with h0 hn
  · simp at h
  · exact hn
  · simp at h; omega

private lemma shiftCode_getLast_eq {n x : ℕ} (h : (shiftCode n x).getLast? = some 1) : x = 0 := by
  dsimp only [shiftCode] at h
  split_ifs at h with h0 hn
  · exact h0
  · simp at h
  · simp at h; omega

private lemma shiftCode_head_inj {n : ℕ} (hn : 2 ≤ n) {x y : ℕ}
    (h : (shiftCode n x)[0]? = (shiftCode n y)[0]?) : x = y := by
  dsimp only [shiftCode] at h
  split_ifs at h with hx0 hy0 hyn hxn <;> simp at h <;> omega

theorem shiftCode_flatMap_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun l : List ℕ ↦ l.flatMap (shiftCode n)) := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b _ =>
      simp only [List.flatMap_nil, List.flatMap_cons] at hv
      exact absurd hv.symm (List.append_ne_nil_of_left_ne_nil (shiftCode_ne_nil n b) _)
  | cons a u' ih =>
    intro v hv
    cases v with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil] at hv
      exact absurd hv (List.append_ne_nil_of_left_ne_nil (shiftCode_ne_nil n a) _)
    | cons b v' =>
      simp only [List.flatMap_cons] at hv
      have h0 : (shiftCode n a)[0]? = (shiftCode n b)[0]? := by
        have hg := congrArg (·[0]?) hv
        have ha_pos : 0 < (shiftCode n a).length :=
          List.length_pos_iff_ne_nil.mpr (shiftCode_ne_nil n a)
        have hb_pos : 0 < (shiftCode n b).length :=
          List.length_pos_iff_ne_nil.mpr (shiftCode_ne_nil n b)
        rwa [List.getElem?_append_left ha_pos, List.getElem?_append_left hb_pos] at hg
      obtain rfl := shiftCode_head_inj hn h0
      exact congrArg (a :: ·) (ih (List.append_cancel_left hv))

private lemma shiftCode_flatMap_range' {n s len : ℕ} (hs : 1 ≤ s) (hlen : s + len ≤ n) :
    (List.range' s len).flatMap (shiftCode n) = List.range' (s + 1) len := by
  induction len generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.flatMap_cons, List.range'_succ]
    have hcode : shiftCode n s = [s + 1] := by
      dsimp only [shiftCode]
      have hs0 : s ≠ 0 := by omega
      have hsn : s ≠ n := by omega
      simp [hs0, hsn]
    rw [hcode, List.singleton_append, ih (by omega) (by omega)]

private lemma shiftCode_flatMap_range'_rev {n s len : ℕ} (hs : 1 ≤ s) (hlen : s + len ≤ n) :
    (List.range' s len).reverse.flatMap (shiftCode n) = (List.range' (s + 1) len).reverse := by
  induction len generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.range'_succ, List.reverse_cons]
    have hcode : shiftCode n s = [s + 1] := by
      dsimp only [shiftCode]
      have hs0 : s ≠ 0 := by omega
      have hsn : s ≠ n := by omega
      simp [hs0, hsn]
    rw [hcode, ih (by omega) (by omega)]

private lemma mirrorWordList_succ_decomp {n : ℕ} (hn : 2 ≤ n) :
    mirrorWordList (n + 1) =
      [0, 1] ++ (List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse) ++ [1, 0] := by
  rw [mirrorWordList_eq_of_pos (by omega : 1 ≤ n + 1)]
  have hr : List.range (n + 1) = 0 :: 1 :: List.range' 2 (n - 1) := by
    rw [List.range_eq_range']
    cases n with
    | zero => omega
    | succ k => rw [List.range'_succ, List.range'_succ]; rfl
  rw [hr, List.reverse_cons, List.reverse_cons]
  simp [List.append_assoc]

private lemma shiftCode_flatMap_shiftMirrorWordList {n : ℕ} (hn : 2 ≤ n) :
    (shiftMirrorWordList n).flatMap (shiftCode n) = mirrorWordList (n + 1) := by
  rw [shiftMirrorWordList_eq_of_two_le hn, mirrorWordList_succ_decomp hn]
  have hr : List.range n = 0 :: List.range' 1 (n - 1) := by
    rw [List.range_eq_range']
    cases n with | zero => omega | succ k => rw [List.range'_succ]; rfl
  have hc0 : shiftCode n 0 = [0, 1] := by simp [shiftCode]
  have hcn : shiftCode n n = [1, 0] := by
    have hn0 : n ≠ 0 := by omega
    simp [shiftCode, hn0]
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_append, List.append_nil, hc0, hcn]
  rw [shiftCode_flatMap_range' (by omega) (by omega),
    shiftCode_flatMap_range'_rev (by omega) (by omega)]

private lemma mem_mid_ge_two_le_n {n y : ℕ}
    (hy : y ∈ List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse) :
    2 ≤ y ∧ y ≤ n := by
  simp only [List.mem_append, List.mem_reverse, List.mem_range'] at hy
  rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega

private lemma mid_eq_flatMap_shiftCode {n : ℕ} {m : List ℕ}
    (hm : m <:+: List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse) :
    (m.map (· - 1)).flatMap (shiftCode n) = m := by
  induction m with
  | nil => simp
  | cons y m' ih =>
    have hy := mem_mid_ge_two_le_n (y := y) (hm.subset List.mem_cons_self)
    have hcode : shiftCode n (y - 1) = [y] := by
      dsimp only [shiftCode]
      have h1 : y - 1 ≠ 0 := by omega
      have h2 : y - 1 ≠ n := by omega
      simp [h1, h2]; omega
    rw [List.map_cons, List.flatMap_cons, hcode, List.singleton_append,
      ih (List.IsInfix.trans ⟨[y], [], by simp⟩ hm)]

private lemma shiftCode_flatMap_not_singleton_zero {n : ℕ} {u : List ℕ} (hu : u ≠ []) :
    u.flatMap (shiftCode n) ≠ [0] := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons a u' =>
    intro h
    rw [List.flatMap_cons] at h
    have hlen := congrArg List.length h
    dsimp only [shiftCode] at h hlen
    split_ifs at h hlen <;> simp at h hlen

private lemma shiftCode_flatMap_head_neq {n : ℕ} (hn : 2 ≤ n) {u r : List ℕ} (hu : u ≠ [])
    (mid : List ℕ) (hmid : ∀ y ∈ mid, 2 ≤ y ∧ y ≤ n)
    (h : u.flatMap (shiftCode n) ++ r = 1 :: mid ++ [1, 0]) : False := by
  cases u with
  | nil => exact hu rfl
  | cons a u' =>
    rw [List.flatMap_cons, List.append_assoc] at h
    have h0 : (shiftCode n a)[0]? = some 1 := by
      have hg := congrArg (·[0]?) h
      rwa [List.getElem?_append_left (List.length_pos_iff_ne_nil.mpr (shiftCode_ne_nil n a))] at hg
    have ha : a = n := shiftCode_head_eq h0
    have hcn : shiftCode n n = [1, 0] := by
      have hn0 : n ≠ 0 := by omega
      simp [shiftCode, hn0]
    rw [ha, hcn] at h
    have h2 := congrArg (·[0]?) (List.cons.inj h).2
    cases mid with
    | nil => simp at h2
    | cons m0 ms =>
      have hm0 := hmid m0 (by simp)
      simp at h2
      omega

theorem infix_shiftMirrorWordList_iff {n : ℕ} (hn : 2 ≤ n) {u : List ℕ} (hu : u ≠ []) :
    u <:+: shiftMirrorWordList n ↔ u.flatMap (shiftCode n) <:+: mirrorWordList (n + 1) := by
  constructor
  · intro hinf
    rw [← shiftCode_flatMap_shiftMirrorWordList hn]
    exact hinf.flatMap (shiftCode n)
  · rintro ⟨l, r, hlr⟩
    let mid := List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse
    have hlr_mid : l ++ u.flatMap (shiftCode n) ++ r = [0, 1] ++ mid ++ [1, 0] := by
      simpa [mid, mirrorWordList_succ_decomp hn] using hlr
    have hmid_ne : mid ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp [mid] at hlen; omega
    have hmid_rev : mid.reverse = mid := by simp [mid, List.reverse_append]
    have hmid_mem : ∀ y ∈ mid, 2 ≤ y ∧ y ≤ n := fun y ↦ mem_mid_ge_two_le_n
    have hu_ne : u.flatMap (shiftCode n) ≠ [] := by
      cases u with
      | nil => exact (hu rfl).elim
      | cons a _ => exact List.append_ne_nil_of_left_ne_nil (shiftCode_ne_nil n a) _
    have hl_exists : ∃ l₀ : List ℕ, l = l₀.flatMap (shiftCode n) := by
      cases l with
      | nil => exact ⟨[], rfl⟩
      | cons a l1 =>
        cases l1 with
        | nil =>
          have htail : u.flatMap (shiftCode n) ++ r = 1 :: mid ++ [1, 0] := by
            have h1 : [a] ++ u.flatMap (shiftCode n) ++ r = 0 :: 1 :: mid ++ [1, 0] := by
              simpa [List.append_assoc] using hlr_mid
            exact (List.cons.inj h1).2
          exact (shiftCode_flatMap_head_neq hn hu mid hmid_mem htail).elim
        | cons b l' =>
          have hlr' : a :: b :: (l' ++ u.flatMap (shiftCode n) ++ r) =
              0 :: 1 :: (mid ++ [1, 0]) := by simpa [List.append_assoc] using hlr_mid
          obtain ⟨rfl, htail⟩ := List.cons.inj hlr'
          obtain ⟨rfl, htail'⟩ := List.cons.inj htail
          have hsp : l' ++ (u.flatMap (shiftCode n) ++ r) = mid ++ [1, 0] := by
            simpa [List.append_assoc] using htail'
          rcases List.append_eq_append_iff.mp hsp with ⟨s, hmid_eq, _⟩ | ⟨s, hl'_eq, hsfr⟩
          · refine ⟨0 :: l'.map (· - 1), ?_⟩
            have hinf : l' <:+: List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse :=
              ⟨[], s, by change l' ++ s = mid; exact hmid_eq.symm⟩
            rw [List.flatMap_cons, mid_eq_flatMap_shiftCode hinf]
            simp [shiftCode]
          · have hs_len : s.length = 0 := by
              have hl := congrArg List.length hsfr
              have hfu : 1 ≤ (u.flatMap (shiftCode n)).length :=
                List.length_pos_iff_ne_nil.mpr hu_ne
              simp only [List.length_cons, List.length_nil, List.length_append] at hl
              by_cases hs1 : s.length = 1
              · obtain ⟨s0, rfl⟩ := List.length_eq_one_iff.mp hs1
                have hr0 : r = [] := List.length_eq_zero_iff.mp (by omega)
                subst hr0
                have huf : u.flatMap (shiftCode n) = [0] := by
                  simpa using (List.cons.inj hsfr).2.symm
                exact (shiftCode_flatMap_not_singleton_zero hu huf).elim
              · omega
            rw [List.length_eq_zero_iff.mp hs_len, List.append_nil] at hl'_eq
            rw [hl'_eq]
            refine ⟨0 :: mid.map (· - 1), ?_⟩
            have hinf : mid <:+: List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse :=
              ⟨[], [], by simp [mid]⟩
            rw [List.flatMap_cons, mid_eq_flatMap_shiftCode hinf]
            simp [shiftCode]
    have hr_exists : ∃ r₀ : List ℕ, r = r₀.flatMap (shiftCode n) := by
      have hrev := congrArg List.reverse hlr_mid
      have hrev' : r.reverse ++ (u.flatMap (shiftCode n)).reverse ++ l.reverse =
          [0, 1] ++ mid ++ [1, 0] := by
        simpa [List.reverse_append, hmid_rev, List.append_assoc] using hrev
      have huv_ne : u.reverse ≠ [] := by simpa using hu
      obtain ⟨u_last, u_rest, hur⟩ := List.exists_cons_of_ne_nil huv_ne
      obtain ⟨u0, rfl⟩ : ∃ u0, u = u0 ++ [u_last] :=
        ⟨u_rest.reverse, by simpa using congrArg List.reverse hur⟩
      cases r using List.reverseRecOn with
      | nil => exact ⟨[], rfl⟩
      | append_singleton r' b =>
        cases r' using List.reverseRecOn with
        | nil =>
          exfalso
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.append_assoc] at hrev'
          have htail : (u0.flatMap (shiftCode n) ++ shiftCode n u_last).reverse ++ l.reverse =
              1 :: mid ++ [1, 0] := by
            have h1 := (List.cons.inj hrev').2
            simpa [List.flatMap_append, List.append_assoc] using h1
          rw [List.reverse_append, List.append_assoc] at htail
          cases hrl : (shiftCode n u_last).reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hrl) (shiftCode_ne_nil n u_last)
          | cons z zs =>
            rw [hrl, List.cons_append, List.cons_append] at htail
            have hz : z = 1 := (List.cons.inj htail).1
            subst hz
            have hu0 : u_last = 0 := by
              dsimp only [shiftCode] at hrl
              split_ifs at hrl with h0 hn0
              · exact h0
              · simp at hrl
              · simp at hrl; omega
            subst hu0
            have htail2 := (List.cons.inj htail).2
            have hzs : zs = [0] := by
              dsimp only [shiftCode] at hrl
              simp only [↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.singleton_append, List.cons.injEq] at hrl
              exact hrl.2.symm
            rw [hzs, List.singleton_append] at htail2
            have h2 := congrArg (·[0]?) htail2
            cases hmid : mid with
            | nil => exact hmid_ne hmid
            | cons m0 ms =>
              have hm0 := hmid_mem m0 (by simp [hmid])
              rw [hmid] at h2
              simp at h2
              omega
        | append_singleton r'' a =>
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.append_assoc] at hrev'
          obtain ⟨rfl, htail⟩ := List.cons.inj hrev'
          obtain ⟨rfl, htail'⟩ := List.cons.inj htail
          have hsp : r''.reverse ++ ((u0 ++ [u_last]).flatMap (shiftCode n)).reverse ++
              l.reverse = mid ++ [1, 0] := by
            simpa [List.append_assoc] using htail'
          rw [List.append_assoc] at hsp
          rcases List.append_eq_append_iff.mp hsp with ⟨s, hmid_eq, _⟩ | ⟨s, hr_eq, hsfr⟩
          · refine ⟨r''.map (· - 1) ++ [n], ?_⟩
            have hinf : r'' <:+: List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse :=
              ⟨s.reverse, [], by
                simpa [hmid_rev] using (congrArg List.reverse hmid_eq).symm⟩
            have hcn : [n].flatMap (shiftCode n) = [1, 0] := by
              have hn0 : n ≠ 0 := by omega
              simp [shiftCode, hn0]
            rw [List.flatMap_append, mid_eq_flatMap_shiftCode hinf, hcn, List.append_assoc]
            rfl
          · have hs_len : s.length = 0 := by
              have hl := congrArg List.length hsfr
              have hfu : 1 ≤ ((u0 ++ [u_last]).flatMap (shiftCode n)).length :=
                List.length_pos_iff_ne_nil.mpr hu_ne
              simp only [List.length_cons, List.length_nil, List.length_append,
                List.length_reverse] at hl
              by_cases hs1 : s.length = 1
              · have hl0 : l.reverse = [] :=
                  List.reverse_eq_nil_iff.mpr (List.length_eq_zero_iff.mp (by omega))
                obtain ⟨s0, rfl⟩ := List.length_eq_one_iff.mp hs1
                have huf : (u0 ++ [u_last]).flatMap (shiftCode n) = [0] := by
                  have htail2 := (List.cons.inj hsfr).2
                  rw [hl0, List.append_nil] at htail2
                  simpa using congrArg List.reverse htail2.symm
                exact (shiftCode_flatMap_not_singleton_zero hu huf).elim
              · omega
            rw [List.length_eq_zero_iff.mp hs_len, List.append_nil] at hr_eq
            have hr''_eq : r'' = mid := by
              simpa [hmid_rev] using congrArg List.reverse hr_eq
            rw [hr''_eq]
            refine ⟨mid.map (· - 1) ++ [n], ?_⟩
            have hcn : [n].flatMap (shiftCode n) = [1, 0] := by
              have hn0 : n ≠ 0 := by omega
              simp [shiftCode, hn0]
            have hinf : mid <:+: List.range' 2 (n - 1) ++ (List.range' 2 (n - 1)).reverse :=
              ⟨[], [], by simp [mid]⟩
            rw [List.flatMap_append, mid_eq_flatMap_shiftCode hinf, hcn,
              List.append_assoc]
            rfl
    obtain ⟨l₀, rfl⟩ := hl_exists
    obtain ⟨r₀, rfl⟩ := hr_exists
    rw [← List.flatMap_append, ← List.flatMap_append,
      ← shiftCode_flatMap_shiftMirrorWordList hn] at hlr
    exact ⟨l₀, r₀, shiftCode_flatMap_injective hn hlr⟩

/-- Canonical embedding `S(w_n) ↪ A_{n+1}` (`n ≥ 2`) induced by `shiftCode n`. -/
noncomputable def shiftMirrorWordEmbedding {n : ℕ} (hn : 2 ≤ n) :
    FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) ↪[addIdempSemiring]
      MirrorWordFlatSemiring (n + 1) := by
  classical
  let mapWord (u : FreeSemigroup ℕ) : FreeSemigroup ℕ :=
    FreeSemigroup.ofList (u.toList.flatMap (shiftCode n))
      (by
        rw [FreeSemigroup.toList_def, List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil (shiftCode_ne_nil n u.head) _)
  have hmap_inj : Function.Injective mapWord := fun u v huv ↦ by
    have hl := congrArg FreeSemigroup.toList huv
    simp only [mapWord, FreeSemigroup.toList_ofList] at hl
    exact FreeSemigroup.toList_injective (shiftCode_flatMap_injective hn hl)
  have hmap_mul : ∀ u v : FreeSemigroup ℕ, mapWord (u * v) = mapWord u * mapWord v :=
    fun u v ↦ FreeSemigroup.toList_injective (by simp [mapWord])
  have hmem_iff : ∀ u : FreeSemigroup ℕ,
      u ∈ wordSubwords ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) ↔
        mapWord u ∈ wordSubwords ({mirrorWord (n + 1)} : Set (FreeSemigroup ℕ)) := by
    intro u
    simp only [mem_wordSubwords_iff, Set.mem_singleton_iff, exists_eq_left,
      FreeSemigroup.isSubword_iff, toList_shiftMirrorWord, toList_mirrorWord,
      mapWord, FreeSemigroup.toList_ofList]
    exact infix_shiftMirrorWordList_iff hn u.toList_ne_nil
  let f : FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) →
      MirrorWordFlatSemiring (n + 1)
    | .zero => .zero
    | .word u hu => .word (mapWord u) ((hmem_iff u).mp hu)
  have hinj : Function.Injective f := by
    intro a b hab
    cases a with
    | zero => cases b <;> simp [f] at hab ⊢
    | word u hu =>
      cases b with
      | zero => simp [f] at hab
      | word v hv =>
        simp only [f, FlatWordSemiring.word_inj] at hab
        exact FlatWordSemiring.word_inj.mpr (hmap_inj hab)
  have hadd : ∀ a b, f (a + b) = f a + f b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [add_self, add_self]
    · rw [FlatWordSemiring.add_eq_of_ne hab, FlatWordSemiring.add_eq_of_ne (hinj.ne hab)]; rfl
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b ↦ by
    cases a with
    | zero => cases b <;> rfl
    | word u hu =>
      cases b with
      | zero => rfl
      | word v hv =>
        by_cases huv : u * v ∈ wordSubwords ({shiftMirrorWord n} : Set (FreeSemigroup ℕ))
        · have huv' : mapWord u * mapWord v ∈
              wordSubwords ({mirrorWord (n + 1)} : Set (FreeSemigroup ℕ)) :=
            hmap_mul u v ▸ (hmem_iff (u * v)).mp huv
          rw [FlatWordSemiring.mul_word_word_of_mem hu hv huv]
          change FlatWordSemiring.word (mapWord (u * v)) _ =
            FlatWordSemiring.word (mapWord u) _ * FlatWordSemiring.word (mapWord v) _
          rw [FlatWordSemiring.mul_word_word_of_mem _ _ huv', FlatWordSemiring.word_inj]
          exact hmap_mul u v
        · have huv' : mapWord u * mapWord v ∉
              wordSubwords ({mirrorWord (n + 1)} : Set (FreeSemigroup ℕ)) := by
            rw [← hmap_mul, ← hmem_iff]; exact huv
          rw [FlatWordSemiring.mul_word_word_of_notMem hu hv huv]
          change FlatWordSemiring.zero =
            FlatWordSemiring.word (mapWord u) _ * FlatWordSemiring.word (mapWord v) _
          rw [FlatWordSemiring.mul_word_word_of_notMem _ _ huv']; rfl
  exact ⟨⟨f, hinj⟩, fun g x ↦ by
    cases g <;> simp only [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply]
    · exact hadd (x 0) (x 1)
    · exact hmul (x 0) (x 1), fun r _ ↦ r.elim⟩

theorem variety_shiftMirrorWord_subset_varietyW_succ {n : ℕ} (hn : 2 ≤ n) :
    AddIdempSemiring.variety
      (FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ))) ⊆ varietyW (n + 1) := by
  have hemb : FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) ↪[addIdempSemiring]
      HatMirrorWordSemiring (n + 1) :=
    (ZeroAdjunction.ofEmbedding (MirrorWordFlatSemiring (n + 1))).comp
      (shiftMirrorWordEmbedding hn)
  have hmem : bundled (FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ))) ∈
      varietyW (n + 1) :=
    (isEquationalVariety_iff_closed.mp (isEquationalVariety_varietyW (n + 1))).2.1
      ⟨bundled (HatMirrorWordSemiring (n + 1)),
        by rw [varietyW_def']; exact bundled_mem_variety _, ⟨hemb⟩⟩
  exact variety_subset_of_mem (isEquationalVariety_varietyW (n + 1)) hmem

end ShiftedMirrorWord

/-! ### Graph Languages `P_{n,G}`, Semirings `T_{n,G}`, and `W_{n+1}` Membership -/

section GraphSemirings

/-- Anchor variable type for the graph language `P_{n,G}` (`n ≥ 1`). -/
def GraphAnchor : ℕ → Type
  | 0 => Empty
  | 1 => Unit
  | k + 2 => Bool × Fin (k + 1)

instance instDecidableEqGraphAnchor (n : ℕ) : DecidableEq (GraphAnchor n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq Unit)
  | _ + 2 => inferInstanceAs (DecidableEq (Bool × Fin _))

instance instFintypeGraphAnchor (n : ℕ) : Fintype (GraphAnchor n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Empty)
  | 1 => inferInstanceAs (Fintype Unit)
  | _ + 2 => inferInstanceAs (Fintype (Bool × Fin _))

/-- Variable alphabet `GraphVar n V = GraphAnchor n ⊕ V` for `P_{n,G}`. -/
abbrev GraphVar (n : ℕ) (V : Type) : Type := GraphAnchor n ⊕ V

/-- Word `a y_u y_v` over `GraphVar 1 V` associated to an oriented edge `(u, v)`. -/
def graphWordOne {V : Type} (u v : V) : FreeSemigroup (GraphVar 1 V) :=
  FreeSemigroup.ofList [.inl (), .inr u, .inr v] (by simp)

theorem toList_graphWordOne {V : Type} (u v : V) :
    (graphWordOne u v).toList = [.inl (), .inr u, .inr v] := rfl

/-- Position letter of `graphWordSucc k s u v` at index `t < 2 * (k + 2)`. -/
def graphPos {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V)
    (t : Fin (2 * (k + 2))) : GraphVar (k + 2) V :=
  if h0 : t.1 = 0 then .inl (false, ⟨0, Nat.succ_pos k⟩)
  else if h1 : t.1 < k + 1 then .inl (s ⟨t.1 - 1, by omega⟩, ⟨t.1, h1⟩)
  else if hk1 : t.1 = k + 1 then .inr u
  else if hk2 : t.1 = k + 2 then .inr v
  else if h2 : t.1 < 2 * k + 3 then
    let j := 2 * k + 2 - t.1
    .inl (!(s ⟨j, by omega⟩), ⟨j + 1, by omega⟩)
  else .inl (true, ⟨0, Nat.succ_pos k⟩)

theorem graphPos_def {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V)
    (t : Fin (2 * (k + 2))) :
    graphPos k s u v t =
      if h0 : t.1 = 0 then .inl (false, ⟨0, Nat.succ_pos k⟩)
      else if h1 : t.1 < k + 1 then .inl (s ⟨t.1 - 1, by omega⟩, ⟨t.1, h1⟩)
      else if hk1 : t.1 = k + 1 then .inr u
      else if hk2 : t.1 = k + 2 then .inr v
      else if h2 : t.1 < 2 * k + 3 then
        let j := 2 * k + 2 - t.1
        .inl (!(s ⟨j, by omega⟩), ⟨j + 1, by omega⟩)
      else .inl (true, ⟨0, Nat.succ_pos k⟩) := rfl

lemma graphPos_zero {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    graphPos k s u v ⟨0, by omega⟩ = .inl (false, ⟨0, Nat.succ_pos k⟩) := by
  simp [graphPos]

@[simp] lemma graphPos_last {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    graphPos k s u v ⟨2 * k + 3, by omega⟩ = .inl (true, ⟨0, Nat.succ_pos k⟩) := by
  dsimp only [graphPos]
  split_ifs <;> first | omega | contradiction | rfl

lemma graphPos_mid_fst {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    graphPos k s u v ⟨k + 1, by omega⟩ = .inr u := by
  dsimp only [graphPos]
  split_ifs <;> first | omega | rfl

lemma graphPos_mid_snd {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    graphPos k s u v ⟨k + 2, by omega⟩ = .inr v := by
  dsimp only [graphPos]
  split_ifs <;> first | omega | rfl

/-- Mirror-anchor word of length `2 * (k + 2)` over `GraphVar (k + 2) V` associated to swap
choice `s : Fin k → Bool` and oriented edge `(u, v)`. -/
def graphWordSucc {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    FreeSemigroup (GraphVar (k + 2) V) :=
  FreeSemigroup.ofList (List.ofFn (graphPos k s u v)) (by simp)

theorem toList_graphWordSucc {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    (graphWordSucc k s u v).toList = List.ofFn (graphPos k s u v) :=
  FreeSemigroup.toList_ofList _ _

/-- Finite graph language `P_{n,G}` over `GraphVar n V` (`n ≥ 1`). -/
noncomputable def graphLang (n : ℕ) {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) : Finset (FreeSemigroup (GraphVar n V)) := by
  classical
  exact match n with
  | 0 => ∅
  | 1 => (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).image fun p ↦ graphWordOne p.1 p.2
  | k + 2 =>
    ((Finset.univ : Finset (Fin k → Bool)) ×ˢ
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2)).image
      fun x ↦ graphWordSucc k x.1 x.2.1 x.2.2

lemma mem_graphLang_one {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {w : FreeSemigroup (GraphVar 1 V)} :
    w ∈ graphLang 1 G ↔ ∃ u v, G.Adj u v ∧ w = graphWordOne u v := by
  classical
  simp only [graphLang, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]
  exact ⟨fun ⟨u, v, h, eq⟩ ↦ ⟨u, v, h, eq.symm⟩, fun ⟨u, v, h, eq⟩ ↦ ⟨u, v, h, eq.symm⟩⟩

lemma mem_graphLang_succ {k : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {w : FreeSemigroup (GraphVar (k + 2) V)} :
    w ∈ graphLang (k + 2) G ↔
      ∃ (s : Fin k → Bool) (u v : V), G.Adj u v ∧ w = graphWordSucc k s u v := by
  classical
  simp only [graphLang, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_filter, true_and, Prod.exists]
  exact ⟨fun ⟨s, u, v, h, eq⟩ ↦ ⟨s, u, v, h, eq.symm⟩, fun ⟨s, u, v, h, eq⟩ ↦ ⟨s, u, v, h, eq.symm⟩⟩

theorem graphLang_nonempty {n : ℕ} (hn : 1 ≤ n) {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hG : ∃ u v, G.Adj u v) : (graphLang n G).Nonempty := by
  obtain ⟨u, v, huv⟩ := hG
  rcases n with _ | _ | k
  · omega
  · exact ⟨graphWordOne u v, mem_graphLang_one.mpr ⟨u, v, huv, rfl⟩⟩
  · exact ⟨graphWordSucc k (fun _ ↦ false) u v,
      mem_graphLang_succ.mpr ⟨fun _ ↦ false, u, v, huv, rfl⟩⟩

/-- Additive term `u_{n,G}` corresponding to `P_{n,G}`. -/
noncomputable def graphTerm (n : ℕ) (hn : 1 ≤ n) {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (hG : ∃ u v, G.Adj u v) : addIdempSemiring.Term (GraphVar n V) :=
  finsetToTerm (graphLang n G) (graphLang_nonempty hn hG)

theorem graphTerm_def (n : ℕ) (hn : 1 ≤ n) {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (hG : ∃ u v, G.Adj u v) :
    graphTerm n hn G hG = finsetToTerm (graphLang n G) (graphLang_nonempty hn hG) := rfl

/-- Syntactic quotient semiring `T_{n,G} = D(P_{n,G})`. -/
abbrev graphSemiring (n : ℕ) {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) : Type :=
  SyntacticQuotient (graphLang n G : Set (FreeSemigroup (GraphVar n V)))

/-- Finiteness of `T_{n,G}` (`lem:adjacent-graph`). -/
theorem graphSemiring_finite (n : ℕ) {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) : Finite (graphSemiring n G) :=
  finite_syntacticQuotient (graphLang n G).finite_toSet

private def foldVarIdx {V : Type} (k : ℕ) : GraphVar (k + 2) V → ℕ
  | .inl (_, idx) => idx.1
  | .inr _ => k + 1

private def shiftFoldVarIdx {V : Type} (k : ℕ) : GraphVar (k + 2) V → ℕ
  | .inl (side, idx) => if idx.1 = 0 then (if side then k + 2 else 0) else idx.1
  | .inr _ => k + 1

lemma mirrorWordList_getElem_val {n : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t < 2 * n) :
    (mirrorWordList n)[t]'(by rw [length_mirrorWordList hn]; exact ht) =
      if t < n then t else 2 * n - 1 - t := by
  simp only [mirrorWordList_eq_of_pos hn]
  by_cases hkn : t < n
  · rw [List.getElem_append_left (by simp [hkn])]
    simp [hkn]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse (by simp; omega)]
    simp only [List.length_range, List.getElem_range]
    split_ifs; omega

private lemma shiftMirrorWordList_getElem_val {k : ℕ} {t : ℕ} (ht : t < 2 * (k + 2)) :
    (shiftMirrorWordList (k + 2))[t]'(by
        simp [shiftMirrorWordList_eq_of_two_le (by omega : 2 ≤ k + 2)]; omega) =
      if t = 0 then 0
      else if t < k + 2 then t
      else if t = k + 2 then k + 1
      else if t < 2 * k + 3 then 2 * k + 3 - t
      else k + 2 := by
  simp only [shiftMirrorWordList_eq_of_two_le (by omega : 2 ≤ k + 2)]
  by_cases ht0 : t = 0
  · subst ht0; simp [List.getElem_append_left]
  · by_cases htk : t < k + 2
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp [htk]), List.getElem_range]
      split_ifs; omega
    · by_cases htk2 : t = k + 2
      · subst htk2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp),
          List.getElem_reverse (by simp)]
        simp; omega
      · by_cases ht2k : t < 2 * k + 3
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_reverse (by simp; omega)]
          simp only [List.length_range, List.length_range', List.getElem_range']
          split_ifs; omega
        · rw [List.getElem_append_right (by simp; omega)]
          have hidx : t - (List.range (k + 2) ++
              (List.range' 1 (k + 2 - 1)).reverse).length = 0 := by simp; omega
          simp only [hidx, List.getElem_cons_zero]
          split_ifs; omega

private lemma graphPos_injective {V : Type} {k : ℕ} (s : Fin k → Bool) {u v : V}
    (huv : u ≠ v) : Function.Injective (graphPos k s u v) := by
  have hfold : ∀ t : Fin (2 * (k + 2)),
      foldVarIdx k (graphPos k s u v t) = if t.1 < k + 2 then t.1 else 2 * k + 3 - t.1 := by
    intro t
    dsimp only [graphPos]
    split_ifs <;> simp only [foldVarIdx] <;> omega
  have hcontra : ∀ {a b : Fin (2 * (k + 2))}, a.1 ≤ b.1 → a.1 + b.1 = 2 * k + 3 →
      graphPos k s u v a = graphPos k s u v b → False := by
    intro a b hab hsum heq
    by_cases ha0 : a.1 = 0
    · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
      have hb : b = ⟨2 * k + 3, by omega⟩ := Fin.ext (show b.1 = 2 * k + 3 by omega)
      rw [ha, hb, graphPos_zero, graphPos_last] at heq
      cases heq
    · by_cases hak : a.1 < k + 1
      · have ha_eq : graphPos k s u v a = .inl (s ⟨a.1 - 1, by omega⟩, ⟨a.1, hak⟩) := by
          dsimp only [graphPos]; split_ifs; rfl
        have hb_eq : graphPos k s u v b =
            .inl (!(s ⟨2 * k + 2 - b.1, by omega⟩), ⟨2 * k + 2 - b.1 + 1, by omega⟩) := by
          dsimp only [graphPos]; split_ifs <;> first | omega | rfl
        rw [ha_eq, hb_eq] at heq
        have h1 := congrArg Prod.fst (Sum.inl.inj heq)
        have hidx : (⟨a.1 - 1, by omega⟩ : Fin k) = ⟨2 * k + 2 - b.1, by omega⟩ :=
          Fin.ext (show a.1 - 1 = 2 * k + 2 - b.1 by omega)
        rw [hidx] at h1
        exact Bool.not_ne_self _ h1.symm
      · have ha_eq : graphPos k s u v a = .inr u := by
          dsimp only [graphPos]; split_ifs <;> first | omega | rfl
        have hb_eq : graphPos k s u v b = .inr v := by
          dsimp only [graphPos]; split_ifs <;> first | omega | rfl
        rw [ha_eq, hb_eq] at heq
        exact huv (Sum.inr.inj heq)
  intro i j hij
  ext
  have hfeq := congrArg (foldVarIdx k) hij
  rw [hfold i, hfold j] at hfeq
  have hpair : i.1 = j.1 ∨ i.1 + j.1 = 2 * k + 3 := by split_ifs at hfeq <;> omega
  rcases hpair with h | hsum
  · exact h
  · exfalso
    rcases le_total i.1 j.1 with hle | hle
    · exact hcontra hle hsum hij
    · exact hcontra hle (by omega) hij.symm

private lemma foldVarIdx_graphWordSucc {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    (graphWordSucc k s u v).toList.map (foldVarIdx k) = mirrorWordList (k + 2) := by
  refine List.ext_getElem (by
      simp only [List.length_map, graphWordSucc, FreeSemigroup.toList_ofList, List.length_ofFn]
      rw [length_mirrorWordList (by omega)])
    fun t h1 h2 ↦ ?_
  simp only [List.length_map, graphWordSucc, FreeSemigroup.toList_ofList, List.length_ofFn] at h1
  simp only [List.getElem_map, graphWordSucc, FreeSemigroup.toList_ofList, List.getElem_ofFn,
    mirrorWordList_getElem_val (by omega : 1 ≤ k + 2) h1, graphPos]
  split_ifs <;> simp only [foldVarIdx] <;> omega

private lemma shiftFoldVarIdx_graphWordSucc {V : Type} (k : ℕ) (s : Fin k → Bool) (u v : V) :
    (graphWordSucc k s u v).toList.map (shiftFoldVarIdx k) = shiftMirrorWordList (k + 2) := by
  refine List.ext_getElem (by
      simp [graphWordSucc, shiftMirrorWordList_eq_of_two_le (by omega : 2 ≤ k + 2)]; omega)
    fun t h1 h2 ↦ ?_
  simp only [List.length_map, graphWordSucc, FreeSemigroup.toList_ofList, List.length_ofFn] at h1
  simp only [List.getElem_map, graphWordSucc, FreeSemigroup.toList_ofList, List.getElem_ofFn,
    shiftMirrorWordList_getElem_val h1]
  rcases show t = 0 ∨ (0 < t ∧ t < k + 1) ∨ t = k + 1 ∨ t = k + 2 ∨
      (k + 2 < t ∧ t < 2 * k + 3) ∨ t = 2 * k + 3 by omega with
    rfl | ⟨hpos, hlt⟩ | rfl | rfl | ⟨hgt, hlt⟩ | rfl
  · simp [graphPos, shiftFoldVarIdx]
  · simp [graphPos, shiftFoldVarIdx, Nat.ne_of_gt hpos, hlt, show t < k + 2 by omega]
  · simp [graphPos, shiftFoldVarIdx, show k + 1 < k + 2 by omega]
  · simp [graphPos, shiftFoldVarIdx]
  · simp [graphPos, shiftFoldVarIdx, show t ≠ 0 by omega, show ¬ t < k + 1 by omega,
      show t ≠ k + 1 by omega, show t ≠ k + 2 by omega, show ¬ t < k + 2 by omega, hlt]
    omega
  · simp [graphPos, shiftFoldVarIdx, show ¬ 2 * k + 3 < k + 1 by omega,
      show 2 * k + 3 ≠ k + 1 by omega, show 2 * k + 3 ≠ k + 2 by omega,
      show ¬ 2 * k + 3 < k + 2 by omega]

private lemma graphWordSucc_vars_card {V : Type} [DecidableEq V] (k : ℕ) (s : Fin k → Bool)
    {u v : V} (huv : u ≠ v) :
    (graphWordSucc k s u v).vars.card = 2 * (k + 2) := by
  rw [FreeSemigroup.vars_def, graphWordSucc, FreeSemigroup.toList_ofList,
    List.toFinset_card_of_nodup (List.nodup_ofFn.mpr (graphPos_injective s huv)),
    List.length_ofFn]

private lemma graphWordSucc_mem_vars_inr {V : Type} [DecidableEq V] (k : ℕ) (s : Fin k → Bool)
    (u₀ v₀ x : V) (hx : .inr x ∈ (graphWordSucc k s u₀ v₀).vars) : x = u₀ ∨ x = v₀ := by
  rw [FreeSemigroup.mem_vars, graphWordSucc, FreeSemigroup.toList_ofList, List.mem_ofFn] at hx
  obtain ⟨t, ht⟩ := hx
  dsimp only [graphPos] at ht
  split_ifs at ht <;> simp only [Sum.inr.injEq] at ht
  · exact Or.inl ht.symm
  · exact Or.inr ht.symm

private lemma graphSemiring_mem_varietyW_two {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hG : ∃ u v, G.Adj u v) :
    bundled (graphSemiring 1 G) ∈ varietyW 2 := by
  refine syntacticQuotient_mem_variety (isEquationalVariety_varietyW 2)
    (by rw [varietyW_def']; exact variety_subset_aiSemiringClass _)
    (graphLang 1 G) (graphLang_nonempty (le_refl 1) hG) fun q hq ↦ ?_
  obtain ⟨r, hr_mem, hr_sub⟩ := d2_absorb_vars_subset (graphLang 1 G)
    (graphLang_nonempty (le_refl 1) hG) q (hq (bundled D2) (d2_mem_varietyW 2))
  obtain ⟨u₀, v₀, huv₀, rfl⟩ := mem_graphLang_one.mp hr_mem
  have hu₀v₀ : u₀ ≠ v₀ := huv₀.ne
  let f : GraphVar 1 V → ℕ := fun | .inl _ => 0 | .inr _ => 1
  have hf_sub : ∀ z : GraphVar 1 V, FreeSemigroup.of (f z) ∈
      wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := fun z ↦
    mirrorWord_letter_mem_wordSubwords (by omega : 1 ≤ 2) (by
      rcases z with _ | _ <;> simp [f])
  let g : GraphVar 1 V → MirrorWordFlatSemiring 2 := fun z ↦
    FlatWordSemiring.word (FreeSemigroup.of (f z)) (hf_sub z)
  have h011_mem : FreeSemigroup.ofList [0, 1, 1] (by simp) ∈
      wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
    ⟨mirrorWord 2, Set.mem_singleton _, by
      rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord,
        mirrorWordList_eq_of_pos (by omega : 1 ≤ 2)]
      exact ⟨[], [0], by decide⟩⟩
  have hmap_word : ∀ p ∈ graphLang 1 G, FreeSemigroup.lift g p =
      FlatWordSemiring.word (FreeSemigroup.ofList [0, 1, 1] (by simp)) h011_mem := by
    intro p hp
    obtain ⟨u, v, _, rfl⟩ := mem_graphLang_one.mp hp
    have hmap_eq : FreeSemigroup.ofList ((graphWordOne u v).toList.map f) (by simp) =
        FreeSemigroup.ofList [0, 1, 1] (by simp) :=
      FreeSemigroup.toList_injective (by simp [graphWordOne, f])
    have hmem' : FreeSemigroup.ofList ((graphWordOne u v).toList.map f) (by simp) ∈
        wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := hmap_eq ▸ h011_mem
    have h := lift_flatWord_eq_word_of_mem _ f hf_sub (graphWordOne u v).toList
      (graphWordOne u v).toList_ne_nil hmem'
    rw [FreeSemigroup.ofList_toList] at h
    exact h.trans (FlatWordSemiring.word_inj.mpr hmap_eq)
  have hv := (satisfiesEquation_bundled_iff.mp (hq (bundled (HatMirrorWordSemiring 2))
    (by rw [varietyW_def']; exact bundled_mem_variety _))) (ZeroAdjunction.of ∘ g)
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, realize_finsetToTerm,
    zeroAdjunction_lift_of_comp,
    finsetSum_const_of_mem _ _ _ fun p hp ↦ by rw [zeroAdjunction_lift_of_comp, hmap_word p hp],
    ZeroAdjunction.of_add_of, ZeroAdjunction.of_inj] at hv
  have hq_eq := flatWord_eq_of_natLE_word (natLE_iff.mpr hv)
  rcases lift_flatWord_of_letters ({mirrorWord 2} : Set (FreeSemigroup ℕ)) f hf_sub q with
    hz | ⟨_, heq⟩
  · exact absurd (hz ▸ hq_eq).symm (FlatWordSemiring.word_ne_zero _ h011_mem)
  · rw [heq, FlatWordSemiring.word_inj] at hq_eq
    have hmap_q : q.toList.map f = [0, 1, 1] := by simpa using congrArg FreeSemigroup.toList hq_eq
    have hlen_q : q.toList.length = 3 := by have := congrArg List.length hmap_q; simpa using this
    have hr_vars_card : (graphWordOne u₀ v₀).vars.card = 3 := by
      rw [FreeSemigroup.vars_def, List.toFinset_card_of_nodup (by simp [graphWordOne, hu₀v₀])]
      simp [graphWordOne]
    have hvars_eq : q.vars = (graphWordOne u₀ v₀).vars :=
      (Finset.eq_of_subset_of_card_le hr_sub (by
        rw [hr_vars_card, ← hlen_q, FreeSemigroup.vars_def]
        exact List.toFinset_card_le q.toList)).symm
    obtain ⟨z0, z1, z2, hqz⟩ : ∃ z0 z1 z2, q.toList = [z0, z1, z2] := by
      rcases q with ⟨hd, tl⟩
      rcases tl with _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩ <;> simp [FreeSemigroup.toList_def] at hlen_q
      exact ⟨hd, b, c, rfl⟩
    rw [hqz] at hmap_q
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap_q
    have hz0 : z0 = .inl () := by
      cases z0 with | inl u => cases u; rfl | inr _ => simp [f] at hmap_q
    obtain ⟨u, rfl⟩ : ∃ u, z1 = .inr u := by
      cases z1 with | inl _ => simp [f] at hmap_q | inr u => exact ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v, z2 = .inr v := by
      cases z2 with | inl _ => simp [f] at hmap_q | inr v => exact ⟨v, rfl⟩
    have hu₀_mem : .inr u₀ ∈ q.vars := hvars_eq ▸ by simp [graphWordOne]
    have hv₀_mem : .inr v₀ ∈ q.vars := hvars_eq ▸ by simp [graphWordOne]
    rw [FreeSemigroup.mem_vars, hqz, hz0] at hu₀_mem hv₀_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
      false_or] at hu₀_mem hv₀_mem
    have huv_adj : G.Adj u v := by
      rcases hu₀_mem with rfl | rfl <;> rcases hv₀_mem with h1 | h2
      · exact absurd h1.symm hu₀v₀
      · subst h2; exact huv₀
      · subst h1; exact huv₀.symm
      · exact absurd h2.symm hu₀v₀
    have hq_word : q = graphWordOne u v :=
      FreeSemigroup.toList_injective (by simp [graphWordOne, hqz, hz0])
    exact hq_word ▸ mem_graphLang_one.mpr ⟨u, v, huv_adj, rfl⟩

private lemma graphSemiring_mem_varietyW_succ_succ {k : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hG : ∃ u v, G.Adj u v) :
    bundled (graphSemiring (k + 2) G) ∈ varietyW (k + 3) := by
  let n := k + 2
  let K : Set (Bundled.{0} addIdempSemiring.Structure) :=
    varietyJoin (varietyW n)
      (AddIdempSemiring.variety (FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ))))
  have hKvar : IsEquationalVariety K := isEquationalVariety_varietyJoin _ _
  have hKai : K ⊆ aiSemiringClass.{0} := by
    rw [aiSemiringClass_def, varietyJoin_subset_iff (isEquationalVariety_modelsFinEquations _),
      ← aiSemiringClass_def]
    exact ⟨by rw [varietyW_def']; exact variety_subset_aiSemiringClass _,
      variety_subset_aiSemiringClass _⟩
  have hKW : K ⊆ varietyW (n + 1) := by
    rw [varietyJoin_subset_iff (isEquationalVariety_varietyW (n + 1))]
    exact ⟨varietyW_subset_of_le (by omega) (Nat.le_succ n),
      variety_shiftMirrorWord_subset_varietyW_succ (by omega : 2 ≤ n)⟩
  apply hKW
  refine syntacticQuotient_mem_variety hKvar hKai (graphLang n G)
    (graphLang_nonempty (by omega : 1 ≤ n) hG) fun q hq ↦ ?_
  obtain ⟨r, hr_mem, hr_sub⟩ := d2_absorb_vars_subset (graphLang n G)
    (graphLang_nonempty (by omega : 1 ≤ n) hG) q
    (hq (bundled D2) (subset_varietyJoin_left _ _ (d2_mem_varietyW n)))
  obtain ⟨s₀, u₀, v₀, huv₀, rfl⟩ := mem_graphLang_succ.mp hr_mem
  have hu₀v₀ : u₀ ≠ v₀ := huv₀.ne
  -- Fold into `A_n`
  have hf_sub : ∀ z : GraphVar n V, FreeSemigroup.of (foldVarIdx k z) ∈
      wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)) := fun z ↦
    mirrorWord_letter_mem_wordSubwords (by omega : 1 ≤ n) (by
      cases z with
      | inl a => rcases a with ⟨_, idx⟩; simp [foldVarIdx]; omega
      | inr _ => simp [foldVarIdx, n])
  let gA : GraphVar n V → MirrorWordFlatSemiring n := fun z ↦
    FlatWordSemiring.word (FreeSemigroup.of (foldVarIdx k z)) (hf_sub z)
  have hmn_mem : mirrorWord n ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)) :=
    ⟨mirrorWord n, Set.mem_singleton _, FreeSemigroup.IsSubword.refl _⟩
  have hgA_word : ∀ p ∈ graphLang n G, FreeSemigroup.lift gA p =
      FlatWordSemiring.word (mirrorWord n) hmn_mem := by
    intro p hp
    obtain ⟨s', u', v', _, rfl⟩ := mem_graphLang_succ.mp hp
    have hmap_mn : FreeSemigroup.ofList ((graphWordSucc k s' u' v').toList.map (foldVarIdx k))
        (by simp) = mirrorWord n :=
      FreeSemigroup.toList_injective (by simp [foldVarIdx_graphWordSucc, n])
    have hmem_map : FreeSemigroup.ofList ((graphWordSucc k s' u' v').toList.map (foldVarIdx k))
        (by simp) ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)) := hmap_mn ▸ hmn_mem
    have h := lift_flatWord_eq_word_of_mem _ (foldVarIdx k) hf_sub
      (graphWordSucc k s' u' v').toList (graphWordSucc k s' u' v').toList_ne_nil hmem_map
    rw [FreeSemigroup.ofList_toList] at h
    exact h.trans (FlatWordSemiring.word_inj.mpr hmap_mn)
  have hvA := (satisfiesEquation_bundled_iff.mp (hq (bundled (HatMirrorWordSemiring n))
    (subset_varietyJoin_left _ _ (by rw [varietyW_def']; exact bundled_mem_variety _))))
    (ZeroAdjunction.of ∘ gA)
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, realize_finsetToTerm,
    zeroAdjunction_lift_of_comp,
    finsetSum_const_of_mem _ _ _ fun p hp ↦ by rw [zeroAdjunction_lift_of_comp, hgA_word p hp],
    ZeroAdjunction.of_add_of, ZeroAdjunction.of_inj] at hvA
  have hqA_eq := flatWord_eq_of_natLE_word (natLE_iff.mpr hvA)
  have hmap_mn : q.toList.map (foldVarIdx k) = mirrorWordList n := by
    rcases lift_flatWord_of_letters ({mirrorWord n} : Set (FreeSemigroup ℕ)) (foldVarIdx k)
        hf_sub q with hz | ⟨_, heq⟩
    · exact absurd (hz ▸ hqA_eq).symm (FlatWordSemiring.word_ne_zero _ hmn_mem)
    · rw [heq, FlatWordSemiring.word_inj] at hqA_eq
      simpa using congrArg FreeSemigroup.toList hqA_eq
  -- Fold into `S(w_n)`
  have hsf_sub : ∀ z : GraphVar n V, FreeSemigroup.of (shiftFoldVarIdx k z) ∈
      wordSubwords ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) := fun z ↦ by
    refine ⟨shiftMirrorWord n, Set.mem_singleton _, ?_⟩
    rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_of, toList_shiftMirrorWord,
      shiftMirrorWordList_eq_of_two_le (by omega : 2 ≤ n)]
    refine singleton_infix_of_mem ?_
    cases z with
    | inl a =>
      rcases a with ⟨side, ⟨j, hj⟩⟩
      rcases j with _ | j
      · cases side <;> simp [shiftFoldVarIdx, n]
      · simp only [shiftFoldVarIdx, Nat.add_one_ne_zero, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.mpr (by omega)))
    | inr _ =>
      simp only [shiftFoldVarIdx]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.mpr (by omega)))
  let gS : GraphVar n V → FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) :=
    fun z ↦ FlatWordSemiring.word (FreeSemigroup.of (shiftFoldVarIdx k z)) (hsf_sub z)
  have hwn_mem : shiftMirrorWord n ∈ wordSubwords ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) :=
    ⟨shiftMirrorWord n, Set.mem_singleton _, FreeSemigroup.IsSubword.refl _⟩
  have hgS_word : ∀ p ∈ graphLang n G, FreeSemigroup.lift gS p =
      FlatWordSemiring.word (shiftMirrorWord n) hwn_mem := by
    intro p hp
    obtain ⟨s', u', v', _, rfl⟩ := mem_graphLang_succ.mp hp
    have hmap_wn : FreeSemigroup.ofList ((graphWordSucc k s' u' v').toList.map
        (shiftFoldVarIdx k)) (by simp) = shiftMirrorWord n :=
      FreeSemigroup.toList_injective (by simp [shiftFoldVarIdx_graphWordSucc, n])
    have hmem_map : FreeSemigroup.ofList ((graphWordSucc k s' u' v').toList.map
        (shiftFoldVarIdx k)) (by simp) ∈
        wordSubwords ({shiftMirrorWord n} : Set (FreeSemigroup ℕ)) := hmap_wn ▸ hwn_mem
    have h := lift_flatWord_eq_word_of_mem _ (shiftFoldVarIdx k) hsf_sub
      (graphWordSucc k s' u' v').toList (graphWordSucc k s' u' v').toList_ne_nil hmem_map
    rw [FreeSemigroup.ofList_toList] at h
    exact h.trans (FlatWordSemiring.word_inj.mpr hmap_wn)
  have hvS := (satisfiesEquation_bundled_iff.mp
    (hq (bundled (FlatWordSemiring ({shiftMirrorWord n} : Set (FreeSemigroup ℕ))))
      (subset_varietyJoin_right _ _ (bundled_mem_variety _)))) gS
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, realize_finsetToTerm,
    finsetSum_const_of_mem _ _ _ hgS_word] at hvS
  have hqS_eq := flatWord_eq_of_natLE_word (natLE_iff.mpr hvS)
  have hmap_wn : q.toList.map (shiftFoldVarIdx k) = shiftMirrorWordList n := by
    rcases lift_flatWord_of_letters ({shiftMirrorWord n} : Set (FreeSemigroup ℕ))
        (shiftFoldVarIdx k) hsf_sub q with hz | ⟨_, heq⟩
    · exact absurd (hz ▸ hqS_eq).symm (FlatWordSemiring.word_ne_zero _ hwn_mem)
    · rw [heq, FlatWordSemiring.word_inj] at hqS_eq
      simpa using congrArg FreeSemigroup.toList hqS_eq
  have hlen_q : q.toList.length = 2 * n := by
    have := congrArg List.length hmap_mn
    simpa [length_mirrorWordList (by omega : 1 ≤ n)] using this
  have hr_card : (graphWordSucc k s₀ u₀ v₀).vars.card = 2 * n :=
    graphWordSucc_vars_card k s₀ hu₀v₀
  have hvars_eq : q.vars = (graphWordSucc k s₀ u₀ v₀).vars :=
    (Finset.eq_of_subset_of_card_le hr_sub (by
      rw [hr_card, ← hlen_q, FreeSemigroup.vars_def]
      exact List.toFinset_card_le q.toList)).symm
  have hq_nodup : q.toList.Nodup := finset_card_toList_eq (by
    rw [← FreeSemigroup.vars_def, hvars_eq, hr_card, hlen_q])
  have hfold_at : ∀ t (ht : t < 2 * n),
      foldVarIdx k (q.toList[t]'(by omega)) = if t < n then t else 2 * n - 1 - t := fun t ht ↦ by
    have hg := congrArg (·[t]?) hmap_mn
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by rw [length_mirrorWordList (by omega)]; exact ht),
      Option.map_some, Option.some.injEq] at hg
    rwa [mirrorWordList_getElem_val (by omega : 1 ≤ n) ht] at hg
  have hsfold_at : ∀ t (ht : t < 2 * n),
      shiftFoldVarIdx k (q.toList[t]'(by omega)) =
        if t = 0 then 0 else if t < n then t else if t = n then k + 1
        else if t < 2 * k + 3 then 2 * k + 3 - t else n := fun t ht ↦ by
    have hg := congrArg (·[t]?) hmap_wn
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by
        simp [shiftMirrorWordList_eq_of_two_le (by omega : 2 ≤ n)]; omega),
      Option.map_some, Option.some.injEq] at hg
    simpa [shiftMirrorWordList_getElem_val ht, n] using hg
  have hmem_r : ∀ t (ht : t < 2 * n), q.toList[t]'(by omega) ∈ (graphWordSucc k s₀ u₀ v₀).vars :=
    fun t ht ↦ hvars_eq ▸ FreeSemigroup.mem_vars.mpr (List.getElem_mem _)
  have hq0 : q.toList[0]'(by omega) = .inl (false, ⟨0, Nat.succ_pos k⟩) := by
    have hs0 := hsfold_at 0 (by omega)
    simp only [↓reduceIte] at hs0
    cases h : q.toList[0]'(by omega) with
    | inr _ => simp [h, shiftFoldVarIdx] at hs0
    | inl a =>
      rcases a with ⟨side, ⟨j, hj⟩⟩
      cases j <;> cases side <;> simp [h, shiftFoldVarIdx] at hs0
      rfl
  have hqlast : q.toList[2 * k + 3]'(by omega) = .inl (true, ⟨0, Nat.succ_pos k⟩) := by
    have hsn := hsfold_at (2 * k + 3) (by omega)
    have hneq0 : ¬ (2 * k + 3 = 0) := by omega
    have hnlt : ¬ (2 * k + 3 < n) := by omega
    have hneqn : ¬ (2 * k + 3 = n) := by omega
    have hnlt2 : ¬ (2 * k + 3 < 2 * k + 3) := lt_irrefl _
    simp only [hneq0, hnlt, hneqn, hnlt2, ↓reduceIte] at hsn
    cases h : q.toList[2 * k + 3]'(by omega) with
    | inr _ => simp [h, shiftFoldVarIdx, n] at hsn
    | inl a =>
      rcases a with ⟨side, ⟨j, hj⟩⟩
      cases j with
      | zero =>
        cases side <;> simp [h, shiftFoldVarIdx, n] at hsn
        rfl
      | succ j' =>
        simp [h, shiftFoldVarIdx, n] at hsn
        omega
  have hmid_u : ∃ u, q.toList[k + 1]'(by omega) = .inr u := by
    have hf := hfold_at (k + 1) (by omega)
    have hlt : k + 1 < n := by omega
    simp only [hlt, ↓reduceIte] at hf
    cases h : q.toList[k + 1]'(by omega) with
    | inr u => exact ⟨u, rfl⟩
    | inl a => rcases a with ⟨_, ⟨j, hj⟩⟩; simp [h, foldVarIdx] at hf; omega
  have hmid_v : ∃ v, q.toList[k + 2]'(by omega) = .inr v := by
    have hf := hfold_at (k + 2) (by omega)
    have hlt : ¬ (k + 2 < n) := by omega
    simp only [hlt, ↓reduceIte] at hf
    have heq : 2 * n - 1 - (k + 2) = k + 1 := by omega
    rw [heq] at hf
    cases h : q.toList[k + 2]'(by omega) with
    | inr v => exact ⟨v, rfl⟩
    | inl a => rcases a with ⟨_, ⟨j, hj⟩⟩; simp [h, foldVarIdx] at hf; omega
  obtain ⟨u, hqu⟩ := hmid_u
  obtain ⟨v, hqv⟩ := hmid_v
  have hu_mem := graphWordSucc_mem_vars_inr k s₀ u₀ v₀ u (hqu ▸ hmem_r (k + 1) (by omega))
  have hv_mem := graphWordSucc_mem_vars_inr k s₀ u₀ v₀ v (hqv ▸ hmem_r (k + 2) (by omega))
  have huv_ne : u ≠ v := fun h ↦ by
    have hidx := hq_nodup.getElem_inj_iff.mp ((hqu.trans (congrArg Sum.inr h)).trans hqv.symm)
    omega
  have huv_adj : G.Adj u v := by
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact absurd rfl huv_ne
    · exact huv₀
    · exact huv₀.symm
    · exact absurd rfl huv_ne
  let s : Fin k → Bool := fun i ↦ decide (q.toList[i.1 + 1]'(by omega) = .inl (true, i.succ))
  have hint : ∀ i : Fin k,
      q.toList[i.1 + 1]'(by omega) = .inl (s i, i.succ) ∧
      q.toList[2 * k + 2 - i.1]'(by omega) = .inl (!(s i), i.succ) := by
    intro i
    have hfi := hfold_at (i.1 + 1) (by omega)
    have hfi' := hfold_at (2 * k + 2 - i.1) (by omega)
    have hlt1 : i.1 + 1 < n := by omega
    have hlt2 : ¬ (2 * k + 2 - i.1 < n) := by omega
    simp only [hlt1, hlt2, ↓reduceIte] at hfi hfi'
    have hsub2 : 2 * n - 1 - (2 * k + 2 - i.1) = i.1 + 1 := by omega
    rw [hsub2] at hfi'
    have hpair : ∀ {t} (ht : t < 2 * n), foldVarIdx k (q.toList[t]'(by omega)) = i.1 + 1 →
        q.toList[t]'(by omega) = .inl (false, i.succ) ∨
        q.toList[t]'(by omega) = .inl (true, i.succ) := fun {t} ht hft ↦ by
      cases h : q.toList[t]'(by omega) with
      | inr _ => simp [h, foldVarIdx] at hft; omega
      | inl a =>
        obtain ⟨side, idx⟩ : Bool × Fin (k + 1) := a
        simp only [h, foldVarIdx] at hft
        have heq_idx : idx = i.succ := Fin.ext hft
        rw [heq_idx]
        cases side <;> simp
    have hne : q.toList[i.1 + 1]'(by omega) ≠ q.toList[2 * k + 2 - i.1]'(by omega) := fun h ↦ by
      have hidx := hq_nodup.getElem_inj_iff.mp h
      omega
    rcases hpair (by omega) hfi with h1f | h1t <;> rcases hpair (by omega) hfi' with h2f | h2t
    · exact absurd (h1f.trans h2f.symm) hne
    · have hs : s i = false := decide_eq_false (fun ht ↦ by cases (h1f.symm.trans ht))
      rw [hs]; exact ⟨h1f, h2t⟩
    · have hs : s i = true := by simp [s, h1t]
      rw [hs]; exact ⟨h1t, h2f⟩
    · exact absurd (h1t.trans h2t.symm) hne
  have hq_word : q = graphWordSucc k s u v := by
    refine FreeSemigroup.toList_injective (List.ext_getElem (by
        simp [graphWordSucc, hlen_q, n]; omega) fun t h1 h2 ↦ ?_)
    simp only [graphWordSucc, FreeSemigroup.toList_ofList, List.getElem_ofFn, graphPos]
    split_ifs with ht0 htk htk1 htk2 htk3
    · subst ht0; exact hq0
    · have hi := (hint ⟨t - 1, by omega⟩).1
      have hsucc : (⟨t - 1, by omega⟩ : Fin k).succ = ⟨t, htk⟩ := Fin.ext (by simp; omega)
      have ht1 : (⟨t - 1, by omega⟩ : Fin k).1 + 1 = t := by simp; omega
      simpa [ht1, hsucc] using hi
    · subst htk1; exact hqu
    · subst htk2; exact hqv
    · have hi := (hint ⟨2 * k + 2 - t, by omega⟩).2
      have ht2 : 2 * k + 2 - (⟨2 * k + 2 - t, by omega⟩ : Fin k).1 = t := by simp; omega
      simpa [ht2] using hi
    · have htlast : t = 2 * k + 3 := by omega
      subst htlast; exact hqlast
  exact hq_word ▸ mem_graphLang_succ.mpr ⟨s, u, v, huv_adj, rfl⟩

/-- **Proposition `lem:adjacent-graph` (membership part)**: for every `n ≥ 1` and every finite
simple graph `G` with at least one edge, `T_{n,G} ∈ W_{n+1}`. -/
theorem graphSemiring_mem_varietyW_succ {n : ℕ} (hn : 1 ≤ n) {V : Type} [DecidableEq V]
    [Fintype V] {G : SimpleGraph V} (hG : ∃ u v, G.Adj u v) :
    bundled (graphSemiring n G) ∈ varietyW (n + 1) := by
  rcases n with _ | _ | k
  · omega
  · exact graphSemiring_mem_varietyW_two hG
  · exact graphSemiring_mem_varietyW_succ_succ hG

end GraphSemirings

end Papers.arxiv_2610_23478
