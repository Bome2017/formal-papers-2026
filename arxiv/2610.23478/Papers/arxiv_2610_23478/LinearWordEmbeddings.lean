module

public import PaperLib.Algebra.Semiring.LimitVariety
public import Papers.arxiv_2610_23478.MirrorWordChains
public import Papers.arxiv_2610_23478.PathSemiring

import Papers.arxiv_2610_23478.LocalQuotients
import Papers.arxiv_2610_23478.SyntacticQuotients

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
# Linear-Word Embeddings into `W_2`, Path Quotients, and Rectangular/Tau Separations

This module establishes the unconditional algebraic embeddings, quotients, and equational
separations connecting linear-word and square-word flat semirings (`S(abc)`, `S(ab)`, `S(a²)`,
their zero adjunctions, and `R_3`) with the mirror-word zero-extension variety `W_2` and the
infinite directed-path variety `U = V(T_∞)` in `arXiv:2610.23478` (`§4.4` and `§6.4`):

1. **Five-coordinate embedding (`lem:SG-cyclic-endpoints`, `cor:five-limits`)**: five-coordinate
   representation into `Â_2^5` proving `ZeroAdjunction FlatLinear3 ∈ W_2`, hence
   `V(S(abc)^0) ⊆ W_2` and `V(R_3) ⊆ W_n` for all `n ≥ 2` (`variety_r3Semiring_subset_varietyW`).
2. **Factor surjections (`cor:five-limits`)**: explicit surjections `Â_2 ↠ S(a²)^0` and
   `Â_2 ↠ S(ab)^0` (`hatMirrorWord2ToZeroAdjFlatSquare2Hom`,
   `hatMirrorWord2ToZeroAdjFlatLinear2Hom`), yielding `V(S(a²)^0) ∨ V(S(ab)^0) ⊆ W_2`.
3. **Path quotient and rectangular absorption (`prop:exact-intersection`)**: three-element ideal
   `pathSemiring2Ideal = {∞, q_0, p_1}` of `PathSemiringFin 2` with
   `pathSemiring2QuotEquivFlatLinear3 : IdealQuotient hI ≃[addIdempSemiring] FlatLinear3`,
   `variety_flatLinear3_subset_varietyU`, and `varietyU_subset_models_rectAbsorbFinEq`.
4. **Refutation of `τ` in `T_3` (`prop:other-limit`)**: refutation of `tauFinEq` (`xy + yz ≈ x²`)
   in `PathSemiringFin 3` at `(p_0, u_1, q_2)`, yielding `not_varietyU_subset_variety_r3Semiring`.

All results in this module are proved unconditionally under standard Lean axioms.
-/

public section

universe u

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Five-Coordinate Embedding `S(abc)^0 ∈ W_2` and `V(R_3) ⊆ W_2` -/

section FlatLinear3InVarietyW2

private def substTerm {α β : Type*} (g : α → addIdempSemiring.Term β) :
    addIdempSemiring.Term α → addIdempSemiring.Term β
  | .var a => g a
  | .func f ts => .func f (fun i ↦ substTerm g (ts i))

private lemma realize_substTerm {S α β : Type*} [AddIdempSemiring S]
    (g : α → addIdempSemiring.Term β) (v : β → S) (t : addIdempSemiring.Term α) :
    (substTerm g t).realize v = t.realize (fun a ↦ (g a).realize v) := by
  induction t using term_ind with
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change (addTerm (substTerm g t₁) (substTerm g t₂)).realize v = _
    rw [realize_addTerm, realize_addTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    change (mulTerm (substTerm g t₁) (substTerm g t₂)).realize v = _
    rw [realize_mulTerm, realize_mulTerm, ih₁, ih₂]

private lemma lift_ofList_map {α β M : Type*} [Semigroup M] (f : α → β) (g : β → M)
    (l : List α) (hl : l ≠ []) :
    FreeSemigroup.lift g (FreeSemigroup.ofList (l.map f) (by simpa using hl)) =
      FreeSemigroup.lift (g ∘ f) (FreeSemigroup.ofList l hl) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      have h1 : FreeSemigroup.ofList ([a].map f) (by simp) = FreeSemigroup.of (f a) :=
        FreeSemigroup.toList_injective (by simp)
      have h2 : FreeSemigroup.ofList [a] hl = FreeSemigroup.of a :=
        FreeSemigroup.toList_injective (by simp)
      rw [h1, h2, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
      rfl
    | cons b r =>
      have h1 : FreeSemigroup.ofList ((a :: b :: r).map f) (by simp) =
          FreeSemigroup.of (f a) * FreeSemigroup.ofList ((b :: r).map f) (by simp) :=
        FreeSemigroup.toList_injective (by simp)
      have h2 : FreeSemigroup.ofList (a :: b :: r) hl =
          FreeSemigroup.of a * FreeSemigroup.ofList (b :: r) (List.cons_ne_nil b r) :=
        FreeSemigroup.toList_injective (by simp)
      rw [h1, h2, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
        ih (List.cons_ne_nil b r)]
      rfl

private lemma toList_linearWord3_eq :
    linearWord3.toList = ([0, 1, 2] : List (Fin 3)) := by
  simp [linearWord3_def, FreeSemigroup.toList_mul, FreeSemigroup.toList_of]

private lemma mem_wordSubwords_linearWord3_iff {u : FreeSemigroup (Fin 3)} :
    u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) ↔
      u.toList <:+: ([0, 1, 2] : List (Fin 3)) := by
  rw [mem_wordSubwords_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left, FreeSemigroup.isSubword_iff,
    toList_linearWord3_eq]

private lemma lin3Letter_mem (i : Fin 3) :
    FreeSemigroup.of i ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) := by
  rw [mem_wordSubwords_linearWord3_iff, FreeSemigroup.toList_of]
  fin_cases i <;> decide

private def lin3Gen (i : Fin 3) : FlatLinear3 :=
  FlatWordSemiring.word (FreeSemigroup.of i) (lin3Letter_mem i)

private noncomputable def lin3EvalWord (u : FreeSemigroup (Fin 3)) : FlatLinear3 := by
  classical
  exact if hu : u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) then
    FlatWordSemiring.word u hu
  else FlatWordSemiring.zero

private lemma lin3EvalWord_of_mem {u : FreeSemigroup (Fin 3)}
    (hu : u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))) :
    lin3EvalWord u = FlatWordSemiring.word u hu := by
  classical
  change (if h : u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) then
    FlatWordSemiring.word u h else FlatWordSemiring.zero) = _
  simp only [hu, ↓reduceDIte]

private lemma lin3EvalWord_of_notMem {u : FreeSemigroup (Fin 3)}
    (hu : u ∉ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))) :
    lin3EvalWord u = FlatWordSemiring.zero := by
  classical
  change (if h : u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) then
    FlatWordSemiring.word u h else FlatWordSemiring.zero) = _
  simp only [hu, ↓reduceDIte]

private lemma lift_lin3Gen_eq (u : FreeSemigroup (Fin 3)) :
    FreeSemigroup.lift lin3Gen u = lin3EvalWord u := by
  classical
  induction u using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.lift_of, lin3EvalWord_of_mem (lin3Letter_mem a)]
    rfl
  | @ih2 a u _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, ih]
    by_cases hu : u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))
    · rw [lin3EvalWord_of_mem hu]
      by_cases hau :
          FreeSemigroup.of a * u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))
      · rw [lin3EvalWord_of_mem hau]
        exact FlatWordSemiring.mul_word_word_of_mem (lin3Letter_mem a) hu hau
      · rw [lin3EvalWord_of_notMem hau]
        exact FlatWordSemiring.mul_word_word_of_notMem (lin3Letter_mem a) hu hau
    · have hau :
          FreeSemigroup.of a * u ∉ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) :=
        fun ⟨w, hw, hsub⟩ ↦
          hu ⟨w, hw, (FreeSemigroup.IsSubword.right_of_mul (FreeSemigroup.of a) u).trans hsub⟩
      rw [lin3EvalWord_of_notMem hu, lin3EvalWord_of_notMem hau, FlatWordSemiring.zero_eq,
        mul_zero]

private def lin3Target : Fin 4 → ZeroAdjunction FlatLinear3
  | 0 => ZeroAdjunction.zero
  | 1 => ZeroAdjunction.of (lin3Gen 0)
  | 2 => ZeroAdjunction.of (lin3Gen 1)
  | 3 => ZeroAdjunction.of (lin3Gen 2)

private lemma lin3Target_succ (i : Fin 3) :
    lin3Target i.succ = ZeroAdjunction.of (lin3Gen i) := by
  fin_cases i <;> rfl

private def predFin4 : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

private lemma succ_predFin4 {x : Fin 4} (hx : x ≠ 0) : (predFin4 x).succ = x := by
  fin_cases x
  · exact (hx rfl).elim
  all_goals rfl

private lemma predFin4_succ (i : Fin 3) : predFin4 i.succ = i := by
  fin_cases i <;> rfl

private lemma exists_term_realize_lin3Target (y : ZeroAdjunction FlatLinear3) :
    ∃ t : addIdempSemiring.Term (Fin 4), t.realize lin3Target = y := by
  cases y with
  | zero => exact ⟨.var 0, rfl⟩
  | of a =>
    cases a with
    | zero =>
      refine ⟨(FreeSemigroup.of (1 : Fin 4) * FreeSemigroup.of 1).toTerm, ?_⟩
      rw [FreeSemigroup.realize_toTerm, map_mul, FreeSemigroup.lift_of]
      dsimp only [lin3Target]
      rw [ZeroAdjunction.of_mul_of, ZeroAdjunction.of_inj]
      have h00 : FreeSemigroup.of (0 : Fin 3) * FreeSemigroup.of 0 ∉
          wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) := by
        rw [mem_wordSubwords_linearWord3_iff, FreeSemigroup.toList_mul, FreeSemigroup.toList_of]
        decide
      exact FlatWordSemiring.mul_word_word_of_notMem (lin3Letter_mem 0) (lin3Letter_mem 0) h00
    | word u hu =>
      let w : FreeSemigroup (Fin 4) := FreeSemigroup.ofList (u.toList.map Fin.succ) (by simp)
      refine ⟨w.toTerm, ?_⟩
      rw [FreeSemigroup.realize_toTerm]
      have hw : FreeSemigroup.lift lin3Target w =
          ZeroAdjunction.of (FreeSemigroup.lift (lin3Gen ∘ predFin4) w) :=
        zeroAdjunction_lift_eq_of fun x hx ↦ by
          have hx0 : x ≠ 0 := by
            rw [FreeSemigroup.toList_ofList, List.mem_map] at hx
            rcases hx with ⟨i, _, rfl⟩
            exact Fin.succ_ne_zero i
          conv_lhs => rw [← succ_predFin4 hx0, lin3Target_succ]
          rfl
      have hmap : FreeSemigroup.lift (lin3Gen ∘ predFin4) w = FreeSemigroup.lift lin3Gen u := by
        dsimp only [w]
        rw [lift_ofList_map Fin.succ (lin3Gen ∘ predFin4) u.toList u.toList_ne_nil,
          FreeSemigroup.ofList_toList]
        have hcomp : (lin3Gen ∘ predFin4) ∘ Fin.succ = lin3Gen := by
          ext i; exact congrArg lin3Gen (predFin4_succ i)
        rw [hcomp]
      rw [hw, hmap, lift_lin3Gen_eq, lin3EvalWord_of_mem hu]

private def lin3CoordList : Fin 5 → Fin 3 → List ℕ
  | 0, 0 => [0]    | 0, 1 => [1]    | 0, 2 => [1]
  | 1, 0 => [1]    | 1, 1 => [1]    | 1, 2 => [0]
  | 2, 0 => [0]    | 2, 1 => [1, 1] | 2, 2 => [0]
  | 3, 0 => [0, 1] | 3, 1 => [1]    | 3, 2 => [0]
  | 4, 0 => [0]    | 4, 1 => [1]    | 4, 2 => [1, 0]

private lemma lin3CoordList_ne_nil (c : Fin 5) (i : Fin 3) : lin3CoordList c i ≠ [] := by
  fin_cases c <;> fin_cases i <;> simp [lin3CoordList]

private lemma lin3CoordList_infix (c : Fin 5) (i : Fin 3) :
    lin3CoordList c i <:+: ([0, 1, 1, 0] : List ℕ) := by
  fin_cases c <;> fin_cases i <;> decide

private lemma length_flatMap_lin3CoordList_zero (l : List (Fin 3)) :
    (l.flatMap (lin3CoordList 0)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : (lin3CoordList 0 a).length = 1 := by fin_cases a <;> rfl
    rw [List.flatMap_cons, List.length_append, List.length_cons, ha, ih]
    omega

private lemma lin3CoordList_all_infix_iff {l : List (Fin 3)} :
    (∀ c : Fin 5, l.flatMap (lin3CoordList c) <:+: ([0, 1, 1, 0] : List ℕ)) ↔
      l <:+: ([0, 1, 2] : List (Fin 3)) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩
  · decide
  · revert a; decide
  · revert a b; decide
  · revert a b d; decide
  · revert a b d e; decide
  · constructor <;> intro h <;> exfalso
    · have hlen := (h 0).length_le
      rw [length_flatMap_lin3CoordList_zero] at hlen
      simp only [List.length_cons, List.length_nil] at hlen; omega
    · have hlen := h.length_le
      simp only [List.length_cons, List.length_nil] at hlen; omega

private lemma lin3_len3_infix_eq {a b d : Fin 3}
    (h : [a, b, d] <:+: ([0, 1, 2] : List (Fin 3))) :
    [a, b, d] = ([0, 1, 2] : List (Fin 3)) := by
  revert a b d h; decide

private lemma lin3CoordList_inj_of_infix {l₁ l₂ : List (Fin 3)}
    (h₁ : l₁ <:+: ([0, 1, 2] : List (Fin 3))) (h₂ : l₂ <:+: ([0, 1, 2] : List (Fin 3)))
    (hc0 : l₁.flatMap (lin3CoordList 0) = l₂.flatMap (lin3CoordList 0))
    (hc1 : l₁.flatMap (lin3CoordList 1) = l₂.flatMap (lin3CoordList 1)) :
    l₁ = l₂ := by
  have hlen12 : l₁.length = l₂.length := by
    rw [← length_flatMap_lin3CoordList_zero l₁, ← length_flatMap_lin3CoordList_zero l₂, hc0]
  have hle1 : l₁.length ≤ 3 := h₁.length_le
  rcases l₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨d₁, r₁⟩⟩⟩
  · exact (List.length_eq_zero_iff.mp hlen12.symm).symm
  · obtain ⟨a₂, rfl⟩ := List.length_eq_one_iff.mp hlen12.symm
    clear h₁ h₂ hlen12 hle1; revert a₁ a₂ hc0 hc1; decide
  · rcases l₂ with _ | ⟨a₂, _ | ⟨b₂, r₂⟩⟩
    · simp only [List.length_cons, List.length_nil] at hlen12; omega
    · simp only [List.length_cons, List.length_nil] at hlen12; omega
    · have hr₂ : r₂ = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons, List.length_nil] at hlen12; omega)
      subst hr₂; clear h₁ h₂ hlen12 hle1; revert a₁ b₁ a₂ b₂ hc0 hc1; decide
  · have hr₁ : r₁ = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons] at hle1; omega)
    subst hr₁
    rcases l₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨d₂, r₂⟩⟩⟩
    · simp only [List.length_cons, List.length_nil] at hlen12; omega
    · simp only [List.length_cons, List.length_nil] at hlen12; omega
    · simp only [List.length_cons, List.length_nil] at hlen12; omega
    · have hr₂ : r₂ = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons, List.length_nil] at hlen12; omega)
      subst hr₂; exact (lin3_len3_infix_eq h₁).trans (lin3_len3_infix_eq h₂).symm

private def lin3Val (c : Fin 5) : Fin 4 → HatMirrorWordSemiring 2
  | 0 => ZeroAdjunction.zero
  | 1 => hatWord2 (lin3CoordList c 0) (lin3CoordList_ne_nil c 0) (lin3CoordList_infix c 0)
  | 2 => hatWord2 (lin3CoordList c 1) (lin3CoordList_ne_nil c 1) (lin3CoordList_infix c 1)
  | 3 => hatWord2 (lin3CoordList c 2) (lin3CoordList_ne_nil c 2) (lin3CoordList_infix c 2)

private lemma lin3Val_succ (c : Fin 5) (i : Fin 3) :
    lin3Val c i.succ =
      hatWord2 (lin3CoordList c i) (lin3CoordList_ne_nil c i) (lin3CoordList_infix c i) := by
  fin_cases i <;> rfl

private lemma lift_lin3Target_of_zero_notMem {w : FreeSemigroup (Fin 4)} (h0 : 0 ∉ w.toList) :
    let u := FreeSemigroup.ofList (w.toList.map predFin4) (by simp)
    FreeSemigroup.lift lin3Target w = ZeroAdjunction.of (FreeSemigroup.lift lin3Gen u) := by
  intro u
  have hw : FreeSemigroup.lift lin3Target w =
      ZeroAdjunction.of (FreeSemigroup.lift (lin3Gen ∘ predFin4) w) :=
    zeroAdjunction_lift_eq_of fun x hx ↦ by
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      conv_lhs => rw [← succ_predFin4 hx0, lin3Target_succ]
      rfl
  have hmap : FreeSemigroup.lift lin3Gen u = FreeSemigroup.lift (lin3Gen ∘ predFin4) w := by
    dsimp only [u]
    rw [lift_ofList_map predFin4 lin3Gen w.toList w.toList_ne_nil, FreeSemigroup.ofList_toList]
  rw [hw, hmap]

private lemma lift_lin3Val_of_zero_notMem (c : Fin 5) {w : FreeSemigroup (Fin 4)}
    (h0 : 0 ∉ w.toList) :
    let u := FreeSemigroup.ofList (w.toList.map predFin4) (by simp)
    FreeSemigroup.lift (lin3Val c) w =
      if h : u.toList.flatMap (lin3CoordList c) <:+: ([0, 1, 1, 0] : List ℕ) then
        hatWord2 (u.toList.flatMap (lin3CoordList c))
          (flatMap_ne_nil_of_ne_nil (lin3CoordList c) (lin3CoordList_ne_nil c) u) h
      else hatTop 2 := by
  intro u
  let gVal : Fin 3 → HatMirrorWordSemiring 2 := fun i ↦
    hatWord2 (lin3CoordList c i) (lin3CoordList_ne_nil c i) (lin3CoordList_infix c i)
  have hcongr : FreeSemigroup.lift (lin3Val c) w =
      FreeSemigroup.lift (gVal ∘ predFin4) w := by
    induction w using FreeSemigroup.recOnMul with
    | ih1 a =>
      have ha0 : a ≠ 0 := fun h ↦ h0 (by simp [h])
      rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]
      conv_lhs => rw [← succ_predFin4 ha0, lin3Val_succ]
      rfl
    | @ih2 a w' _ ih =>
      have ha0 : a ≠ 0 := fun h ↦ h0 (by simp [h, FreeSemigroup.toList_mul])
      have hw0 : 0 ∉ w'.toList := fun h ↦ h0 (by simp [h, FreeSemigroup.toList_mul])
      rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, ih hw0]
      conv_lhs => rw [← succ_predFin4 ha0, lin3Val_succ]
      rfl
  have hmap : FreeSemigroup.lift gVal u = FreeSemigroup.lift (gVal ∘ predFin4) w := by
    dsimp only [u]
    rw [lift_ofList_map predFin4 gVal w.toList w.toList_ne_nil, FreeSemigroup.ofList_toList]
  rw [hcongr, ← hmap]
  exact lift_hatWord2_eq (lin3CoordList c) (lin3CoordList_ne_nil c) (lin3CoordList_infix c) u

private lemma lift_lin3Target_eq_zero_iff (w : FreeSemigroup (Fin 4)) :
    FreeSemigroup.lift lin3Target w = ZeroAdjunction.zero ↔ 0 ∈ w.toList := by
  rw [zeroAdjunction_lift_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, hza⟩
    have ha0 : a = 0 := by fin_cases a <;> simp [lin3Target] at hza ⊢
    exact ha0 ▸ ha
  · intro h0; exact ⟨0, h0, rfl⟩

private lemma lift_lin3Val_eq_zero_iff (c : Fin 5) (w : FreeSemigroup (Fin 4)) :
    FreeSemigroup.lift (lin3Val c) w = ZeroAdjunction.zero ↔ 0 ∈ w.toList := by
  rw [zeroAdjunction_lift_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, hza⟩
    by_contra hne
    have ha0 : a ≠ 0 := fun h ↦ hne (h ▸ ha)
    rw [← succ_predFin4 ha0, lin3Val_succ] at hza
    exact hatWord2_ne_zero hza
  · intro h0; exact ⟨0, h0, rfl⟩

private lemma realize_lin3Target_eq_zero_iff (t : addIdempSemiring.Term (Fin 4)) :
    t.realize lin3Target = ZeroAdjunction.zero ↔
      ∀ w ∈ t.wordSupport, 0 ∈ w.toList := by
  rw [realize_eq_finsetSum_wordSupport, ← zeroExtension_natLE_zero_iff, finsetSum_natLE_iff]
  refine forall₂_congr fun w _ ↦ ?_
  rw [zeroExtension_natLE_zero_iff, lift_lin3Target_eq_zero_iff]

private lemma realize_lin3Val_eq_zero_iff (c : Fin 5) (t : addIdempSemiring.Term (Fin 4)) :
    t.realize (lin3Val c) = ZeroAdjunction.zero ↔
      ∀ w ∈ t.wordSupport, 0 ∈ w.toList := by
  rw [realize_eq_finsetSum_wordSupport, ← zeroExtension_natLE_zero_iff, finsetSum_natLE_iff]
  refine forall₂_congr fun w _ ↦ ?_
  rw [zeroExtension_natLE_zero_iff, lift_lin3Val_eq_zero_iff]

private lemma realize_lin3Target_eq_word_iff (t : addIdempSemiring.Term (Fin 4))
    (u₀ : FreeSemigroup (Fin 3))
    (hu₀ : u₀ ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))) :
    t.realize lin3Target = ZeroAdjunction.of (FlatWordSemiring.word u₀ hu₀) ↔
      ∀ c : Fin 5, t.realize (lin3Val c) =
        hatWord2 (u₀.toList.flatMap (lin3CoordList c))
          (flatMap_ne_nil_of_ne_nil (lin3CoordList c) (lin3CoordList_ne_nil c) u₀)
          (lin3CoordList_all_infix_iff.mpr (mem_wordSubwords_linearWord3_iff.mp hu₀) c) := by
  have hu₀_sub : u₀.toList <:+: ([0, 1, 2] : List (Fin 3)) :=
    mem_wordSubwords_linearWord3_iff.mp hu₀
  have hu₀_inf : ∀ c : Fin 5, u₀.toList.flatMap (lin3CoordList c) <:+: [0, 1, 1, 0] :=
    lin3CoordList_all_infix_iff.mpr hu₀_sub
  let targetWord (c : Fin 5) : HatMirrorWordSemiring 2 :=
    hatWord2 (u₀.toList.flatMap (lin3CoordList c))
      (flatMap_ne_nil_of_ne_nil (lin3CoordList c) (lin3CoordList_ne_nil c) u₀)
      (hu₀_inf c)
  constructor
  · intro ht c
    have hnot_zero : ¬ ∀ w ∈ t.wordSupport, 0 ∈ w.toList := by
      rw [← realize_lin3Target_eq_zero_iff, ht]; exact ZeroAdjunction.of_ne_zero _
    push Not at hnot_zero
    obtain ⟨w₀, hw₀, hw₀_nz⟩ := hnot_zero
    have hw_eq : ∀ w ∈ t.wordSupport, 0 ∉ w.toList →
        FreeSemigroup.ofList (w.toList.map predFin4) (by simp) = u₀ := fun w hw hnz ↦ by
      let u := FreeSemigroup.ofList (w.toList.map predFin4) (by simp)
      have hle : natLE (FreeSemigroup.lift lin3Target w)
          (ZeroAdjunction.of (FlatWordSemiring.word u₀ hu₀)) := by
        rw [← ht, realize_eq_finsetSum_wordSupport]
        exact natLE_finsetSum t.wordSupport_nonempty _ hw
      rw [lift_lin3Target_of_zero_notMem hnz, zeroAdjunction_natLE_of_iff] at hle
      have heq := flatWord_eq_of_natLE_word hle
      rw [lift_lin3Gen_eq] at heq
      by_cases hu : u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))
      · rw [lin3EvalWord_of_mem hu] at heq; exact FlatWordSemiring.word_inj.mp heq
      · rw [lin3EvalWord_of_notMem hu] at heq
        exact (FlatWordSemiring.word_ne_zero _ hu₀ heq.symm).elim
    rw [realize_eq_finsetSum_wordSupport]
    refine natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_) ?_
    · by_cases h0 : 0 ∈ w.toList
      · rw [(lift_lin3Val_eq_zero_iff c w).mpr h0]; exact zeroAdjunction_natLE_zero _
      · rw [lift_lin3Val_of_zero_notMem c h0]
        simp only [hw_eq w hw h0, hu₀_inf c, ↓reduceDIte]
        exact natLE_refl _
    · have hle := natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift (lin3Val c)) hw₀
      rw [lift_lin3Val_of_zero_notMem c hw₀_nz] at hle
      simpa only [hw_eq w₀ hw₀ hw₀_nz, hu₀_inf c, ↓reduceDIte] using hle
  · intro hval
    have hnot_zero : ¬ ∀ w ∈ t.wordSupport, 0 ∈ w.toList := by
      rw [← realize_lin3Val_eq_zero_iff 0, hval 0]; exact hatWord2_ne_zero
    push Not at hnot_zero
    obtain ⟨w₀, hw₀, hw₀_nz⟩ := hnot_zero
    have hw_eq : ∀ w ∈ t.wordSupport, 0 ∉ w.toList →
        FreeSemigroup.ofList (w.toList.map predFin4) (by simp) = u₀ := fun w hw hnz ↦ by
      let u := FreeSemigroup.ofList (w.toList.map predFin4) (by simp)
      have hall_c : ∀ c : Fin 5,
          u.toList.flatMap (lin3CoordList c) <:+: ([0, 1, 1, 0] : List ℕ) ∧
          u.toList.flatMap (lin3CoordList c) = u₀.toList.flatMap (lin3CoordList c) := fun c ↦ by
        have hle : natLE (FreeSemigroup.lift (lin3Val c) w) (targetWord c) := by
          rw [show targetWord c = t.realize (lin3Val c) from (hval c).symm,
            realize_eq_finsetSum_wordSupport]
          exact natLE_finsetSum t.wordSupport_nonempty _ hw
        rw [lift_lin3Val_of_zero_notMem c hnz] at hle
        have hstep :
            natLE (if h : u.toList.flatMap (lin3CoordList c) <:+: [0, 1, 1, 0] then
              hatWord2 (u.toList.flatMap (lin3CoordList c))
                (flatMap_ne_nil_of_ne_nil (lin3CoordList c) (lin3CoordList_ne_nil c) u) h
              else hatTop 2) (targetWord c) := hle
        split_ifs at hstep with hinf
        · rcases hatMirrorWord_natLE_hatWord_iff.mp hstep with hz | heq
          · exact (hatWord2_ne_zero hz).elim
          · have heq' : hatWord2 (u.toList.flatMap (lin3CoordList c))
                (flatMap_ne_nil_of_ne_nil (lin3CoordList c) (lin3CoordList_ne_nil c) u) hinf =
              hatWord2 (u₀.toList.flatMap (lin3CoordList c))
                (flatMap_ne_nil_of_ne_nil (lin3CoordList c) (lin3CoordList_ne_nil c) u₀)
                (hu₀_inf c) := heq
            exact ⟨hinf, hatWord2_inj.mp heq'⟩
        · exfalso
          rw [natLE_iff, hatTop_add_left] at hstep
          exact hatWord2_ne_hatTop hstep.symm
      have hu_sub : u.toList <:+: ([0, 1, 2] : List (Fin 3)) :=
        lin3CoordList_all_infix_iff.mp fun c ↦ (hall_c c).1
      exact FreeSemigroup.toList_injective
        (lin3CoordList_inj_of_infix hu_sub hu₀_sub (hall_c 0).2 (hall_c 1).2)
    rw [realize_eq_finsetSum_wordSupport]
    refine natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_) ?_
    · by_cases h0 : 0 ∈ w.toList
      · rw [(lift_lin3Target_eq_zero_iff w).mpr h0]; exact zeroAdjunction_natLE_zero _
      · rw [lift_lin3Target_of_zero_notMem h0, hw_eq w hw h0, lift_lin3Gen_eq,
          lin3EvalWord_of_mem hu₀]
    · have hle := natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift lin3Target) hw₀
      rw [lift_lin3Target_of_zero_notMem hw₀_nz] at hle
      rwa [hw_eq w₀ hw₀ hw₀_nz, lift_lin3Gen_eq, lin3EvalWord_of_mem hu₀] at hle

private lemma lin3_kernel_le (t₁ t₂ : addIdempSemiring.Term (Fin 4))
    (hval : ∀ c : Fin 5, t₁.realize (lin3Val c) = t₂.realize (lin3Val c)) :
    t₁.realize lin3Target = t₂.realize lin3Target := by
  cases ht₁ : t₁.realize lin3Target with
  | zero =>
    have hz : t₂.realize lin3Target = ZeroAdjunction.zero := by
      rw [realize_lin3Target_eq_zero_iff, ← realize_lin3Val_eq_zero_iff 0, ← hval 0,
        realize_lin3Val_eq_zero_iff 0, ← realize_lin3Target_eq_zero_iff]
      exact ht₁
    exact hz.symm
  | of a₁ =>
    cases a₁ with
    | word u₀ hu₀ =>
      have hw : t₂.realize lin3Target = ZeroAdjunction.of (FlatWordSemiring.word u₀ hu₀) := by
        rw [realize_lin3Target_eq_word_iff]
        intro c; rw [← hval c]
        exact (realize_lin3Target_eq_word_iff t₁ u₀ hu₀).mp ht₁ c
      exact hw.symm
    | zero =>
      cases ht₂ : t₂.realize lin3Target with
      | zero =>
        have hz : t₁.realize lin3Target = ZeroAdjunction.zero := by
          rw [realize_lin3Target_eq_zero_iff, ← realize_lin3Val_eq_zero_iff 0, hval 0,
            realize_lin3Val_eq_zero_iff 0, ← realize_lin3Target_eq_zero_iff]
          exact ht₂
        rw [ht₁] at hz; cases hz
      | of a₂ =>
        cases a₂ with
        | zero => rfl
        | word u₀ hu₀ =>
          have hw : t₁.realize lin3Target = ZeroAdjunction.of (FlatWordSemiring.word u₀ hu₀) := by
            rw [realize_lin3Target_eq_word_iff]
            intro c; rw [hval c]
            exact (realize_lin3Target_eq_word_iff t₂ u₀ hu₀).mp ht₂ c
          rw [ht₁] at hw
          exact (FlatWordSemiring.word_ne_zero _ hu₀ (zeroAdjunction_of_injective hw).symm).elim

/-- `ZeroAdjunction FlatLinear3` (`S(abc)^0`) belongs to the mirror-word variety `W_2`. -/
theorem zeroAdjunction_flatLinear3_mem_varietyW_two :
    bundled (ZeroAdjunction FlatLinear3) ∈ varietyW 2 := by
  change bundled (ZeroAdjunction FlatLinear3) ∈
    AddIdempSemiring.variety (HatMirrorWordSemiring 2)
  rw [mem_variety_iff]
  rintro ⟨k, u, v⟩ he
  rw [satisfiesEquation_bundled_iff]
  intro f
  choose g hg using fun j : Fin k ↦ exists_term_realize_lin3Target (f j)
  have hval : ∀ c : Fin 5,
      (substTerm g u).realize (lin3Val c) = (substTerm g v).realize (lin3Val c) :=
    fun c ↦ by
      rw [realize_substTerm, realize_substTerm]
      exact he (fun j ↦ (g j).realize (lin3Val c))
  have htar := lin3_kernel_le (substTerm g u) (substTerm g v) hval
  rw [realize_substTerm, realize_substTerm] at htar
  have hg_eq : (fun j ↦ (g j).realize lin3Target) = f := funext hg
  rwa [hg_eq] at htar

/-- The variety generated by `ZeroAdjunction FlatLinear3` (`S(abc)^0`) is contained in `W_2`. -/
theorem variety_zeroAdjunction_flatLinear3_subset_varietyW_two :
    AddIdempSemiring.variety (ZeroAdjunction FlatLinear3) ⊆ varietyW 2 :=
  variety_subset_of_mem (isEquationalVariety_varietyW 2)
    zeroAdjunction_flatLinear3_mem_varietyW_two

/-- The variety generated by `ZeroAdjunction FlatLinear3` (`S(abc)^0`) is contained in `W_n` for
every `n ≥ 2`. -/
theorem variety_zeroAdjunction_flatLinear3_subset_varietyW {n : ℕ} (hn : 2 ≤ n) :
    AddIdempSemiring.variety (ZeroAdjunction FlatLinear3) ⊆ varietyW n :=
  variety_zeroAdjunction_flatLinear3_subset_varietyW_two.trans
    (varietyW_subset_of_le (by omega) hn)

/-- The variety generated by `R3Semiring` is contained in `W_2`. -/
theorem variety_r3Semiring_subset_varietyW_two :
    AddIdempSemiring.variety R3Semiring ⊆ varietyW 2 :=
  variety_r3Semiring_ssubset_variety_zeroAdjunction_flatLinear3.subset.trans
    variety_zeroAdjunction_flatLinear3_subset_varietyW_two

/-- The variety generated by `R3Semiring` is contained in `W_n` for every `n ≥ 2`. -/
theorem variety_r3Semiring_subset_varietyW {n : ℕ} (hn : 2 ≤ n) :
    AddIdempSemiring.variety R3Semiring ⊆ varietyW n :=
  variety_r3Semiring_subset_varietyW_two.trans (varietyW_subset_of_le (by omega) hn)

end FlatLinear3InVarietyW2

/-! ### Factor Surjections `Â_2 ↠ S(a²)^0` and `Â_2 ↠ S(ab)^0` -/

section FactorSurjectionsFromMirrorWord2

private lemma toList_squareWord2_eq : squareWord2.toList = [(), ()] := by
  simp [squareWord2_def, FreeSemigroup.toList_mul, FreeSemigroup.toList_of]

private lemma toList_linearWord2_eq : linearWord2.toList = ([0, 1] : List (Fin 2)) := by
  simp [linearWord2_def, FreeSemigroup.toList_mul, FreeSemigroup.toList_of]

private lemma sq2_one_mem :
    FreeSemigroup.of () ∈ wordSubwords ({squareWord2} : Set (FreeSemigroup Unit)) :=
  ⟨squareWord2, Set.mem_singleton _, by
    rw [squareWord2_def]; exact FreeSemigroup.IsSubword.left_of_mul _ _⟩

private lemma sq2_two_mem :
    squareWord2 ∈ wordSubwords ({squareWord2} : Set (FreeSemigroup Unit)) :=
  subset_wordSubwords _ (Set.mem_singleton _)

private lemma lin2_zero_mem :
    FreeSemigroup.of (0 : Fin 2) ∈ wordSubwords ({linearWord2} : Set (FreeSemigroup (Fin 2))) :=
  ⟨linearWord2, Set.mem_singleton _, by
    rw [linearWord2_def]; exact FreeSemigroup.IsSubword.left_of_mul _ _⟩

private lemma lin2_one_mem :
    FreeSemigroup.of (1 : Fin 2) ∈ wordSubwords ({linearWord2} : Set (FreeSemigroup (Fin 2))) :=
  ⟨linearWord2, Set.mem_singleton _, by
    rw [linearWord2_def]; exact FreeSemigroup.IsSubword.right_of_mul _ _⟩

private lemma lin2_01_mem :
    linearWord2 ∈ wordSubwords ({linearWord2} : Set (FreeSemigroup (Fin 2))) :=
  subset_wordSubwords _ (Set.mem_singleton _)

private lemma flat_map_add_of_injOn_nonzero {α β : Type}
    {W₁ : Set (FreeSemigroup α)} {W₂ : Set (FreeSemigroup β)}
    (f : FlatWordSemiring W₁ → FlatWordSemiring W₂)
    (hf0 : f 0 = 0)
    (hinj : ∀ x y : FlatWordSemiring W₁, f x ≠ 0 → f x = f y → x = y)
    (x y : FlatWordSemiring W₁) :
    f (x + y) = f x + f y := by
  by_cases hxy : x = y
  · subst hxy; rw [add_self, add_self]
  · rw [FlatWordSemiring.add_eq_of_ne hxy, hf0]
    by_cases hfx : f x = f y
    · have h0 : f x = 0 := by
        by_contra hnz
        exact hxy (hinj x y hnz hfx)
      rw [← hfx, h0, add_self]
    · exact (FlatWordSemiring.add_eq_of_ne hfx).symm

private def sq2FromList (l : List ℕ) : FlatSquare2 :=
  if l = [1] then FlatWordSemiring.word (FreeSemigroup.of ()) sq2_one_mem
  else if l = [1, 1] then FlatWordSemiring.word squareWord2 sq2_two_mem
  else 0

private lemma sq2FromList_eq_zero_of_bad {l : List ℕ} (h1 : l ≠ [1]) (h11 : l ≠ [1, 1]) :
    sq2FromList l = 0 := by
  simp [sq2FromList, h1, h11]

private lemma sq2FromList_inj_nonzero {l₁ l₂ : List ℕ} (hnz : sq2FromList l₁ ≠ 0)
    (heq : sq2FromList l₁ = sq2FromList l₂) : l₁ = l₂ := by
  have hc1 : l₁ = [1] ∨ l₁ = [1, 1] := by
    by_contra! hc; exact hnz (sq2FromList_eq_zero_of_bad hc.1 hc.2)
  have hc2 : l₂ = [1] ∨ l₂ = [1, 1] := by
    by_contra! hc; exact hnz (heq.trans (sq2FromList_eq_zero_of_bad hc.1 hc.2))
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
  · rfl
  · simp only [sq2FromList, ↓reduceIte, List.cons.injEq, reduceCtorEq] at heq
    have hl := congrArg FreeSemigroup.toList (FlatWordSemiring.word_inj.mp heq)
    simp [toList_squareWord2_eq] at hl
  · simp only [sq2FromList, ↓reduceIte, List.cons.injEq, reduceCtorEq] at heq
    have hl := congrArg FreeSemigroup.toList (FlatWordSemiring.word_inj.mp heq)
    simp [toList_squareWord2_eq] at hl
  · rfl

private lemma sq2_long_notMem (w : FreeSemigroup Unit) (hlen : 3 ≤ w.toList.length) :
    w ∉ wordSubwords ({squareWord2} : Set (FreeSemigroup Unit)) := by
  rintro ⟨_, rfl, hsub⟩
  have hle := ((FreeSemigroup.isSubword_iff _ _).mp hsub).length_le
  rw [toList_squareWord2_eq] at hle
  simp only [List.length_cons, List.length_nil] at hle; omega

private lemma append_ne_singleton {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (a : α) : l₁ ++ l₂ ≠ [a] := fun h ↦ by
  have hp1 := List.length_pos_iff_ne_nil.mpr h₁
  have hp2 := List.length_pos_iff_ne_nil.mpr h₂
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega

private lemma append_eq_pair_iff {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (a b : α) : l₁ ++ l₂ = [a, b] ↔ l₁ = [a] ∧ l₂ = [b] := by
  constructor
  · intro h
    have hp2 := List.length_pos_iff_ne_nil.mpr h₂
    rcases l₁ with _ | ⟨x, _ | _⟩
    · exact (h₁ rfl).elim
    · simp only [List.singleton_append, List.cons.injEq] at h
      exact ⟨congrArg (· :: []) h.1, h.2⟩
    · have hl := congrArg List.length h
      simp only [List.cons_append, List.length_cons, List.length_append,
        List.length_nil] at hl; omega
  · rintro ⟨rfl, rfl⟩; rfl

private lemma sq2FromList_append {l₁ l₂ : List ℕ} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    sq2FromList (l₁ ++ l₂) = sq2FromList l₁ * sq2FromList l₂ := by
  by_cases hboth : l₁ = [1] ∧ l₂ = [1]
  · obtain ⟨rfl, rfl⟩ := hboth
    have hsq_mem : FreeSemigroup.of () * FreeSemigroup.of () ∈
        wordSubwords ({squareWord2} : Set (FreeSemigroup Unit)) :=
      squareWord2_def ▸ sq2_two_mem
    simp only [sq2FromList, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, ↓reduceIte]
    rw [FlatWordSemiring.mul_word_word_of_mem sq2_one_mem sq2_one_mem hsq_mem]
    exact FlatWordSemiring.word_inj.mpr squareWord2_def
  · rw [sq2FromList_eq_zero_of_bad (append_ne_singleton h₁ h₂ 1)
      (mt (append_eq_pair_iff h₁ h₂ 1 1).mp hboth)]
    symm
    by_cases hc1 : l₁ = [1] ∨ l₁ = [1, 1]
    · by_cases hc2 : l₂ = [1] ∨ l₂ = [1, 1]
      · rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
        · exact (hboth ⟨rfl, rfl⟩).elim
        all_goals
          simp only [sq2FromList, List.cons.injEq, reduceCtorEq, ↓reduceIte]
          exact FlatWordSemiring.mul_word_word_of_notMem _ _
            (sq2_long_notMem _ (by simp [toList_squareWord2_eq]))
      · push Not at hc2; rw [sq2FromList_eq_zero_of_bad hc2.1 hc2.2, mul_zero]
    · push Not at hc1; rw [sq2FromList_eq_zero_of_bad hc1.1 hc1.2, zero_mul]

private def mirrorWordFlat2ToFlatSquare2Fun : MirrorWordFlatSemiring 2 → FlatSquare2
  | .zero => 0
  | .word u _ => sq2FromList u.toList

private lemma mirrorWordFlat2ToFlatSquare2Fun_mul (x y : MirrorWordFlatSemiring 2) :
    mirrorWordFlat2ToFlatSquare2Fun (x * y) =
      mirrorWordFlat2ToFlatSquare2Fun x * mirrorWordFlat2ToFlatSquare2Fun y := by
  cases x with
  | zero => exact (zero_mul _).symm
  | word u hu =>
    cases y with
    | zero =>
      change mirrorWordFlat2ToFlatSquare2Fun (FlatWordSemiring.word u hu * 0) = _ * 0
      rw [mul_zero, mul_zero]; rfl
    | word v hv =>
      change mirrorWordFlat2ToFlatSquare2Fun (FlatWordSemiring.word u hu *
        FlatWordSemiring.word v hv) = sq2FromList u.toList * sq2FromList v.toList
      rw [← sq2FromList_append u.toList_ne_nil v.toList_ne_nil]
      by_cases huv : u * v ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ))
      · rw [FlatWordSemiring.mul_word_word_of_mem hu hv huv]
        change sq2FromList (u * v).toList = _; rw [FreeSemigroup.toList_mul]
      · rw [FlatWordSemiring.mul_word_word_of_notMem hu hv huv]
        have hnot11 : u.toList ++ v.toList ≠ [1, 1] := fun h11 ↦ huv
          ⟨mirrorWord 2, Set.mem_singleton _, by
            rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul, h11, toList_mirrorWord,
              mirrorWordList_eq_of_pos (by decide : 1 ≤ 2)]
            exact ⟨[0], [0], by decide⟩⟩
        exact (sq2FromList_eq_zero_of_bad
          (append_ne_singleton u.toList_ne_nil v.toList_ne_nil 1) hnot11).symm

private noncomputable def mirrorWordFlat2ToFlatSquare2Hom :
    MirrorWordFlatSemiring 2 →[addIdempSemiring] FlatSquare2 :=
  mkHom mirrorWordFlat2ToFlatSquare2Fun
    (flat_map_add_of_injOn_nonzero _ rfl fun x y hnz heq ↦ by
      cases x with
      | zero => exact (hnz rfl).elim
      | word u _ =>
        cases y with
        | zero => exact (hnz heq).elim
        | word v _ =>
          exact FlatWordSemiring.word_inj.mpr
            (FreeSemigroup.toList_injective (sq2FromList_inj_nonzero hnz heq)))
    mirrorWordFlat2ToFlatSquare2Fun_mul

private lemma mirrorWordFlat2ToFlatSquare2Hom_surjective :
    Function.Surjective mirrorWordFlat2ToFlatSquare2Hom := by
  intro y
  cases y with
  | zero =>
    refine ⟨.zero, ?_⟩
    rw [mirrorWordFlat2ToFlatSquare2Hom, mkHom_apply]; exact FlatWordSemiring.zero_eq.symm
  | word w hw =>
    rcases mem_wordSubwords_iff.mp hw with ⟨_, rfl, hsub⟩
    have hinf := (FreeSemigroup.isSubword_iff _ _).mp hsub
    rw [toList_squareWord2_eq] at hinf
    have hlen := hinf.length_le
    rcases hwl : w.toList with _ | ⟨⟨⟩, _ | ⟨⟨⟩, rest⟩⟩
    · exact (w.toList_ne_nil hwl).elim
    · have hw_eq : w = FreeSemigroup.of () := FreeSemigroup.toList_injective (by simp [hwl])
      subst hw_eq
      refine ⟨FlatWordSemiring.word (FreeSemigroup.of 1)
        (mirrorWord_letter_mem_wordSubwords (by decide) (by decide)), ?_⟩
      rw [mirrorWordFlat2ToFlatSquare2Hom, mkHom_apply]
      simp [mirrorWordFlat2ToFlatSquare2Fun, sq2FromList]
    · have hrest : rest = [] := List.length_eq_zero_iff.mp (by
        rw [hwl] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega)
      subst hrest
      have hw_eq : w = squareWord2 :=
        FreeSemigroup.toList_injective (by simp [hwl, toList_squareWord2_eq])
      subst hw_eq
      have hm11 : FreeSemigroup.ofList [1, 1] (by simp) ∈
          wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
        ⟨mirrorWord 2, Set.mem_singleton _, by
          rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord,
            mirrorWordList_eq_of_pos (by decide : 1 ≤ 2)]
          exact ⟨[0], [0], by decide⟩⟩
      refine ⟨FlatWordSemiring.word (FreeSemigroup.ofList [1, 1] (by simp)) hm11, ?_⟩
      rw [mirrorWordFlat2ToFlatSquare2Hom, mkHom_apply]
      simp [mirrorWordFlat2ToFlatSquare2Fun, sq2FromList]

private def lin2FromList (l : List ℕ) : FlatLinear2 :=
  if l = [0] then FlatWordSemiring.word (FreeSemigroup.of 0) lin2_zero_mem
  else if l = [1] then FlatWordSemiring.word (FreeSemigroup.of 1) lin2_one_mem
  else if l = [0, 1] then FlatWordSemiring.word linearWord2 lin2_01_mem
  else 0

private lemma lin2FromList_eq_zero_of_bad {l : List ℕ}
    (h0 : l ≠ [0]) (h1 : l ≠ [1]) (h01 : l ≠ [0, 1]) : lin2FromList l = 0 := by
  simp [lin2FromList, h0, h1, h01]

private lemma lin2FromList_inj_nonzero {l₁ l₂ : List ℕ} (hnz : lin2FromList l₁ ≠ 0)
    (heq : lin2FromList l₁ = lin2FromList l₂) : l₁ = l₂ := by
  have h1_cases : l₁ = [0] ∨ l₁ = [1] ∨ l₁ = [0, 1] := by
    by_contra! hc; exact hnz (lin2FromList_eq_zero_of_bad hc.1 hc.2.1 hc.2.2)
  have h2_cases : l₂ = [0] ∨ l₂ = [1] ∨ l₂ = [0, 1] := by
    by_contra! hc; exact hnz (heq.trans (lin2FromList_eq_zero_of_bad hc.1 hc.2.1 hc.2.2))
  rcases h1_cases with rfl | rfl | rfl <;> rcases h2_cases with rfl | rfl | rfl
  all_goals try rfl
  all_goals
    dsimp only [lin2FromList] at heq; split_ifs at heq <;> try contradiction
    have hl := congrArg FreeSemigroup.toList (FlatWordSemiring.word_inj.mp heq)
    simp [toList_linearWord2_eq, FreeSemigroup.toList_of] at hl

private lemma lin2_len2_infix_eq {a b : Fin 2} (h : [a, b] <:+: ([0, 1] : List (Fin 2))) :
    [a, b] = ([0, 1] : List (Fin 2)) := by
  revert a b h; decide

private lemma lin2_notMem_of_ne_01 (w : FreeSemigroup (Fin 2)) (hlen : 2 ≤ w.toList.length)
    (hne : w.toList ≠ [0, 1]) :
    w ∉ wordSubwords ({linearWord2} : Set (FreeSemigroup (Fin 2))) := by
  rintro ⟨_, rfl, hsub⟩
  have hinf := (FreeSemigroup.isSubword_iff _ _).mp hsub
  rw [toList_linearWord2_eq] at hinf
  have hle := hinf.length_le
  rcases hwl : w.toList with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [hwl] at hlen
  · simp [hwl] at hlen
  · have hrest : rest = [] := List.length_eq_zero_iff.mp (by
      rw [hwl] at hle; simp only [List.length_cons, List.length_nil] at hle; omega)
    subst hrest; rw [hwl] at hinf hne; exact hne (lin2_len2_infix_eq hinf)

private lemma lin2FromList_append {l₁ l₂ : List ℕ} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    lin2FromList (l₁ ++ l₂) = lin2FromList l₁ * lin2FromList l₂ := by
  by_cases hboth : l₁ = [0] ∧ l₂ = [1]
  · obtain ⟨rfl, rfl⟩ := hboth
    have hlin2_mem : FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1 ∈
        wordSubwords ({linearWord2} : Set (FreeSemigroup (Fin 2))) :=
      linearWord2_def ▸ lin2_01_mem
    simp only [lin2FromList, List.cons_append, List.nil_append, List.cons.injEq, and_true,
      reduceCtorEq, false_and, ↓reduceIte]
    rw [FlatWordSemiring.mul_word_word_of_mem lin2_zero_mem lin2_one_mem hlin2_mem]
    exact FlatWordSemiring.word_inj.mpr linearWord2_def
  · rw [lin2FromList_eq_zero_of_bad (append_ne_singleton h₁ h₂ 0)
      (append_ne_singleton h₁ h₂ 1) (mt (append_eq_pair_iff h₁ h₂ 0 1).mp hboth)]
    symm
    by_cases hc1 : l₁ = [0] ∨ l₁ = [1] ∨ l₁ = [0, 1]
    · by_cases hc2 : l₂ = [0] ∨ l₂ = [1] ∨ l₂ = [0, 1]
      · rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
        all_goals
          first
          | exact (hboth ⟨rfl, rfl⟩).elim
          | (dsimp only [lin2FromList]; split_ifs <;> try contradiction
             exact FlatWordSemiring.mul_word_word_of_notMem _ _
               (lin2_notMem_of_ne_01 _ (by simp [toList_linearWord2_eq])
                 (by simp [toList_linearWord2_eq])))
      · push Not at hc2; rw [lin2FromList_eq_zero_of_bad hc2.1 hc2.2.1 hc2.2.2, mul_zero]
    · push Not at hc1; rw [lin2FromList_eq_zero_of_bad hc1.1 hc1.2.1 hc1.2.2, zero_mul]

private def mirrorWordFlat2ToFlatLinear2Fun : MirrorWordFlatSemiring 2 → FlatLinear2
  | .zero => 0
  | .word u _ => lin2FromList u.toList

private lemma mirrorWordFlat2ToFlatLinear2Fun_mul (x y : MirrorWordFlatSemiring 2) :
    mirrorWordFlat2ToFlatLinear2Fun (x * y) =
      mirrorWordFlat2ToFlatLinear2Fun x * mirrorWordFlat2ToFlatLinear2Fun y := by
  cases x with
  | zero => exact (zero_mul _).symm
  | word u hu =>
    cases y with
    | zero =>
      change mirrorWordFlat2ToFlatLinear2Fun (FlatWordSemiring.word u hu * 0) = _ * 0
      rw [mul_zero, mul_zero]; rfl
    | word v hv =>
      change mirrorWordFlat2ToFlatLinear2Fun (FlatWordSemiring.word u hu *
        FlatWordSemiring.word v hv) = lin2FromList u.toList * lin2FromList v.toList
      rw [← lin2FromList_append u.toList_ne_nil v.toList_ne_nil]
      by_cases huv : u * v ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ))
      · rw [FlatWordSemiring.mul_word_word_of_mem hu hv huv]
        change lin2FromList (u * v).toList = _; rw [FreeSemigroup.toList_mul]
      · rw [FlatWordSemiring.mul_word_word_of_notMem hu hv huv]
        have hne01 : u.toList ++ v.toList ≠ [0, 1] := fun h01 ↦ huv
          ⟨mirrorWord 2, Set.mem_singleton _, by
            rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul, h01, toList_mirrorWord,
              mirrorWordList_eq_of_pos (by decide : 1 ≤ 2)]
            exact ⟨[], [1, 0], by decide⟩⟩
        exact (lin2FromList_eq_zero_of_bad
          (append_ne_singleton u.toList_ne_nil v.toList_ne_nil 0)
          (append_ne_singleton u.toList_ne_nil v.toList_ne_nil 1) hne01).symm

private noncomputable def mirrorWordFlat2ToFlatLinear2Hom :
    MirrorWordFlatSemiring 2 →[addIdempSemiring] FlatLinear2 :=
  mkHom mirrorWordFlat2ToFlatLinear2Fun
    (flat_map_add_of_injOn_nonzero _ rfl fun x y hnz heq ↦ by
      cases x with
      | zero => exact (hnz rfl).elim
      | word u _ =>
        cases y with
        | zero => exact (hnz heq).elim
        | word v _ =>
          exact FlatWordSemiring.word_inj.mpr
            (FreeSemigroup.toList_injective (lin2FromList_inj_nonzero hnz heq)))
    mirrorWordFlat2ToFlatLinear2Fun_mul

private lemma mirrorWordFlat2ToFlatLinear2Hom_surjective :
    Function.Surjective mirrorWordFlat2ToFlatLinear2Hom := by
  intro y
  cases y with
  | zero =>
    refine ⟨.zero, ?_⟩
    rw [mirrorWordFlat2ToFlatLinear2Hom, mkHom_apply]; exact FlatWordSemiring.zero_eq.symm
  | word w hw =>
    rcases mem_wordSubwords_iff.mp hw with ⟨_, rfl, hsub⟩
    have hinf := (FreeSemigroup.isSubword_iff _ _).mp hsub
    rw [toList_linearWord2_eq] at hinf
    have hlen := hinf.length_le
    rcases hwl : w.toList with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact (w.toList_ne_nil hwl).elim
    · fin_cases a
      · have hw_eq : w = FreeSemigroup.of 0 := FreeSemigroup.toList_injective (by simp [hwl])
        subst hw_eq
        refine ⟨FlatWordSemiring.word (FreeSemigroup.of 0)
          (mirrorWord_letter_mem_wordSubwords (by decide) (by decide)), ?_⟩
        rw [mirrorWordFlat2ToFlatLinear2Hom, mkHom_apply]
        simp [mirrorWordFlat2ToFlatLinear2Fun, lin2FromList]
      · have hw_eq : w = FreeSemigroup.of 1 := FreeSemigroup.toList_injective (by simp [hwl])
        subst hw_eq
        refine ⟨FlatWordSemiring.word (FreeSemigroup.of 1)
          (mirrorWord_letter_mem_wordSubwords (by decide) (by decide)), ?_⟩
        rw [mirrorWordFlat2ToFlatLinear2Hom, mkHom_apply]
        simp [mirrorWordFlat2ToFlatLinear2Fun, lin2FromList]
    · have hrest : rest = [] := List.length_eq_zero_iff.mp (by
        rw [hwl] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega)
      subst hrest
      rw [hwl] at hinf
      have hab : [a, b] = ([0, 1] : List (Fin 2)) := lin2_len2_infix_eq hinf
      have hw_eq : w = linearWord2 :=
        FreeSemigroup.toList_injective (by rw [hwl, hab, toList_linearWord2_eq])
      subst hw_eq
      have hm01 : FreeSemigroup.ofList [0, 1] (by simp) ∈
          wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
        ⟨mirrorWord 2, Set.mem_singleton _, by
          rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord,
            mirrorWordList_eq_of_pos (by decide : 1 ≤ 2)]
          exact ⟨[], [1, 0], by decide⟩⟩
      refine ⟨FlatWordSemiring.word (FreeSemigroup.ofList [0, 1] (by simp)) hm01, ?_⟩
      rw [mirrorWordFlat2ToFlatLinear2Hom, mkHom_apply]
      simp [mirrorWordFlat2ToFlatLinear2Fun, lin2FromList]

/-- Natural factor homomorphism `Â_2 = S(abba)^0 → S(a²)^0` fixing the central `b`-factors `[1]`
and `[1, 1]`, sending all other old elements to `0 : FlatSquare2`, and mapping
`ZeroAdjunction.zero` to `ZeroAdjunction.zero`. -/
noncomputable def hatMirrorWord2ToZeroAdjFlatSquare2Hom :
    HatMirrorWordSemiring 2 →[addIdempSemiring] ZeroAdjunction FlatSquare2 :=
  ZeroAdjunction.mapHom mirrorWordFlat2ToFlatSquare2Hom

@[simp] theorem hatMirrorWord2ToZeroAdjFlatSquare2Hom_zero :
    hatMirrorWord2ToZeroAdjFlatSquare2Hom .zero = .zero :=
  ZeroAdjunction.mapHom_zero _

/-- `hatMirrorWord2ToZeroAdjFlatSquare2Hom` is surjective (`Â_2 ↠ S(a²)^0`). -/
theorem hatMirrorWord2ToZeroAdjFlatSquare2Hom_surjective :
    Function.Surjective hatMirrorWord2ToZeroAdjFlatSquare2Hom :=
  ZeroAdjunction.mapHom_surjective mirrorWordFlat2ToFlatSquare2Hom_surjective

/-- Natural factor homomorphism `Â_2 = S(abba)^0 → S(ab)^0` fixing the prefix factors `[0]`,
`[1]`, and `[0, 1]`, sending all other old elements to `0 : FlatLinear2`, and mapping
`ZeroAdjunction.zero` to `ZeroAdjunction.zero`. -/
noncomputable def hatMirrorWord2ToZeroAdjFlatLinear2Hom :
    HatMirrorWordSemiring 2 →[addIdempSemiring] ZeroAdjunction FlatLinear2 :=
  ZeroAdjunction.mapHom mirrorWordFlat2ToFlatLinear2Hom

@[simp] theorem hatMirrorWord2ToZeroAdjFlatLinear2Hom_zero :
    hatMirrorWord2ToZeroAdjFlatLinear2Hom .zero = .zero :=
  ZeroAdjunction.mapHom_zero _

/-- `hatMirrorWord2ToZeroAdjFlatLinear2Hom` is surjective (`Â_2 ↠ S(ab)^0`). -/
theorem hatMirrorWord2ToZeroAdjFlatLinear2Hom_surjective :
    Function.Surjective hatMirrorWord2ToZeroAdjFlatLinear2Hom :=
  ZeroAdjunction.mapHom_surjective mirrorWordFlat2ToFlatLinear2Hom_surjective

/-- `ZeroAdjunction FlatSquare2` (`S(a²)^0`) belongs to `W_2`. -/
theorem zeroAdjunction_flatSquare2_mem_varietyW_two :
    bundled (ZeroAdjunction FlatSquare2) ∈ varietyW 2 :=
  (isEquationalVariety_iff_closed.mp (isEquationalVariety_varietyW 2)).1
    ⟨bundled (HatMirrorWordSemiring 2), bundled_mem_variety _,
      hatMirrorWord2ToZeroAdjFlatSquare2Hom, hatMirrorWord2ToZeroAdjFlatSquare2Hom_surjective⟩

/-- `ZeroAdjunction FlatLinear2` (`S(ab)^0`) belongs to `W_2`. -/
theorem zeroAdjunction_flatLinear2_mem_varietyW_two :
    bundled (ZeroAdjunction FlatLinear2) ∈ varietyW 2 :=
  (isEquationalVariety_iff_closed.mp (isEquationalVariety_varietyW 2)).1
    ⟨bundled (HatMirrorWordSemiring 2), bundled_mem_variety _,
      hatMirrorWord2ToZeroAdjFlatLinear2Hom, hatMirrorWord2ToZeroAdjFlatLinear2Hom_surjective⟩

/-- The variety join `V(S(a²)^0) ∨ V(S(ab)^0)` is contained in `W_2`. -/
theorem variety_zeroAdjunction_flatSquare2_join_flatLinear2_subset_varietyW_two :
    varietyJoin (AddIdempSemiring.variety (ZeroAdjunction FlatSquare2))
      (AddIdempSemiring.variety (ZeroAdjunction FlatLinear2)) ⊆ varietyW 2 :=
  (varietyJoin_subset_iff (isEquationalVariety_varietyW 2)).mpr
    ⟨variety_subset_of_mem (isEquationalVariety_varietyW 2)
        zeroAdjunction_flatSquare2_mem_varietyW_two,
      variety_subset_of_mem (isEquationalVariety_varietyW 2)
        zeroAdjunction_flatLinear2_mem_varietyW_two⟩

/-- The variety join `V(S(a²)^0) ∨ V(S(ab)^0)` is contained in `W_n` for every `n ≥ 2`. -/
theorem variety_zeroAdjunction_flatSquare2_join_flatLinear2_subset_varietyW {n : ℕ}
    (hn : 2 ≤ n) :
    varietyJoin (AddIdempSemiring.variety (ZeroAdjunction FlatSquare2))
      (AddIdempSemiring.variety (ZeroAdjunction FlatLinear2)) ⊆ varietyW n :=
  variety_zeroAdjunction_flatSquare2_join_flatLinear2_subset_varietyW_two.trans
    (varietyW_subset_of_le (by omega) hn)

end FactorSurjectionsFromMirrorWord2

/-! ### Path Quotient `T_2 / I ≅ S(abc)`, `V(S(abc)) ⊆ U`, and `U ⊆ Mod(ρ_0)` -/

section PathQuotientAndRectAbsorb

/-- Three-element annihilating ideal `I = {∞, q_0, p_1}` of `PathSemiringFin 2` (`T_2`). -/
def pathSemiring2Ideal : Set (PathSemiringFin 2) :=
  {DirGraphSemiring.infty, DirGraphSemiring.q 0, DirGraphSemiring.p 1}

theorem pathSemiring2Ideal_def :
    pathSemiring2Ideal =
      ({DirGraphSemiring.infty, DirGraphSemiring.q 0, DirGraphSemiring.p 1} :
        Set (PathSemiringFin 2)) := by rfl

@[simp] theorem mem_pathSemiring2Ideal_iff {x : PathSemiringFin 2} :
    x ∈ pathSemiring2Ideal ↔
      x = DirGraphSemiring.infty ∨ x = DirGraphSemiring.q 0 ∨ x = DirGraphSemiring.p 1 := by
  simp [pathSemiring2Ideal]

/-- `pathSemiring2Ideal` is a semiring ideal-filter of `PathSemiringFin 2`. -/
theorem isIdealFilter_pathSemiring2Ideal : IsIdealFilter pathSemiring2Ideal := by
  classical
  refine isIdealFilter_of_mulIdeal ?_ ?_ ?_
  · rw [pathSemiringFin_flatZero_eq]; simp
  · intro a b hb
    rw [mem_pathSemiring2Ideal_iff] at hb ⊢
    left
    rcases hb with rfl | rfl | rfl
    · exact mul_zero a
    · rcases a with ⟨av⟩
      cases av with
      | u i =>
        have hno : ¬ pathEdgeFin 2 i 0 := fun (h : i.1 + 1 = 0) ↦ by omega
        change (DirGraphSemiring.u i : PathSemiringFin 2) * DirGraphSemiring.q 0 = _
        rw [DirGraphSemiring.u_mul_q]
        exact ite_eq_right_iff.mpr fun h ↦ (hno h).elim
      | infty | omega | e | p _ | q _ => rfl
    · rcases a with ⟨av⟩; cases av <;> rfl
  · intro a ha b
    rw [mem_pathSemiring2Ideal_iff] at ha ⊢
    left
    rcases ha with rfl | rfl | rfl
    · exact zero_mul b
    · rcases b with ⟨bv⟩; cases bv <;> rfl
    · rcases b with ⟨bv⟩
      cases bv with
      | u j =>
        have hno : ¬ pathEdgeFin 2 1 j := fun (h : (1 : ℕ) + 1 = j.1) ↦ by
          have hj := j.isLt; omega
        change (DirGraphSemiring.p 1 : PathSemiringFin 2) * DirGraphSemiring.u j = _
        rw [DirGraphSemiring.p_mul_u]
        exact ite_eq_right_iff.mpr fun h ↦ (hno h).elim
      | infty | omega | e | p _ | q _ => rfl

private def toLin3Opt : DirGraphEl (Fin 2) → Option (List (Fin 3))
  | .u 0 => some [0]
  | .e => some [1]
  | .u 1 => some [2]
  | .p 0 => some [0, 1]
  | .q 1 => some [1, 2]
  | .omega => some [0, 1, 2]
  | _ => none

private def mulElFin2 : DirGraphEl (Fin 2) → DirGraphEl (Fin 2) → DirGraphEl (Fin 2)
  | .u i, .e => .p i
  | .e, .u i => .q i
  | .p i, .u j => if i.1 + 1 = j.1 then .omega else .infty
  | .u i, .q j => if i.1 + 1 = j.1 then .omega else .infty
  | _, _ => .infty

private lemma mul_pathSemiringFin2_eq (x y : PathSemiringFin 2) :
    x * y = ⟨mulElFin2 x.val y.val⟩ := by
  classical
  rcases x with ⟨xv⟩; rcases y with ⟨yv⟩
  apply congrArg DirGraphSemiring.mk
  cases xv <;> cases yv <;> try rfl
  all_goals
    change @ite _ (pathEdgeFin 2 _ _) (Classical.propDecidable _) _ _ = _
    dsimp only [mulElFin2]
    split_ifs <;> first | rfl | contradiction

private lemma toLin3Opt_ne_nil (xv : DirGraphEl (Fin 2)) (l : List (Fin 3))
    (h : toLin3Opt xv = some l) : l ≠ [] := by
  revert xv l h; decide

private lemma toLin3Opt_infix (xv : DirGraphEl (Fin 2)) (l : List (Fin 3))
    (h : toLin3Opt xv = some l) : l <:+: ([0, 1, 2] : List (Fin 3)) := by
  revert xv l h; decide

private lemma toLin3Opt_eq_none_iff (x : PathSemiringFin 2) :
    toLin3Opt x.val = none ↔ x ∈ pathSemiring2Ideal := by
  rcases x with ⟨xv⟩
  rw [mem_pathSemiring2Ideal_iff]
  simp only [DirGraphSemiring.ext_iff, DirGraphSemiring.val_infty, DirGraphSemiring.val_q,
    DirGraphSemiring.val_p]
  revert xv; decide

private lemma toLin3Opt_inj_some {xv yv : DirGraphEl (Fin 2)}
    (hne : toLin3Opt xv ≠ none) (heq : toLin3Opt xv = toLin3Opt yv) : xv = yv := by
  revert xv yv hne heq; decide

private lemma toLin3Opt_mulElFin2 (xv yv : DirGraphEl (Fin 2)) :
    toLin3Opt (mulElFin2 xv yv) =
      match toLin3Opt xv, toLin3Opt yv with
      | some l₁, some l₂ =>
        if (l₁ ++ l₂) <:+: ([0, 1, 2] : List (Fin 3)) then some (l₁ ++ l₂) else none
      | _, _ => none := by
  revert xv yv; decide

private def ofLin3List (l : List (Fin 3)) (hne : l ≠ [])
    (hinf : l <:+: ([0, 1, 2] : List (Fin 3))) : FlatLinear3 :=
  FlatWordSemiring.word (FreeSemigroup.ofList l hne)
    (mem_wordSubwords_linearWord3_iff.mpr (by simpa using hinf))

private def pathSemiring2ToFlatLinear3Fun (x : PathSemiringFin 2) : FlatLinear3 :=
  match h : toLin3Opt x.val with
  | none => 0
  | some l => ofLin3List l (toLin3Opt_ne_nil x.val l h) (toLin3Opt_infix x.val l h)

private lemma pathSemiring2ToFlatLinear3Fun_eq_zero_iff (x : PathSemiringFin 2) :
    pathSemiring2ToFlatLinear3Fun x = 0 ↔ x ∈ pathSemiring2Ideal := by
  rw [← toLin3Opt_eq_none_iff]
  dsimp only [pathSemiring2ToFlatLinear3Fun]
  split
  · rename_i h; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rename_i l h
    exact ⟨fun h0 ↦ (FlatWordSemiring.word_ne_zero _ _ h0).elim, fun hn ↦ by simp [h] at hn⟩

private lemma pathSemiring2ToFlatLinear3Fun_inj_off_ideal (x y : PathSemiringFin 2)
    (hx : x ∉ pathSemiring2Ideal)
    (heq : pathSemiring2ToFlatLinear3Fun x = pathSemiring2ToFlatLinear3Fun y) :
    x = y := by
  have hnx : toLin3Opt x.val ≠ none := mt (toLin3Opt_eq_none_iff x).mp hx
  have hnz : pathSemiring2ToFlatLinear3Fun x ≠ 0 :=
    mt (pathSemiring2ToFlatLinear3Fun_eq_zero_iff x).mp hx
  have hy : y ∉ pathSemiring2Ideal :=
    fun hy0 ↦ hnz (heq.trans ((pathSemiring2ToFlatLinear3Fun_eq_zero_iff y).mpr hy0))
  have hny : toLin3Opt y.val ≠ none := mt (toLin3Opt_eq_none_iff y).mp hy
  obtain ⟨lx, hlx⟩ := Option.ne_none_iff_exists'.mp hnx
  obtain ⟨ly, hly⟩ := Option.ne_none_iff_exists'.mp hny
  have hword : ofLin3List lx (toLin3Opt_ne_nil _ _ hlx) (toLin3Opt_infix _ _ hlx) =
      ofLin3List ly (toLin3Opt_ne_nil _ _ hly) (toLin3Opt_infix _ _ hly) := by
    dsimp only [pathSemiring2ToFlatLinear3Fun] at heq
    split at heq <;> [simp [hlx] at *; skip]
    rename_i lx' hlx'
    split at heq <;> [simp [hly] at *; skip]
    rename_i ly' hly'
    obtain rfl : lx' = lx := Option.some.inj (hlx'.symm.trans hlx)
    obtain rfl : ly' = ly := Option.some.inj (hly'.symm.trans hly)
    exact heq
  have hl_eq : lx = ly := by
    have hw := congrArg FreeSemigroup.toList (FlatWordSemiring.word_inj.mp hword)
    simpa using hw
  exact DirGraphSemiring.ext (toLin3Opt_inj_some hnx (hlx.trans (hl_eq ▸ hly.symm)))

private lemma pathSemiring2ToFlatLinear3Fun_add (x y : PathSemiringFin 2) :
    pathSemiring2ToFlatLinear3Fun (x + y) =
      pathSemiring2ToFlatLinear3Fun x + pathSemiring2ToFlatLinear3Fun y := by
  by_cases hxy : x = y
  · subst hxy; rw [add_self, add_self]
  · rw [add_eq_flatZero_of_ne hxy, pathSemiringFin_flatZero_eq]
    have hinfI : (DirGraphSemiring.infty : PathSemiringFin 2) ∈ pathSemiring2Ideal := by simp
    rw [(pathSemiring2ToFlatLinear3Fun_eq_zero_iff _).mpr hinfI]
    by_cases hfx : pathSemiring2ToFlatLinear3Fun x = pathSemiring2ToFlatLinear3Fun y
    · have hx0 : pathSemiring2ToFlatLinear3Fun x = 0 := by
        by_contra hnz
        exact hxy (pathSemiring2ToFlatLinear3Fun_inj_off_ideal x y
          (mt (pathSemiring2ToFlatLinear3Fun_eq_zero_iff x).mpr hnz) hfx)
      rw [← hfx, hx0, add_self]
    · exact (FlatWordSemiring.add_eq_of_ne hfx).symm

private lemma pathSemiring2ToFlatLinear3Fun_mul (x y : PathSemiringFin 2) :
    pathSemiring2ToFlatLinear3Fun (x * y) =
      pathSemiring2ToFlatLinear3Fun x * pathSemiring2ToFlatLinear3Fun y := by
  have hval_xy : (x * y).val = mulElFin2 x.val y.val :=
    congrArg DirGraphSemiring.val (mul_pathSemiringFin2_eq x y)
  have hmul_opt := toLin3Opt_mulElFin2 x.val y.val
  rw [← hval_xy] at hmul_opt
  dsimp only [pathSemiring2ToFlatLinear3Fun]
  split
  · rename_i hxy_none
    rw [hxy_none] at hmul_opt
    split
    · exact (zero_mul _).symm
    · rename_i l₁ hl₁
      split
      · exact (mul_zero _).symm
      · rename_i l₂ hl₂
        rw [hl₁, hl₂] at hmul_opt; dsimp only at hmul_opt
        by_cases hinf : (l₁ ++ l₂) <:+: ([0, 1, 2] : List (Fin 3))
        · simp [hinf] at hmul_opt
        · symm
          refine FlatWordSemiring.mul_word_word_of_notMem _ _ ?_
          rw [mem_wordSubwords_linearWord3_iff, FreeSemigroup.toList_mul,
            FreeSemigroup.toList_ofList, FreeSemigroup.toList_ofList]
          exact hinf
  · rename_i lxy hlxy
    rw [hlxy] at hmul_opt
    split
    · rename_i hx_none; rw [hx_none] at hmul_opt; cases hmul_opt
    · rename_i l₁ hl₁
      split
      · rename_i hy_none; rw [hl₁, hy_none] at hmul_opt; cases hmul_opt
      · rename_i l₂ hl₂
        rw [hl₁, hl₂] at hmul_opt; dsimp only at hmul_opt
        by_cases hinf : (l₁ ++ l₂) <:+: ([0, 1, 2] : List (Fin 3))
        · simp only [hinf, ↓reduceIte, Option.some.injEq] at hmul_opt
          have hmem : FreeSemigroup.ofList l₁ (toLin3Opt_ne_nil _ _ hl₁) *
              FreeSemigroup.ofList l₂ (toLin3Opt_ne_nil _ _ hl₂) ∈
              wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) := by
            rw [mem_wordSubwords_linearWord3_iff, FreeSemigroup.toList_mul,
              FreeSemigroup.toList_ofList, FreeSemigroup.toList_ofList]
            exact hinf
          dsimp only [ofLin3List]
          rw [FlatWordSemiring.mul_word_word_of_mem _ _ hmem, FlatWordSemiring.word_inj]
          exact FreeSemigroup.toList_injective (by simp [hmul_opt])
        · simp [hinf] at hmul_opt

/-- Explicit quotient homomorphism `PathSemiringFin 2 → FlatLinear3` (`T_2 → S(abc)`) collapsing
`pathSemiring2Ideal = {∞, q_0, p_1}` to `0`. -/
noncomputable def pathSemiring2ToFlatLinear3Hom :
    PathSemiringFin 2 →[addIdempSemiring] FlatLinear3 :=
  mkHom pathSemiring2ToFlatLinear3Fun
    pathSemiring2ToFlatLinear3Fun_add
    pathSemiring2ToFlatLinear3Fun_mul

private lemma exists_toLin3Opt_of_infix {l : List (Fin 3)} (hne : l ≠ [])
    (hinf : l <:+: ([0, 1, 2] : List (Fin 3))) :
    ∃ xv : DirGraphEl (Fin 2), toLin3Opt xv = some l := by
  have hle := hinf.length_le
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · exact (hne rfl).elim
  · clear hne hle; revert a hinf; decide
  · clear hne hle; revert a b hinf; decide
  · have hrest : rest = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons, List.length_nil] at hle; omega)
    subst hrest; clear hne hle; revert a b d hinf; decide

/-- `pathSemiring2ToFlatLinear3Hom` is surjective (`T_2 ↠ S(abc)`). -/
theorem pathSemiring2ToFlatLinear3Hom_surjective :
    Function.Surjective pathSemiring2ToFlatLinear3Hom := by
  intro y
  cases y with
  | zero =>
    refine ⟨DirGraphSemiring.infty, ?_⟩
    rw [pathSemiring2ToFlatLinear3Hom, mkHom_apply]
    exact (pathSemiring2ToFlatLinear3Fun_eq_zero_iff _).mpr (by simp)
  | word u hu =>
    have hinf : u.toList <:+: ([0, 1, 2] : List (Fin 3)) := mem_wordSubwords_linearWord3_iff.mp hu
    obtain ⟨xv, hxv⟩ := exists_toLin3Opt_of_infix u.toList_ne_nil hinf
    refine ⟨⟨xv⟩, ?_⟩
    rw [pathSemiring2ToFlatLinear3Hom, mkHom_apply]
    dsimp only [pathSemiring2ToFlatLinear3Fun]
    split
    · rename_i hn; simp [hxv] at hn
    · rename_i l hl
      obtain rfl : l = u.toList := Option.some.inj (hl.symm.trans hxv)
      exact FlatWordSemiring.word_inj.mpr (FreeSemigroup.ofList_toList u)

private lemma pathSemiring2ToFlatLinear3Hom_ker {a b : PathSemiringFin 2} :
    pathSemiring2ToFlatLinear3Hom a = pathSemiring2ToFlatLinear3Hom b ↔
      idealCongruence isIdealFilter_pathSemiring2Ideal a b := by
  rw [idealCongruence_rel, idealRel_iff, pathSemiring2ToFlatLinear3Hom, mkHom_apply, mkHom_apply]
  constructor
  · intro heq
    by_cases ha : a ∈ pathSemiring2Ideal
    · right; refine ⟨ha, (pathSemiring2ToFlatLinear3Fun_eq_zero_iff b).mp ?_⟩
      rw [← heq, (pathSemiring2ToFlatLinear3Fun_eq_zero_iff a).mpr ha]
    · left; exact pathSemiring2ToFlatLinear3Fun_inj_off_ideal a b ha heq
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · rw [(pathSemiring2ToFlatLinear3Fun_eq_zero_iff a).mpr ha,
        (pathSemiring2ToFlatLinear3Fun_eq_zero_iff b).mpr hb]

/-- Explicit isomorphism `T_2 / I ≃[addIdempSemiring] S(abc)` between the ideal quotient of
`PathSemiringFin 2` by `pathSemiring2Ideal` and `FlatLinear3`. -/
noncomputable def pathSemiring2QuotEquivFlatLinear3 :
    IdealQuotient isIdealFilter_pathSemiring2Ideal ≃[addIdempSemiring] FlatLinear3 := by
  let c := idealCongruence isIdealFilter_pathSemiring2Ideal
  let fwd : IdealQuotient isIdealFilter_pathSemiring2Ideal → FlatLinear3 :=
    Quotient.lift pathSemiring2ToFlatLinear3Hom fun _ _ hab ↦
      pathSemiring2ToFlatLinear3Hom_ker.mpr hab
  have hbij : Function.Bijective fwd :=
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.ind with | _ a =>
      induction q₂ using Quotient.ind with | _ b =>
      exact (idealQuotMk_eq_iff isIdealFilter_pathSemiring2Ideal).mpr
        ((idealCongruence_rel isIdealFilter_pathSemiring2Ideal).mp
          (pathSemiring2ToFlatLinear3Hom_ker.mp hq)),
     fun y ↦ let ⟨x, hx⟩ := pathSemiring2ToFlatLinear3Hom_surjective y; ⟨c.quotMk x, hx⟩⟩
  have hmap_bin : ∀ (fn : addIdempSemiring.Functions 2)
      (xs : Fin 2 → IdealQuotient isIdealFilter_pathSemiring2Ideal),
      fwd (Structure.funMap fn xs) = Structure.funMap fn (fwd ∘ xs) := fun fn xs ↦ by
    let q0 := xs 0; let q1 := xs 1
    have hxs : xs = ![q0, q1] := by ext i; fin_cases i <;> rfl
    rw [hxs]
    induction q0 using Quotient.ind with | _ a =>
    induction q1 using Quotient.ind with | _ b =>
    have hmap_q := c.quotMk.map_fun fn ![a, b]
    have hcomp_q : c.quotMk ∘ ![a, b] = ![c.quotMk a, c.quotMk b] := by ext i; fin_cases i <;> rfl
    rw [hcomp_q] at hmap_q
    change fwd (Structure.funMap fn ![c.quotMk a, c.quotMk b]) =
      Structure.funMap fn (fwd ∘ ![c.quotMk a, c.quotMk b])
    rw [← hmap_q]
    have hcomp_f : fwd ∘ ![c.quotMk a, c.quotMk b] = pathSemiring2ToFlatLinear3Hom ∘ ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp_f]; exact pathSemiring2ToFlatLinear3Hom.map_fun fn ![a, b]
  refine ⟨Equiv.ofBijective fwd hbij, @fun n fn xs ↦ ?_, fun r _ ↦ r.elim⟩
  cases fn
  · exact hmap_bin addIdempAddFunc xs
  · exact hmap_bin addIdempMulFunc xs

/-- `FlatLinear3` (`S(abc)`) belongs to the infinite directed-path variety `U = V(T_∞)`. -/
theorem flatLinear3_mem_varietyU : bundled FlatLinear3 ∈ varietyU :=
  (isEquationalVariety_iff_closed.mp isEquationalVariety_varietyU).1
    ⟨bundled (PathSemiringFin 2), pathSemiringFin_mem_varietyU 2,
      pathSemiring2ToFlatLinear3Hom, pathSemiring2ToFlatLinear3Hom_surjective⟩

/-- The variety generated by `FlatLinear3` (`S(abc)`) is contained in `U = V(T_∞)`. -/
theorem variety_flatLinear3_subset_varietyU :
    AddIdempSemiring.variety FlatLinear3 ⊆ varietyU :=
  variety_subset_of_mem isEquationalVariety_varietyU flatLinear3_mem_varietyU

/-- `PathSemiringInf` (`T_∞`) satisfies the rectangular absorption identity `rectAbsorbFinEq`
(`xy + xz + tz ≈ xy + xz + tz + ty`). -/
theorem pathSemiringInf_satisfies_rectAbsorbFinEq :
    SatisfiesEquation PathSemiringInf rectAbsorbFinEq.2.1 rectAbsorbFinEq.2.2 := by
  rw [satisfies_rectAbsorbFinEq_iff]
  intro x y z t
  let lhs := x * y + x * z + t * z
  change lhs = lhs + t * y
  by_cases h0 : lhs = flatZero PathSemiringInf
  · rw [h0, flatZero_add]
  · have hxy_xz : x * y + x * z = lhs :=
      eq_of_add_ne_flatZero (by rw [natLE_iff.mp (natLE_add_left _ _)]; exact h0)
    have hxy_ne : x * y + x * z ≠ flatZero PathSemiringInf := hxy_xz.symm ▸ h0
    have hxy_eq_xz : x * y = x * z := eq_of_add_ne_flatZero hxy_ne
    have hxy_nz : x * y ≠ flatZero PathSemiringInf := by
      have hne' := hxy_ne
      rwa [← hxy_eq_xz, add_self] at hne'
    have hyz : y = z := mul_left_cancel_of_ne_flatZero hxy_eq_xz hxy_nz
    dsimp only [lhs]
    rw [hyz, add_assoc (x * z + x * z) (t * z) (t * z), add_self (t * z)]

/-- Every algebra in `varietyU` satisfies the rectangular absorption identity
`rectAbsorbFinEq`. -/
theorem varietyU_subset_models_rectAbsorbFinEq :
    varietyU ⊆ modelsFinEquations {rectAbsorbFinEq} := by
  intro A hA
  rw [mem_modelsFinEquations_iff]
  rintro e rfl
  exact (mem_variety_iff.mp hA) rectAbsorbFinEq pathSemiringInf_satisfies_rectAbsorbFinEq

end PathQuotientAndRectAbsorb

/-! ### Refutation of `τ` in `T_3` and `U ⊈ V(R_3)` -/

section OtherLimitSeparation

/-- `PathSemiringFin 3` (`T_3`) refutes `tauFinEq` (`xy + yz ≈ x²`), witnessed at
`(x, y, z) = (p_0, u_1, q_2)`. -/
theorem pathSemiringFin3_not_satisfies_tauFinEq :
    ¬ SatisfiesEquation (PathSemiringFin 3) tauFinEq.2.1 tauFinEq.2.2 := by
  classical
  rw [satisfies_tauFinEq_iff]
  intro htau
  have hed01 : pathEdgeFin 3 0 1 := rfl
  have hed12 : pathEdgeFin 3 1 2 := rfl
  have hxy : (DirGraphSemiring.p 0 : PathSemiringFin 3) * DirGraphSemiring.u 1 =
      DirGraphSemiring.omega := by
    rw [DirGraphSemiring.p_mul_u]
    exact ite_eq_left_iff.mpr fun h ↦ (h hed01).elim
  have hyz : (DirGraphSemiring.u 1 : PathSemiringFin 3) * DirGraphSemiring.q 2 =
      DirGraphSemiring.omega := by
    rw [DirGraphSemiring.u_mul_q]
    exact ite_eq_left_iff.mpr fun h ↦ (h hed12).elim
  have hxx : (DirGraphSemiring.p 0 : PathSemiringFin 3) * DirGraphSemiring.p 0 =
      DirGraphSemiring.infty :=
    DirGraphSemiring.mul_self_eq_infty _
  have heq := htau (DirGraphSemiring.p 0) (DirGraphSemiring.u 1) (DirGraphSemiring.q 2)
  rw [hxy, hyz, add_self, hxx] at heq
  cases heq

/-- The directed-path variety `U = V(T_∞)` is not contained in `V(R_3)`. -/
theorem not_varietyU_subset_variety_r3Semiring :
    ¬ (varietyU ⊆ AddIdempSemiring.variety R3Semiring) := by
  intro hsub
  have h3 : bundled (PathSemiringFin 3) ∈ AddIdempSemiring.variety R3Semiring :=
    hsub (pathSemiringFin_mem_varietyU 3)
  have htau_r3 : @SatisfiesEquation _ R3Semiring
      (@toStructure R3Semiring instAddIdempSemiringR3Semiring) _ tauFinEq.2.1 tauFinEq.2.2 :=
    (satisfiesEquation_iff_of_compatible
      (s₁ := inferInstanceAs (addIdempSemiring.Structure R3Semiring))
      (s₂ := @toStructure R3Semiring instAddIdempSemiringR3Semiring)).mp
      r3Semiring_satisfies_tauFinEq
  have htau_t3 : SatisfiesEquation (PathSemiringFin 3) tauFinEq.2.1 tauFinEq.2.2 :=
    satisfiesEquation_bundled_iff.mp ((mem_variety_iff.mp h3) tauFinEq htau_r3)
  exact pathSemiringFin3_not_satisfies_tauFinEq htau_t3

end OtherLimitSeparation

end Papers.arxiv_2610_23478
