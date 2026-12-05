module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.Concretizations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Partial Concretizations and Polynomial-Size Model Bounds

This module formalizes Section 3.3 and the polynomial-size partial concretization theorems of
Sections 3 and 4 of Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions
(extended version)* (`arXiv:2608.18007`):

* `PartialConcretization` (Section 3.3, `main.tex:573-584`) and its evaluation functions
  `PartialConcretization.evalPure` and `PartialConcretization.evalFull`, together with soundness
  embeddings into total concretizations (`evalPure_mem_lang`, `evalFull_mem_lang`).
* **Example `ex:bigconc`** (`example_bigconc`, `main.tex:588-598`).
* **Theorem `thm:pconcPoly`** (`exists_partialConcretization_pure_size_le`, `main.tex:602-642`):
  pure sregex partial concretizations of size `≤ 1 + |s| · |w|`.
* **Theorem `thm:pconcPolyFull`** (`exists_partialConcretization_full_size_le`,
  `main.tex:699-722`): full sregex partial concretizations of size `≤ 1 + |s| + |s| · |w|`
  (and `≤ 1 + |s|^2 · |w|` when `w ≠ []` and `2 ≤ |s|`), plus universe-independence of
  `FullSRegex.lang` (`evalFull_mem_lang`).
-/

public section

namespace Papers.arxiv_2608_18007

universe u v w

/-! ### Partial Concretizations (Section 3.3, `main.tex:573-584`) -/

/-- A *partial concretization* `C = (I, î, ‖·‖)` over finite world set `Fin size`
(Section 3.3, `main.tex:573-584`). Its size is `|C| = |I| = size`. -/
@[ext] structure PartialConcretization (L : Type v) where
  /-- Number of worlds `|C| = |I|`. -/
  size : ℕ
  /-- Designated initial world `î ∈ Fin size`. -/
  init : Fin size
  /-- Partial choice function `I ↛ {left, right}` for each alternation label `l`. -/
  alt : L → Fin size → Option Choice
  /-- Partial star transition function `I ↛ I*` for each star label `l`. -/
  star : L → Fin size → Option (List (Fin size))

namespace PartialConcretization

variable {L : Type v} {α : Type u}

/-- Directed edge relation of a partial concretization. -/
def Edge (P : PartialConcretization L) (i j : Fin P.size) : Prop :=
  ∃ (l : L) (js : List (Fin P.size)), P.star l i = some js ∧ j ∈ js

/-- Characterization of edges in a partial concretization. -/
theorem edge_iff (P : PartialConcretization L) (i j : Fin P.size) :
    P.Edge i j ↔ ∃ (l : L) (js : List (Fin P.size)), P.star l i = some js ∧ j ∈ js := Iff.rfl

/-- A partial concretization is *injective* iff every world has at most one predecessor. -/
def IsInjective (P : PartialConcretization L) : Prop :=
  ∀ ⦃i₁ i₂ j : Fin P.size⦄, P.Edge i₁ j → P.Edge i₂ j → i₁ = i₂

/-- Characterization of injectivity of a partial concretization. -/
theorem isInjective_iff (P : PartialConcretization L) :
    P.IsInjective ↔ ∀ ⦃i₁ i₂ j : Fin P.size⦄, P.Edge i₁ j → P.Edge i₂ j → i₁ = i₂ := Iff.rfl

/-- A partial concretization is *acyclic* iff its transition graph has no directed cycle. -/
def IsAcyclic (P : PartialConcretization L) : Prop :=
  ∀ i : Fin P.size, ¬ Relation.TransGen P.Edge i i

/-- Characterization of acyclicity of a partial concretization. -/
theorem isAcyclic_iff (P : PartialConcretization L) :
    P.IsAcyclic ↔ ∀ i : Fin P.size, ¬ Relation.TransGen P.Edge i i := Iff.rfl

/-- Partial evaluation of a pure sregex (`main.tex:583`). Returns `none` whenever `∅` is hit or a
required partial function value is undefined. -/
@[expose] def evalPure (P : PartialConcretization L) :
    PureSRegex α L → Fin P.size → Option (List α)
  | .empty, _ => none
  | .epsilon, _ => some []
  | .char a, _ => some [a]
  | .concat r s, i =>
      match P.evalPure r i, P.evalPure s i with
      | some w₁, some w₂ => some (w₁ ++ w₂)
      | _, _ => none
  | .alt l r s, i =>
      match P.alt l i with
      | none => none
      | some .left => P.evalPure r i
      | some .right => P.evalPure s i
  | .star l r, i =>
      match P.star l i with
      | none => none
      | some js => (js.mapM (P.evalPure r)).map List.flatten

/-- Partial parent lookup: returns `some p` iff `p` is a predecessor of `i` in `P`. -/
noncomputable def parent? (P : PartialConcretization L) (i : Fin P.size) : Option (Fin P.size) :=
  let _ := Classical.decPred (fun p => P.Edge p i)
  if h : ∃ p, P.Edge p i then some h.choose else none

/-- Partial evaluation of a full sregex on a partial concretization (returns `none` whenever `∅`
is hit, a required partial function is undefined, or an uptransition has no defined parent). -/
noncomputable def evalFull (P : PartialConcretization L) :
    FullSRegex α L → Fin P.size → Option (List α)
  | .empty, _ => none
  | .epsilon, _ => some []
  | .char a, _ => some [a]
  | .concat r s, i =>
      match P.evalFull r i, P.evalFull s i with
      | some w₁, some w₂ => some (w₁ ++ w₂)
      | _, _ => none
  | .alt l r s, i =>
      match P.alt l i with
      | none => none
      | some .left => P.evalFull r i
      | some .right => P.evalFull s i
  | .star l r, i =>
      match P.star l i with
      | none => none
      | some js => (js.mapM (P.evalFull r)).map List.flatten
  | .up r, i =>
      match P.parent? i with
      | none => none
      | some p => P.evalFull r p

@[simp] theorem evalFull_empty (P : PartialConcretization L) (i : Fin P.size) :
    P.evalFull (.empty : FullSRegex α L) i = none := by simp [evalFull]

@[simp] theorem evalFull_epsilon (P : PartialConcretization L) (i : Fin P.size) :
    P.evalFull (.epsilon : FullSRegex α L) i = some [] := by simp [evalFull]

@[simp] theorem evalFull_char (P : PartialConcretization L) (a : α) (i : Fin P.size) :
    P.evalFull (.char a) i = some [a] := by simp [evalFull]

/-- Equation lemma for `PartialConcretization.evalFull` on concatenation. -/
theorem evalFull_concat (P : PartialConcretization L) (r s : FullSRegex α L) (i : Fin P.size) :
    P.evalFull (r.concat s) i =
      match P.evalFull r i, P.evalFull s i with
      | some w₁, some w₂ => some (w₁ ++ w₂)
      | _, _ => none := by
  cases h₁ : P.evalFull r i <;> cases h₂ : P.evalFull s i <;> simp [evalFull, h₁, h₂]

/-- Equation lemma for `PartialConcretization.evalFull` on alternation. -/
theorem evalFull_alt (P : PartialConcretization L) (l : L) (r s : FullSRegex α L)
    (i : Fin P.size) :
    P.evalFull (.alt l r s) i =
      match P.alt l i with
      | none => none
      | some .left => P.evalFull r i
      | some .right => P.evalFull s i := by
  cases h : P.alt l i with
  | none => simp [evalFull, h]
  | some ch => cases ch <;> simp [evalFull, h]

/-- Equation lemma for `PartialConcretization.evalFull` on Kleene star. -/
theorem evalFull_star (P : PartialConcretization L) (l : L) (r : FullSRegex α L)
    (i : Fin P.size) :
    P.evalFull (.star l r) i =
      match P.star l i with
      | none => none
      | some js => (js.mapM (P.evalFull r)).map List.flatten := by
  cases h : P.star l i <;> simp [evalFull, h]

/-- Equation lemma for `PartialConcretization.evalFull` on uptransition. -/
theorem evalFull_up (P : PartialConcretization L) (r : FullSRegex α L) (i : Fin P.size) :
    P.evalFull (.up r) i =
      match P.parent? i with
      | none => none
      | some p => P.evalFull r p := by
  cases h : P.parent? i <;> simp [evalFull, h]

/-- Uniqueness of `parent?` in an injective partial concretization. -/
theorem parent?_eq_some_of_edge (P : PartialConcretization L) (hinj : P.IsInjective)
    {p i : Fin P.size} (h : P.Edge p i) : P.parent? i = some p := by
  simp only [parent?]
  have hex : ∃ q, P.Edge q i := ⟨p, h⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (hinj hex.choose_spec h)

/-- Every partial concretization realizing `w = ‖s‖` on a pure sregex extends to a total
concretization realizing `w`, hence `w ∈ s.lang`. -/
theorem evalPure_mem_lang (P : PartialConcretization L) (s : PureSRegex α L) {w : List α}
    (h : P.evalPure s P.init = some w) : w ∈ s.lang := by
  let C : Concretization (Fin P.size) L :=
    { init := P.init
      alt := fun l i => (P.alt l i).getD .left
      star := fun l i => (P.star l i).getD [] }
  have hagree : ∀ (t : PureSRegex α L) (i : Fin P.size) (u : List α),
      P.evalPure t i = some u → C.evalPure t i = some u := by
    intro t
    induction t with
    | empty => intro _ _ ht; simp [evalPure] at ht
    | epsilon => intro _ _ ht; simpa [evalPure] using ht
    | char a => intro _ _ ht; simpa [evalPure] using ht
    | concat r t ihr iht =>
      intro i u ht
      simp only [evalPure] at ht
      cases hr : P.evalPure r i with
      | none => simp [hr] at ht
      | some w₁ =>
        cases htr : P.evalPure t i with
        | none => simp [hr, htr] at ht
        | some w₂ =>
          simp only [hr, htr, Option.some.injEq] at ht
          subst ht
          simp [Concretization.evalPure_concat, ihr i w₁ hr, iht i w₂ htr]
    | alt l r t ihr iht =>
      intro i u ht
      simp only [evalPure] at ht
      cases hch : P.alt l i with
      | none => simp [hch] at ht
      | some ch =>
        cases ch with
        | left => simp [Concretization.evalPure_alt_eq, C, hch, ihr i u (by simpa [hch] using ht)]
        | right => simp [Concretization.evalPure_alt_eq, C, hch, iht i u (by simpa [hch] using ht)]
    | star l r ihr =>
      intro i u ht
      simp only [evalPure] at ht
      cases hjs : P.star l i with
      | none => simp [hjs] at ht
      | some js =>
        simp only [hjs, Option.map_eq_some_iff] at ht
        rcases ht with ⟨ws, hws, rfl⟩
        have hmapM : ∀ (xs : List (Fin P.size)) (ys : List (List α)),
            xs.mapM (P.evalPure r) = some ys → xs.mapM (C.evalPure r) = some ys := by
          intro xs
          induction xs with
          | nil => intro ys hys; simpa using hys
          | cons x xs ihxs =>
            intro ys hys
            simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
              Option.bind_eq_some_iff] at hys ⊢
            rcases hys with ⟨y, hy, ys', hys', hcons⟩
            exact ⟨y, ihr x y hy, ys', ihxs ys' hys', hcons⟩
        simp [Concretization.evalPure_star, C, hjs, hmapM js ws hws]
  exact (PureSRegex.mem_lang_iff s w).mpr ⟨Fin P.size, C, hagree s P.init w h⟩

/-- Every injective partial concretization realizing `w = ‖s‖` on a full sregex extends (when
`L` is nonempty) to a full, injective total concretization realizing `w`, hence `w ∈ s.lang`. -/
theorem evalFull_mem_lang [Nonempty L] (P : PartialConcretization L) (hinj : P.IsInjective)
    (s : FullSRegex α L) {w : List α} (h : P.evalFull s P.init = some w) : w ∈ s.lang := by
  classical
  let l₀ : L := Classical.arbitrary L
  let _ : DecidableEq L := Classical.decEq L
  let hasPar (i : Fin P.size) : Prop := ∃ p, P.Edge p i
  let C : Concretization (Fin P.size ⊕ (Fin P.size × ℕ)) L :=
    { init := Sum.inl P.init
      alt := fun l x =>
        match x with
        | .inl i => (P.alt l i).getD .left
        | .inr _ => .left
      star := fun l x =>
        match x with
        | .inl i => ((P.star l i).getD []).map Sum.inl
        | .inr (i, 0) => if l = l₀ ∧ ¬ hasPar i then [.inl i] else []
        | .inr (i, k + 1) => if l = l₀ then [.inr (i, k)] else [] }
  have hEdge_inl : ∀ {p i : Fin P.size}, P.Edge p i → C.Edge (.inl p) (.inl i) := by
    rintro p i ⟨l, js, hjs, hj⟩
    rw [Concretization.edge_iff]
    refine ⟨l, ?_⟩
    simp only [C, hjs, Option.getD_some, List.mem_map]
    exact ⟨i, hj, rfl⟩
  have hfull : C.IsFull := by
    rw [Concretization.isFull_iff]
    rintro (i | ⟨i, k⟩)
    · by_cases hp : hasPar i
      · obtain ⟨p, hpi⟩ := hp
        exact ⟨.inl p, hEdge_inl hpi⟩
      · refine ⟨.inr (i, 0), ?_⟩
        rw [Concretization.edge_iff]
        exact ⟨l₀, by simp [C, hp]⟩
    · refine ⟨.inr (i, k + 1), ?_⟩
      rw [Concretization.edge_iff]
      exact ⟨l₀, by simp [C]⟩
  have hinjC : C.IsInjective := by
    rw [Concretization.isInjective_iff]
    intro x₁ x₂ y h₁ h₂
    rw [Concretization.edge_iff] at h₁ h₂
    rcases h₁ with ⟨l₁, hl₁⟩
    rcases h₂ with ⟨l₂, hl₂⟩
    rcases y with i | ⟨i, k⟩
    · rcases x₁ with p₁ | ⟨j₁, k₁⟩ <;> rcases x₂ with p₂ | ⟨j₂, k₂⟩
      · simp only [C, List.mem_map, Sum.inl.injEq, exists_eq_right] at hl₁ hl₂
        have hp₁ : P.Edge p₁ i := by
          cases hst₁ : P.star l₁ p₁ with
          | none => simp [hst₁] at hl₁
          | some js => exact ⟨l₁, js, hst₁, by simpa [hst₁] using hl₁⟩
        have hp₂ : P.Edge p₂ i := by
          cases hst₂ : P.star l₂ p₂ with
          | none => simp [hst₂] at hl₂
          | some js => exact ⟨l₂, js, hst₂, by simpa [hst₂] using hl₂⟩
        exact congrArg Sum.inl (hinj hp₁ hp₂)
      · exfalso
        cases k₂ with
        | zero =>
          simp only [C] at hl₁ hl₂
          split_ifs at hl₂ with hcond
          · simp only [List.mem_singleton, Sum.inl.injEq] at hl₂
            subst hl₂
            cases hst₁ : P.star l₁ p₁ with
            | none => simp [hst₁] at hl₁
            | some js => exact hcond.2 ⟨p₁, l₁, js, hst₁, by simpa [hst₁] using hl₁⟩
          · simp at hl₂
        | succ k₂ =>
          simp only [C] at hl₂
          split_ifs at hl₂ <;> simp at hl₂
      · exfalso
        cases k₁ with
        | zero =>
          simp only [C] at hl₁ hl₂
          split_ifs at hl₁ with hcond
          · simp only [List.mem_singleton, Sum.inl.injEq] at hl₁
            subst hl₁
            cases hst₂ : P.star l₂ p₂ with
            | none => simp [hst₂] at hl₂
            | some js => exact hcond.2 ⟨p₂, l₂, js, hst₂, by simpa [hst₂] using hl₂⟩
          · simp at hl₁
        | succ k₁ =>
          simp only [C] at hl₁
          split_ifs at hl₁ <;> simp at hl₁
      · cases k₁ with
        | zero =>
          cases k₂ with
          | zero =>
            simp only [C] at hl₁ hl₂
            split_ifs at hl₁ <;> split_ifs at hl₂ <;> simp_all
          | succ k₂ => simp only [C] at hl₂; split_ifs at hl₂ <;> simp at hl₂
        | succ k₁ => simp only [C] at hl₁; split_ifs at hl₁ <;> simp at hl₁
    · rcases x₁ with p₁ | ⟨j₁, k₁⟩
      · simp [C] at hl₁
      · rcases x₂ with p₂ | ⟨j₂, k₂⟩
        · simp [C] at hl₂
        · cases k₁ with
          | zero => simp only [C] at hl₁; split_ifs at hl₁ <;> simp at hl₁
          | succ k₁ =>
            cases k₂ with
            | zero => simp only [C] at hl₂; split_ifs at hl₂ <;> simp at hl₂
            | succ k₂ =>
              simp only [C] at hl₁ hl₂
              split_ifs at hl₁ <;> split_ifs at hl₂ <;> simp_all
  have hagree : ∀ (t : FullSRegex α L) (i : Fin P.size) (u : List α),
      P.evalFull t i = some u → C.evalFull hfull t (.inl i) = some u := by
    intro t
    induction t with
    | empty => intro _ _ ht; simp at ht
    | epsilon => intro _ _ ht; simpa using ht
    | char a => intro _ _ ht; simpa using ht
    | concat r t ihr iht =>
      intro i u ht
      rw [evalFull_concat] at ht
      cases hr : P.evalFull r i with
      | none => simp [hr] at ht
      | some w₁ =>
        cases htr : P.evalFull t i with
        | none => simp [hr, htr] at ht
        | some w₂ =>
          simp only [hr, htr, Option.some.injEq] at ht
          subst ht
          rw [Concretization.evalFull_concat_eq_some]
          exact ⟨w₁, w₂, ihr i w₁ hr, iht i w₂ htr, rfl⟩
    | alt l r t ihr iht =>
      intro i u ht
      rw [evalFull_alt] at ht
      rw [Concretization.evalFull_alt_eq]
      cases hch : P.alt l i with
      | none => simp [hch] at ht
      | some ch =>
        cases ch with
        | left => simpa [C, hch] using ihr i u (by simpa [hch] using ht)
        | right => simpa [C, hch] using iht i u (by simpa [hch] using ht)
    | star l r ihr =>
      intro i u ht
      rw [evalFull_star] at ht
      rw [Concretization.evalFull_star_eq_some]
      cases hjs : P.star l i with
      | none => simp [hjs] at ht
      | some js =>
        simp only [hjs, Option.map_eq_some_iff] at ht
        rcases ht with ⟨ws, hws, rfl⟩
        have hmapM : ∀ (xs : List (Fin P.size)) (ys : List (List α)),
            xs.mapM (P.evalFull r) = some ys →
              (xs.map Sum.inl).mapM (C.evalFull hfull r) = some ys := by
          intro xs
          induction xs with
          | nil => intro ys hys; simpa using hys
          | cons x xs ihxs =>
            intro ys hys
            simp only [List.mapM_cons, List.map_cons, Option.bind_eq_bind, Option.pure_def,
              Option.bind_eq_some_iff] at hys ⊢
            rcases hys with ⟨y, hy, ys', hys', hcons⟩
            exact ⟨y, ihr x y hy, ys', ihxs ys' hys', hcons⟩
        exact ⟨ws, by simpa [C, hjs] using hmapM js ws hws, rfl⟩
    | up r ihr =>
      intro i u ht
      rw [evalFull_up] at ht
      cases hp : P.parent? i with
      | none => simp [hp] at ht
      | some p =>
        have hpe : P.Edge p i := by
          simp only [parent?] at hp
          split_ifs at hp with hex
          · cases hp
            exact hex.choose_spec
        have hpar : C.parent hfull (.inl i) = .inl p :=
          C.parent_eq_of_edge hfull hinjC (hEdge_inl hpe)
        rw [Concretization.evalFull_up, hpar]
        exact ihr p u (by simpa [hp] using ht)
  exact (FullSRegex.mem_lang_iff s w).mpr
    ⟨Fin P.size ⊕ (Fin P.size × ℕ), C, hfull, hinjC, hagree s P.init w h⟩

end PartialConcretization

/-! ### Example `ex:bigconc` and Theorems `thm:pconcPoly` & `thm:pconcPolyFull` -/

section PolyPartial

variable {I : Type w} {L : Type v} {α : Type u}

/-- **Example `ex:bigconc` (`main.tex:588-598`)**: for `s = (a^{*_1})^{*_2}` and `n < N`, the
large partial concretization of size `N + 1` and the pruned partial concretization of size `n + 1`
both evaluate `s` to `a^n`. -/
theorem example_bigconc (a : α) (n N : ℕ) (hN : n < N) :
    let s : PureSRegex α ℕ := .star 2 (.star 1 (.char a))
    ∃ (Pbig Psmall : PartialConcretization ℕ),
      Pbig.size = N + 1 ∧ Psmall.size = n + 1 ∧
      Pbig.evalPure s Pbig.init = some (List.replicate n a) ∧
      Psmall.evalPure s Psmall.init = some (List.replicate n a) := by
  have hmap_char : ∀ (P : PartialConcretization ℕ) (js : List (Fin P.size)),
      js.mapM (P.evalPure (.char a)) = some (List.replicate js.length [a]) := by
    intro P js
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.mapM_cons]
      have hch : P.evalPure (.char a) j = some [a] := rfl
      simp [hch, ih, List.replicate_succ]
  have hflat : ∀ k : ℕ, (List.replicate k [a]).flatten = List.replicate k a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  let Pbig : PartialConcretization ℕ :=
    { size := N + 1
      init := ⟨0, by omega⟩
      alt := fun _ _ => none
      star := fun l i =>
        if l = 2 ∧ i.val = 0 then
          some ((List.finRange N).map fun k => ⟨k.val + 1, by omega⟩)
        else if l = 1 ∧ i.val = 1 then
          some ((List.finRange n).map fun k => ⟨k.val + 1, by omega⟩)
        else if l = 1 ∧ 2 ≤ i.val then
          some []
        else none }
  let Psmall : PartialConcretization ℕ :=
    { size := n + 1
      init := ⟨0, by omega⟩
      alt := fun _ _ => none
      star := fun l i =>
        if l = 2 ∧ i.val = 0 then
          some (if h : n = 0 then [] else [⟨1, by omega⟩])
        else if l = 1 ∧ i.val = 1 then
          some ((List.finRange n).map fun k => ⟨k.val + 1, by omega⟩)
        else none }
  have heval_star : ∀ (P : PartialConcretization ℕ) (l : ℕ) (r : PureSRegex α ℕ)
      (i : Fin P.size) (js : List (Fin P.size)), P.star l i = some js →
      P.evalPure (.star l r) i = (js.mapM (P.evalPure r)).map List.flatten := by
    intro P l r i js h
    simp [PartialConcretization.evalPure, h]
  refine ⟨Pbig, Psmall, rfl, rfl, ?_, ?_⟩
  · have hinner1 : Pbig.evalPure (.star 1 (.char a))
        (⟨1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size) =
        some (List.replicate n a) := by
      have hst : Pbig.star 1 (⟨1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size) =
          some ((List.finRange n).map fun k =>
            (⟨k.val + 1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size)) := by
        simp [Pbig]
      rw [heval_star _ _ _ _ _ hst, hmap_char Pbig]
      simp [hflat]
    have hinner_ge2 : ∀ (k : Fin N), 1 ≤ k.val →
        Pbig.evalPure (.star 1 (.char a))
          (⟨k.val + 1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size) = some [] := by
      intro k hk
      have hk0 : k.val ≠ 0 := by omega
      have hge : 2 ≤ k.val + 1 := by omega
      have hst : Pbig.star 1
          (⟨k.val + 1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size) = some [] := by
        simp [Pbig, hk0, hge]
      rw [heval_star _ _ _ _ _ hst]
      rfl
    have hmap_big : ∀ (m : ℕ) (hm : m ≤ N),
        ((List.finRange m).map fun k : Fin m =>
          (⟨k.val + 1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size)).mapM
          (Pbig.evalPure (.star 1 (.char a))) =
        some (if m = 0 then [] else List.replicate n a :: List.replicate (m - 1) []) := by
      intro m hm
      cases m with
      | zero => simp
      | succ m =>
        have htail : ∀ (r : ℕ) (hr : r ≤ m),
            ((List.finRange r).map fun k : Fin r =>
              (⟨k.val + 2, by dsimp [Pbig]; omega⟩ : Fin Pbig.size)).mapM
              (Pbig.evalPure (.star 1 (.char a))) = some (List.replicate r []) := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.mapM_append]
            have h1 := ihr (by omega)
            have hlast : Pbig.evalPure (.star 1 (.char a))
                (⟨r + 2, by dsimp [Pbig]; omega⟩ : Fin Pbig.size) =
                some [] := hinner_ge2 ⟨r + 1, by omega⟩ (Nat.succ_pos r)
            simp only [List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
            rw [h1]
            simp [hlast, List.replicate_succ']
        rw [List.finRange_succ, List.map_cons, List.mapM_cons]
        have h0 : Pbig.evalPure (.star 1 (.char a))
            (⟨1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size) =
            some (List.replicate n a) := hinner1
        have ht := htail m (le_refl m)
        simp only [List.map_map, Function.comp_def, Fin.val_succ, Fin.val_zero, zero_add] at ht ⊢
        rw [h0, ht]
        simp
    have hflat_nil : ∀ r : ℕ, (List.replicate r ([] : List α)).flatten = [] := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, ih]
    have hNpos : N ≠ 0 := by omega
    have hst : Pbig.star 2 Pbig.init =
        some ((List.finRange N).map fun k =>
          (⟨k.val + 1, by dsimp [Pbig]; omega⟩ : Fin Pbig.size)) := by
      simp [Pbig]
    rw [heval_star _ _ _ _ _ hst, hmap_big N (le_refl N)]
    simp [hNpos, hflat_nil]
  · by_cases hn : n = 0
    · subst hn
      simp [PartialConcretization.evalPure, Psmall]
    · have hinner : Psmall.evalPure (.star 1 (.char a))
          (⟨1, by dsimp [Psmall]; omega⟩ : Fin Psmall.size) =
          some (List.replicate n a) := by
        have hst : Psmall.star 1 (⟨1, by dsimp [Psmall]; omega⟩ : Fin Psmall.size) =
            some ((List.finRange n).map fun k =>
              (⟨k.val + 1, by dsimp [Psmall]; omega⟩ : Fin Psmall.size)) := by
          simp [Psmall]
        rw [heval_star _ _ _ _ _ hst, hmap_char Psmall]
        simp [hflat]
      have hst : Psmall.star 2 Psmall.init =
          some [⟨1, by dsimp [Psmall]; omega⟩] := by
        simp [Psmall, hn]
      rw [heval_star _ _ _ _ _ hst]
      simp [hinner]

/-- Active non-spine worlds required during `evalFull` of a full sregex `t` starting at world `x`
in `C.toSpineTree hfull`: collects every star iteration child whose body evaluates to a non-empty
word, recursively. -/
private noncomputable def activeNodes (C : Concretization I L) (hfull : C.IsFull) :
    FullSRegex α L → SpineWorld C hfull → Finset (SpineWorld C hfull)
  | .empty, _ => ∅
  | .epsilon, _ => ∅
  | .char _, _ => ∅
  | .concat r s, x =>
      let _ : DecidableEq (SpineWorld C hfull) := Classical.decEq _
      activeNodes C hfull r x ∪ activeNodes C hfull s x
  | .alt l r s, x =>
      match (C.toSpineTree hfull).alt l x with
      | .left => activeNodes C hfull r x
      | .right => activeNodes C hfull s x
  | .star l r, x =>
      let _ : DecidableEq (SpineWorld C hfull) := Classical.decEq _
      ((C.toSpineTree hfull).star l x).foldr (fun j acc =>
        match (C.toSpineTree hfull).evalFull (C.isFull_toSpineTree hfull) r j with
        | some (_ :: _) => insert j (activeNodes C hfull r j ∪ acc)
        | _ => acc) ∅
  | .up r, x => activeNodes C hfull r x.parentDirect

/-- Cardinality bound on `activeNodes`: `(activeNodes C hfull t x).card ≤ t.starCount * u.length`
whenever `evalFull t x = some u`. -/
private theorem card_activeNodes_le (C : Concretization I L) (hfull : C.IsFull)
    (t : FullSRegex α L) (x : SpineWorld C hfull) (u : List α)
    (heval : (C.toSpineTree hfull).evalFull (C.isFull_toSpineTree hfull) t x = some u) :
    (activeNodes C hfull t x).card ≤ t.starCount * u.length := by
  classical
  induction t generalizing x u with
  | empty => simp at heval
  | epsilon => simp [activeNodes]
  | char a => simp [activeNodes]
  | concat r s ihr ihs =>
    rw [Concretization.evalFull_concat_eq_some] at heval
    rcases heval with ⟨w₁, w₂, h₁, h₂, rfl⟩
    have c₁ := ihr x w₁ h₁
    have c₂ := ihs x w₂ h₂
    calc (activeNodes C hfull (r.concat s) x).card
        ≤ (activeNodes C hfull r x).card + (activeNodes C hfull s x).card :=
          Finset.card_union_le _ _
      _ ≤ r.starCount * w₁.length + s.starCount * w₂.length := Nat.add_le_add c₁ c₂
      _ ≤ (r.starCount + s.starCount) * (w₁.length + w₂.length) := by nlinarith
      _ = (r.concat s).starCount * (w₁ ++ w₂).length := by
          simp [List.length_append]
  | alt l r s ihr ihs =>
    rw [Concretization.evalFull_alt_eq] at heval
    cases hch : (C.toSpineTree hfull).alt l x
    · simp only [hch, Choice.apply_left] at heval
      have c₁ := ihr x u heval
      simp only [activeNodes, hch, FullSRegex.starCount_alt]
      exact c₁.trans (Nat.mul_le_mul_right u.length (Nat.le_add_right _ _))
    · simp only [hch, Choice.apply_right] at heval
      have c₂ := ihs x u heval
      simp only [activeNodes, hch, FullSRegex.starCount_alt]
      exact c₂.trans (Nat.mul_le_mul_right u.length (Nat.le_add_left _ _))
  | up r ihr =>
    rw [Concretization.evalFull_up, C.parent_toSpineTree hfull] at heval
    exact ihr x.parentDirect u heval
  | star l r ihr =>
    rw [Concretization.evalFull_star_eq_some] at heval
    rcases heval with ⟨ws, hws, rfl⟩
    simp only [activeNodes, FullSRegex.starCount_star]
    generalize (C.toSpineTree hfull).star l x = js at hws ⊢
    induction js generalizing ws with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hws
      subst hws
      simp
    | cons j js ihjs =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff] at hws
      rcases hws with ⟨w₁, hw₁, ws', hws', hcons⟩
      have hws_eq : w₁ :: ws' = ws := Option.some.inj hcons
      subst hws_eq
      have htail := ihjs ws' hws'
      simp only [List.foldr_cons, hw₁, List.flatten_cons, List.length_append]
      cases w₁ with
      | nil =>
        simpa using htail
      | cons a rest =>
        have hhead := ihr j (a :: rest) hw₁
        let accSet := js.foldr (fun j acc =>
          match (C.toSpineTree hfull).evalFull (C.isFull_toSpineTree hfull) r j with
          | some (_ :: _) => insert j (activeNodes C hfull r j ∪ acc)
          | _ => acc) ∅
        have hstep : (insert j (activeNodes C hfull r j ∪ accSet)).card ≤
            1 + (activeNodes C hfull r j).card + accSet.card := by
          have h1 := Finset.card_insert_le j (activeNodes C hfull r j ∪ accSet)
          have h2 := Finset.card_union_le (activeNodes C hfull r j) accSet
          omega
        change (insert j (activeNodes C hfull r j ∪ accSet)).card ≤ _
        simp only [List.length_cons] at hhead ⊢
        nlinarith

/-- Ancestor-in-set invariant for `SpineDown` nodes. -/
private def AncInDown {C : Concretization I L} {hfull : C.IsFull} (D : ℕ)
    (K : Finset (SpineWorld C hfull)) : {i : I} → SpineDown C hfull i → Prop
  | _, .first n l idx h =>
      SpineWorld.down (.first n l idx h) ∈ K ∧ n ≤ D ∧ ∀ m ≤ D, SpineWorld.spine m ∈ K
  | _, .step p l idx =>
      SpineWorld.down (.step p l idx) ∈ K ∧ AncInDown D K p

/-- Ancestor-in-set invariant for pruning a `SpineWorld` concretization to a finite set `K`. -/
private def AncIn {C : Concretization I L} {hfull : C.IsFull} (D : ℕ)
    (K : Finset (SpineWorld C hfull)) : SpineWorld C hfull → Prop
  | .spine k => k ≤ D ∧ ∀ m ≤ D, SpineWorld.spine m ∈ K
  | .down d => AncInDown D K d

private theorem mem_of_ancIn {C : Concretization I L} {hfull : C.IsFull} {D : ℕ}
    {K : Finset (SpineWorld C hfull)} {x : SpineWorld C hfull} (h : AncIn D K x) : x ∈ K := by
  cases x with
  | spine k => exact h.2 k h.1
  | down d => cases d <;> exact h.1

/-- Upward depth headroom for `SpineDown` nodes. -/
private def HasUpHeadroomDown {C : Concretization I L} {hfull : C.IsFull} (D : ℕ) :
    {i : I} → SpineDown C hfull i → ℕ → Prop
  | _, .first n _ _ _, d => n + (d - 1) ≤ D
  | _, .step p _ _, d => HasUpHeadroomDown D p (d - 1)

/-- Upward depth headroom: `x` stays at or below spine level `D` under `d` uptransitions. -/
private def HasUpHeadroom {C : Concretization I L} {hfull : C.IsFull} (D : ℕ) :
    SpineWorld C hfull → ℕ → Prop
  | .spine k, d => k + d ≤ D
  | .down d', d => HasUpHeadroomDown D d' d

private theorem hasUpHeadroom_mono {C : Concretization I L} {hfull : C.IsFull} {D : ℕ}
    {x : SpineWorld C hfull} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : HasUpHeadroom D x d₂) :
    HasUpHeadroom D x d₁ := by
  cases x with
  | spine k => simp only [HasUpHeadroom] at h ⊢; omega
  | down d =>
    induction d generalizing d₁ d₂ with
    | first n l idx hc => simp only [HasUpHeadroom, HasUpHeadroomDown] at h ⊢; omega
    | step p l idx ih => exact ih (Nat.sub_le_sub_right hle 1) h

private theorem hasUpHeadroom_parentDirect {C : Concretization I L} {hfull : C.IsFull} {D : ℕ}
    {x : SpineWorld C hfull} {d : ℕ} (h : HasUpHeadroom D x (d + 1)) :
    HasUpHeadroom D x.parentDirect d := by
  cases x with
  | spine k => simp only [SpineWorld.parentDirect_spine, HasUpHeadroom] at h ⊢; omega
  | down dd =>
    cases dd with
    | first n l idx hc =>
      simp only [SpineWorld.parentDirect_down_first, HasUpHeadroom, HasUpHeadroomDown] at h ⊢
      omega
    | step p l idx =>
      simpa [HasUpHeadroom, HasUpHeadroomDown] using h

private theorem ancIn_parentDirect {C : Concretization I L} {hfull : C.IsFull} {D : ℕ}
    {K : Finset (SpineWorld C hfull)} {x : SpineWorld C hfull}
    (hanc : AncIn D K x) (hup : HasUpHeadroom D x 1) :
    AncIn D K x.parentDirect := by
  cases x with
  | spine k =>
    simp only [HasUpHeadroom] at hup
    exact ⟨hup, hanc.2⟩
  | down d =>
    cases d with
    | first n l idx hc => exact ⟨hanc.2.1, hanc.2.2⟩
    | step p l idx => exact hanc.2

private theorem ancIn_child {C : Concretization I L} {hfull : C.IsFull} {D : ℕ}
    {K : Finset (SpineWorld C hfull)} {x y : SpineWorld C hfull}
    (hanc : AncIn D K x) (hedge : (C.toSpineTree hfull).Edge x y) (hyK : y ∈ K) :
    AncIn D K y := by
  have hx := Concretization.toSpineTree_edge_eq_parentDirect hedge
  cases y with
  | spine m =>
    rw [SpineWorld.parentDirect_spine] at hx
    subst hx
    exact ⟨by have := hanc.1; omega, hanc.2⟩
  | down d =>
    cases d with
    | first n l idx hc =>
      rw [SpineWorld.parentDirect_down_first] at hx
      subst hx
      exact ⟨hyK, hanc.1, hanc.2⟩
    | step p l idx =>
      rw [SpineWorld.parentDirect_down_step] at hx
      subst hx
      exact ⟨hyK, hanc⟩

private theorem hasUpHeadroom_child {C : Concretization I L} {hfull : C.IsFull} {D : ℕ}
    {x y : SpineWorld C hfull} {d : ℕ}
    (hup : HasUpHeadroom D x (d - 1)) (hedge : (C.toSpineTree hfull).Edge x y) :
    HasUpHeadroom D y d := by
  have hx := Concretization.toSpineTree_edge_eq_parentDirect hedge
  cases y with
  | spine m =>
    rw [SpineWorld.parentDirect_spine] at hx
    subst hx
    simp only [HasUpHeadroom] at hup ⊢
    omega
  | down dd =>
    cases dd with
    | first n l idx hc =>
      rw [SpineWorld.parentDirect_down_first] at hx
      subst hx
      simpa [HasUpHeadroom, HasUpHeadroomDown] using hup
    | step p l idx =>
      rw [SpineWorld.parentDirect_down_step] at hx
      subst hx
      simpa [HasUpHeadroom, HasUpHeadroomDown] using hup

/-- Unified pruning theorem with duplicate-free star child lists: given a full, injective
concretization `C` and a full sregex `s` with `C.evalFull hfull s C.init = some w`, produces an
acyclic, injective partial concretization `P` of size at most `1 + s.upDepth + s.starCount * |w|`
with `P.evalFull s P.init = some w` and every `P.star l k` duplicate-free. -/
theorem exists_partialConcretization_full_sharp_nodup (s : FullSRegex α L) (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) {w : List α}
    (heval : C.evalFull hfull s C.init = some w) :
    ∃ P : PartialConcretization L,
      P.IsAcyclic ∧ P.IsInjective ∧
      P.evalFull s P.init = some w ∧
      P.size ≤ 1 + s.upDepth + s.starCount * w.length ∧
      ∀ l i js, P.star l i = some js → js.Nodup := by
  classical
  let C₁ := C.toSpineTree hfull
  have hfull₁ : C₁.IsFull := C.isFull_toSpineTree hfull
  have hinj₁ : C₁.IsInjective := C.isInjective_toSpineTree hfull
  have hacyc₁ : C₁.IsAcyclic := C.isAcyclic_toSpineTree hfull
  have heval₁ : C₁.evalFull hfull₁ s (.spine 0) = some w := by
    have hsp := C.evalFull_toSpineTree hfull hinj s (.spine 0)
    exact hsp.trans heval
  let D := s.upDepth
  let spineSet : Finset (SpineWorld C hfull) :=
    (Finset.range (D + 1)).image SpineWorld.spine
  let K : Finset (SpineWorld C hfull) := spineSet ∪ activeNodes C hfull s (.spine 0)
  have hspine_sub : ∀ m ≤ D, SpineWorld.spine m ∈ K := by
    intro m hm
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩
  have hinitK : SpineWorld.spine 0 ∈ K := hspine_sub 0 (Nat.zero_le D)
  let e : K ≃ Fin K.card := K.equivFin
  let toK (x : SpineWorld C hfull) (hx : x ∈ K) : Fin K.card := e ⟨x, hx⟩
  let ofK (k : Fin K.card) : SpineWorld C hfull := (e.symm k).1
  have hofK_mem : ∀ k : Fin K.card, ofK k ∈ K := fun k => (e.symm k).2
  have hofK_toK : ∀ (x : SpineWorld C hfull) (hx : x ∈ K), ofK (toK x hx) = x := fun x hx => by
    simp [ofK, toK]
  have htoK_ofK : ∀ k : Fin K.card, toK (ofK k) (hofK_mem k) = k := fun k => by
    simp [ofK, toK]
  let P : PartialConcretization L :=
    { size := K.card
      init := toK (.spine 0) hinitK
      alt := fun l k => some (C₁.alt l (ofK k))
      star := fun l k =>
        some ((C₁.star l (ofK k)).filterMap fun j =>
          if hj : j ∈ K then some (toK j hj) else none) }
  have hEdge_P : ∀ {k₁ k₂ : Fin K.card}, P.Edge k₁ k₂ → C₁.Edge (ofK k₁) (ofK k₂) := by
    intro k₁ k₂ h
    rw [PartialConcretization.edge_iff] at h
    rcases h with ⟨l, js, hjs, hj⟩
    simp only [P, Option.some.injEq] at hjs
    subst hjs
    rw [List.mem_filterMap] at hj
    rcases hj with ⟨y, hy_star, hy_eq⟩
    split_ifs at hy_eq with hyK
    · cases hy_eq
      rw [hofK_toK y hyK, Concretization.edge_iff]
      exact ⟨l, hy_star⟩
  have hEdge_of_C₁ : ∀ {k₁ k₂ : Fin K.card}, C₁.Edge (ofK k₁) (ofK k₂) → P.Edge k₁ k₂ := by
    intro k₁ k₂ h
    rw [Concretization.edge_iff] at h
    rcases h with ⟨l, hl⟩
    rw [PartialConcretization.edge_iff]
    refine ⟨l, _, rfl, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨ofK k₂, hl, ?_⟩
    simp [hofK_mem k₂, htoK_ofK k₂]
  have hinjP : P.IsInjective := by
    rw [PartialConcretization.isInjective_iff]
    intro k₁ k₂ k h₁ h₂
    have heq := (Concretization.isInjective_iff _).mp hinj₁ (hEdge_P h₁) (hEdge_P h₂)
    have : e.symm k₁ = e.symm k₂ := Subtype.ext heq
    exact e.symm.injective this
  have hacycP : P.IsAcyclic := by
    rw [PartialConcretization.isAcyclic_iff]
    have htr : ∀ {k₁ k₂ : Fin K.card},
        Relation.TransGen P.Edge k₁ k₂ → Relation.TransGen C₁.Edge (ofK k₁) (ofK k₂) := by
      intro k₁ k₂ h
      induction h with
      | single h₁ => exact Relation.TransGen.single (hEdge_P h₁)
      | tail _ h₂ ih => exact ih.tail (hEdge_P h₂)
    intro k hk
    exact (Concretization.isAcyclic_iff _).mp hacyc₁ (ofK k) (htr hk)
  have hparent_P : ∀ {x : SpineWorld C hfull} (hx : x ∈ K) (hp : x.parentDirect ∈ K),
      P.parent? (toK x hx) = some (toK x.parentDirect hp) := by
    intro x hx hp
    apply P.parent?_eq_some_of_edge hinjP
    apply hEdge_of_C₁
    rw [hofK_toK, hofK_toK]
    exact C.toSpineTree_edge_parentDirect hfull x
  have hagree : ∀ (t : FullSRegex α L) (x : SpineWorld C hfull) (u : List α)
      (hanc : AncIn D K x) (hup : HasUpHeadroom D x t.upDepth)
      (hact : activeNodes C hfull t x ⊆ K)
      (ht : C₁.evalFull hfull₁ t x = some u),
      P.evalFull t (toK x (mem_of_ancIn hanc)) = some u := by
    intro t
    induction t with
    | empty => intro _ _ _ _ _ ht; simp at ht
    | epsilon => intro _ _ _ _ _ ht; simpa using ht
    | char a => intro _ _ _ _ _ ht; simpa using ht
    | concat r t ihr iht =>
      intro x u hanc hup hact ht
      rw [Concretization.evalFull_concat_eq_some] at ht
      rcases ht with ⟨w₁, w₂, h₁, h₂, rfl⟩
      have hact₁ : activeNodes C hfull r x ⊆ K := Finset.subset_union_left.trans hact
      have hact₂ : activeNodes C hfull t x ⊆ K := Finset.subset_union_right.trans hact
      have hup₁ : HasUpHeadroom D x r.upDepth := hasUpHeadroom_mono (le_max_left _ _) hup
      have hup₂ : HasUpHeadroom D x t.upDepth := hasUpHeadroom_mono (le_max_right _ _) hup
      rw [PartialConcretization.evalFull_concat, ihr x w₁ hanc hup₁ hact₁ h₁,
        iht x w₂ hanc hup₂ hact₂ h₂]
    | alt l r t ihr iht =>
      intro x u hanc hup hact ht
      rw [Concretization.evalFull_alt_eq] at ht
      have hup₁ : HasUpHeadroom D x r.upDepth := hasUpHeadroom_mono (le_max_left _ _) hup
      have hup₂ : HasUpHeadroom D x t.upDepth := hasUpHeadroom_mono (le_max_right _ _) hup
      rw [PartialConcretization.evalFull_alt]
      cases hch : C₁.alt l x
      · simp only [hch, Choice.apply_left] at ht
        have hact' : activeNodes C hfull r x ⊆ K := by
          simpa only [activeNodes, show (C.toSpineTree hfull).alt l x = .left from hch] using hact
        have haltP : P.alt l (toK x (mem_of_ancIn hanc)) = some .left := by
          simp [P, hofK_toK, hch]
        rw [haltP]
        exact ihr x u hanc hup₁ hact' ht
      · simp only [hch, Choice.apply_right] at ht
        have hact' : activeNodes C hfull t x ⊆ K := by
          simpa only [activeNodes, show (C.toSpineTree hfull).alt l x = .right from hch] using hact
        have haltP : P.alt l (toK x (mem_of_ancIn hanc)) = some .right := by
          simp [P, hofK_toK, hch]
        rw [haltP]
        exact iht x u hanc hup₂ hact' ht
    | up r ihr =>
      intro x u hanc hup hact ht
      rw [Concretization.evalFull_up, C.parent_toSpineTree hfull] at ht
      have hanc' : AncIn D K x.parentDirect :=
        ancIn_parentDirect hanc (hasUpHeadroom_mono (Nat.succ_le_succ (Nat.zero_le _)) hup)
      have hup' : HasUpHeadroom D x.parentDirect r.upDepth := hasUpHeadroom_parentDirect hup
      rw [PartialConcretization.evalFull_up,
        hparent_P (mem_of_ancIn hanc) (mem_of_ancIn hanc')]
      exact ihr x.parentDirect u hanc' hup' hact ht
    | star l r ihr =>
      intro x u hanc hup hact ht
      rw [Concretization.evalFull_star_eq_some] at ht
      rcases ht with ⟨ws, hws, rfl⟩
      rw [PartialConcretization.evalFull_star]
      have hstarP : P.star l (toK x (mem_of_ancIn hanc)) =
          some ((C₁.star l x).filterMap fun j =>
            if hj : j ∈ K then some (toK j hj) else none) := by
        simp [P, hofK_toK]
      rw [hstarP]
      have hsub_star : ∀ (js : List (SpineWorld C hfull)) (ys : List (List α)),
          (∀ j ∈ js, C₁.Edge x j) →
          js.mapM (C₁.evalFull hfull₁ r) = some ys →
          (js.foldr (fun j acc =>
            match C₁.evalFull hfull₁ r j with
            | some (_ :: _) => insert j (activeNodes C hfull r j ∪ acc)
            | _ => acc) ∅ ⊆ K) →
          ∃ ys' : List (List α),
            (js.filterMap fun j =>
              if hj : j ∈ K then some (toK j hj) else none).mapM (P.evalFull r) = some ys' ∧
            ys'.flatten = ys.flatten := by
        intro js
        induction js with
        | nil =>
          intro ys _ hys _
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hys
          subst hys
          exact ⟨[], rfl, rfl⟩
        | cons j js ihjs =>
          intro ys hedges hys hfold
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
            Option.bind_eq_some_iff] at hys
          rcases hys with ⟨y, hy, ys', hys', hcons⟩
          have hys_eq : y :: ys' = ys := Option.some.inj hcons
          subst hys_eq
          have hedge_j : C₁.Edge x j := hedges j List.mem_cons_self
          have hedges_tl : ∀ j' ∈ js, C₁.Edge x j' :=
            fun j' hj' => hedges j' (List.mem_cons_of_mem j hj')
          have hfold_tl : js.foldr (fun j acc =>
              match C₁.evalFull hfull₁ r j with
              | some (_ :: _) => insert j (activeNodes C hfull r j ∪ acc)
              | _ => acc) ∅ ⊆ K := by
            simp only [List.foldr_cons, hy] at hfold
            cases y with
            | nil => exact hfold
            | cons a rest =>
              intro z hz
              exact hfold (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
          obtain ⟨zs', hzs'_map, hzs'_flat⟩ := ihjs ys' hedges_tl hys' hfold_tl
          rw [List.filterMap_cons]
          by_cases hjK : j ∈ K
          · simp only [hjK, ↓reduceDIte, List.mapM_cons]
            have hanc_j : AncIn D K j := ancIn_child hanc hedge_j hjK
            have hup_j : HasUpHeadroom D j r.upDepth := hasUpHeadroom_child hup hedge_j
            have hact_j : activeNodes C hfull r j ⊆ K := by
              cases y with
              | nil =>
                have hzero : (activeNodes C hfull r j).card = 0 :=
                  Nat.eq_zero_of_le_zero (by simpa using card_activeNodes_le C hfull r j [] hy)
                rw [Finset.card_eq_zero.mp hzero]
                exact Finset.empty_subset K
              | cons a rest =>
                simp only [List.foldr_cons, hy] at hfold
                intro z hz
                exact hfold (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
            have hpj : P.evalFull r (toK j hjK) = some y := ihr j y hanc_j hup_j hact_j hy
            refine ⟨y :: zs', ?_, by simp [hzs'_flat]⟩
            simp [hpj, hzs'_map]
          · simp only [hjK, ↓reduceDIte]
            have hy_nil : y = [] := by
              cases y with
              | nil => rfl
              | cons a rest =>
                simp only [List.foldr_cons, hy] at hfold
                exact False.elim (hjK (hfold (Finset.mem_insert_self j _)))
            subst hy_nil
            exact ⟨zs', hzs'_map, by simpa using hzs'_flat⟩
      obtain ⟨ws', hws', hflat⟩ :=
        hsub_star (C₁.star l x) ws (fun j hj => (C₁.edge_iff x j).mpr ⟨l, hj⟩) hws hact
      dsimp only
      rw [hws', Option.map_some, hflat]
  have hanc0 : AncIn D K (.spine 0) := ⟨Nat.zero_le D, hspine_sub⟩
  have hup0 : HasUpHeadroom D (SpineWorld.spine 0 : SpineWorld C hfull) s.upDepth := by
    simp [HasUpHeadroom, D]
  have hact0 : activeNodes C hfull s (.spine 0) ⊆ K := Finset.subset_union_right
  have hevalP : P.evalFull s P.init = some w := hagree s (.spine 0) w hanc0 hup0 hact0 heval₁
  have hcard : P.size ≤ 1 + s.upDepth + s.starCount * w.length := by
    have hsp : spineSet.card ≤ D + 1 :=
      (Finset.card_image_le).trans (by simp)
    have hact_card : (activeNodes C hfull s (.spine 0)).card ≤ s.starCount * w.length :=
      card_activeNodes_le C hfull s (.spine 0) w heval₁
    have hu : K.card ≤ spineSet.card + (activeNodes C hfull s (.spine 0)).card :=
      Finset.card_union_le _ _
    change K.card ≤ _
    omega
  have hnodupP : ∀ l i js, P.star l i = some js → js.Nodup := by
    intro l i js hjs
    simp only [P, Option.some.injEq] at hjs
    subst hjs
    refine List.Nodup.filterMap (f := fun j => if hj : j ∈ K then some (toK j hj) else none)
      (fun a b c ha hb => ?_) (C.nodup_star_toSpineTree hfull l (ofK i))
    split_ifs at ha with haK
    · split_ifs at hb with hbK
      · have hsub : (⟨a, haK⟩ : K) = ⟨b, hbK⟩ :=
          e.injective ((Option.some.inj ha).trans (Option.some.inj hb).symm)
        exact congrArg Subtype.val hsub
      · cases hb
    · cases ha
  exact ⟨P, hacycP, hinjP, hevalP, hcard, hnodupP⟩

/-- Unified pruning theorem: given a full, injective concretization `C` and a full sregex `s`
with `C.evalFull hfull s C.init = some w`, produces an acyclic, injective partial concretization
`P` of size at most `1 + s.upDepth + s.starCount * w.length` with `P.evalFull s P.init = some w`.
-/
theorem exists_partialConcretization_full_sharp (s : FullSRegex α L) (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) {w : List α}
    (heval : C.evalFull hfull s C.init = some w) :
    ∃ P : PartialConcretization L,
      P.IsAcyclic ∧ P.IsInjective ∧
      P.evalFull s P.init = some w ∧
      P.size ≤ 1 + s.upDepth + s.starCount * w.length := by
  obtain ⟨P, h1, h2, h3, h4, _⟩ :=
    exists_partialConcretization_full_sharp_nodup s C hfull hinj heval
  exact ⟨P, h1, h2, h3, h4⟩

/-- Universe-independence for `FullSRegex.lang`: any full, injective concretization in an
arbitrary universe `Type w` realizing `w = ‖s‖` witnesses `w ∈ s.lang`. -/
theorem evalFull_mem_lang [Nonempty L] (C : Concretization I L) (hfull : C.IsFull)
    (hinj : C.IsInjective) (s : FullSRegex α L) {word : List α}
    (h : C.evalFull hfull s C.init = some word) : word ∈ s.lang := by
  obtain ⟨P, _, hinjP, hevalP, _⟩ := exists_partialConcretization_full_sharp s C hfull hinj h
  exact P.evalFull_mem_lang hinjP s hevalP

/-- **Theorem `thm:pconcPoly` (`main.tex:602-642`)**: given a pure sregex `s` and a concretization
`C` with `w = ‖s‖`, there exists an acyclic, injective partial concretization `P` with
`‖s‖_P = w` and `|P| ≤ 1 + |s| · |w|` (linear in both `|s|` and `|w|`). -/
theorem exists_partialConcretization_pure_size_le (s : PureSRegex α L) (C : Concretization I L)
    {w : List α} (h : C.evalPure s C.init = some w) :
    ∃ P : PartialConcretization L,
      P.IsAcyclic ∧ P.IsInjective ∧
      P.evalPure s P.init = some w ∧
      P.size ≤ 1 + s.size * w.length := by
  let C_opt : Concretization I (Option L) :=
    { init := C.init
      alt := fun ol i => match ol with | some l => C.alt l i | none => .left
      star := fun ol i => match ol with | some l => C.star l i | none => [] }
  let s_opt : PureSRegex α (Option L) := s.relabel some
  have hopt : C_opt.evalPure s_opt C_opt.init = some w := by
    rw [C_opt.evalPure_relabel some s C.init]
    exact h
  let C_full := C_opt.toFullInjective none
  have hfull : C_full.IsFull := C_opt.isFull_toFullInjective none
  have hinj : C_full.IsInjective := C_opt.isInjective_toFullInjective none
  have heval_full : C_full.evalFull hfull (FullSRegex.ofPure s_opt) C_full.init = some w := by
    rw [C_full.evalFull_ofPure hfull s_opt C_full.init]
    have hinit : C_full.init = .down (.root C.init) := rfl
    rw [hinit]
    exact (C_opt.evalPure_toFullInjective none s_opt (.root C.init)).trans hopt
  obtain ⟨P_opt, hacyc, hinjP, hevalP, hsize⟩ :=
    exists_partialConcretization_full_sharp (FullSRegex.ofPure s_opt) C_full hfull hinj heval_full
  let P : PartialConcretization L :=
    { size := P_opt.size
      init := P_opt.init
      alt := fun l i => P_opt.alt (some l) i
      star := fun l i => P_opt.star (some l) i }
  have hEdge : ∀ {i j : Fin P.size}, P.Edge i j → P_opt.Edge i j := by
    intro i j hE
    rw [PartialConcretization.edge_iff] at hE ⊢
    rcases hE with ⟨l, js, hjs, hj⟩
    exact ⟨some l, js, hjs, hj⟩
  have hacycP : P.IsAcyclic := by
    rw [PartialConcretization.isAcyclic_iff]
    have htr : ∀ {i j : Fin P.size},
        Relation.TransGen P.Edge i j → Relation.TransGen P_opt.Edge i j := by
      intro i j ht
      induction ht with
      | single h₁ => exact Relation.TransGen.single (hEdge h₁)
      | tail _ h₂ ih => exact ih.tail (hEdge h₂)
    intro i hi
    exact (PartialConcretization.isAcyclic_iff _).mp hacyc i (htr hi)
  have hinjP' : P.IsInjective := by
    rw [PartialConcretization.isInjective_iff]
    exact fun _ _ _ h₁ h₂ =>
      (PartialConcretization.isInjective_iff _).mp hinjP (hEdge h₁) (hEdge h₂)
  have heval_eq : ∀ (t : PureSRegex α L) (i : Fin P.size),
      P.evalPure t i = P_opt.evalFull (FullSRegex.ofPure (t.relabel some)) i := by
    intro t
    induction t with
    | empty | epsilon | char => intro _; simp [PartialConcretization.evalPure]
    | concat r t ihr iht =>
      intro i
      simp [PartialConcretization.evalPure, PartialConcretization.evalFull_concat, ihr i, iht i]
    | alt l r t ihr iht =>
      intro i
      simp only [PartialConcretization.evalPure, PartialConcretization.evalFull_alt,
        PureSRegex.relabel_alt, FullSRegex.ofPure_alt]
      change (match P_opt.alt (some l) i with
        | none => none
        | some .left => P.evalPure r i
        | some .right => P.evalPure t i) = _
      cases h : P_opt.alt (some l) i with
      | none => rfl
      | some ch =>
        cases ch with
        | left => exact ihr i
        | right => exact iht i
    | star l r ihr =>
      intro i
      simp only [PartialConcretization.evalPure, PartialConcretization.evalFull_star,
        PureSRegex.relabel_star, FullSRegex.ofPure_star]
      have hst : P.star l i = P_opt.star (some l) i := rfl
      rw [hst]
      cases h : P_opt.star (some l) i with
      | none => rfl
      | some js =>
        clear h
        have hmap : js.mapM (P.evalPure r) =
            js.mapM (P_opt.evalFull (FullSRegex.ofPure (r.relabel some))) := by
          induction js with
          | nil => rfl
          | cons j js ihjs =>
            rw [List.mapM_cons, List.mapM_cons, ihr j]
            cases P_opt.evalFull (FullSRegex.ofPure (r.relabel some)) j with
            | none => rfl
            | some w₁ => simp [ihjs]
        simp [hmap]
  have hstar_eq : ∀ t : PureSRegex α L,
      (FullSRegex.ofPure (t.relabel some)).starCount = t.starCount := by
    intro t
    induction t <;> simp [*]
  have hup_zero : (FullSRegex.ofPure s_opt).upDepth = 0 := FullSRegex.upDepth_ofPure s_opt
  have hbound : P.size ≤ 1 + s.size * w.length := by
    have h1 := s.starCount_le_size
    change P_opt.size ≤ _
    rw [hup_zero, hstar_eq s, Nat.add_zero] at hsize
    exact hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right w.length h1) 1)
  exact ⟨P, hacycP, hinjP', (heval_eq s P.init).trans hevalP, hbound⟩

/-- **Theorem `thm:pconcPolyFull` (`main.tex:699-722`)**: given a full sregex `s` and a full,
injective concretization `C` with `w = ‖s‖` (acyclicity is not even required), there exists an
acyclic, injective partial concretization `P` with `‖s‖_P = w` and
`|P| ≤ 1 + |s| + |s| · |w|`, and in particular `|P| ≤ 1 + |s|^2 · |w|` whenever `w ≠ []` and
`2 ≤ |s|`. -/
theorem exists_partialConcretization_full_size_le (s : FullSRegex α L) (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) {w : List α}
    (h : C.evalFull hfull s C.init = some w) :
    ∃ P : PartialConcretization L,
      P.IsAcyclic ∧ P.IsInjective ∧
      P.evalFull s P.init = some w ∧
      P.size ≤ 1 + s.size + s.size * w.length ∧
      (w ≠ [] → 2 ≤ s.size → P.size ≤ 1 + s.size ^ 2 * w.length) := by
  obtain ⟨P, hacyc, hinjP, hevalP, hsharp⟩ :=
    exists_partialConcretization_full_sharp s C hfull hinj h
  have hup := s.upDepth_lt_size
  have hst := s.starCount_le_size
  have hlin : P.size ≤ 1 + s.size + s.size * w.length := by
    have hmul : s.starCount * w.length ≤ s.size * w.length :=
      Nat.mul_le_mul_right w.length hst
    omega
  refine ⟨P, hacyc, hinjP, hevalP, hlin, fun hne hsz => ?_⟩
  have hwpos : 1 ≤ w.length := List.length_pos_iff.mpr hne
  have h1 : s.size ≤ s.size * w.length := Nat.le_mul_of_pos_right _ hwpos
  have h2 : 2 * (s.size * w.length) ≤ s.size * s.size * w.length := by
    have hss : 2 * s.size ≤ s.size * s.size := Nat.mul_le_mul_right s.size hsz
    calc 2 * (s.size * w.length) = (2 * s.size) * w.length := (Nat.mul_assoc 2 s.size w.length).symm
      _ ≤ (s.size * s.size) * w.length := Nat.mul_le_mul_right w.length hss
  rw [Nat.pow_two]
  omega

end PolyPartial

end Papers.arxiv_2608_18007
