module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\\mathsf{V}(S_7),\\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07116.FlatMonoidSemiring

/-!
# The Flat Monoid Word Semiring $M(abacdc)$

Formalizes the 21-element flat monoid word semiring $M(abacdc)$ (`abacdcSemiring`),
embeddings `s7EmbAbacdc : S7 ↪ abacdcSemiring` and `m2EmbAbacdc : M2 ↪ abacdcSemiring`,
and the finite minimality criterion `abacdcSemiring_isMinimalWord_of_fin4` from
Section 3 (`GRY.tex:536-542`, citing `\\cite[Example 5.7]{rjzl}`).

## Main declarations

- `abacdcWord`, `abacdcSemiring`, `s7EmbAbacdc`, `m2EmbAbacdc`,
  `abacdcSemiring_isMinimalWord_of_eval_inj`, `abacdcSemiring_isMinimalWord_of_fin4`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 3 ($M(abacdc)$,
  `GRY.tex:536-542`).
-/

public section

namespace Papers.arxiv_2601_07116

open FirstOrder FirstOrder.Language

private lemma freeMonoid_eq_of_toList_eq {α : Type*} {u v : FreeMonoid α}
    (h : u.toList = v.toList) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

section AbacdcSemiring

/-! ### The Flat Monoid Word Semiring `M(abacdc)` -/

/-- The word `abacdc` (`[0, 1, 0, 2, 3, 2]`) in `FreeMonoid (Fin 4)` (`GRY.tex:536`). -/
@[expose] def abacdcWord : FreeMonoid (Fin 4) :=
  FreeMonoid.ofList [0, 1, 0, 2, 3, 2]

/-- The flat monoid word semiring `M(abacdc)` (`GRY.tex:536`). -/
abbrev abacdcSemiring : Type :=
  FlatMonoidWordSemiring ({abacdcWord} : Set (FreeMonoid (Fin 4)))

/-- The empty word `1` is a contiguous subword of `abacdcWord`. -/
theorem one_mem_abacdc :
    (1 : FreeMonoid (Fin 4)) ∈ monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) :=
  one_mem_monoidWordSubwords_of_nonempty ⟨abacdcWord, rfl⟩

/-- Every letter `i : Fin 4` is a contiguous subword of `abacdcWord`. -/
theorem of_mem_abacdc (i : Fin 4) :
    FreeMonoid.of i ∈ monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := by
  fin_cases i <;> decide

/-- Canonical `addIdempSemiring`-embedding `S7 ↪ M(abacdc)` sending `0 ↦ 0`, `a ↦ b`, `1 ↦ ε`. -/
@[expose] def s7EmbAbacdc : S7 ↪[addIdempSemiring] abacdcSemiring where
  toFun
    | .zero => .zero
    | .a => .word (FreeMonoid.of 1) (of_mem_abacdc 1)
    | .one => .word 1 one_mem_abacdc
  inj' x y h := by
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
  map_fun' := fun {_} f xs ↦ by
    cases f <;> simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add,
      AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      cases xs 0 <;> cases xs 1 <;> decide
  map_rel' := fun {_} r _ ↦ r.elim

/-- Canonical `addIdempSemiring`-embedding `M2 ↪ M(abacdc)` via `M2 ↪ S7 ↪ M(abacdc)`. -/
@[expose] def m2EmbAbacdc : AddIdempSemiring.M2 ↪[addIdempSemiring] abacdcSemiring :=
  s7EmbAbacdc.comp m2EmbS7

private lemma m2EmbAbacdc_map_mul (x y : AddIdempSemiring.M2) :
    m2EmbAbacdc (x * y) = m2EmbAbacdc x * m2EmbAbacdc y := by
  cases x <;> cases y <;> decide

private lemma m2EmbAbacdc_map_add (x y : AddIdempSemiring.M2) :
    m2EmbAbacdc (x + y) = m2EmbAbacdc x + m2EmbAbacdc y := by
  cases x <;> cases y <;> decide

/-- The finite set of all 20 contiguous subword lists of `abacdc`. -/
@[expose] def abacdcSubwordLists : Finset (List (Fin 4)) :=
  {[], [0], [1], [2], [3],
   [0, 1], [1, 0], [0, 2], [2, 3], [3, 2],
   [0, 1, 0], [1, 0, 2], [0, 2, 3], [2, 3, 2],
   [0, 1, 0, 2], [1, 0, 2, 3], [0, 2, 3, 2],
   [0, 1, 0, 2, 3], [1, 0, 2, 3, 2],
   [0, 1, 0, 2, 3, 2]}

/-- Every element of `abacdcSubwordLists` is a contiguous infix of `[0, 1, 0, 2, 3, 2]`. -/
theorem mem_abacdcSubwordLists_infix :
    ∀ l ∈ abacdcSubwordLists, l <:+: [0, 1, 0, 2, 3, 2] := by
  decide

private lemma mem_abacdcSubwordLists_of_infix {l : List (Fin 4)}
    (hl : l <:+: [0, 1, 0, 2, 3, 2]) : l ∈ abacdcSubwordLists := by
  obtain ⟨s, t, hst⟩ := hl
  have hlen : s.length + l.length + t.length = 6 := by
    simpa [Nat.add_assoc] using congrArg List.length hst
  have hl_eq : l = (([0, 1, 0, 2, 3, 2] : List (Fin 4)).drop s.length).take l.length := by
    rw [← hst, List.append_assoc, List.drop_left, List.take_left]
  rw [hl_eq]
  have hs_le : s.length ≤ 6 := by omega
  have hl_le : l.length ≤ 6 := by omega
  rcases hs_eq : s.length with _ | _ | _ | _ | _ | _ | _ | _
  all_goals try omega
  all_goals
    rcases hl_eq' : l.length with _ | _ | _ | _ | _ | _ | _ | _
    all_goals try omega
    all_goals decide

instance instFintypeAbacdcSemiring : Fintype abacdcSemiring where
  elems := insert FlatMonoidWordSemiring.zero
    (abacdcSubwordLists.attach.image fun l ↦
      FlatMonoidWordSemiring.word (FreeMonoid.ofList l.1)
        ⟨abacdcWord, rfl, mem_abacdcSubwordLists_infix l.1 l.2⟩)
  complete x := by
    cases x with
    | zero => exact Finset.mem_insert_self _ _
    | word u hu =>
      apply Finset.mem_insert_of_mem
      have hinf : u.toList <:+: [0, 1, 0, 2, 3, 2] := by
        obtain ⟨w, hw, hinf⟩ := hu
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact hinf
      refine Finset.mem_image.mpr ⟨⟨u.toList, mem_abacdcSubwordLists_of_infix hinf⟩,
        Finset.mem_attach _ _, ?_⟩
      exact FlatMonoidWordSemiring.word_inj.mpr (FreeMonoid.ofList_toList u)

/-- Standard letter assignment `i ↦ word (FreeMonoid.of i)` in `abacdcSemiring`. -/
@[expose] def abacdcLetterAssign (i : Fin 4) : abacdcSemiring :=
  FlatMonoidWordSemiring.word (FreeMonoid.of i) (of_mem_abacdc i)

/-- Direct evaluation criterion for `IsMinimalWord abacdcSemiring w`. -/
theorem abacdcSemiring_isMinimalWord_of_eval_inj (w : FreeSemigroup (Fin 4))
    (v : Fin 4 → abacdcSemiring) (hw : w.toTerm.realize v ≠ 0)
    (hinj : ∀ u : FreeSemigroup (Fin 4), u.toTerm.realize v = w.toTerm.realize v → u = w) :
    IsMinimalWord abacdcSemiring w := by
  intro u hle
  have hrel := hle v
  simp only [AddIdempSemiring.realize_addTerm] at hrel
  have heq : u.toTerm.realize v = w.toTerm.realize v := by
    by_contra hne
    rw [FlatMonoidWordSemiring.add_eq_of_ne hne] at hrel
    exact hw hrel.symm
  exact hinj u heq

private def evalList (v : Fin 4 → abacdcSemiring) : List (Fin 4) → abacdcSemiring
  | [] => FlatMonoidWordSemiring.word 1 one_mem_abacdc
  | x :: xs => v x * evalList v xs

private lemma abacdc_one_mul (x : abacdcSemiring) :
    FlatMonoidWordSemiring.word 1 one_mem_abacdc * x = x := by
  cases x with
  | zero => rfl
  | word s hs =>
    rw [FlatMonoidWordSemiring.mul_word_word_of_mem one_mem_abacdc hs (by simpa using hs)]
    exact FlatMonoidWordSemiring.word_inj.mpr (one_mul s)

private lemma abacdc_mul_one (x : abacdcSemiring) :
    x * FlatMonoidWordSemiring.word 1 one_mem_abacdc = x := by
  cases x with
  | zero => rfl
  | word s hs =>
    rw [FlatMonoidWordSemiring.mul_word_word_of_mem hs one_mem_abacdc (by simpa using hs)]
    exact FlatMonoidWordSemiring.word_inj.mpr (mul_one s)

private lemma lift_eq_evalList (v : Fin 4 → abacdcSemiring) (u : FreeSemigroup (Fin 4)) :
    FreeSemigroup.lift v u = evalList v u.toList := by
  have hu : u = FreeSemigroup.ofList u.toList u.toList_ne_nil :=
    (FreeSemigroup.ofList_toList u).symm
  rw [hu]
  generalize u.toList = l, u.toList_ne_nil = hl
  induction l with
  | nil => exact (hl rfl).elim
  | cons x t ih =>
    cases t with
    | nil =>
      rw [← show FreeSemigroup.of x = FreeSemigroup.ofList [x] hl from rfl,
        FreeSemigroup.lift_of]
      exact (abacdc_mul_one (v x)).symm
    | cons y s =>
      have hmul : FreeSemigroup.ofList (x :: y :: s) hl =
          FreeSemigroup.of x * FreeSemigroup.ofList (y :: s) (List.cons_ne_nil y s) :=
        FreeSemigroup.toList_injective (by simp)
      rw [hmul, map_mul, FreeSemigroup.lift_of, ih (List.cons_ne_nil y s)]
      rfl

private lemma evalList_abacdcLetterAssign (l : List (Fin 4)) :
    evalList abacdcLetterAssign l =
      if hu : FreeMonoid.ofList l ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) then
        FlatMonoidWordSemiring.word (FreeMonoid.ofList l) hu
      else 0 := by
  induction l with
  | nil =>
    split_ifs with h0
    · rfl
    · exact (h0 one_mem_abacdc).elim
  | cons a s ih =>
    simp only [evalList, ih]
    have ha : FreeMonoid.of a ∈
        monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := of_mem_abacdc a
    have hprod : FreeMonoid.of a * FreeMonoid.ofList s = FreeMonoid.ofList (a :: s) :=
      freeMonoid_eq_of_toList_eq (by simp)
    change FlatMonoidWordSemiring.word (FreeMonoid.of a) ha *
      (if hu : FreeMonoid.ofList s ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) then
        FlatMonoidWordSemiring.word (FreeMonoid.ofList s) hu
      else 0) =
      if hu : FreeMonoid.ofList (a :: s) ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) then
        FlatMonoidWordSemiring.word (FreeMonoid.ofList (a :: s)) hu
      else 0
    by_cases hs : FreeMonoid.ofList s ∈
        monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4)))
    · simp only [hs, ↓reduceDIte]
      by_cases has : FreeMonoid.ofList (a :: s) ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4)))
      · simp only [has, ↓reduceDIte,
          FlatMonoidWordSemiring.mul_word_word_of_mem ha hs (hprod ▸ has)]
        exact FlatMonoidWordSemiring.word_inj.mpr hprod
      · simp only [has, ↓reduceDIte,
          FlatMonoidWordSemiring.mul_word_word_of_notMem ha hs (hprod ▸ has)]
    · simp only [hs, ↓reduceDIte, mul_zero]
      have hnot : FreeMonoid.ofList (a :: s) ∉
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := by
        intro has
        rw [← hprod] at has
        exact hs (right_mem_monoidWordSubwords_of_mul has)
      simp only [hnot, ↓reduceDIte]

private lemma lift_comp_m2EmbAbacdc (g : Fin 4 → AddIdempSemiring.M2)
    (u : FreeSemigroup (Fin 4)) :
    FreeSemigroup.lift (fun i ↦ m2EmbAbacdc (g i)) u =
      m2EmbAbacdc (FreeSemigroup.lift g u) := by
  have hu : u = FreeSemigroup.ofList u.toList u.toList_ne_nil :=
    (FreeSemigroup.ofList_toList u).symm
  rw [hu]
  generalize u.toList = l, u.toList_ne_nil = hl
  induction l with
  | nil => exact (hl rfl).elim
  | cons x t ih =>
    cases t with
    | nil =>
      rw [← show FreeSemigroup.of x = FreeSemigroup.ofList [x] hl from rfl,
        FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    | cons y s =>
      have hmul : FreeSemigroup.ofList (x :: y :: s) hl =
          FreeSemigroup.of x * FreeSemigroup.ofList (y :: s) (List.cons_ne_nil y s) :=
        FreeSemigroup.toList_injective (by simp)
      rw [hmul, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
        ih (List.cons_ne_nil y s), ← m2EmbAbacdc_map_mul]

private lemma vars_subset_of_abacdc_absorb {u w : FreeSemigroup (Fin 4)}
    (hle : SatisfiesEquation abacdcSemiring
      (AddIdempSemiring.addTerm u.toTerm w.toTerm) w.toTerm) :
    u.vars ⊆ w.vars := by
  intro a ha
  by_contra hnot
  let g : Fin 4 → AddIdempSemiring.M2 := fun i ↦
    if i ∈ w.vars then AddIdempSemiring.M2.zero else AddIdempSemiring.M2.one
  have hrel := hle (fun i ↦ m2EmbAbacdc (g i))
  simp only [AddIdempSemiring.realize_addTerm, FreeSemigroup.realize_toTerm,
    lift_comp_m2EmbAbacdc, ← m2EmbAbacdc_map_add] at hrel
  have hm2 := m2EmbAbacdc.injective hrel
  have hw0 : FreeSemigroup.lift g w = AddIdempSemiring.M2.zero := by
    have hw_list : w = FreeSemigroup.ofList w.toList w.toList_ne_nil :=
      (FreeSemigroup.ofList_toList w).symm
    have hmem_all : ∀ x ∈ w.toList, g x = AddIdempSemiring.M2.zero := fun x hx ↦
      ite_eq_left_iff.mpr (fun h ↦ (h (FreeSemigroup.mem_vars.mpr hx)).elim)
    rw [hw_list]
    generalize w.toList = l, w.toList_ne_nil = hl at hmem_all
    induction l with
    | nil => exact (hl rfl).elim
    | cons x t ih =>
      cases t with
      | nil =>
        rw [← show FreeSemigroup.of x = FreeSemigroup.ofList [x] hl from rfl,
          FreeSemigroup.lift_of]
        exact hmem_all x (List.mem_cons_self ..)
      | cons y s =>
        have hmul : FreeSemigroup.ofList (x :: y :: s) hl =
            FreeSemigroup.of x * FreeSemigroup.ofList (y :: s) (List.cons_ne_nil y s) :=
          FreeSemigroup.toList_injective (by simp)
        rw [hmul, map_mul, FreeSemigroup.lift_of, hmem_all x (List.mem_cons_self ..),
          ih (List.cons_ne_nil y s) (fun z hz ↦ hmem_all z (List.mem_cons_of_mem _ hz)),
          AddIdempSemiring.M2.zero_mul]
  have hu1 : FreeSemigroup.lift g u = AddIdempSemiring.M2.one := by
    have hu_list : u = FreeSemigroup.ofList u.toList u.toList_ne_nil :=
      (FreeSemigroup.ofList_toList u).symm
    have ha_list : a ∈ u.toList := FreeSemigroup.mem_vars.mp ha
    rw [hu_list]
    generalize u.toList = l, u.toList_ne_nil = hl at ha_list
    induction l with
    | nil => exact (hl rfl).elim
    | cons x t ih =>
      cases t with
      | nil =>
        rw [← show FreeSemigroup.of x = FreeSemigroup.ofList [x] hl from rfl,
          FreeSemigroup.lift_of]
        have hxa : x = a := (List.mem_singleton.mp ha_list).symm
        subst hxa
        exact ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)
      | cons y s =>
        have hmul : FreeSemigroup.ofList (x :: y :: s) hl =
            FreeSemigroup.of x * FreeSemigroup.ofList (y :: s) (List.cons_ne_nil y s) :=
          FreeSemigroup.toList_injective (by simp)
        rw [hmul, map_mul, FreeSemigroup.lift_of]
        rcases List.mem_cons.mp ha_list with hxa | ht
        · subst hxa
          have ha1 : g a = AddIdempSemiring.M2.one :=
            ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)
          rw [ha1, AddIdempSemiring.M2.one_mul]
        · rw [ih (List.cons_ne_nil y s) ht, AddIdempSemiring.M2.mul_one]
  rw [hu1, hw0, AddIdempSemiring.M2.one_add] at hm2
  exact absurd hm2 (by decide)

private def deleteExtra (a : Fin 4) (seen : Bool) : List (Fin 4) → List (Fin 4)
  | [] => []
  | x :: xs =>
    if x = a then
      if seen then deleteExtra a true xs else x :: deleteExtra a true xs
    else x :: deleteExtra a seen xs

private lemma deleteExtra_false_ne_nil {a : Fin 4} {l : List (Fin 4)} (hl : l ≠ []) :
    deleteExtra a false l ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons x xs =>
    by_cases hxa : x = a <;> simp [deleteExtra, hxa]

private lemma deleteExtra_length_lt {a : Fin 4} {l : List (Fin 4)} (ha : 2 ≤ l.count a) :
    (deleteExtra a false l).length < l.length := by
  have h1 : ∀ (seen : Bool) (xs : List (Fin 4)),
      (deleteExtra a seen xs).length ≤ xs.length := by
    intro seen xs
    induction xs generalizing seen with
    | nil => simp [deleteExtra]
    | cons x xs ih =>
      simp only [deleteExtra]
      split_ifs
      · have := ih true; simp only [List.length_cons]; omega
      · have := ih true; simp only [List.length_cons]; omega
      · have := ih seen; simp only [List.length_cons]; omega
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.count_cons, beq_iff_eq] at ha
    by_cases hxa : x = a
    · subst hxa
      simp only [deleteExtra, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ha ⊢
      have hge1 : 1 ≤ xs.count x := by omega
      clear ha ih
      induction xs with
      | nil => simp at hge1
      | cons y ys ihy =>
        simp only [List.count_cons, beq_iff_eq] at hge1
        by_cases hyx : y = x
        · simp only [deleteExtra, hyx, ↓reduceIte, List.length_cons] at hge1 ⊢
          have := h1 true ys; omega
        · simp only [deleteExtra, hyx, ↓reduceIte, List.length_cons] at hge1 ⊢
          have := ihy (by omega); omega
    · simp only [deleteExtra, hxa, ↓reduceIte, List.length_cons] at ha ⊢
      have := ih (by omega); omega

private lemma count_deleteExtra_eq_one {a : Fin 4} {l : List (Fin 4)} (ha : a ∈ l) :
    (deleteExtra a false l).count a = 1 := by
  have htrue : ∀ xs : List (Fin 4), (deleteExtra a true xs).count a = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      by_cases hya : y = a
      · subst hya; simp [deleteExtra, ih]
      · simp [deleteExtra, hya, ih]
  induction l with
  | nil => simp at ha
  | cons y ys ih =>
    by_cases hya : y = a
    · subst hya; simp [deleteExtra, htrue]
    · simp only [deleteExtra, hya, ↓reduceIte, List.count_cons, beq_iff_eq, add_zero]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact (hya rfl).elim
      · exact ih hmem

private lemma mem_deleteExtra_iff {a x : Fin 4} {l : List (Fin 4)} :
    x ∈ deleteExtra a false l ↔ x ∈ l := by
  have htrue : ∀ xs : List (Fin 4), x ∈ deleteExtra a true xs ↔ x ∈ xs ∧ x ≠ a := by
    intro xs
    induction xs with
    | nil => simp [deleteExtra]
    | cons y ys ih =>
      by_cases hya : y = a
      · subst hya; simp [deleteExtra, ih]; omega
      · simp only [deleteExtra, hya, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hx, hne⟩)
          · exact ⟨Or.inl rfl, hya⟩
          · exact ⟨Or.inr hx, hne⟩
        · rintro ⟨rfl | hx, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hne⟩
  induction l with
  | nil => simp [deleteExtra]
  | cons y ys ih =>
    by_cases hya : y = a
    · subst hya; simp only [deleteExtra, ↓reduceIte, Bool.false_eq_true, List.mem_cons, htrue]
      constructor
      · rintro (rfl | ⟨hx, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hx
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · by_cases hxy : x = y
          · exact Or.inl hxy
          · exact Or.inr ⟨hx, hxy⟩
    · simp only [deleteExtra, hya, ↓reduceIte, List.mem_cons, ih]

private lemma evalList_deleteExtra (v : Fin 4 → abacdcSemiring) {a : Fin 4}
    (hva : v a = FlatMonoidWordSemiring.word 1 one_mem_abacdc) :
    ∀ (seen : Bool) (l : List (Fin 4)), evalList v (deleteExtra a seen l) = evalList v l := by
  intro seen l
  induction l generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [deleteExtra, evalList]
    split_ifs with hxa hseen
    · subst hxa
      rw [ih true, hva, abacdc_one_mul]
    · simp only [evalList, ih true]
    · simp only [evalList, ih seen]

private lemma evalList_filter_ne (v : Fin 4 → abacdcSemiring) {a : Fin 4}
    (hva : v a = FlatMonoidWordSemiring.word 1 one_mem_abacdc) :
    ∀ l : List (Fin 4), evalList v (l.filter (· ≠ a)) = evalList v l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp only [List.filter_cons_of_neg, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, not_false_eq_true, evalList, ih, hva, abacdc_one_mul]
    · simp only [List.filter_cons_of_pos, ne_eq, hxa, not_false_eq_true, decide_true,
        evalList, ih]

private lemma evalList_words_eq (v : Fin 4 → abacdcSemiring) (sv : Fin 4 → List (Fin 4))
    (l : List (Fin 4))
    (hvl : ∀ x ∈ l, ∃ hsx, v x = FlatMonoidWordSemiring.word (FreeMonoid.ofList (sv x)) hsx)
    (hinf : (l.map sv).flatten <:+: [0, 1, 0, 2, 3, 2]) :
    evalList v l = FlatMonoidWordSemiring.word
      (FreeMonoid.ofList (l.map sv).flatten) ⟨abacdcWord, rfl, hinf⟩ := by
  induction l with
  | nil =>
    exact FlatMonoidWordSemiring.word_inj.mpr (freeMonoid_eq_of_toList_eq (by simp))
  | cons x xs ih =>
    obtain ⟨hsx, hvx⟩ := hvl x (List.mem_cons_self ..)
    have hinf_xs : (xs.map sv).flatten <:+: [0, 1, 0, 2, 3, 2] :=
      (List.suffix_append (sv x) (xs.map sv).flatten).isInfix.trans hinf
    simp only [evalList]
    rw [hvx, ih (fun z hz ↦ hvl z (List.mem_cons_of_mem _ hz)) hinf_xs]
    have hprod : FreeMonoid.ofList (sv x) * FreeMonoid.ofList (xs.map sv).flatten =
        FreeMonoid.ofList ((x :: xs).map sv).flatten :=
      freeMonoid_eq_of_toList_eq
        (by simp only [FreeMonoid.toList_mul, List.map_cons, List.flatten_cons])
    have hmem_prod : FreeMonoid.ofList (sv x) * FreeMonoid.ofList (xs.map sv).flatten ∈
        monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := by
      rw [hprod]; exact ⟨abacdcWord, rfl, hinf⟩
    rw [FlatMonoidWordSemiring.mul_word_word_of_mem hsx ⟨abacdcWord, rfl, hinf_xs⟩ hmem_prod]
    exact FlatMonoidWordSemiring.word_inj.mpr hprod

private lemma evalList_ne_zero_infix (v : Fin 4 → abacdcSemiring) (l : List (Fin 4))
    (hne : evalList v l ≠ 0) :
    ∃ sv : Fin 4 → List (Fin 4),
      (∀ x ∈ l, ∃ hsx, v x = FlatMonoidWordSemiring.word (FreeMonoid.ofList (sv x)) hsx) ∧
      (l.map sv).flatten <:+: [0, 1, 0, 2, 3, 2] := by
  induction l with
  | nil => exact ⟨fun _ ↦ [], fun _ hx ↦ by simp at hx, by simp⟩
  | cons x xs ih =>
    simp only [evalList] at hne
    have hne_xs : evalList v xs ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
    obtain ⟨sv_t, hvt, hinf_t⟩ := ih hne_xs
    cases hvx : v x with
    | zero =>
      rw [hvx, FlatMonoidWordSemiring.zero_eq, zero_mul] at hne
      exact (hne rfl).elim
    | word sx hsx =>
      rw [hvx, evalList_words_eq v sv_t xs hvt hinf_t,
        FlatMonoidWordSemiring.mul_word_word sx (FreeMonoid.ofList (xs.map sv_t).flatten)
          hsx ⟨abacdcWord, rfl, hinf_t⟩] at hne
      split_ifs at hne with hprod
      · obtain ⟨w, hw, hinf_all⟩ := hprod
        rw [Set.mem_singleton_iff] at hw
        subst hw
        let sv : Fin 4 → List (Fin 4) := fun z ↦ if z = x then sx.toList else sv_t z
        have hmap_xs : (xs.map sv).flatten = (xs.map sv_t).flatten := by
          congr 1
          refine List.map_congr_left fun z hz ↦ ?_
          simp only [sv]
          split_ifs with hzx
          · subst hzx
            obtain ⟨_, hvz⟩ := hvt z hz
            rw [hvx] at hvz
            exact congrArg FreeMonoid.toList (FlatMonoidWordSemiring.word_inj.mp hvz)
          · rfl
        refine ⟨sv, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzt
          · refine ⟨by simpa [sv, FreeMonoid.ofList_toList] using hsx, ?_⟩
            rw [hvx]
            exact FlatMonoidWordSemiring.word_inj.mpr (freeMonoid_eq_of_toList_eq (by simp [sv]))
          · by_cases hzx : z = x
            · subst hzx
              refine ⟨by simpa [sv, FreeMonoid.ofList_toList] using hsx, ?_⟩
              rw [hvx]
              exact FlatMonoidWordSemiring.word_inj.mpr (freeMonoid_eq_of_toList_eq (by simp [sv]))
            · simp only [sv, hzx, ↓reduceIte]
              exact hvt z hzt
        · have hinf_all' : sx.toList ++ (xs.map sv_t).flatten <:+: [0, 1, 0, 2, 3, 2] :=
            hinf_all
          simpa [sv, hmap_xs] using hinf_all'
      · exact (hne rfl).elim

private lemma sum_fin4_count (l : List (Fin 4)) :
    l.count 0 + l.count 1 + l.count 2 + l.count 3 = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    fin_cases x <;> simp [← ih] <;> omega

private def singleZeroAssign (b : Fin 4) (x : Fin 4) : abacdcSemiring :=
  if x = b then FlatMonoidWordSemiring.word (FreeMonoid.of 0) (of_mem_abacdc 0)
  else FlatMonoidWordSemiring.word 1 one_mem_abacdc

private lemma zero_mul_zero_notMem_abacdc :
    FreeMonoid.of (0 : Fin 4) * FreeMonoid.of 0 ∉
      monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := by
  decide

private lemma evalList_singleZeroAssign (b : Fin 4) (l : List (Fin 4)) :
    (l.count b = 0 →
      evalList (singleZeroAssign b) l = FlatMonoidWordSemiring.word 1 one_mem_abacdc) ∧
    (l.count b = 1 →
      evalList (singleZeroAssign b) l =
        FlatMonoidWordSemiring.word (FreeMonoid.of 0) (of_mem_abacdc 0)) ∧
    (2 ≤ l.count b → evalList (singleZeroAssign b) l = 0) := by
  induction l with
  | nil =>
    exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  | cons x xs ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    by_cases hxb : x = b
    · subst hxb
      simp only [List.count_cons, beq_iff_eq, ↓reduceIte, evalList]
      have hval : singleZeroAssign x x =
          FlatMonoidWordSemiring.word (FreeMonoid.of 0) (of_mem_abacdc 0) :=
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
      rw [hval]
      refine ⟨fun h ↦ by omega, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [ih0 (by omega), abacdc_mul_one]
      · by_cases hxs1 : xs.count x = 1
        · rw [ih1 hxs1]
          exact FlatMonoidWordSemiring.mul_word_word_of_notMem
            (of_mem_abacdc 0) (of_mem_abacdc 0) zero_mul_zero_notMem_abacdc
        · rw [ih2 (by omega), mul_zero]
    · simp only [List.count_cons, beq_iff_eq, hxb, ↓reduceIte, add_zero, evalList]
      have hval : singleZeroAssign b x = FlatMonoidWordSemiring.word 1 one_mem_abacdc :=
        ite_eq_right_iff.mpr (fun h ↦ (hxb h).elim)
      rw [hval, abacdc_one_mul]
      exact ⟨ih0, ih1, ih2⟩

private lemma flatten_map_length_bound (sv : Fin 4 → List (Fin 4)) (a d : Fin 4)
    (l : List (Fin 4)) :
    l.count a * (sv a).length ≤ (l.map sv).flatten.length ∧
    l.count a * (sv a).count d ≤ (l.map sv).flatten.count d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ihlen, ihcnt⟩ := ih
    simp only [List.count_cons, beq_iff_eq, List.map_cons, List.flatten_cons,
      List.length_append, List.count_append]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega⟩
    · simp only [hxa, ↓reduceIte, add_zero]
      exact ⟨by omega, by omega⟩

private lemma flatten_map_eq_triple_of_count_three (sv : Fin 4 → List (Fin 4)) (a : Fin 4)
    (l : List (Fin 4)) (hcnt : l.count a = 3)
    (hzero : ∀ x ∈ l, x ≠ a → sv x = []) :
    (l.map sv).flatten = sv a ++ sv a ++ sv a := by
  have aux : ∀ (k : ℕ) (m : List (Fin 4)),
      m.count a = k → (∀ x ∈ m, x ≠ a → sv x = []) →
      (m.map sv).flatten = (List.replicate k (sv a)).flatten := by
    intro k
    induction k with
    | zero =>
      intro m hm hzm
      induction m with
      | nil => rfl
      | cons x xs ihm =>
        simp only [List.count_cons, beq_iff_eq] at hm
        have hxa : x ≠ a := by intro h; subst h; simp at hm
        simp only [List.map_cons, List.flatten_cons,
          hzm x (List.mem_cons_self ..) hxa, List.nil_append]
        exact ihm (by omega) (fun z hz hza ↦ hzm z (List.mem_cons_of_mem _ hz) hza)
    | succ k ihk =>
      intro m hm hzm
      induction m with
      | nil => simp at hm
      | cons x xs ihm =>
        simp only [List.count_cons, beq_iff_eq] at hm
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte] at hm
          simp only [List.map_cons, List.flatten_cons, List.replicate_succ]
          rw [ihk xs (by omega) (fun z hz hza ↦ hzm z (List.mem_cons_of_mem _ hz) hza)]
        · simp only [hxa, ↓reduceIte] at hm
          simp only [List.map_cons, List.flatten_cons,
            hzm x (List.mem_cons_self ..) hxa, List.nil_append]
          exact ihm (by omega) (fun z hz hza ↦ hzm z (List.mem_cons_of_mem _ hz) hza)
  have h3 := aux 3 l hcnt hzero
  simpa [List.replicate, List.append_assoc] using h3

private lemma eq_one_of_count_ge_three {p : FreeSemigroup (Fin 4)} {a : Fin 4}
    (hcnt : 3 ≤ p.toList.count a) (v : Fin 4 → abacdcSemiring)
    (hpv : p.toTerm.realize v ≠ 0) :
    v a = FlatMonoidWordSemiring.word 1 one_mem_abacdc := by
  rw [FreeSemigroup.realize_toTerm, lift_eq_evalList] at hpv
  obtain ⟨sv, hvs, hinf⟩ := evalList_ne_zero_infix v p.toList hpv
  have hmem_a : a ∈ p.toList := List.count_pos_iff.mp (by omega)
  obtain ⟨_, hva⟩ := hvs a hmem_a
  have hlen_inf : (p.toList.map sv).flatten.length ≤ 6 := by
    simpa using hinf.length_le
  obtain ⟨hbound_len, _⟩ := flatten_map_length_bound sv a 0 p.toList
  have hsv_le2 : (sv a).length ≤ 2 := by nlinarith
  have hsv_nil : sv a = [] := by
    rcases hsv_eq : sv a with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, rest⟩⟩⟩
    · rfl
    · exfalso
      obtain ⟨_, hbc⟩ := flatten_map_length_bound sv a d0 p.toList
      have hcnt_d0 : (sv a).count d0 = 1 := by simp [hsv_eq]
      have hcnt_inf : (p.toList.map sv).flatten.count d0 ≤
          ([0, 1, 0, 2, 3, 2] : List (Fin 4)).count d0 :=
        hinf.count_le d0
      have hmax2 : ([0, 1, 0, 2, 3, 2] : List (Fin 4)).count d0 ≤ 2 := by
        fin_cases d0 <;> decide
      nlinarith
    · exfalso
      have hsv_len2 : (sv a).length = 2 := by simp [hsv_eq]
      have hcnt3 : p.toList.count a = 3 := by nlinarith
      have hflat_len6 : (p.toList.map sv).flatten.length = 6 := by nlinarith
      have hflat_eq : (p.toList.map sv).flatten = [0, 1, 0, 2, 3, 2] := by
        obtain ⟨s, t, hst⟩ := hinf
        have hlen_st : s.length + (p.toList.map sv).flatten.length + t.length = 6 := by
          simpa [Nat.add_assoc] using congrArg List.length hst
        have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs0 ht0
        simpa using hst
      have hzero_other : ∀ x ∈ p.toList, x ≠ a → sv x = [] := by
        intro x hx hxa
        by_contra hne
        have hx_pos : 1 ≤ (sv x).length := List.length_pos_iff.mpr hne
        have hsplit_len : p.toList.count a * (sv a).length + (sv x).length ≤
            (p.toList.map sv).flatten.length := by
          generalize p.toList = l at hx
          induction l with
          | nil => simp at hx
          | cons y ys ih =>
            simp only [List.count_cons, beq_iff_eq, List.map_cons, List.flatten_cons,
              List.length_append]
            rcases List.mem_cons.mp hx with rfl | hmem_ys
            · simp only [hxa, ↓reduceIte, add_zero]
              have := (flatten_map_length_bound sv a 0 ys).1
              omega
            · by_cases hya : y = a
              · subst hya
                simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
                have := ih hmem_ys
                omega
              · simp only [hya, ↓reduceIte, add_zero]
                have := ih hmem_ys
                omega
        rw [hcnt3, hsv_len2] at hsplit_len
        omega
      have htriple := flatten_map_eq_triple_of_count_three sv a p.toList hcnt3 hzero_other
      rw [hflat_eq] at htriple
      have hsub : sv a ∈ abacdcSubwordLists :=
        mem_abacdcSubwordLists_of_infix
          (by rw [htriple, List.append_assoc]; exact (List.prefix_append _ _).isInfix)
      have hno_triple : ∀ s ∈ abacdcSubwordLists, [0, 1, 0, 2, 3, 2] ≠ s ++ s ++ s := by decide
      exact hno_triple (sv a) hsub htriple
    · simp [hsv_eq] at hsv_le2
  rw [hva]
  exact FlatMonoidWordSemiring.word_inj.mpr (freeMonoid_eq_of_toList_eq (by simp [hsv_nil]))

/-- Finite bounded-length characterization of minimal words of length at most `6` in
`M(abacdc)` (`GRY.tex:536`). -/
theorem abacdcSemiring_isMinimalWord_of_fin4 (w : FreeSemigroup (Fin 4))
    (hw_len : w.length ≤ 6)
    (h : ∀ u : FreeSemigroup (Fin 4), u.length ≤ 6 → u.vars ⊆ w.vars →
      (∀ v : Fin 4 → abacdcSemiring,
        u.toTerm.realize v + w.toTerm.realize v = w.toTerm.realize v) → u = w) :
    IsMinimalWord abacdcSemiring w := by
  intro u hle
  have hvars : u.vars ⊆ w.vars := vars_subset_of_abacdc_absorb hle
  have habsorb (v : Fin 4 → abacdcSemiring) :
      u.toTerm.realize v + w.toTerm.realize v = w.toTerm.realize v := by
    simpa [AddIdempSemiring.realize_addTerm] using hle v
  have hw_nz_eq (v : Fin 4 → abacdcSemiring) (hwv : w.toTerm.realize v ≠ 0) :
      u.toTerm.realize v = w.toTerm.realize v := by
    by_contra hne
    have h0 := habsorb v
    rw [FlatMonoidWordSemiring.add_eq_of_ne hne] at h0
    exact hwv h0.symm
  have hcnt_le (a : Fin 4) : u.toList.count a ≤ w.toList.count a := by
    by_cases ha_w : a ∈ w.vars
    · have ha_cnt_pos : 1 ≤ w.toList.count a :=
        List.count_pos_iff.mpr (FreeSemigroup.mem_vars.mp ha_w)
      by_cases hw1 : w.toList.count a = 1
      · have hw_eval : w.toTerm.realize (singleZeroAssign a) =
            FlatMonoidWordSemiring.word (FreeMonoid.of 0) (of_mem_abacdc 0) := by
          rw [FreeSemigroup.realize_toTerm, lift_eq_evalList]
          exact (evalList_singleZeroAssign a w.toList).2.1 hw1
        have hu_eval : u.toTerm.realize (singleZeroAssign a) =
            FlatMonoidWordSemiring.word (FreeMonoid.of 0) (of_mem_abacdc 0) :=
          (hw_nz_eq (singleZeroAssign a)
            (by rw [hw_eval]; exact FlatMonoidWordSemiring.word_ne_zero _ _)).trans hw_eval
        rw [FreeSemigroup.realize_toTerm, lift_eq_evalList] at hu_eval
        obtain ⟨hu0, _, hu2⟩ := evalList_singleZeroAssign a u.toList
        by_cases huc0 : u.toList.count a = 0
        · have h1 := hu0 huc0
          rw [hu_eval] at h1
          exact absurd
            (congrArg FreeMonoid.toList (FlatMonoidWordSemiring.word_inj.mp h1)) (by simp)
        · by_cases huc2 : 2 ≤ u.toList.count a
          · have h0 := hu2 huc2
            rw [hu_eval] at h0
            exact absurd h0 (FlatMonoidWordSemiring.word_ne_zero _ _)
          · omega
      · have hw_ge2 : 2 ≤ w.toList.count a := by omega
        have hu_le2 : u.toList.count a ≤ 2 := by
          by_contra hgt2
          have hu_ge3 : 3 ≤ u.toList.count a := by omega
          let w' := FreeSemigroup.ofList (deleteExtra a false w.toList)
            (deleteExtra_false_ne_nil w.toList_ne_nil)
          have hw'_lt : w'.length < w.length := by
            rw [FreeSemigroup.length_ofList]
            exact deleteExtra_length_lt hw_ge2
          have hw'_vars : w'.vars ⊆ w.vars := by
            intro z hz
            rw [FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList, mem_deleteExtra_iff] at hz
            exact FreeSemigroup.mem_vars.mpr hz
          have hw'_abs (v : Fin 4 → abacdcSemiring) :
              w'.toTerm.realize v + w.toTerm.realize v = w.toTerm.realize v := by
            by_cases hwv : w.toTerm.realize v = 0
            · rw [hwv]
              cases hw'v : w'.toTerm.realize v with
              | zero => rfl
              | word s hs =>
                exact FlatMonoidWordSemiring.add_eq_of_ne
                  (FlatMonoidWordSemiring.word_ne_zero s hs)
            · have huv : u.toTerm.realize v ≠ 0 := by rw [hw_nz_eq v hwv]; exact hwv
              have hva := eq_one_of_count_ge_three hu_ge3 v huv
              rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm,
                lift_eq_evalList, lift_eq_evalList]
              have hdel : evalList v w'.toList = evalList v w.toList := by
                simpa [w'] using evalList_deleteExtra v hva false w.toList
              rw [hdel]
              exact AddIdempSemiring.add_self _
          have hpw : w' = w := h w' (by omega) hw'_vars hw'_abs
          have hlen_eq : w'.length = w.length := congrArg FreeSemigroup.length hpw
          omega
        omega
    · have ha_u : a ∉ u.vars := fun hmem ↦ ha_w (hvars hmem)
      have huc0 : u.toList.count a = 0 :=
        List.count_eq_zero.mpr (fun hmem ↦ ha_u (FreeSemigroup.mem_vars.mpr hmem))
      omega
  have hu_len : u.length ≤ 6 := by
    have hsum_u := sum_fin4_count u.toList
    have hsum_w := sum_fin4_count w.toList
    have h0 := hcnt_le 0
    have h1 := hcnt_le 1
    have h2 := hcnt_le 2
    have h3 := hcnt_le 3
    have hw_to : w.toList.length = w.length := rfl
    have hu_to : u.toList.length = u.length := rfl
    omega
  exact h u hu_len hvars habsorb

end AbacdcSemiring

end Papers.arxiv_2601_07116
