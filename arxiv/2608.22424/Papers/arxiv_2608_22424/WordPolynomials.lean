module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Basic.Nontrivial.Defs

import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

/-!
# Univariate Word Polynomials and Free Monoid Affine Completeness

This module formalizes univariate word polynomials $w_0 x w_1 x \cdots x w_n$ on free monoids
`List α` under concatenation (`++`) and proves the Arnold–Cégielski–Guessarian affine-completeness
theorem (`[acg22]`) used in Section 3.2 of Patrick Cégielski and
Irène Guessarian, *Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1`.

## Main declarations

- `Papers.arxiv_2608_22424.IsAppendCong`: binary equivalence relations on `List α` compatible
  with word concatenation `++`.
- `Papers.arxiv_2608_22424.IsAppendPreorder`: reflexive, transitive binary relations on `List α`
  compatible with word concatenation `++`.
- `Papers.arxiv_2608_22424.evalWordPoly`: evaluation of a univariate word polynomial
  $w_0 x w_1 x \cdots x w_n$ on `List α`.
- `Papers.arxiv_2608_22424.IsWordPolynomial`: functions `List α → List α` represented by
  univariate word polynomials, together with stable-preorder and congruence preservation
  (`IsWordPolynomial.preserves_appendPreorder`, `IsWordPolynomial.preserves_appendCong`).
- `Papers.arxiv_2608_22424.isWordPolynomial_of_preserves_appendCong`: the
  Arnold–Cégielski–Guessarian theorem (`[acg22]`) showing that over any alphabet `α` with
  `[Nontrivial α]`, every `++`-congruence-preserving map `List α → List α` is a word polynomial.
- `Papers.arxiv_2608_22424.preserves_appendCong_iff_preserves_appendPreorder`: equivalence
  between `++`-congruence preservation and `++`-stable preorder preservation on `List α` when
  `[Nontrivial α]`.

## Source correspondence

- Theorem `\label{th:freeMLat}` item 1 (`FuturTCSrevArxiv.tex`, lines 1015–1031, citing `[acg22]`):
  `isWordPolynomial_of_preserves_appendCong`,
  `preserves_appendCong_iff_preserves_appendPreorder`,
  `IsWordPolynomial.preserves_appendPreorder`,
  `IsWordPolynomial.preserves_appendCong`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22424

/-! ### Concatenation congruences, stable preorders, and word polynomials -/

section WordPoly

variable {α : Type*}

/-- A binary relation on `List α` is a concatenation congruence if it is an equivalence relation
compatible with `++` in both arguments. -/
def IsAppendCong (r : List α → List α → Prop) : Prop :=
  Equivalence r ∧ ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂)

theorem isAppendCong_def (r : List α → List α → Prop) :
    IsAppendCong r =
      (Equivalence r ∧
        ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂)) := by rfl

@[simp, grind =]
theorem isAppendCong_iff {r : List α → List α → Prop} :
    IsAppendCong r ↔
      Equivalence r ∧
        ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂) := by rfl

/-- A binary relation on `List α` is a concatenation-stable preorder if it is reflexive,
transitive, and compatible with `++` in both arguments. -/
def IsAppendPreorder (r : List α → List α → Prop) : Prop :=
  (∀ u, r u u) ∧ (∀ ⦃u v w⦄, r u v → r v w → r u w) ∧
    ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂)

theorem isAppendPreorder_def (r : List α → List α → Prop) :
    IsAppendPreorder r =
      ((∀ u, r u u) ∧ (∀ ⦃u v w⦄, r u v → r v w → r u w) ∧
        ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂)) := by rfl

@[simp, grind =]
theorem isAppendPreorder_iff {r : List α → List α → Prop} :
    IsAppendPreorder r ↔
      (∀ u, r u u) ∧ (∀ ⦃u v w⦄, r u v → r v w → r u w) ∧
        ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂) := by rfl

/-- Every concatenation congruence on `List α` is a concatenation-stable preorder. -/
theorem IsAppendCong.isAppendPreorder {r : List α → List α → Prop} (hr : IsAppendCong r) :
    IsAppendPreorder r :=
  ⟨hr.1.refl, fun {_ _ _} h₁ h₂ ↦ hr.1.trans h₁ h₂, hr.2⟩

/-- Evaluate the univariate word polynomial $w_0 x w_1 x \cdots x w_n$ on `List α` with leading
constant word `w₀` and trailing coefficient list `ws = [w₁, …, wₙ]`. -/
def evalWordPoly (w₀ : List α) : List (List α) → List α → List α
  | [], _ => w₀
  | w :: ws, x => w₀ ++ x ++ evalWordPoly w ws x

theorem evalWordPoly_def (w₀ : List α) (ws : List (List α)) (x : List α) :
    evalWordPoly w₀ ws x =
      match ws with
      | [] => w₀
      | w :: ws' => w₀ ++ x ++ evalWordPoly w ws' x := by cases ws <;> rfl

@[simp, grind =]
theorem evalWordPoly_nil (w₀ x : List α) : evalWordPoly w₀ [] x = w₀ := by rfl

@[simp, grind =]
theorem evalWordPoly_cons (w₀ w : List α) (ws : List (List α)) (x : List α) :
    evalWordPoly w₀ (w :: ws) x = w₀ ++ x ++ evalWordPoly w ws x := by rfl

theorem evalWordPoly_singleton (w₀ w₁ x : List α) :
    evalWordPoly w₀ [w₁] x = w₀ ++ x ++ w₁ := by rfl

/-- Appending coefficient blocks corresponds to concatenating word polynomial evaluations separated
by `x`. -/
@[simp]
theorem evalWordPoly_append (w₀ : List α) (ws₁ : List (List α)) (v₀ : List α)
    (ws₂ : List (List α)) (x : List α) :
    evalWordPoly w₀ (ws₁ ++ v₀ :: ws₂) x =
      evalWordPoly w₀ ws₁ x ++ x ++ evalWordPoly v₀ ws₂ x := by
  induction ws₁ generalizing w₀ with
  | nil => simp
  | cons w ws₁ ih => simp [ih w, List.append_assoc]

/-- Exact length formula for `evalWordPoly w₀ ws x`: the sum of the lengths of all coefficient
words plus `ws.length * x.length`. -/
theorem length_evalWordPoly (w₀ : List α) (ws : List (List α)) (x : List α) :
    (evalWordPoly w₀ ws x).length =
      w₀.length + (ws.map List.length).sum + ws.length * x.length := by
  induction ws generalizing w₀ with
  | nil => simp
  | cons w ws ih =>
    simp only [evalWordPoly_cons, List.length_append, ih w, List.map_cons, List.sum_cons,
      List.length_cons, Nat.add_one_mul]
    omega

/-- The leading coefficient `w₀` has length bounded by `(evalWordPoly w₀ ws x).length`. -/
theorem length_left_le_length_evalWordPoly (w₀ : List α) (ws : List (List α)) (x : List α) :
    w₀.length ≤ (evalWordPoly w₀ ws x).length := by
  rw [length_evalWordPoly]
  omega

/-- Every coefficient `w ∈ ws` has length bounded by `(evalWordPoly w₀ ws x).length`. -/
theorem length_mem_le_length_evalWordPoly {w₀ w : List α} {ws : List (List α)}
    (hw : w ∈ ws) (x : List α) :
    w.length ≤ (evalWordPoly w₀ ws x).length := by
  induction ws generalizing w₀ with
  | nil => cases hw
  | cons w' ws ih =>
    simp only [evalWordPoly_cons, List.length_append]
    rcases List.mem_cons.mp hw with rfl | hw'
    · have h := length_left_le_length_evalWordPoly w ws x
      omega
    · have h := ih (w₀ := w') hw'
      omega

/-- Evaluation of any univariate word polynomial preserves every reflexive, `++`-compatible binary
relation on `List α`. -/
theorem evalWordPoly_rel {r : List α → List α → Prop}
    (hrefl : ∀ u, r u u)
    (happ : ∀ ⦃u₁ u₂ v₁ v₂ : List α⦄, r u₁ u₂ → r v₁ v₂ → r (u₁ ++ v₁) (u₂ ++ v₂))
    (w₀ : List α) (ws : List (List α)) {x y : List α} (hxy : r x y) :
    r (evalWordPoly w₀ ws x) (evalWordPoly w₀ ws y) := by
  induction ws generalizing w₀ with
  | nil => exact hrefl w₀
  | cons w ws ih =>
    simp only [evalWordPoly_cons]
    exact happ (happ (hrefl w₀) hxy) (ih w)

/-- A map `f : List α → List α` is a univariate word polynomial if it agrees everywhere with
`evalWordPoly w₀ ws` for some coefficient words `w₀` and `ws`. -/
def IsWordPolynomial (f : List α → List α) : Prop :=
  ∃ (w₀ : List α) (ws : List (List α)), ∀ x : List α, f x = evalWordPoly w₀ ws x

theorem isWordPolynomial_def (f : List α → List α) :
    IsWordPolynomial f =
      ∃ (w₀ : List α) (ws : List (List α)), ∀ x : List α, f x = evalWordPoly w₀ ws x := by rfl

@[simp, grind =]
theorem isWordPolynomial_iff {f : List α → List α} :
    IsWordPolynomial f ↔
      ∃ (w₀ : List α) (ws : List (List α)), ∀ x : List α, f x = evalWordPoly w₀ ws x := by rfl

/-- Every word polynomial `evalWordPoly w₀ ws` satisfies `IsWordPolynomial`. -/
theorem isWordPolynomial_evalWordPoly (w₀ : List α) (ws : List (List α)) :
    IsWordPolynomial (evalWordPoly w₀ ws) := ⟨w₀, ws, fun _ ↦ rfl⟩

/-- Every univariate word polynomial preserves all concatenation-stable preorders on `List α`. -/
theorem IsWordPolynomial.preserves_appendPreorder {f : List α → List α}
    (hf : IsWordPolynomial f) {r : List α → List α → Prop} (hr : IsAppendPreorder r)
    {x y : List α} (hxy : r x y) : r (f x) (f y) := by
  rcases hf with ⟨w₀, ws, hfeq⟩
  rw [hfeq x, hfeq y]
  exact evalWordPoly_rel hr.1 hr.2.2 w₀ ws hxy

/-- Every univariate word polynomial preserves all concatenation congruences on `List α`. -/
theorem IsWordPolynomial.preserves_appendCong {f : List α → List α}
    (hf : IsWordPolynomial f) {r : List α → List α → Prop} (hr : IsAppendCong r)
    {x y : List α} (hxy : r x y) : r (f x) (f y) :=
  hf.preserves_appendPreorder hr.isAppendPreorder hxy

end WordPoly

/-! ### Unbordered marker words and zero-overlap lemmas -/

section MarkerWords

variable {α : Type*}

/-- Unbordered marker word `a² b^k a b²` of length `k + 5` used to separate and substitute formal
indeterminates in free monoids with at least two distinct letters `a ≠ b`. -/
def markerWord (a b : α) (k : ℕ) : List α :=
  [a, a] ++ List.replicate k b ++ [a, b, b]

theorem markerWord_def (a b : α) (k : ℕ) :
    markerWord a b k = [a, a] ++ List.replicate k b ++ [a, b, b] := by rfl

@[simp]
theorem length_markerWord (a b : α) (k : ℕ) : (markerWord a b k).length = k + 5 := by
  simp [markerWord]

private lemma getElem?_eq_of_isPrefix {u w : List α} (h : u <+: w) {i : ℕ} (hi : i < u.length) :
    w[i]? = some u[i] := by
  rcases h with ⟨r, rfl⟩; rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private lemma markerWord_getElem_zero (a b : α) (k : ℕ) :
    (markerWord a b k)[0]'(by simp) = a := by simp [markerWord]

private lemma markerWord_getElem_one (a b : α) (k : ℕ) :
    (markerWord a b k)[1]'(by simp) = a := by simp [markerWord]

private lemma markerWord_getElem_mid (a b : α) {k j : ℕ} (hj : j < k) :
    (markerWord a b k)[j + 2]'(by simp; omega) = b := by simp [markerWord, hj]

private lemma markerWord_getElem_mid_of_idx (a b : α) {k t : ℕ} (ht1 : 2 ≤ t) (ht2 : t < k + 2) :
    (markerWord a b k)[t]'(by simp; omega) = b := by
  have heq : (markerWord a b k)[t]'(by simp; omega) =
      (markerWord a b k)[(t - 2) + 2]'(by simp; omega) := by congr 1; omega
  exact heq.trans (markerWord_getElem_mid a b (by omega))

private lemma markerWord_getElem_after (a b : α) (k : ℕ) :
    (markerWord a b k)[k + 2]'(by simp) = a := by simp [markerWord]

private lemma markerWord_getElem_penult (a b : α) (k : ℕ) :
    (markerWord a b k)[k + 3]'(by simp) = b := by simp [markerWord]

private lemma markerWord_getElem_last (a b : α) (k : ℕ) :
    (markerWord a b k)[k + 4]'(by simp) = b := by simp [markerWord]

private lemma getElem?_append_left_eq {u R : List α} {i : ℕ} (hi : i < u.length) :
    (u ++ R)[i]? = some u[i] := by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

/-- Zero-overlap lemma for `markerWord`: for `a ≠ b` and `m ≥ 1`, if `markerWord a b k`
starts inside `markerWord a b m` at offset `t < m + 5`, then `t = 0` and `k = m`. -/
private lemma markerWord_overlap_prefix {a b : α} (hab : a ≠ b) {k m t : ℕ}
    (hm : 1 ≤ m) (ht : t < m + 5) {R : List α}
    (hpref : markerWord a b k <+: List.drop t (markerWord a b m ++ R)) :
    t = 0 ∧ k = m := by
  have hget0 : (markerWord a b m ++ R)[t]? = some a := by
    have h0 := getElem?_eq_of_isPrefix hpref (i := 0) (by simp)
    rwa [List.getElem?_drop, Nat.add_zero, markerWord_getElem_zero] at h0
  have hget1 : (markerWord a b m ++ R)[t + 1]? = some a := by
    have h1 := getElem?_eq_of_isPrefix hpref (i := 1) (by simp)
    rwa [List.getElem?_drop, markerWord_getElem_one] at h1
  have ht0 : t = 0 := by
    by_contra ht_ne
    by_cases ht1 : t = 1
    · subst ht1
      rw [getElem?_append_left_eq (by simp), markerWord_getElem_mid a b (j := 0) hm] at hget1
      exact hab (Option.some.inj hget1).symm
    · by_cases htm : t ≤ m + 1
      · rw [getElem?_append_left_eq (by simp; omega),
          markerWord_getElem_mid_of_idx a b (by omega) (by omega)] at hget0
        exact hab (Option.some.inj hget0).symm
      · by_cases htm2 : t = m + 2
        · subst htm2
          rw [getElem?_append_left_eq (by simp), markerWord_getElem_penult] at hget1
          exact hab (Option.some.inj hget1).symm
        · by_cases htm3 : t = m + 3
          · subst htm3
            rw [getElem?_append_left_eq (by simp), markerWord_getElem_penult] at hget0
            exact hab (Option.some.inj hget0).symm
          · have htm4 : t = m + 4 := by omega
            subst htm4
            rw [getElem?_append_left_eq (by simp), markerWord_getElem_last] at hget0
            exact hab (Option.some.inj hget0).symm
  subst ht0
  simp only [List.drop_zero] at hpref
  refine ⟨rfl, ?_⟩
  by_contra hkm
  rcases Nat.lt_or_gt_of_ne hkm with hlt | hgt
  · have hka : (markerWord a b m ++ R)[k + 2]? = some a := by
      have h := getElem?_eq_of_isPrefix hpref (i := k + 2) (by simp)
      rwa [markerWord_getElem_after] at h
    rw [getElem?_append_left_eq (by simp; omega), markerWord_getElem_mid a b hlt] at hka
    exact hab (Option.some.inj hka).symm
  · have hma : (markerWord a b m ++ R)[m + 2]? = some b := by
      have h := getElem?_eq_of_isPrefix hpref (i := m + 2) (by simp; omega)
      rwa [markerWord_getElem_mid a b hgt] at h
    rw [getElem?_append_left_eq (by simp), markerWord_getElem_after] at hma
    exact hab (Option.some.inj hma)

private lemma markerWord_overlap_eq_of_le {a b : α} (hab : a ≠ b) {k m : ℕ}
    (hm : 1 ≤ m) {L₁ R₁ L₂ R₂ : List α}
    (heq : L₁ ++ markerWord a b m ++ R₁ = L₂ ++ markerWord a b k ++ R₂)
    (hle : L₁.length ≤ L₂.length)
    (h2 : L₂.length < L₁.length + (markerWord a b m).length) :
    L₁ = L₂ ∧ k = m ∧ R₁ = R₂ := by
  have hdrop : List.drop L₁.length (L₁ ++ (markerWord a b m ++ R₁)) =
      List.drop L₁.length (L₂ ++ (markerWord a b k ++ R₂)) := by
    simpa only [List.append_assoc] using congrArg (List.drop L₁.length) heq
  rw [List.drop_left, List.drop_append_of_le_length hle] at hdrop
  have hpref : markerWord a b k <+:
      List.drop (L₂.length - L₁.length) (markerWord a b m ++ R₁) := by
    have hd2 := congrArg (List.drop (List.drop L₁.length L₂).length) hdrop
    rw [List.drop_left, List.length_drop] at hd2
    exact ⟨R₂, hd2.symm⟩
  have ht : L₂.length - L₁.length < m + 5 := by rw [length_markerWord] at h2; omega
  obtain ⟨ht0, rfl⟩ := markerWord_overlap_prefix hab hm ht hpref
  obtain ⟨hL, hMR⟩ := List.append_inj (by simpa only [List.append_assoc] using heq) (by omega)
  exact ⟨hL, rfl, (List.append_inj hMR rfl).2⟩

/-- Symmetrized non-overlap of two occurrences of `markerWord` inside the same word. -/
private lemma markerWord_overlap_eq {a b : α} (hab : a ≠ b) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) {L₁ R₁ L₂ R₂ : List α}
    (heq : L₁ ++ markerWord a b m ++ R₁ = L₂ ++ markerWord a b k ++ R₂)
    (h1 : L₁.length < L₂.length + (markerWord a b k).length)
    (h2 : L₂.length < L₁.length + (markerWord a b m).length) :
    L₁ = L₂ ∧ k = m ∧ R₁ = R₂ := by
  rcases le_or_gt L₁.length L₂.length with hle | hgt
  · exact markerWord_overlap_eq_of_le hab hm heq hle h2
  · obtain ⟨hL, hmk, hR⟩ :=
      markerWord_overlap_eq_of_le hab hk heq.symm (Nat.le_of_lt hgt) h1
    exact ⟨hL.symm, hmk.symm, hR.symm⟩

private lemma not_infix_of_lt_length {u w : List α} (hlt : w.length < u.length) :
    ¬ u <:+: w := fun hinf ↦ Nat.not_le_of_gt hlt hinf.length_le

private lemma split_append_of_le_length {A B C D : List α}
    (heq : A ++ B = C ++ D) (hle : A.length ≤ C.length) :
    ∃ M : List α, C = A ++ M ∧ B = M ++ D := by
  rcases List.append_eq_append_iff.mp heq with ⟨M, hC, hB⟩ | ⟨M, hA, _⟩
  · exact ⟨M, hC, hB⟩
  · have hlen : A.length = C.length + M.length := by
      simpa only [List.length_append] using congrArg List.length hA
    have hM0 : M = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hM0; simp only [List.append_nil] at hA; subst hA
    exact ⟨[], by simp, by simpa using List.append_cancel_left heq⟩

/-- Every word `W` decomposes into `u`-free segments for any nonempty word `u`. -/
private lemma exists_uFree_decomp {u : List α} (hu : 0 < u.length) :
    ∀ W : List α, ∃ (w₀ : List α) (ws : List (List α)),
      W = evalWordPoly w₀ ws u ∧ ¬ u <:+: w₀ ∧ ∀ w ∈ ws, ¬ u <:+: w := by
  intro W
  induction hlen : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hinf : u <:+: W
    · have hex : ∃ p ≤ W.length, ∃ R, W.drop p = u ++ R := by
        rcases hinf with ⟨L, R, rfl⟩
        exact ⟨L.length, by simp [List.length_append], R, by rw [List.append_assoc, List.drop_left]⟩
      classical
      let p₀ := Nat.find hex
      rcases Nat.find_spec hex with ⟨hp₀_le, R, hdrop⟩
      have hW_eq : W = W.take p₀ ++ u ++ R := by
        rw [List.append_assoc, ← hdrop, List.take_append_drop]
      have hno_u_take : ¬ u <:+: W.take p₀ := by
        rintro ⟨L₁, R₁, htake⟩
        have hlen_take : (W.take p₀).length = p₀ := List.length_take_of_le hp₀_le
        have hL₁_lt : L₁.length < p₀ := by
          have h := congrArg List.length htake.symm
          simp only [List.length_append, hlen_take] at h; omega
        have hW_eq' : W = L₁ ++ (u ++ (R₁ ++ u ++ R)) := by
          rw [hW_eq, ← htake]; simp [List.append_assoc]
        exact Nat.find_min hex hL₁_lt
          ⟨by omega, R₁ ++ u ++ R, by rw [hW_eq', List.drop_left]⟩
      have hR_lt : R.length < n := by
        have h := congrArg List.length hW_eq
        simp only [List.length_append] at h; omega
      obtain ⟨v₀, vs, hR_decomp, hv₀, hvs⟩ := ih R.length hR_lt R rfl
      refine ⟨W.take p₀, v₀ :: vs, ?_, hno_u_take, ?_⟩
      · rw [evalWordPoly_cons, ← hR_decomp]; exact hW_eq
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hv₀
        · exact hvs w hw'
    · exact ⟨W, [], rfl, hinf, fun _ hw ↦ False.elim (List.not_mem_nil hw)⟩

/-- Any occurrence of `markerWord a b k` (`k ≠ m`) inside `evalWordPoly w₀ ws (markerWord a b m)`
must lie wholly inside `w₀` or one of the coefficients `w ∈ ws`. -/
private lemma markerWord_not_infix_evalWordPoly {a b : α} (hab : a ≠ b) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : k ≠ m) {w₀ : List α} {ws : List (List α)}
    (hw₀ : ¬ markerWord a b k <:+: w₀) (hws : ∀ w ∈ ws, ¬ markerWord a b k <:+: w) :
    ¬ markerWord a b k <:+: evalWordPoly w₀ ws (markerWord a b m) := by
  induction ws generalizing w₀ with
  | nil => exact hw₀
  | cons w₁ ws ih =>
    rintro ⟨L, R, heq⟩
    simp only [evalWordPoly_cons] at heq
    have h1 : ¬ L.length + (markerWord a b k).length ≤ w₀.length := by
      intro hle
      obtain ⟨M, hw₀_eq, _⟩ := split_append_of_le_length
        (A := L ++ markerWord a b k) (B := R)
        (C := w₀) (D := markerWord a b m ++ evalWordPoly w₁ ws (markerWord a b m))
        (by simpa only [List.append_assoc] using heq)
        (by simpa only [List.length_append] using hle)
      exact hw₀ ⟨L, M, hw₀_eq.symm⟩
    by_cases h2 : w₀.length + (markerWord a b m).length ≤ L.length
    · obtain ⟨M, _, hrest⟩ := split_append_of_le_length
        (A := w₀ ++ markerWord a b m) (B := evalWordPoly w₁ ws (markerWord a b m))
        (C := L) (D := markerWord a b k ++ R)
        (by simpa only [List.append_assoc] using heq.symm)
        (by simpa only [List.length_append] using h2)
      exact ih (hws w₁ List.mem_cons_self) (fun w hw ↦ hws w (List.mem_cons_of_mem _ hw))
        ⟨M, R, by simpa only [List.append_assoc] using hrest.symm⟩
    · exact hkm (markerWord_overlap_eq hab hm hk heq (by omega) (by omega)).2.1.symm

/-- Uniqueness of `u`-free polynomial decomposition for `u = markerWord a b m` (`m ≥ 1`). -/
private lemma uFree_decomp_unique {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m) :
    ∀ {w₀ v₀ : List α} {ws vs : List (List α)},
      ¬ markerWord a b m <:+: w₀ → (∀ w ∈ ws, ¬ markerWord a b m <:+: w) →
      ¬ markerWord a b m <:+: v₀ → (∀ v ∈ vs, ¬ markerWord a b m <:+: v) →
      evalWordPoly w₀ ws (markerWord a b m) = evalWordPoly v₀ vs (markerWord a b m) →
      w₀ = v₀ ∧ ws = vs := by
  intro w₀ v₀ ws
  induction ws generalizing w₀ v₀ with
  | nil =>
    intro vs hw₀ _ _ _ heq
    cases vs with
    | nil => exact ⟨heq, rfl⟩
    | cons v₁ vs =>
      simp only [evalWordPoly_nil, evalWordPoly_cons] at heq
      exact False.elim (hw₀ ⟨v₀, evalWordPoly v₁ vs (markerWord a b m), heq.symm⟩)
  | cons w₁ ws ih =>
    intro vs hw₀ hws hv₀ hvs heq
    cases vs with
    | nil =>
      simp only [evalWordPoly_cons, evalWordPoly_nil] at heq
      exact False.elim (hv₀ ⟨w₀, evalWordPoly w₁ ws (markerWord a b m), heq⟩)
    | cons v₁ vs =>
      simp only [evalWordPoly_cons] at heq
      have h1 : ¬ v₀.length + (markerWord a b m).length ≤ w₀.length := fun hle ↦ by
        obtain ⟨M, hw₀_eq, _⟩ := split_append_of_le_length
          (A := v₀ ++ markerWord a b m) (B := evalWordPoly v₁ vs (markerWord a b m))
          (C := w₀) (D := markerWord a b m ++ evalWordPoly w₁ ws (markerWord a b m))
          (by simpa only [List.append_assoc] using heq.symm)
          (by simpa only [List.length_append] using hle)
        exact hw₀ ⟨v₀, M, hw₀_eq.symm⟩
      have h2 : ¬ w₀.length + (markerWord a b m).length ≤ v₀.length := fun hle ↦ by
        obtain ⟨M, hv₀_eq, _⟩ := split_append_of_le_length
          (A := w₀ ++ markerWord a b m) (B := evalWordPoly w₁ ws (markerWord a b m))
          (C := v₀) (D := markerWord a b m ++ evalWordPoly v₁ vs (markerWord a b m))
          (by simpa only [List.append_assoc] using heq)
          (by simpa only [List.length_append] using hle)
        exact hv₀ ⟨w₀, M, hv₀_eq.symm⟩
      obtain ⟨hwv₀, _, hrest⟩ := markerWord_overlap_eq hab hm hm heq (by omega) (by omega)
      obtain ⟨hwv₁, hwvs⟩ := ih (hws w₁ List.mem_cons_self)
        (fun w hw ↦ hws w (List.mem_cons_of_mem _ hw))
        (hvs v₁ List.mem_cons_self) (fun v hv ↦ hvs v (List.mem_cons_of_mem _ hv)) hrest
      exact ⟨hwv₀, by rw [hwv₁, hwvs]⟩

/-- One-step replacement of an occurrence of `u` by `y` inside a word. -/
private def StepReplace (u y W₁ W₂ : List α) : Prop :=
  ∃ L R : List α, W₁ = L ++ u ++ R ∧ W₂ = L ++ y ++ R

private lemma stepReplace_length_lt {u y W₁ W₂ : List α} (hy : y.length < u.length)
    (hs : StepReplace u y W₁ W₂) : W₂.length < W₁.length := by
  rcases hs with ⟨L, R, rfl, rfl⟩
  simp only [List.length_append]; omega

private lemma not_stepReplace_iff {u y W : List α} :
    (∀ W', ¬ StepReplace u y W W') ↔ ¬ u <:+: W :=
  ⟨fun h ⟨L, R, hW⟩ ↦ h (L ++ y ++ R) ⟨L, R, hW.symm, rfl⟩,
    fun h _ ⟨L, R, hW, _⟩ ↦ h ⟨L, R, hW.symm⟩⟩

private lemma stepReplace_append_left {u y W₁ W₂ : List α} (Z : List α)
    (hs : StepReplace u y W₁ W₂) : StepReplace u y (Z ++ W₁) (Z ++ W₂) := by
  rcases hs with ⟨L, R, rfl, rfl⟩
  exact ⟨Z ++ L, R, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private lemma stepReplace_append_right {u y W₁ W₂ : List α} (Z : List α)
    (hs : StepReplace u y W₁ W₂) : StepReplace u y (W₁ ++ Z) (W₂ ++ Z) := by
  rcases hs with ⟨L, R, rfl, rfl⟩
  exact ⟨L, R ++ Z, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private lemma reflTransGen_stepReplace_append {u y u₁ u₂ v₁ v₂ : List α}
    (hu : Relation.ReflTransGen (StepReplace u y) u₁ u₂)
    (hv : Relation.ReflTransGen (StepReplace u y) v₁ v₂) :
    Relation.ReflTransGen (StepReplace u y) (u₁ ++ v₁) (u₂ ++ v₂) := by
  have h1 : Relation.ReflTransGen (StepReplace u y) (u₁ ++ v₁) (u₂ ++ v₁) := by
    induction hu with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (stepReplace_append_right v₁ hstep)
  have h2 : Relation.ReflTransGen (StepReplace u y) (u₂ ++ v₁) (u₂ ++ v₂) := by
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (stepReplace_append_left u₂ hstep)
  exact h1.trans h2

/-- Diamond property of `StepReplace (markerWord a b m) y` when `m ≥ 1`. -/
private lemma stepReplace_diamond {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    {y W W₁ W₂ : List α} (h1 : StepReplace (markerWord a b m) y W W₁)
    (h2 : StepReplace (markerWord a b m) y W W₂) :
    W₁ = W₂ ∨ ∃ W₃, StepReplace (markerWord a b m) y W₁ W₃ ∧
      StepReplace (markerWord a b m) y W₂ W₃ := by
  rcases h1 with ⟨L₁, R₁, hW1, rfl⟩
  rcases h2 with ⟨L₂, R₂, hW2, rfl⟩
  have heq : L₁ ++ markerWord a b m ++ R₁ = L₂ ++ markerWord a b m ++ R₂ := hW1.symm.trans hW2
  by_cases hc1 : L₁.length + (markerWord a b m).length ≤ L₂.length
  · obtain ⟨M, hL₂, hR₁⟩ := split_append_of_le_length
      (A := L₁ ++ markerWord a b m) (B := R₁) (C := L₂) (D := markerWord a b m ++ R₂)
      (by simpa only [List.append_assoc] using heq)
      (by simpa only [List.length_append] using hc1)
    exact Or.inr ⟨L₁ ++ y ++ M ++ y ++ R₂,
      ⟨L₁ ++ y ++ M, R₂, by rw [hR₁]; simp [List.append_assoc], rfl⟩,
      ⟨L₁, M ++ y ++ R₂, by rw [hL₂]; simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  · by_cases hc2 : L₂.length + (markerWord a b m).length ≤ L₁.length
    · obtain ⟨M, hL₁, hR₂⟩ := split_append_of_le_length
        (A := L₂ ++ markerWord a b m) (B := R₂) (C := L₁) (D := markerWord a b m ++ R₁)
        (by simpa only [List.append_assoc] using heq.symm)
        (by simpa only [List.length_append] using hc2)
      exact Or.inr ⟨L₂ ++ y ++ M ++ y ++ R₁,
        ⟨L₂, M ++ y ++ R₁, by rw [hL₁]; simp [List.append_assoc], by simp [List.append_assoc]⟩,
        ⟨L₂ ++ y ++ M, R₁, by rw [hR₂]; simp [List.append_assoc], rfl⟩⟩
    · obtain ⟨rfl, _, rfl⟩ := markerWord_overlap_eq hab hm hm heq (by omega) (by omega)
      exact Or.inl rfl

/-- Existence of a `StepReplace u y`-normal form when `y.length < u.length`. -/
private lemma exists_stepReplace_nf {u y : List α} (hy : y.length < u.length) (W : List α) :
    ∃ N : List α, Relation.ReflTransGen (StepReplace u y) W N ∧ ¬ u <:+: N := by
  induction hlen : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hinf : u <:+: W
    · rcases hinf with ⟨L, R, rfl⟩
      have hstep : StepReplace u y (L ++ u ++ R) (L ++ y ++ R) := ⟨L, R, rfl, rfl⟩
      have hlt : (L ++ y ++ R).length < n := hlen ▸ stepReplace_length_lt hy hstep
      obtain ⟨N, hred, hnf⟩ := ih (L ++ y ++ R).length hlt (L ++ y ++ R) rfl
      exact ⟨N, Relation.ReflTransGen.head hstep hred, hnf⟩
    · exact ⟨W, Relation.ReflTransGen.refl, hinf⟩

/-- Uniqueness of the `StepReplace (markerWord a b m) y`-normal form when `m ≥ 1` and
`y.length < (markerWord a b m).length`. -/
private lemma stepReplace_nf_unique {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    {y : List α} (hy : y.length < (markerWord a b m).length) :
    ∀ {W N₁ N₂ : List α},
      Relation.ReflTransGen (StepReplace (markerWord a b m) y) W N₁ → ¬ markerWord a b m <:+: N₁ →
      Relation.ReflTransGen (StepReplace (markerWord a b m) y) W N₂ → ¬ markerWord a b m <:+: N₂ →
      N₁ = N₂ := by
  intro W
  induction hlen : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    intro N₁ N₂ h1 hnf1 h2 hnf2
    rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨W₁, hs1, hrest1⟩
    · rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨W₂, hs2, _⟩
      · rfl
      · exact False.elim (not_stepReplace_iff.mpr hnf1 W₂ hs2)
    · rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨W₂, hs2, hrest2⟩
      · exact False.elim (not_stepReplace_iff.mpr hnf2 W₁ hs1)
      · have hlt1 : W₁.length < n := hlen ▸ stepReplace_length_lt hy hs1
        have hlt2 : W₂.length < n := hlen ▸ stepReplace_length_lt hy hs2
        rcases stepReplace_diamond hab hm hs1 hs2 with rfl | ⟨W₃, hs13, hs23⟩
        · exact ih W₁.length hlt1 rfl hrest1 hnf1 hrest2 hnf2
        · obtain ⟨N₃, hred3, hnf3⟩ := exists_stepReplace_nf hy W₃
          have heq13 := ih W₁.length hlt1 rfl hrest1 hnf1
            (Relation.ReflTransGen.head hs13 hred3) hnf3
          have heq23 := ih W₂.length hlt2 rfl hrest2 hnf2
            (Relation.ReflTransGen.head hs23 hred3) hnf3
          exact heq13.trans heq23.symm

/-- Canonical normal-form congruence identifying `markerWord a b m` with a shorter word `y`. -/
private def markerReplaceCong (a b : α) (m : ℕ) (y W₁ W₂ : List α) : Prop :=
  ∃ N : List α, ¬ markerWord a b m <:+: N ∧
    Relation.ReflTransGen (StepReplace (markerWord a b m) y) W₁ N ∧
    Relation.ReflTransGen (StepReplace (markerWord a b m) y) W₂ N

private lemma isAppendCong_markerReplaceCong {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    {y : List α} (hy : y.length < (markerWord a b m).length) :
    IsAppendCong (markerReplaceCong a b m y) := by
  refine ⟨⟨fun W ↦ ?_, fun ⟨N, hnf, h1, h2⟩ ↦ ⟨N, hnf, h2, h1⟩, ?_⟩, ?_⟩
  · obtain ⟨N, hred, hnf⟩ := exists_stepReplace_nf hy W
    exact ⟨N, hnf, hred, hred⟩
  · rintro W₁ W₂ W₃ ⟨N₁, hnf1, h1, h2⟩ ⟨N₂, hnf2, h2', h3⟩
    cases stepReplace_nf_unique hab hm hy h2 hnf1 h2' hnf2; exact ⟨N₁, hnf1, h1, h3⟩
  · intro u₁ u₂ v₁ v₂ ⟨N₁, _, hu1, hu2⟩ ⟨N₂, _, hv1, hv2⟩
    obtain ⟨N, hred, hnf⟩ := exists_stepReplace_nf hy (N₁ ++ N₂)
    exact ⟨N, hnf, (reflTransGen_stepReplace_append hu1 hv1).trans hred,
      (reflTransGen_stepReplace_append hu2 hv2).trans hred⟩

private lemma markerReplaceCong_marker_self (a b : α) (m : ℕ) {y : List α}
    (hy : y.length < (markerWord a b m).length) :
    markerReplaceCong a b m y (markerWord a b m) y :=
  ⟨y, not_infix_of_lt_length hy,
    Relation.ReflTransGen.single ⟨[], [], by simp, by simp⟩, Relation.ReflTransGen.refl⟩

private lemma evalWordPoly_reflTransGen_stepReplace (w₀ : List α) (ws : List (List α))
    (u y : List α) :
    Relation.ReflTransGen (StepReplace u y) (evalWordPoly w₀ ws u) (evalWordPoly w₀ ws y) := by
  induction ws generalizing w₀ with
  | nil => exact Relation.ReflTransGen.refl
  | cons w₁ ws ih =>
    exact reflTransGen_stepReplace_append
      (Relation.ReflTransGen.single ⟨w₀, [], by simp, by simp⟩) (ih w₁)

private lemma eq_of_markerReplaceCong_uFree {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    {y W₁ W₂ : List α} (hy : y.length < (markerWord a b m).length)
    (h1 : ¬ markerWord a b m <:+: W₁) (h2 : ¬ markerWord a b m <:+: W₂)
    (hr : markerReplaceCong a b m y W₁ W₂) : W₁ = W₂ := by
  rcases hr with ⟨N, hnf, hr1, hr2⟩
  exact (stepReplace_nf_unique hab hm hy Relation.ReflTransGen.refl h1 hr1 hnf).trans
    (stepReplace_nf_unique hab hm hy Relation.ReflTransGen.refl h2 hr2 hnf).symm

/-- Helper projecting a `markerWord a b M`-free polynomial decomposition of `f (markerWord a b M)`
along `markerWord a b M ↦ markerWord a b k` (`k < M`). -/
private lemma evalWordPoly_marker_eq_of_decomp {a b : α} (hab : a ≠ b) {f : List α → List α}
    (hf : ∀ (r : List α → List α → Prop), IsAppendCong r → ∀ ⦃x y : List α⦄, r x y → r (f x) (f y))
    {M k : ℕ} (hk : 1 ≤ k) (hkM : k < M) {w₀ : List α} {ws : List (List α)}
    (hfM_eq : f (markerWord a b M) = evalWordPoly w₀ ws (markerWord a b M))
    (hw₀ : ¬ markerWord a b M <:+: w₀) (hws : ∀ w ∈ ws, ¬ markerWord a b M <:+: w)
    (hfk_lt : (f (markerWord a b k)).length < (markerWord a b M).length) :
    evalWordPoly w₀ ws (markerWord a b k) = f (markerWord a b k) := by
  have hM : 1 ≤ M := by omega
  have huk_lt : (markerWord a b k).length < (markerWord a b M).length := by simp; omega
  have hcong := isAppendCong_markerReplaceCong hab hM huk_lt
  have hnf_eval := markerWord_not_infix_evalWordPoly hab hM hk (by omega) hw₀ hws
  have hrel_eval : markerReplaceCong a b M (markerWord a b k)
      (evalWordPoly w₀ ws (markerWord a b k)) (f (markerWord a b M)) :=
    ⟨evalWordPoly w₀ ws (markerWord a b k), hnf_eval, Relation.ReflTransGen.refl,
      hfM_eq ▸ evalWordPoly_reflTransGen_stepReplace w₀ ws (markerWord a b M) (markerWord a b k)⟩
  exact eq_of_markerReplaceCong_uFree hab hM huk_lt hnf_eval (not_infix_of_lt_length hfk_lt)
    (hcong.1.trans hrel_eval (hf _ hcong (markerReplaceCong_marker_self a b M huk_lt)))

/-- **Arnold–Cégielski–Guessarian Theorem (`[acg22]`)**: over any alphabet `α` with at least two
distinct letters (`[Nontrivial α]`), every `++`-congruence-preserving unary function
`f : List α → List α` on the free monoid is a univariate word polynomial. -/
theorem isWordPolynomial_of_preserves_appendCong {α : Type*} [Nontrivial α] {f : List α → List α}
    (hf : ∀ (r : List α → List α → Prop), IsAppendCong r →
      ∀ ⦃x y : List α⦄, r x y → r (f x) (f y)) : IsWordPolynomial f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let u₁ := markerWord a b 1
  let m₁ := (f u₁).length + 2
  let uM := markerWord a b m₁
  have hfu₁_lt_uM : (f u₁).length < uM.length := by simp [uM, m₁]; omega
  obtain ⟨w₀, ws, hfuM_eq, hw₀_uM, hws_uM⟩ :=
    exists_uFree_decomp (u := uM) (by simp [uM]) (f uM)
  refine ⟨w₀, ws, fun x ↦ ?_⟩
  let K := (f uM).length + (f x).length + (evalWordPoly w₀ ws x).length + x.length + m₁ + 2
  let uK := markerWord a b K
  have hx_lt_uK : x.length < uK.length := by simp [uK, K]; omega
  obtain ⟨v₀, vs, hfuK_eq, hv₀_uK, hvs_uK⟩ :=
    exists_uFree_decomp (u := uK) (by simp [uK]) (f uK)
  have hfv_u₁ : evalWordPoly v₀ vs u₁ = f u₁ :=
    evalWordPoly_marker_eq_of_decomp hab hf (Nat.le_refl 1) (by omega) hfuK_eq hv₀_uK hvs_uK
      (by simp [u₁, K, m₁]; omega)
  have hv₀_uM : ¬ uM <:+: v₀ := not_infix_of_lt_length
    (lt_of_le_of_lt (hfv_u₁ ▸ length_left_le_length_evalWordPoly v₀ vs u₁) hfu₁_lt_uM)
  have hvs_uM : ∀ v ∈ vs, ¬ uM <:+: v := fun v hv ↦ not_infix_of_lt_length
    (lt_of_le_of_lt (hfv_u₁ ▸ length_mem_le_length_evalWordPoly (w₀ := v₀) hv u₁) hfu₁_lt_uM)
  have hfv_uM : evalWordPoly v₀ vs uM = f uM :=
    evalWordPoly_marker_eq_of_decomp hab hf (by omega) (by omega) hfuK_eq hv₀_uK hvs_uK
      (by simp [uM, K]; omega)
  obtain ⟨rfl, rfl⟩ := uFree_decomp_unique hab (by omega) hv₀_uM hvs_uM hw₀_uM hws_uM
    (hfv_uM.trans hfuM_eq)
  have hcongx := isAppendCong_markerReplaceCong hab (m := K) (by omega) hx_lt_uK
  have hrel_ux := markerReplaceCong_marker_self a b K hx_lt_uK
  have hrel_polyx : markerReplaceCong a b K x (f uK) (evalWordPoly v₀ vs x) :=
    hfuK_eq ▸ (isWordPolynomial_evalWordPoly v₀ vs).preserves_appendCong hcongx hrel_ux
  exact eq_of_markerReplaceCong_uFree hab (by omega) hx_lt_uK
    (not_infix_of_lt_length (by simp [K]; omega))
    (not_infix_of_lt_length (by simp [K]; omega))
    (hcongx.1.trans (hcongx.1.symm (hf _ hcongx hrel_ux)) hrel_polyx)

/-- Over an alphabet `α` with at least two distinct letters, a unary map `f : List α → List α`
preserves all concatenation congruences if and only if it preserves all concatenation-stable
preorders. -/
theorem preserves_appendCong_iff_preserves_appendPreorder {α : Type*} [Nontrivial α]
    {f : List α → List α} :
    (∀ (r : List α → List α → Prop), IsAppendCong r → ∀ ⦃x y : List α⦄, r x y → r (f x) (f y)) ↔
      (∀ (r : List α → List α → Prop), IsAppendPreorder r →
        ∀ ⦃x y : List α⦄, r x y → r (f x) (f y)) :=
  ⟨fun hf _ hr _ _ hxy ↦
    (isWordPolynomial_of_preserves_appendCong hf).preserves_appendPreorder hr hxy,
    fun hf r hr _ _ hxy ↦ hf r hr.isAppendPreorder hxy⟩

end MarkerWords

end Papers.arxiv_2608_22424
