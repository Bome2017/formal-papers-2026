module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "The equality cases
   $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures", arXiv:2608.24948,
   https://arxiv.org/abs/2608.24948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24948.WordsAndSubwords
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Block Profiles, Saturated Binary Words, Deficiency, and Enumeration

This module formalizes the block profile decomposition of binary digit words, the saturation
predicate, greedy subword embeddings, the deficiency lemma for non-saturated words, and the
exact binomial enumeration and Chebyshev density bound for saturated words in Dawid Tarłowski's
paper *The equality cases $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures*
(`arXiv:2608.24948`).

## Main declarations

- `blockProfile`, `ofBlockProfile`: bijective correspondence between binary words
  `w : List (Fin 2)` and nonempty block profiles `(a₀, ..., aₖ) : List ℕ` via
  $w = 1^{a_0} 0 1^{a_1} 0 \cdots 0 1^{a_k}$.
- `IsSaturated`, `shortestSaturatedWord`, `shortestSaturatedWord_eq_periodic`,
  `eq_periodic_of_isSaturated_of_length_le`: saturated words ($a_i \ge \ell_0(w)$ for every block
  $a_i$), decidability, isolated-zero / maximal-block characterization, length lower bound
  $k(k+2) \le |w|$, and uniqueness of the shortest saturated word $1^k (0 1^k)^k$.
- `sublist_of_isSaturated`, `sublist_iff_blockProfile_le`: greedy subword embedding into
  saturated words and characterization of equal-zero-count subwords by coordinatewise profile
  inequalities.
- `blockInsertSlot`, `exists_deficient_subword_of_not_isSaturated`: constructive witness of a
  deficient subword $v \trianglelefteq w$ with $\ell_0(v) = m^\ast = \ell_1(v) + 1$ and failing
  slot $q \le 2m^\ast - 1$ whenever $w$ is non-saturated.
- `saturatedWordsOfLength`, `saturatedCount`, `choose_sub_mul_succ_pos_iff`,
  `saturatedCount_eq_sum`, `saturatedCount_eq_tsum`, `sum_sq_balance_words`,
  `saturatedCount_mul_le`: exact count
  $E(\ell) = \sum_{k \ge 0} \binom{\ell - k(k+1)}{k}$ and Chebyshev bound
  $\ell \cdot E(\ell) \le 4 \cdot 2^\ell$ for $\ell \ge 16$.

## Source correspondence

- `main2.tex`:
  - Section 1 (block profile, saturation definition, and enumeration corollary): `blockProfile`,
    `ofBlockProfile`, `IsSaturated`, `shortestSaturatedWord`, `shortestSaturatedWord_eq_periodic`,
    `eq_periodic_of_isSaturated_of_length_le`, `choose_sub_mul_succ_pos_iff`, `saturatedCount`,
    `saturatedCount_eq_sum`, `saturatedCount_eq_tsum`, `saturatedCount_mul_le`.
  - Section 6 (greedy observation and deficiency lemma): `sublist_of_isSaturated`,
    `sublist_iff_blockProfile_le`, `exists_deficient_subword_of_not_isSaturated`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped List

namespace Papers.arxiv_2608_24948

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by omega

private lemma replicate_sublist_of_le {n m : ℕ} (a : Fin 2) (h : n ≤ m) :
    List.replicate n a <+ List.replicate m a := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact (ih (Nat.le_of_succ_le_succ h)).cons_cons a

/-! ### Block profile decomposition -/

/-- Block profile $(a_0, \dots, a_k)$ of a binary word
$w = 1^{a_0} 0 1^{a_1} 0 \cdots 0 1^{a_k}$ with $k = \ell_0(w)$ zeros. -/
def blockProfile : List (Fin 2) → List ℕ
  | [] => [0]
  | a :: tl =>
    if a = 0 then 0 :: blockProfile tl
    else match blockProfile tl with
      | [] => [1]
      | b :: rest => (b + 1) :: rest

/-- Binary word $1^{a_0} 0 1^{a_1} 0 \cdots 0 1^{a_k}$ reconstructed from a block profile
`[a₀, ..., aₖ]`, mapping `[]` to `[]`. -/
def ofBlockProfile : List ℕ → List (Fin 2)
  | [] => []
  | [a] => List.replicate a 1
  | a :: b :: rest => List.replicate a 1 ++ 0 :: ofBlockProfile (b :: rest)

@[simp, grind =]
lemma blockProfile_nil : blockProfile [] = [0] := rfl

@[simp, grind =]
lemma blockProfile_zero_cons (w : List (Fin 2)) : blockProfile (0 :: w) = 0 :: blockProfile w := rfl

lemma blockProfile_one_cons_eq (w : List (Fin 2)) :
    blockProfile (1 :: w) =
      match blockProfile w with
      | [] => [1]
      | a :: rest => (a + 1) :: rest :=
  rfl

lemma blockProfile_ne_nil (w : List (Fin 2)) : blockProfile w ≠ [] := by
  cases w with
  | nil => simp
  | cons a tl =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp
    · rw [blockProfile_one_cons_eq]
      cases blockProfile tl <;> simp

@[simp, grind =]
lemma blockProfile_one_cons (w : List (Fin 2)) :
    blockProfile (1 :: w) =
      ((blockProfile w).head (blockProfile_ne_nil w) + 1) :: (blockProfile w).tail := by
  rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil w) with ⟨a, rest, h⟩
  simp [blockProfile_one_cons_eq, h]

lemma blockProfile_one_cons_of_eq {w : List (Fin 2)} {a : ℕ} {rest : List ℕ}
    (h : blockProfile w = a :: rest) : blockProfile (1 :: w) = (a + 1) :: rest := by
  simp [h]

@[simp, grind =]
lemma ofBlockProfile_nil : ofBlockProfile [] = [] := rfl

@[simp, grind =]
lemma ofBlockProfile_singleton (a : ℕ) : ofBlockProfile [a] = List.replicate a 1 := rfl

lemma ofBlockProfile_cons_cons (a b : ℕ) (rest : List ℕ) :
    ofBlockProfile (a :: b :: rest) = List.replicate a 1 ++ 0 :: ofBlockProfile (b :: rest) :=
  rfl

lemma ofBlockProfile_zero_cons {c : List ℕ} (hc : c ≠ []) :
    ofBlockProfile (0 :: c) = 0 :: ofBlockProfile c := by
  rcases c with _ | ⟨b, rest⟩
  · exact absurd rfl hc
  · simp [ofBlockProfile]

lemma ofBlockProfile_succ_cons (a : ℕ) (rest : List ℕ) :
    ofBlockProfile ((a + 1) :: rest) = 1 :: ofBlockProfile (a :: rest) := by
  cases rest with
  | nil => simp [ofBlockProfile, List.replicate_succ]
  | cons b rest' => simp [ofBlockProfile, List.replicate_succ]

lemma ofBlockProfile_append {c₁ c₂ : List ℕ} (h₁ : c₁ ≠ []) (h₂ : c₂ ≠ []) :
    ofBlockProfile (c₁ ++ c₂) = ofBlockProfile c₁ ++ 0 :: ofBlockProfile c₂ := by
  induction c₁ with
  | nil => exact absurd rfl h₁
  | cons a rest₁ ih =>
    rcases c₂ with _ | ⟨b, rest₂⟩
    · exact absurd rfl h₂
    · cases rest₁ with
      | nil => simp [ofBlockProfile]
      | cons a' rest₁' =>
        simp only [List.cons_append, ofBlockProfile]
        rw [← List.cons_append, ih (List.cons_ne_nil a' rest₁'), List.append_assoc,
          List.cons_append]

lemma length_blockProfile (w : List (Fin 2)) : (blockProfile w).length = zeroCount w + 1 := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp [ih]

lemma sum_blockProfile (w : List (Fin 2)) : (blockProfile w).sum = oneCount w := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp [ih]
    · rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil tl) with ⟨b, rest, hb⟩
      rw [blockProfile_one_cons_of_eq hb, List.sum_cons, oneCount_one_cons]
      rw [hb, List.sum_cons] at ih
      omega

lemma ofBlockProfile_blockProfile (w : List (Fin 2)) : ofBlockProfile (blockProfile w) = w := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · rw [blockProfile_zero_cons, ofBlockProfile_zero_cons (blockProfile_ne_nil tl), ih]
    · rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil tl) with ⟨b, rest, hb⟩
      rw [blockProfile_one_cons_of_eq hb, ofBlockProfile_succ_cons, ← hb, ih]

private lemma blockProfile_ofBlockProfile_cons (a : ℕ) (rest : List ℕ) :
    blockProfile (ofBlockProfile (a :: rest)) = a :: rest := by
  induction rest generalizing a with
  | nil =>
    induction a with
    | zero => simp
    | succ a iha => rw [ofBlockProfile_succ_cons, blockProfile_one_cons_of_eq iha]
  | cons b rest' ih =>
    have ihb := ih b
    induction a with
    | zero =>
      rw [ofBlockProfile_zero_cons (List.cons_ne_nil b rest'), blockProfile_zero_cons, ihb]
    | succ a iha =>
      rw [ofBlockProfile_succ_cons, blockProfile_one_cons_of_eq iha]

lemma blockProfile_ofBlockProfile {c : List ℕ} (hc : c ≠ []) :
    blockProfile (ofBlockProfile c) = c := by
  rcases List.exists_cons_of_ne_nil hc with ⟨a, rest, rfl⟩
  exact blockProfile_ofBlockProfile_cons a rest

lemma zeroCount_ofBlockProfile {c : List ℕ} (hc : c ≠ []) :
    zeroCount (ofBlockProfile c) = c.length - 1 := by
  have h := length_blockProfile (ofBlockProfile c)
  rw [blockProfile_ofBlockProfile hc] at h
  omega

lemma oneCount_ofBlockProfile (c : List ℕ) : oneCount (ofBlockProfile c) = c.sum := by
  rcases eq_or_ne c [] with rfl | hc
  · simp
  · rw [← sum_blockProfile (ofBlockProfile c), blockProfile_ofBlockProfile hc]

lemma length_ofBlockProfile {c : List ℕ} (hc : c ≠ []) :
    (ofBlockProfile c).length = c.length - 1 + c.sum := by
  rw [← zeroCount_add_oneCount, zeroCount_ofBlockProfile hc, oneCount_ofBlockProfile]

lemma eq_blockProfile_of_ofBlockProfile_eq {c : List ℕ} {w : List (Fin 2)} (hc : c ≠ [])
    (h : ofBlockProfile c = w) : c = blockProfile w := by
  subst h
  exact (blockProfile_ofBlockProfile hc).symm

lemma ofBlockProfile_inj {c₁ c₂ : List ℕ} (h₁ : c₁ ≠ []) (h₂ : c₂ ≠ []) :
    ofBlockProfile c₁ = ofBlockProfile c₂ ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg ofBlockProfile h⟩
  have := congrArg blockProfile h
  rwa [blockProfile_ofBlockProfile h₁, blockProfile_ofBlockProfile h₂] at this

@[simp]
lemma blockProfile_replicate_one (n : ℕ) : blockProfile (List.replicate n 1) = [n] := by
  simpa [ofBlockProfile] using blockProfile_ofBlockProfile (List.cons_ne_nil n [])

lemma blockProfile_replicate_one_append_zero_cons (n : ℕ) (w : List (Fin 2)) :
    blockProfile (List.replicate n 1 ++ 0 :: w) = n :: blockProfile w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, blockProfile_one_cons_of_eq ih]

lemma blockProfile_append_zero_cons (u v : List (Fin 2)) :
    blockProfile (u ++ 0 :: v) = blockProfile u ++ blockProfile v := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp [ih]
    · rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil tl) with ⟨b, rest, htl⟩
      rw [List.cons_append, blockProfile_one_cons_of_eq (by rw [ih, htl]; rfl),
        blockProfile_one_cons_of_eq htl, List.cons_append]
      rfl

/-! ### Saturated words and shortest saturated words -/

/-- A binary word $w$ is *saturated* if every entry of its block profile is at least $\ell_0(w)$. -/
def IsSaturated (w : List (Fin 2)) : Prop :=
  ∀ a ∈ blockProfile w, zeroCount w ≤ a

lemma isSaturated_def (w : List (Fin 2)) :
    IsSaturated w ↔ ∀ a ∈ blockProfile w, zeroCount w ≤ a :=
  Iff.rfl

/-- Decidable saturation check for binary digit words. -/
instance instDecidableIsSaturated (w : List (Fin 2)) : Decidable (IsSaturated w) :=
  inferInstanceAs (Decidable (∀ a ∈ blockProfile w, zeroCount w ≤ a))

@[simp]
lemma isSaturated_nil : IsSaturated [] := by
  simp [IsSaturated]

lemma isSaturated_of_zeroCount_eq_zero {w : List (Fin 2)} (h : zeroCount w = 0) :
    IsSaturated w := by
  intro a _
  omega

lemma isSaturated_replicate_one (n : ℕ) : IsSaturated (List.replicate n 1) :=
  isSaturated_of_zeroCount_eq_zero (zeroCount_replicate_one n)

lemma isSaturated_ofBlockProfile {c : List ℕ} (hc : c ≠ []) :
    IsSaturated (ofBlockProfile c) ↔ ∀ a ∈ c, c.length - 1 ≤ a := by
  rw [isSaturated_def, blockProfile_ofBlockProfile hc, zeroCount_ofBlockProfile hc]

lemma isSaturated_iff_forall_getElem (w : List (Fin 2)) :
    IsSaturated w ↔ ∀ i (hi : i < (blockProfile w).length), zeroCount w ≤ (blockProfile w)[i] :=
  List.forall_mem_iff_getElem

lemma isSaturated_iff_forall_getElem_zeroCount (w : List (Fin 2)) :
    IsSaturated w ↔
      ∀ i (hi : i < zeroCount w + 1),
        zeroCount w ≤ (blockProfile w)[i]'(by rw [length_blockProfile]; exact hi) := by
  rw [isSaturated_iff_forall_getElem]
  constructor
  · intro h i hi
    exact h i (by rw [length_blockProfile]; exact hi)
  · intro h i hi
    exact h i (by rwa [← length_blockProfile w])

private lemma getLast_eq_zero_iff_exists {u : List (Fin 2)} (hu : u.getLast? = some 0) :
    ∃ u', u = u' ++ [0] := by
  rcases eq_or_ne u [] with rfl | hne
  · simp at hu
  · refine ⟨u.dropLast, ?_⟩
    have hlast : u.getLast hne = 0 := by
      rw [List.getLast?_eq_some_getLast hne] at hu
      exact Option.some.inj hu
    simpa [hlast] using (List.dropLast_append_getLast hne).symm

private lemma head_eq_zero_iff_exists {v : List (Fin 2)} (hv : v.head? = some 0) :
    ∃ v', v = 0 :: v' := by
  cases v with
  | nil => simp at hv
  | cons a tl =>
    simp only [List.head?_cons, Option.some.injEq] at hv
    exact ⟨tl, by subst hv; rfl⟩

private lemma mem_blockProfile_of_maxRun {w u v : List (Fin 2)} {m : ℕ}
    (hw : w = u ++ List.replicate m 1 ++ v)
    (hu : u = [] ∨ u.getLast? = some 0) (hv : v = [] ∨ v.head? = some 0) :
    m ∈ blockProfile w := by
  subst hw
  rcases hu with rfl | hu
  · rcases hv with rfl | hv
    · simp
    · obtain ⟨v', rfl⟩ := head_eq_zero_iff_exists hv
      simp [blockProfile_replicate_one_append_zero_cons]
  · obtain ⟨u', rfl⟩ := getLast_eq_zero_iff_exists hu
    rcases hv with rfl | hv
    · simp [List.append_assoc, blockProfile_append_zero_cons]
    · obtain ⟨v', rfl⟩ := head_eq_zero_iff_exists hv
      simp [List.append_assoc, blockProfile_append_zero_cons]

private lemma zero_mem_ofBlockProfile_of_two_le {c : List ℕ} (hlen : 2 ≤ c.length) :
    0 ∈ c →
      (ofBlockProfile c).head? = some 0 ∨ (ofBlockProfile c).getLast? = some 0 ∨
        ∃ u v, ofBlockProfile c = u ++ [0, 0] ++ v := by
  induction c with
  | nil => simp at hlen
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp at hlen
    · intro h0
      rcases eq_or_ne a 0 with rfl | ha
      · left
        rw [ofBlockProfile_zero_cons (List.cons_ne_nil b rest')]
        rfl
      · rcases List.mem_cons.mp h0 with rfl | h0'
        · exact absurd rfl ha
        · rcases rest' with _ | ⟨d, rest''⟩
          · have hb0 : b = 0 := (List.mem_singleton.mp h0').symm
            subst hb0
            right; left
            simp [ofBlockProfile]
          · rcases eq_or_ne b 0 with rfl | _
            · right; right
              refine ⟨List.replicate a 1, ofBlockProfile (d :: rest''), ?_⟩
              simp [ofBlockProfile]
            · set w' := ofBlockProfile (b :: d :: rest'')
              have hne' : w' ≠ [] := by
                intro heq
                have hz' := zeroCount_ofBlockProfile (List.cons_ne_nil b (d :: rest''))
                change zeroCount w' = _ at hz'
                rw [heq] at hz'
                simp at hz'
              rcases ih (by simp) h0' with hhd | hlast | ⟨u', v', heq⟩
              · obtain ⟨tl, htl⟩ := head_eq_zero_iff_exists hhd
                right; right
                refine ⟨List.replicate a 1, tl, ?_⟩
                rw [ofBlockProfile_cons_cons]
                change List.replicate a 1 ++ 0 :: w' = _
                rw [htl]
                simp
              · right; left
                rw [ofBlockProfile_cons_cons,
                  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                  List.getLast?_cons_of_ne_nil hne']
                exact hlast
              · right; right
                refine ⟨List.replicate a 1 ++ 0 :: u', v', ?_⟩
                rw [ofBlockProfile_cons_cons]
                change List.replicate a 1 ++ 0 :: w' = _
                rw [heq]
                simp [List.append_assoc]

private lemma zero_mem_blockProfile_iff {w : List (Fin 2)} (hz : 1 ≤ zeroCount w) :
    0 ∈ blockProfile w ↔
      w.head? = some 0 ∨ w.getLast? = some 0 ∨ ∃ u v, w = u ++ [0, 0] ++ v := by
  constructor
  · intro h0
    have hlen : 2 ≤ (blockProfile w).length := by rw [length_blockProfile]; omega
    have h := zero_mem_ofBlockProfile_of_two_le hlen h0
    rwa [ofBlockProfile_blockProfile] at h
  · rintro (hhd | hlast | ⟨u, v, rfl⟩)
    · obtain ⟨tl, rfl⟩ := head_eq_zero_iff_exists hhd
      simp
    · obtain ⟨u, rfl⟩ := getLast_eq_zero_iff_exists hlast
      simp [blockProfile_append_zero_cons]
    · rw [List.append_assoc, show [0, 0] ++ v = (0 :: 0 :: v : List (Fin 2)) from rfl,
        blockProfile_append_zero_cons, blockProfile_zero_cons]
      simp

private lemma exists_maxRun_of_mem_blockProfile {c : List ℕ} (hc : c ≠ [])
    {x : ℕ} (hx : x ∈ c) :
    ∃ u v, ofBlockProfile c = u ++ List.replicate x 1 ++ v ∧
      (u = [] ∨ u.getLast? = some 0) ∧ (v = [] ∨ v.head? = some 0) := by
  induction c with
  | nil => exact absurd rfl hc
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · obtain rfl : x = a := List.mem_singleton.mp hx
      exact ⟨[], [], by simp [ofBlockProfile], Or.inl rfl, Or.inl rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨[], 0 :: ofBlockProfile (b :: rest'), by simp [ofBlockProfile],
          Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨u', v', heq, hu', hv'⟩ := ih (List.cons_ne_nil b rest') hx'
        refine ⟨List.replicate a 1 ++ 0 :: u', v', ?_, Or.inr ?_, hv'⟩
        · rw [ofBlockProfile_cons_cons, heq]
          simp [List.append_assoc]
        · rcases hu' with rfl | hu'
          · simp
          · have hne : u' ≠ [] := by intro h; rw [h] at hu'; simp at hu'
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil hne, hu']

private lemma adj_zero_iff_exists_append {w : List (Fin 2)} :
    (∃ i, ∃ (hi : i + 1 < w.length), w[i] = 0 ∧ w[i + 1] = 0) ↔
      ∃ u v, w = u ++ [0, 0] ++ v := by
  constructor
  · rintro ⟨i, hi, h0, h1⟩
    refine ⟨w.take i, w.drop (i + 2), ?_⟩
    calc w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
      _ = w.take i ++ w[i] :: w.drop (i + 1) := by rw [List.drop_eq_getElem_cons (by omega)]
      _ = w.take i ++ w[i] :: w[i + 1] :: w.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons hi]
      _ = w.take i ++ [0, 0] ++ w.drop (i + 2) := by rw [h0, h1]; simp [List.append_assoc]
  · rintro ⟨u, v, rfl⟩
    refine ⟨u.length, by simp, ?_, ?_⟩
    · simp [List.append_assoc]
    · simp [List.append_assoc, List.getElem_append_right]

lemma not_zero_adj_of_isSaturated {w : List (Fin 2)} (hw : IsSaturated w) {i : ℕ}
    (hi : i + 1 < w.length) : ¬ (w[i] = 0 ∧ w[i + 1] = 0) := by
  intro h
  have hz : 1 ≤ zeroCount w := List.count_pos_iff.mpr (h.1 ▸ List.getElem_mem (by omega))
  have h0 : 0 ∈ blockProfile w :=
    (zero_mem_blockProfile_iff hz).mpr (Or.inr (Or.inr (adj_zero_iff_exists_append.mp ⟨i, hi, h⟩)))
  have := hw 0 h0
  omega

lemma head?_ne_zero_of_isSaturated {w : List (Fin 2)} (hw : IsSaturated w)
    (hz : 1 ≤ zeroCount w) : w.head? ≠ some 0 := by
  intro h
  have := hw 0 ((zero_mem_blockProfile_iff hz).mpr (Or.inl h))
  omega

lemma getLast?_ne_zero_of_isSaturated {w : List (Fin 2)} (hw : IsSaturated w)
    (hz : 1 ≤ zeroCount w) : w.getLast? ≠ some 0 := by
  intro h
  have := hw 0 ((zero_mem_blockProfile_iff hz).mpr (Or.inr (Or.inl h)))
  omega

/-- A binary word is saturated if and only if no two zeros are adjacent, when $\ell_0(w) \ge 1$
the word neither starts nor ends with $0$, and every maximal block of ones has length at least
$\ell_0(w)$. -/
lemma isSaturated_iff_isolated_and_blocks (w : List (Fin 2)) :
    IsSaturated w ↔
      (∀ i (hi : i + 1 < w.length), ¬ (w[i] = 0 ∧ w[i + 1] = 0)) ∧
      (1 ≤ zeroCount w → w.head? ≠ some 0 ∧ w.getLast? ≠ some 0) ∧
      (∀ u v m, 1 ≤ m → w = u ++ List.replicate m 1 ++ v →
        (u = [] ∨ u.getLast? = some 0) → (v = [] ∨ v.head? = some 0) →
        zeroCount w ≤ m) := by
  constructor
  · intro hw
    refine ⟨fun i hi ↦ not_zero_adj_of_isSaturated hw hi,
      fun hz ↦ ⟨head?_ne_zero_of_isSaturated hw hz, getLast?_ne_zero_of_isSaturated hw hz⟩, ?_⟩
    intro u v m _ hweq hu hv
    exact hw m (mem_blockProfile_of_maxRun hweq hu hv)
  · rintro ⟨hno, hbd, hruns⟩
    rcases eq_or_ne (zeroCount w) 0 with hz0 | hz0
    · exact isSaturated_of_zeroCount_eq_zero hz0
    · have hz1 : 1 ≤ zeroCount w := Nat.pos_of_ne_zero hz0
      obtain ⟨hhead, hlast⟩ := hbd hz1
      have h0_not : 0 ∉ blockProfile w := by
        rw [zero_mem_blockProfile_iff hz1]
        rintro (h | h | h)
        · exact hhead h
        · exact hlast h
        · obtain ⟨i, hi, hp⟩ := adj_zero_iff_exists_append.mpr h
          exact hno i hi hp
      intro m hm
      have hm1 : 1 ≤ m := by
        by_contra hm0
        obtain rfl : m = 0 := by omega
        exact h0_not hm
      obtain ⟨u, v, heq, hu, hv⟩ := exists_maxRun_of_mem_blockProfile (blockProfile_ne_nil w) hm
      rw [ofBlockProfile_blockProfile] at heq
      exact hruns u v m hm1 heq hu hv

private lemma length_mul_le_sum_of_forall {l : List ℕ} {k : ℕ} (h : ∀ a ∈ l, k ≤ a) :
    l.length * k ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : k ≤ a := h a List.mem_cons_self
    have hrest := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

private lemma eq_replicate_of_forall_ge_of_sum_le {l : List ℕ} {k : ℕ} (h : ∀ a ∈ l, k ≤ a)
    (hs : l.sum ≤ l.length * k) : l = List.replicate l.length k := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : k ≤ a := h a List.mem_cons_self
    have hrest_mem : ∀ x ∈ rest, k ≤ x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hrest_ge : rest.length * k ≤ rest.sum := length_mul_le_sum_of_forall hrest_mem
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hs
    have ha_eq : a = k := by omega
    have hrest_le : rest.sum ≤ rest.length * k := by omega
    rw [ha_eq, List.length_cons, List.replicate_succ, congrArg (k :: ·) (ih hrest_mem hrest_le)]

/-- Every saturated word with $k$ zeros has length at least $k(k+2)$. -/
lemma length_ge_of_isSaturated {w : List (Fin 2)} (hw : IsSaturated w) :
    zeroCount w * (zeroCount w + 2) ≤ w.length := by
  have h1 : (blockProfile w).length * zeroCount w ≤ (blockProfile w).sum :=
    length_mul_le_sum_of_forall hw
  rw [length_blockProfile, sum_blockProfile] at h1
  have hlen := zeroCount_add_oneCount w
  have hmul : zeroCount w * (zeroCount w + 2) =
      zeroCount w + (zeroCount w + 1) * zeroCount w := by ring
  omega

/-- Every saturated word satisfies $\ell_0(w)^2 \le |w|$. -/
lemma zeroCount_sq_le_length_of_isSaturated {w : List (Fin 2)} (hw : IsSaturated w) :
    zeroCount w ^ 2 ≤ w.length := by
  have h := length_ge_of_isSaturated hw
  have hsq : zeroCount w ^ 2 ≤ zeroCount w * (zeroCount w + 2) := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (by omega)
  exact hsq.trans h

/-- Shortest saturated word $1^k (0\, 1^k)^k$ having $k$ zeros and length $k(k+2)$. -/
def shortestSaturatedWord (k : ℕ) : List (Fin 2) :=
  ofBlockProfile (List.replicate (k + 1) k)

lemma shortestSaturatedWord_def (k : ℕ) :
    shortestSaturatedWord k = ofBlockProfile (List.replicate (k + 1) k) :=
  rfl

@[simp, grind =]
lemma blockProfile_shortestSaturatedWord (k : ℕ) :
    blockProfile (shortestSaturatedWord k) = List.replicate (k + 1) k :=
  blockProfile_ofBlockProfile (List.ne_nil_of_length_pos (by simp))

@[simp, grind =]
lemma zeroCount_shortestSaturatedWord (k : ℕ) :
    zeroCount (shortestSaturatedWord k) = k := by
  rw [shortestSaturatedWord, zeroCount_ofBlockProfile (List.ne_nil_of_length_pos (by simp)),
    List.length_replicate]
  omega

@[simp, grind =]
lemma oneCount_shortestSaturatedWord (k : ℕ) :
    oneCount (shortestSaturatedWord k) = k * (k + 1) := by
  rw [shortestSaturatedWord, oneCount_ofBlockProfile, List.sum_replicate, smul_eq_mul]
  ring

@[simp, grind =]
lemma length_shortestSaturatedWord (k : ℕ) :
    (shortestSaturatedWord k).length = k * (k + 2) := by
  rw [← zeroCount_add_oneCount, zeroCount_shortestSaturatedWord, oneCount_shortestSaturatedWord]
  ring

lemma isSaturated_shortestSaturatedWord (k : ℕ) : IsSaturated (shortestSaturatedWord k) := by
  rw [isSaturated_def, blockProfile_shortestSaturatedWord, zeroCount_shortestSaturatedWord]
  intro a ha
  rw [List.mem_replicate] at ha
  omega

private lemma ofBlockProfile_replicate_succ (n k : ℕ) :
    ofBlockProfile (List.replicate (n + 1) k) =
      List.replicate k 1 ++ (List.replicate n (0 :: List.replicate k 1)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show List.replicate (n + 1 + 1) k = k :: k :: List.replicate n k from rfl,
      ofBlockProfile_cons_cons,
      show k :: List.replicate n k = List.replicate (n + 1) k from rfl, ih,
      List.replicate_succ, List.flatten_cons, List.cons_append]

/-- Explicit periodic form of the shortest saturated word with $k$ zeros:
$1^k (0\, 1^k)^k$. -/
lemma shortestSaturatedWord_eq_periodic (k : ℕ) :
    shortestSaturatedWord k =
      List.replicate k 1 ++ (List.replicate k (0 :: List.replicate k 1)).flatten :=
  ofBlockProfile_replicate_succ k k

/-- Uniqueness of the shortest saturated word of length $k(k+2)$ with $k$ zeros. -/
lemma eq_shortestSaturatedWord_of_isSaturated_of_length_le {w : List (Fin 2)} {k : ℕ}
    (hw : IsSaturated w) (hk : zeroCount w = k) (hlen : w.length ≤ k * (k + 2)) :
    w = shortestSaturatedWord k := by
  have hsum : (blockProfile w).sum ≤ (blockProfile w).length * k := by
    rw [length_blockProfile, sum_blockProfile, hk]
    have hadd := zeroCount_add_oneCount w
    have hmul : k * (k + 2) = k + (k + 1) * k := by ring
    omega
  have hc : blockProfile w = List.replicate (blockProfile w).length k :=
    eq_replicate_of_forall_ge_of_sum_le (fun a ha ↦ hk ▸ hw a ha) hsum
  rw [length_blockProfile, hk] at hc
  rw [← ofBlockProfile_blockProfile w, hc, shortestSaturatedWord]

/-- Uniqueness of the shortest saturated word in explicit periodic form $1^k (0\, 1^k)^k$. -/
lemma eq_periodic_of_isSaturated_of_length_le {w : List (Fin 2)} {k : ℕ}
    (hw : IsSaturated w) (hk : zeroCount w = k) (hlen : w.length ≤ k * (k + 2)) :
    w = List.replicate k 1 ++ (List.replicate k (0 :: List.replicate k 1)).flatten :=
  (eq_shortestSaturatedWord_of_isSaturated_of_length_le hw hk hlen).trans
    (shortestSaturatedWord_eq_periodic k)

/-! ### Greedy subword embeddings and block-profile comparison -/

private lemma ofBlockProfile_sublist_of_forall_le {c a : List ℕ} (hc : c ≠ [])
    (hlen : c.length ≤ a.length)
    (hle : ∀ i (hi : i < c.length), c[i] ≤ a[i]'(lt_of_lt_of_le hi hlen)) :
    ofBlockProfile c <+ ofBlockProfile a := by
  induction c generalizing a with
  | nil => exact absurd rfl hc
  | cons x rest ih =>
    rcases a with _ | ⟨y, arest⟩
    · simp at hlen
    · have hxy : x ≤ y := hle 0 (by simp)
      cases rest with
      | nil =>
        rw [ofBlockProfile_singleton]
        cases arest with
        | nil =>
          rw [ofBlockProfile_singleton]
          exact replicate_sublist_of_le 1 hxy
        | cons y' arest' =>
          rw [ofBlockProfile_cons_cons]
          exact (replicate_sublist_of_le 1 hxy).trans (List.sublist_append_left _ _)
      | cons x' crest =>
        rcases arest with _ | ⟨y', arest'⟩
        · simp at hlen
        · have ih' := ih (List.cons_ne_nil x' crest) (Nat.succ_le_succ_iff.mp hlen) fun i hi ↦
            hle (i + 1) (Nat.succ_lt_succ hi)
          rw [ofBlockProfile_cons_cons, ofBlockProfile_cons_cons]
          exact (replicate_sublist_of_le 1 hxy).append (ih'.cons_cons 0)

/-- Greedy embedding: if $w$ is saturated with $k$ zeros, then every word $u$ with at most $k$
zeros and at most $k$ ones is a subword of $w$. -/
lemma sublist_of_isSaturated {u w : List (Fin 2)} (hw : IsSaturated w)
    (hz : zeroCount u ≤ zeroCount w) (ho : oneCount u ≤ zeroCount w) : u <+ w := by
  rw [← ofBlockProfile_blockProfile u, ← ofBlockProfile_blockProfile w]
  refine ofBlockProfile_sublist_of_forall_le (blockProfile_ne_nil u)
    (by rw [length_blockProfile, length_blockProfile]; omega) fun i hi ↦ ?_
  have h1 : (blockProfile u)[i] ≤ (blockProfile u).sum :=
    List.single_le_sum (fun x _ ↦ Nat.zero_le x) _ (List.getElem_mem hi)
  rw [sum_blockProfile] at h1
  have hlen_u := length_blockProfile u
  have hlen_w := length_blockProfile w
  have h2 : zeroCount w ≤ (blockProfile w)[i]'(by omega) := hw _ (List.getElem_mem _)
  omega

/-- Two words with the same number of zeros satisfy $u \trianglelefteq w$ if and only if the
block profile of $u$ is componentwise bounded by that of $w$. -/
lemma sublist_iff_blockProfile_le {u w : List (Fin 2)} (hz : zeroCount u = zeroCount w) :
    u <+ w ↔ List.Forall₂ (· ≤ ·) (blockProfile u) (blockProfile w) := by
  constructor
  · intro h
    induction h with
    | slnil => simp
    | @cons l₁ l₂ a h ih =>
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · have hle := zeroCount_le_of_sublist h
        rw [zeroCount_zero_cons] at hz
        omega
      · rw [zeroCount_one_cons] at hz
        have ih' := ih hz
        rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil l₁) with ⟨cu, crest, hcu⟩
        rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil l₂) with ⟨cw, brest, hcw⟩
        rw [blockProfile_one_cons_of_eq hcw, hcu]
        rw [hcu, hcw] at ih'
        cases ih' with
        | cons hhd htl => exact List.Forall₂.cons (Nat.le_succ_of_le hhd) htl
    | @cons_cons l₁ l₂ a _ ih =>
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · rw [zeroCount_zero_cons, zeroCount_zero_cons] at hz
        exact List.Forall₂.cons le_rfl (ih (by omega))
      · rw [zeroCount_one_cons, zeroCount_one_cons] at hz
        have ih' := ih hz
        rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil l₁) with ⟨cu, crest, hcu⟩
        rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil l₂) with ⟨cw, brest, hcw⟩
        rw [blockProfile_one_cons_of_eq hcu, blockProfile_one_cons_of_eq hcw]
        rw [hcu, hcw] at ih'
        cases ih' with
        | cons hhd htl => exact List.Forall₂.cons (Nat.add_le_add_right hhd 1) htl
  · intro hf
    rw [← ofBlockProfile_blockProfile u, ← ofBlockProfile_blockProfile w]
    apply ofBlockProfile_sublist_of_forall_le (blockProfile_ne_nil u) hf.length_eq.le
    intro i hi
    exact (List.forall₂_iff_get.mp hf).2 i hi (lt_of_lt_of_le hi hf.length_eq.le)

lemma sublist_iff_forall_blockProfile_le {u w : List (Fin 2)} (hz : zeroCount u = zeroCount w) :
    u <+ w ↔
      ∀ i (hi : i < zeroCount w + 1),
        (blockProfile u)[i]'(by rw [length_blockProfile, hz]; exact hi) ≤
          (blockProfile w)[i]'(by rw [length_blockProfile]; exact hi) := by
  rw [sublist_iff_blockProfile_le hz, List.forall₂_iff_get]
  constructor
  · intro ⟨_, h⟩ i hi
    exact h i (by rw [length_blockProfile, hz]; exact hi) (by rw [length_blockProfile]; exact hi)
  · intro h
    refine ⟨by rw [length_blockProfile, length_blockProfile, hz], fun i hi₁ hi₂ ↦ ?_⟩
    exact h i (by rwa [← length_blockProfile w])

/-! ### Deficiency lemma for non-saturated words -/

/-- Slot index immediately after the `r`-th zero (or slot `0` when `r = 0`) in `ofBlockProfile c`,
used to insert a `1` into the `r`-th block of ones. -/
def blockInsertSlot (c : List ℕ) (r : ℕ) : ℕ :=
  (c.take r).sum + r

lemma blockInsertSlot_def (c : List ℕ) (r : ℕ) :
    blockInsertSlot c r = (c.take r).sum + r :=
  rfl

private lemma insertDigit_length_add (x : Fin 2) (p v : List (Fin 2)) (q : ℕ) :
    insertDigit x (p.length + q) (p ++ v) = p ++ insertDigit x q v := by
  induction p with
  | nil => simp
  | cons y p' ih =>
    rw [List.length_cons, Nat.succ_add, List.cons_append, insertDigit_succ_cons, ih,
      List.cons_append]

lemma insertDigit_blockInsertSlot {c : List ℕ} {r : ℕ} (hr : r < c.length) :
    insertDigit 1 (blockInsertSlot c r) (ofBlockProfile c) =
      ofBlockProfile (c.set r (c[r] + 1)) := by
  induction r generalizing c with
  | zero =>
    rcases c with _ | ⟨a, rest⟩
    · simp at hr
    · simp [blockInsertSlot, ofBlockProfile_succ_cons]
  | succ r ih =>
    rcases c with _ | ⟨a, rest⟩
    · simp at hr
    · rcases rest with _ | ⟨b, rest'⟩
      · simp at hr
      · set c' := b :: rest'
        have hr' : r < c'.length := by simpa [c'] using hr
        have hslot : blockInsertSlot (a :: c') (r + 1) =
            (List.replicate a (1 : Fin 2) ++ [0]).length + blockInsertSlot c' r := by
          simp [blockInsertSlot, List.take_succ_cons]
          omega
        rw [hslot, ofBlockProfile_cons_cons,
          show List.replicate a (1 : Fin 2) ++ 0 :: ofBlockProfile (b :: rest') =
            (List.replicate a (1 : Fin 2) ++ [0]) ++ ofBlockProfile c' by
            simp [c', List.append_assoc],
          insertDigit_length_add, ih hr']
        simp only [List.set_cons_succ, List.getElem_cons_succ, List.append_assoc,
          List.singleton_append]
        have hne : c'.set r (c'[r] + 1) ≠ [] := by simp [c']
        rcases List.exists_cons_of_ne_nil hne with ⟨b', rest'', hset⟩
        rw [hset, ofBlockProfile_cons_cons]

lemma blockInsertSlot_le_length_ofBlockProfile {c : List ℕ} {r : ℕ} (hr : r < c.length) :
    blockInsertSlot c r ≤ (ofBlockProfile c).length := by
  have hc : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [blockInsertSlot, length_ofBlockProfile hc]
  have hsum : (c.take r).sum ≤ c.sum := by
    calc (c.take r).sum ≤ (c.take r).sum + (c.drop r).sum := Nat.le_add_right _ _
      _ = (c.take r ++ c.drop r).sum := (List.sum_append).symm
      _ = c.sum := by rw [List.take_append_drop]
  omega

private def capListSum : ℕ → List ℕ → List ℕ
  | _, [] => []
  | t, x :: xs => min t x :: capListSum (t - min t x) xs

private lemma length_capListSum (t : ℕ) (l : List ℕ) : (capListSum t l).length = l.length := by
  induction l generalizing t with
  | nil => rfl
  | cons x xs ih => simp [capListSum, ih]

private lemma forall₂_capListSum (t : ℕ) (l : List ℕ) :
    List.Forall₂ (· ≤ ·) (capListSum t l) l := by
  induction l generalizing t with
  | nil => simp [capListSum]
  | cons x xs ih => exact List.Forall₂.cons (min_le_right _ _) (ih _)

private lemma sum_capListSum_zero (l : List ℕ) : (capListSum 0 l).sum = 0 := by
  induction l with
  | nil => simp [capListSum]
  | cons x xs ih => simp [capListSum, ih]

private lemma sum_capListSum_of_le {t : ℕ} {l : List ℕ} (ht : t ≤ l.sum) :
    (capListSum t l).sum = t := by
  induction l generalizing t with
  | nil =>
    rw [List.sum_nil] at ht
    obtain rfl : t = 0 := by omega
    rfl
  | cons x xs ih =>
    rw [capListSum, List.sum_cons]
    rcases le_or_gt t x with htx | hxt
    · rw [min_eq_left htx, Nat.sub_self, sum_capListSum_zero, Nat.add_zero]
    · rw [min_eq_right hxt.le, ih (by simp only [List.sum_cons] at ht; omega)]
      omega

private def keepFirstZeros : ℕ → List (Fin 2) → List (Fin 2)
  | _, [] => []
  | m, a :: w =>
    if a = 0 then
      match m with
      | 0 => keepFirstZeros 0 w
      | m' + 1 => 0 :: keepFirstZeros m' w
    else 1 :: keepFirstZeros m w

private lemma keepFirstZeros_sublist (m : ℕ) (w : List (Fin 2)) : keepFirstZeros m w <+ w := by
  induction w generalizing m with
  | nil => simp [keepFirstZeros]
  | cons a w ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · cases m with
      | zero => exact (ih 0).cons 0
      | succ m' => exact (ih m').cons_cons 0
    · exact (ih m).cons_cons 1

private lemma oneCount_keepFirstZeros (m : ℕ) (w : List (Fin 2)) :
    oneCount (keepFirstZeros m w) = oneCount w := by
  induction w generalizing m with
  | nil => simp [keepFirstZeros]
  | cons a w ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · cases m with
      | zero => simp [keepFirstZeros, ih]
      | succ m' => simp [keepFirstZeros, ih]
    · simp [keepFirstZeros, ih]

private lemma zeroCount_keepFirstZeros (m : ℕ) (w : List (Fin 2)) :
    zeroCount (keepFirstZeros m w) = min m (zeroCount w) := by
  induction w generalizing m with
  | nil => simp [keepFirstZeros]
  | cons a w ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · cases m with
      | zero => simp [keepFirstZeros, ih]
      | succ m' =>
        change zeroCount (0 :: keepFirstZeros m' w) = min (m' + 1) (zeroCount (0 :: w))
        rw [zeroCount_zero_cons, zeroCount_zero_cons, ih]
        omega
    · simp [keepFirstZeros, ih]

private lemma sum_set_add (l : List ℕ) (i : ℕ) (hi : i < l.length) (x : ℕ) :
    (l.set i x).sum + l[i] = l.sum + x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => simp; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih i' (by simpa using hi)
      omega

/-- Deficiency witness for non-saturated words: if $w$ is not saturated and
$m^\ast = \min(\ell_0(w), \ell_1(w)+1)$, then $m^\ast \ge 1$ and there exist a subword
$v \trianglelefteq w$ with $\ell_0(v) = m^\ast$, $\ell_1(v) = m^\ast - 1$, and a slot
$q \le 2m^\ast - 1$ whose $1$-insertion fails to embed into $w$. -/
lemma exists_deficient_subword_of_not_isSaturated {w : List (Fin 2)} (hw : ¬ IsSaturated w) :
    let m := min (zeroCount w) (oneCount w + 1)
    1 ≤ m ∧ ∃ v, v <+ w ∧ zeroCount v = m ∧ oneCount v = m - 1 ∧
      ∃ q ≤ 2 * m - 1, ¬ (insertDigit 1 q v <+ w) := by
  intro m
  have hk_pos : 1 ≤ zeroCount w := by
    by_contra hk0
    exact hw (isSaturated_of_zeroCount_eq_zero (by omega))
  have hm_pos : 1 ≤ m := le_min hk_pos (by omega)
  refine ⟨hm_pos, ?_⟩
  rcases le_or_gt (zeroCount w) (oneCount w + 1) with hcase | hcase
  · have hm_eq : m = zeroCount w := min_eq_left hcase
    rw [isSaturated_iff_forall_getElem] at hw
    push Not at hw
    obtain ⟨r, hr, har⟩ := hw
    set a := blockProfile w
    change r < a.length at hr
    change a[r] < zeroCount w at har
    set target := zeroCount w - 1
    have har_le : a[r] ≤ target := by omega
    have htarget_le : target ≤ a.sum := by
      rw [sum_blockProfile]
      omega
    set a₀ := a.set r 0
    have ha₀_sum : a₀.sum + a[r] = a.sum := by simpa [a₀] using sum_set_add a r hr 0
    set c₀ := capListSum (target - a[r]) a₀
    have hc₀_len : c₀.length = a.length := by simp [c₀, length_capListSum, a₀]
    have hc₀_le : List.Forall₂ (· ≤ ·) c₀ a₀ := forall₂_capListSum _ _
    have hc₀_sum : c₀.sum = target - a[r] := sum_capListSum_of_le (by omega)
    have hr_c₀ : r < c₀.length := by omega
    have hc₀_r : c₀[r] = 0 := by
      have hget := (List.forall₂_iff_get.mp hc₀_le).2 r hr_c₀ (by simp [a₀, hr])
      have ha₀_r : a₀[r]'(by simp [a₀, hr]) = 0 := by simp [a₀]
      simp only [List.get_eq_getElem] at hget
      omega
    set c := c₀.set r a[r]
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by simp [c]; omega)
    have hc_len : c.length = a.length := by simp [c, hc₀_len]
    have hc_le : List.Forall₂ (· ≤ ·) c a := by
      rw [List.forall₂_iff_get]
      refine ⟨hc_len, fun i hi₁ hi₂ ↦ ?_⟩
      simp only [List.get_eq_getElem]
      by_cases hir : i = r
      · subst hir
        simp [c]
      · have hget := (List.forall₂_iff_get.mp hc₀_le).2 i (by simpa [c] using hi₁)
          (by simpa [a₀] using hi₂)
        simp only [List.get_eq_getElem] at hget
        have ha₀_i : a₀[i]'(by simpa [a₀] using hi₂) = a[i] := by
          simp [a₀, List.getElem_set_ne (Ne.symm hir)]
        have hc_i : c[i] = c₀[i]'(by simpa [c] using hi₁) :=
          List.getElem_set_ne (Ne.symm hir) _
        omega
    have hc_sum : c.sum = target := by
      have hs := sum_set_add c₀ r hr_c₀ a[r]
      rw [hc₀_r, hc₀_sum] at hs
      change c.sum + 0 = target - a[r] + a[r] at hs
      omega
    set v := ofBlockProfile c
    have hzv : zeroCount v = m := by
      rw [zeroCount_ofBlockProfile hc_ne, hc_len, length_blockProfile, hm_eq]
      omega
    have hov : oneCount v = m - 1 := by
      rw [oneCount_ofBlockProfile, hc_sum, hm_eq]
    have hvw : v <+ w := by
      rw [sublist_iff_blockProfile_le (by rw [hzv, hm_eq])]
      rwa [blockProfile_ofBlockProfile hc_ne]
    set q := blockInsertSlot c r
    have hq_le : q ≤ 2 * m - 1 := by
      have hq := blockInsertSlot_le_length_ofBlockProfile (by rw [hc_len]; exact hr : r < c.length)
      have hv_len : (ofBlockProfile c).length = 2 * m - 1 := by
        have hsum := zeroCount_add_oneCount v
        dsimp only [v] at hsum
        rw [hzv, hov] at hsum
        omega
      omega
    refine ⟨v, hvw, hzv, hov, q, hq_le, fun hsub ↦ ?_⟩
    rw [insertDigit_blockInsertSlot (by rw [hc_len]; exact hr : r < c.length)] at hsub
    have hc'_ne : c.set r (c[r]'(by rw [hc_len]; exact hr) + 1) ≠ [] :=
      List.ne_nil_of_length_pos (by simp; omega)
    have hz_ins : zeroCount (ofBlockProfile (c.set r (c[r] + 1))) = zeroCount w := by
      dsimp only [a] at hc_len
      rw [zeroCount_ofBlockProfile hc'_ne, List.length_set, hc_len, length_blockProfile]
      omega
    rw [sublist_iff_blockProfile_le hz_ins, blockProfile_ofBlockProfile hc'_ne] at hsub
    have hget := (List.forall₂_iff_get.mp hsub).2 r (by simp; omega) hr
    simp only [List.get_eq_getElem, List.getElem_set_self] at hget
    change c[r]'(by rw [hc_len]; exact hr) + 1 ≤ a[r] at hget
    have hcr : c[r]'(by rw [hc_len]; exact hr) = a[r] := by simp [c]
    omega
  · have hm_eq : m = oneCount w + 1 := min_eq_right (by omega)
    set v := keepFirstZeros m w
    have hvw : v <+ w := keepFirstZeros_sublist m w
    have hzv : zeroCount v = m := by
      rw [zeroCount_keepFirstZeros, min_eq_left (by omega)]
    have hov : oneCount v = m - 1 := by
      rw [oneCount_keepFirstZeros, hm_eq]
      omega
    refine ⟨v, hvw, hzv, hov, 0, by omega, fun hsub ↦ ?_⟩
    have ho_ins := oneCount_le_of_sublist hsub
    rw [insertDigit_zero, oneCount_one_cons, hov, hm_eq] at ho_ins
    omega

lemma exists_mem_levelSet_odd_neg_one_deficient {w : List (Fin 2)} (hw : ¬ IsSaturated w) :
    let m := min (zeroCount w) (oneCount w + 1)
    1 ≤ m ∧ ∃ v ∈ levelSet w (2 * m - 1) (-1), ∃ q ≤ 2 * m - 1, ¬ (insertDigit 1 q v <+ w) := by
  intro m
  obtain ⟨hm, v, hvw, hzv, hov, q, hq, hnot⟩ := exists_deficient_subword_of_not_isSaturated hw
  exact ⟨hm, v, (mem_levelSet_odd_neg_one hm).mpr ⟨hvw, hzv, hov⟩, q, hq, hnot⟩

/-! ### Enumerative combinatorics and Chebyshev tail bound -/

/-- Finset of all saturated binary words of length `ℓ`. -/
def saturatedWordsOfLength (ℓ : ℕ) : Finset (List (Fin 2)) :=
  ((Finset.univ : Finset (Fin ℓ → Fin 2)).image List.ofFn).filter IsSaturated

/-- Number $E(\ell)$ of saturated binary words of length $\ell$. -/
def saturatedCount (ℓ : ℕ) : ℕ :=
  (saturatedWordsOfLength ℓ).card

lemma saturatedWordsOfLength_def (ℓ : ℕ) :
    saturatedWordsOfLength ℓ =
      ((Finset.univ : Finset (Fin ℓ → Fin 2)).image List.ofFn).filter IsSaturated :=
  rfl

lemma saturatedCount_def (ℓ : ℕ) : saturatedCount ℓ = (saturatedWordsOfLength ℓ).card := rfl

lemma mem_saturatedWordsOfLength {ℓ : ℕ} {w : List (Fin 2)} :
    w ∈ saturatedWordsOfLength ℓ ↔ w.length = ℓ ∧ IsSaturated w := by
  simp only [saturatedWordsOfLength, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hsat⟩
    exact ⟨List.length_ofFn, hsat⟩
  · rintro ⟨rfl, hsat⟩
    exact ⟨⟨fun i ↦ w[i.1], List.ofFn_getElem⟩, hsat⟩

/-- Positivity of $\binom{\ell - k(k+1)}{k}$ holds if and only if $\ell \ge k(k+2)$. -/
lemma choose_sub_mul_succ_pos_iff (ℓ k : ℕ) :
    0 < Nat.choose (ℓ - k * (k + 1)) k ↔ k * (k + 2) ≤ ℓ := by
  rw [Nat.pos_iff_ne_zero, Nat.choose_ne_zero_iff]
  have hmul : k * (k + 2) = k * (k + 1) + k := by ring
  rw [hmul]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · omega

private def wordsWithZeros (N k : ℕ) : Finset (List (Fin 2)) :=
  ((Finset.univ : Finset (Fin N → Fin 2)).image List.ofFn).filter (fun u ↦ zeroCount u = k)

private lemma mem_wordsWithZeros {N k : ℕ} {u : List (Fin 2)} :
    u ∈ wordsWithZeros N k ↔ u.length = N ∧ zeroCount u = k := by
  simp only [wordsWithZeros, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hz⟩
    exact ⟨List.length_ofFn, hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨⟨fun i ↦ u[i.1], List.ofFn_getElem⟩, hz⟩

private lemma zeroCount_ofFn (N : ℕ) (f : Fin N → Fin 2) :
    zeroCount (List.ofFn f) = (Finset.univ.filter (fun i ↦ f i = 0)).card := by
  rw [Finset.card_filter]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, zeroCount_cons, Fin.sum_univ_succ, ih (fun i ↦ f i.succ)]
    omega

private lemma card_wordsWithZeros (N k : ℕ) :
    (wordsWithZeros N k).card = Nat.choose N k := by
  have hpow : (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card = Nat.choose N k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij
    (fun u hu ↦ Finset.univ.filter (fun i : Fin N ↦
      u[i.1]'(by rw [(mem_wordsWithZeros.mp hu).1]; exact i.isLt) = 0))
    ?_ ?_ ?_
  · intro u hu
    obtain ⟨hlen, hz⟩ := mem_wordsWithZeros.mp hu
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hu_eq : u = List.ofFn (fun i : Fin N ↦ u[i.1]'(by rw [hlen]; exact i.isLt)) := by
      subst hlen
      exact List.ofFn_getElem.symm
    have hzc := zeroCount_ofFn N (fun i : Fin N ↦ u[i.1]'(by rw [hlen]; exact i.isLt))
    rw [← hu_eq, hz] at hzc
    exact hzc.symm
  · intro u₁ hu₁ u₂ hu₂ hfilt
    obtain ⟨hlen₁, _⟩ := mem_wordsWithZeros.mp hu₁
    obtain ⟨hlen₂, _⟩ := mem_wordsWithZeros.mp hu₂
    apply List.ext_getElem (hlen₁.trans hlen₂.symm)
    intro i hi₁ hi₂
    have hmem : (⟨i, by omega⟩ : Fin N) ∈ Finset.univ.filter (fun j : Fin N ↦
        u₁[j.1]'(by rw [hlen₁]; exact j.isLt) = 0) ↔
      (⟨i, by omega⟩ : Fin N) ∈ Finset.univ.filter (fun j : Fin N ↦
        u₂[j.1]'(by rw [hlen₂]; exact j.isLt) = 0) := by rw [hfilt]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases fin2_eq_zero_or_one u₁[i] with h1 | h1 <;>
      rcases fin2_eq_zero_or_one u₂[i] with h2 | h2 <;> simp_all
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    let f : Fin N → Fin 2 := fun i ↦ if i ∈ S then 0 else 1
    refine ⟨List.ofFn f, mem_wordsWithZeros.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
    · rw [zeroCount_ofFn, ← hS.2]
      congr 1
      exact Finset.ext fun i ↦ by simp [f]
    · exact Finset.ext fun i ↦ by simp [f]

private lemma sum_map_sub_add_length_mul (l : List ℕ) (k : ℕ) (h : ∀ a ∈ l, k ≤ a) :
    (l.map (· - k)).sum + l.length * k = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ih' := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private lemma card_saturatedWordsOfLength_filter_zeroCount (ℓ k : ℕ) :
    ((saturatedWordsOfLength ℓ).filter (fun w ↦ zeroCount w = k)).card =
      Nat.choose (ℓ - k * (k + 1)) k := by
  by_cases hle : k * (k + 2) ≤ ℓ
  · have hmul : k * (k + 2) = k * (k + 1) + k := by ring
    rw [← card_wordsWithZeros (ℓ - k * (k + 1)) k]
    refine Finset.card_bij
      (fun w _ ↦ ofBlockProfile ((blockProfile w).map (· - k))) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, mem_saturatedWordsOfLength] at hw
      obtain ⟨⟨hw_len, hsat⟩, hk⟩ := hw
      set c := blockProfile w
      have hc_ne : c ≠ [] := blockProfile_ne_nil w
      set d := c.map (· - k)
      have hd_ne : d ≠ [] :=
        List.ne_nil_of_length_pos (by
          dsimp only [d]; rw [List.length_map]; exact List.length_pos_of_ne_nil hc_ne)
      have hc_len : c.length = k + 1 := by rw [length_blockProfile, hk]
      have hd_sum : d.sum + c.length * k = c.sum :=
        sum_map_sub_add_length_mul c k (fun a ha ↦ hk ▸ hsat a ha)
      rw [mem_wordsWithZeros]
      refine ⟨?_, ?_⟩
      · rw [length_ofBlockProfile hd_ne, List.length_map, hc_len]
        rw [hc_len] at hd_sum
        have htot := zeroCount_add_oneCount w
        rw [hk, hw_len, ← sum_blockProfile w] at htot
        change k + c.sum = ℓ at htot
        have hmul1 : k * (k + 1) = (k + 1) * k := by ring
        omega
      · rw [zeroCount_ofBlockProfile hd_ne, List.length_map, hc_len]
        omega
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_filter, mem_saturatedWordsOfLength] at hw₁ hw₂
      obtain ⟨⟨_, hsat₁⟩, hz₁⟩ := hw₁
      obtain ⟨⟨_, hsat₂⟩, hz₂⟩ := hw₂
      have hd₁ : (blockProfile w₁).map (· - k) ≠ [] :=
        List.ne_nil_of_length_pos
          (by rw [List.length_map]; exact List.length_pos_of_ne_nil (blockProfile_ne_nil w₁))
      have hd₂ : (blockProfile w₂).map (· - k) ≠ [] :=
        List.ne_nil_of_length_pos
          (by rw [List.length_map]; exact List.length_pos_of_ne_nil (blockProfile_ne_nil w₂))
      have hbp := (ofBlockProfile_inj hd₁ hd₂).mp heq
      have hback : ∀ {l : List ℕ}, (∀ a ∈ l, k ≤ a) → (l.map (· - k)).map (· + k) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx := hl x List.mem_cons_self
          have ih' := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
          simp only [List.map_cons, Nat.sub_add_cancel hx, ih']
      have hprof : blockProfile w₁ = blockProfile w₂ := by
        rw [← hback (fun a ha ↦ hz₁ ▸ hsat₁ a ha), hbp, hback (fun a ha ↦ hz₂ ▸ hsat₂ a ha)]
      rw [← ofBlockProfile_blockProfile w₁, hprof, ofBlockProfile_blockProfile]
    · intro u hu
      obtain ⟨hu_len, hu_z⟩ := mem_wordsWithZeros.mp hu
      set d := blockProfile u
      have hd_ne : d ≠ [] := blockProfile_ne_nil u
      have hd_len : d.length = k + 1 := by rw [length_blockProfile, hu_z]
      have hd_sum : d.sum = ℓ - k * (k + 2) := by
        have htot := zeroCount_add_oneCount u
        rw [hu_z, hu_len, ← sum_blockProfile u] at htot
        change k + d.sum = ℓ - k * (k + 1) at htot
        omega
      set c := d.map (· + k)
      have hc_ne : c ≠ [] :=
        List.ne_nil_of_length_pos (by
          dsimp only [c]; rw [List.length_map]; exact List.length_pos_of_ne_nil hd_ne)
      have hc_sum : c.sum = d.sum + d.length * k := by
        dsimp only [c]
        clear hu_len hu_z hle hd_ne hd_len hd_sum hmul
        induction d with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      set w := ofBlockProfile c
      have hw_z : zeroCount w = k := by
        rw [zeroCount_ofBlockProfile hc_ne, List.length_map, hd_len]
        omega
      have hw_len : w.length = ℓ := by
        rw [length_ofBlockProfile hc_ne, List.length_map, hd_len, hc_sum, hd_len, hd_sum]
        have hmul1 : (k + 1) * k = k * (k + 1) := by ring
        omega
      have hw_sat : IsSaturated w := by
        rw [isSaturated_ofBlockProfile hc_ne, List.length_map, hd_len]
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨x, _, rfl⟩ := ha
        omega
      refine ⟨w, by
        simp only [Finset.mem_filter, mem_saturatedWordsOfLength]
        exact ⟨⟨hw_len, hw_sat⟩, hw_z⟩, ?_⟩
      have hback : c.map (· - k) = d := by
        dsimp only [c]
        rw [List.map_map]
        simp [Function.comp_def]
      rw [blockProfile_ofBlockProfile hc_ne, hback, ofBlockProfile_blockProfile]
  · have hzero : Nat.choose (ℓ - k * (k + 1)) k = 0 := by
      by_contra hne
      have hpos : 0 < Nat.choose (ℓ - k * (k + 1)) k := Nat.pos_of_ne_zero hne
      exact hle ((choose_sub_mul_succ_pos_iff ℓ k).mp hpos)
    rw [hzero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [Finset.mem_filter, mem_saturatedWordsOfLength] at hw
    obtain ⟨⟨hw_len, hsat⟩, hw_z⟩ := hw
    have hge := length_ge_of_isSaturated hsat
    rw [hw_z, hw_len] at hge
    exact hle hge

/-- Exact binomial enumeration formula $E(\ell) = \sum_{k=0}^\ell \binom{\ell - k(k+1)}{k}$
for the number of saturated binary words of length $\ell$. -/
lemma saturatedCount_eq_sum (ℓ : ℕ) :
    saturatedCount ℓ = ∑ k ∈ Finset.range (ℓ + 1), Nat.choose (ℓ - k * (k + 1)) k := by
  rw [saturatedCount]
  have hpart : (saturatedWordsOfLength ℓ).card =
      ∑ k ∈ Finset.range (ℓ + 1),
        ((saturatedWordsOfLength ℓ).filter (fun w ↦ zeroCount w = k)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro w hw
    rw [Finset.mem_coe, Finset.mem_range]
    have hlen := (mem_saturatedWordsOfLength.mp hw).1
    have hle := zeroCount_le_length w
    omega
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact card_saturatedWordsOfLength_filter_zeroCount ℓ k

/-- Infinite-series form $E(\ell) = \sum'_{k \in \mathbb{N}} \binom{\ell - k(k+1)}{k}$ of the
saturated-word count. -/
lemma saturatedCount_eq_tsum (ℓ : ℕ) :
    saturatedCount ℓ = ∑' k : ℕ, Nat.choose (ℓ - k * (k + 1)) k := by
  rw [saturatedCount_eq_sum]
  symm
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  by_contra hne
  have hpos : 0 < Nat.choose (ℓ - k * (k + 1)) k := Nat.pos_of_ne_zero hne
  have hle := (choose_sub_mul_succ_pos_iff ℓ k).mp hpos
  have hk_le : k ≤ k * (k + 2) := Nat.le_mul_of_pos_right k (by omega)
  omega

/-- Variance identity $\sum_{w \in \{0,1\}^\ell} (2\ell_0(w) - \ell)^2 = \ell \cdot 2^\ell$. -/
lemma sum_sq_balance_words (ℓ : ℕ) :
    ∑ w ∈ (Finset.univ : Finset (Fin ℓ → Fin 2)),
      ((2 * zeroCount (List.ofFn w) : ℤ) - ℓ) ^ 2 = ℓ * 2 ^ ℓ := by
  induction ℓ with
  | zero =>
    simp
  | succ ℓ ih =>
    have heq : ∑ w ∈ (Finset.univ : Finset (Fin (ℓ + 1) → Fin 2)),
        ((2 * zeroCount (List.ofFn w) : ℤ) - ↑(ℓ + 1)) ^ 2 =
      ∑ p : Fin 2 × (Fin ℓ → Fin 2),
        ((2 * zeroCount (List.ofFn (Fin.cons p.1 p.2)) : ℤ) - ↑(ℓ + 1)) ^ 2 := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (ℓ + 1) ↦ Fin 2)).symm _ _ fun w ↦ ?_
      simp [Fin.consEquiv_symm_apply]
    rw [heq, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [List.ofFn_cons, zeroCount_zero_cons, zeroCount_one_cons]
    have hsum :
        (∑ v : Fin ℓ → Fin 2,
          ((2 * (zeroCount (List.ofFn v) + 1 : ℕ) : ℤ) - ↑(ℓ + 1)) ^ 2) +
        (∑ v : Fin ℓ → Fin 2,
          ((2 * zeroCount (List.ofFn v) : ℤ) - ↑(ℓ + 1)) ^ 2) =
        ∑ v : Fin ℓ → Fin 2,
          (2 * (((2 * zeroCount (List.ofFn v) : ℤ) - ℓ) ^ 2) + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      push_cast
      ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring

/-- Chebyshev tail bound $\ell \cdot E(\ell) \le 4 \cdot 2^\ell$ for $\ell \ge 16$, implying that
saturated words have asymptotic density zero. -/
lemma saturatedCount_mul_le : ∀ ℓ, 16 ≤ ℓ → ℓ * saturatedCount ℓ ≤ 4 * 2 ^ ℓ := by
  intro ℓ hℓ
  let S : Finset (Fin ℓ → Fin 2) :=
    Finset.univ.filter (fun w ↦ IsSaturated (List.ofFn w))
  have hcard : S.card = saturatedCount ℓ := by
    rw [saturatedCount, saturatedWordsOfLength, Finset.filter_image,
      Finset.card_image_of_injective _ List.ofFn_injective]
  have hbound : ∀ w ∈ S, (ℓ : ℤ) ^ 2 ≤ 4 * ((2 * zeroCount (List.ofFn w) : ℤ) - ℓ) ^ 2 := by
    intro w hw
    have hsat : IsSaturated (List.ofFn w) := (Finset.mem_filter.mp hw).2
    have hsq := zeroCount_sq_le_length_of_isSaturated hsat
    rw [List.length_ofFn] at hsq
    set k := zeroCount (List.ofFn w)
    have h4k_sq : (4 * k) ^ 2 ≤ ℓ ^ 2 := by
      calc (4 * k) ^ 2 = 16 * k ^ 2 := by ring
        _ ≤ 16 * ℓ := Nat.mul_le_mul_left 16 hsq
        _ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hℓ
        _ = ℓ ^ 2 := (sq ℓ).symm
    have h4k : 4 * k ≤ ℓ := by nlinarith
    have hint : (ℓ : ℤ) ≤ 2 * (ℓ : ℤ) - 4 * (k : ℤ) := by omega
    have hsqz : (ℓ : ℤ) ^ 2 ≤ (2 * (ℓ : ℤ) - 4 * (k : ℤ)) ^ 2 := by nlinarith
    calc (ℓ : ℤ) ^ 2 ≤ (2 * (ℓ : ℤ) - 4 * (k : ℤ)) ^ 2 := hsqz
      _ = 4 * ((2 * (k : ℤ) - ℓ) ^ 2) := by ring
  have hsum_le : (ℓ : ℤ) ^ 2 * (saturatedCount ℓ : ℤ) ≤ 4 * ((ℓ : ℤ) * 2 ^ ℓ) := by
    calc (ℓ : ℤ) ^ 2 * (saturatedCount ℓ : ℤ)
        = (S.card : ℤ) * (ℓ : ℤ) ^ 2 := by rw [hcard]; ring
      _ = ∑ _ ∈ S, (ℓ : ℤ) ^ 2 := by simp [Finset.sum_const]
      _ ≤ ∑ w ∈ S, 4 * ((2 * zeroCount (List.ofFn w) : ℤ) - ℓ) ^ 2 :=
        Finset.sum_le_sum hbound
      _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin ℓ → Fin 2)),
            4 * ((2 * zeroCount (List.ofFn w) : ℤ) - ℓ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = 4 * ∑ w ∈ (Finset.univ : Finset (Fin ℓ → Fin 2)),
            ((2 * zeroCount (List.ofFn w) : ℤ) - ℓ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = 4 * ((ℓ : ℤ) * 2 ^ ℓ) := by rw [sum_sq_balance_words]
  have hℓ_pos : (0 : ℤ) < ℓ := by omega
  have hcancel : (ℓ : ℤ) * (saturatedCount ℓ : ℤ) ≤ 4 * 2 ^ ℓ := by nlinarith
  exact_mod_cast hcancel

/-! ### Benchmark evaluations -/

lemma isSaturated_oneZeroOne : IsSaturated [1, 0, 1] := by
  decide

lemma not_isSaturated_zeroOne : ¬ IsSaturated [0, 1] := by
  decide

lemma shortestSaturatedWord_zero : shortestSaturatedWord 0 = [] := by
  decide

lemma shortestSaturatedWord_one : shortestSaturatedWord 1 = [1, 0, 1] := by
  decide

lemma shortestSaturatedWord_two : shortestSaturatedWord 2 = [1, 1, 0, 1, 1, 0, 1, 1] := by
  decide

lemma saturatedCount_zero : saturatedCount 0 = 1 := by
  rw [saturatedCount_eq_sum]
  decide

lemma saturatedCount_three : saturatedCount 3 = 2 := by
  rw [saturatedCount_eq_sum]
  decide

end Papers.arxiv_2608_24948
