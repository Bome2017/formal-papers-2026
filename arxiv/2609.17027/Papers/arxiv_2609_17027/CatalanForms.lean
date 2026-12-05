module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2609_17027.Contours
public import Papers.arxiv_2609_17027.Projection

/-!
# Catalan Normal Forms, Frid's Five Four-Palindrome Forms, and Worked Examples

This module completes the main structural characterization of bounded palindromic length in free
groups, under standard Lean axioms:

1. **Catalan closure lemma**: wrapping any free word `A` and its parity-determined return word
   `returnWord r A` (`A⁻¹` for even `r`, `A.reverse` for odd `r`) around a product of `r`
   palindromes yields a product of `r` palindromes via alternating `θ`-twisted conjugation factors.
2. **Sufficiency of Catalan templates**: every literal `k`-leaf Catalan template instance
   represents an element of palindromic length at most `k`.
3. **Catalan template characterization**: for any basis `X`, any freely reduced word
   `w : List (X × Bool)` representing `g : FreeGroup X`, and any `k ≥ 1`, `palindromicLength g ≤ k`
   if and only if `w` is a literal instance of the Catalan template of some ordered full binary tree
   with `k` leaves (counted by `catalan (k - 1) = (2 * k - 2).choose (k - 1) / k`), together with
   explicit `k = 1, 2, 3` specializations and `g.toWord` versions.
4. **Frid's four-palindrome classification**: specializing `k = 4` proves that
   `palindromicLength g ≤ 4` if and only if the reduced word `w` of `g` literally matches one of
   Frid's five four-leaf forms (`IsFridFourForm w`), including both arbitrary-basis and finite-rank
   `FreeGroup (Fin n)` formulations.
5. **Group-theoretic vs. monoid-cutting example**: for distinct letters `a ≠ b`, the reduced word
   `w = a b a⁻¹ b⁻¹ a b` contains no contiguous palindrome subword of length `> 1` (requiring `6`
   factors in literal palindromic cutting), admits the four-palindrome factorization
   `(a)(b a⁻¹ b)(b⁻³)(b a b)`, lifts in the Coxeter extension to `(s_a s_0 s_b)^3` with maximum
   noncrossing matching size `2`, and therefore satisfies `palindromicLength (FreeGroup.mk w) = 4`.

## Main declarations

* `Papers.arxiv_2609_17027.isPalindromeProd_mk_mul_returnWord`,
  `Papers.arxiv_2609_17027.isPalindromeProd_mk_append_returnWord`: closure of `r`-palindrome
  products under parity-return wrapping `A h returnWord r A`.
* `Papers.arxiv_2609_17027.isPalindromeProd_catalanTemplateWord`,
  `Papers.arxiv_2609_17027.isPalindromeProd_of_isCatalanInstance`,
  `Papers.arxiv_2609_17027.palindromicLength_le_leafCount_of_isCatalanInstance`: sufficiency of
  literal Catalan word templates.
* `Papers.arxiv_2609_17027.palindromicLength_le_iff_exists_isCatalanInstance`,
  `Papers.arxiv_2609_17027.palindromicLength_le_iff_exists_mem_treesOfNumNodesEq`,
  `Papers.arxiv_2609_17027.catalan_template_characterization`,
  `Papers.arxiv_2609_17027.palindromicLength_le_iff_exists_isCatalanInstance_toWord`:
  equivalence between `palindromicLength g ≤ k` (`1 ≤ k`) and literal `k`-leaf Catalan template
  membership together with the Catalan shape count `catalan (k - 1)`.
* `Papers.arxiv_2609_17027.palindromicLength_le_one_iff_isPalindromeWord`,
  `Papers.arxiv_2609_17027.palindromicLength_le_two_iff`,
  `Papers.arxiv_2609_17027.palindromicLength_le_three_iff`: small-length normal-form
  corollaries (`k = 1, 2, 3`).
* `Papers.arxiv_2609_17027.palindromicLength_le_four_iff_isFridFourForm`,
  `Papers.arxiv_2609_17027.palindromicLength_le_four_iff_isFridFourForm_toWord`,
  `Papers.arxiv_2609_17027.palindromicLength_le_four_iff_isFridFourForm_fin`: Frid's
  four-palindrome classification (`k = 4`) for arbitrary bases and finite ranks `Fin n`.
* `Papers.arxiv_2609_17027.exampleWord`,
  `Papers.arxiv_2609_17027.isReduced_exampleWord`,
  `Papers.arxiv_2609_17027.reverse_ne_of_infix_exampleWord`,
  `Papers.arxiv_2609_17027.six_le_length_of_flatten_isPalindromeWord_exampleWord`,
  `Papers.arxiv_2609_17027.palindromicLength_exampleWord_le_four`,
  `Papers.arxiv_2609_17027.wordProd_exampleCoxeterWord`,
  `Papers.arxiv_2609_17027.coxeterEncode_exampleWord`,
  `Papers.arxiv_2609_17027.exampleWitnessMatching`,
  `Papers.arxiv_2609_17027.minUnmatched_exampleCoxeterWord`,
  `Papers.arxiv_2609_17027.reflectionLength_exampleWord_mul_parityInvolution`,
  `Papers.arxiv_2609_17027.palindromicLength_exampleWord_eq_four`: complete verification of
  `palindromicLength (a b a⁻¹ b⁻¹ a b) = 4`.

## Source correspondence

Sections 6–8 of `main_.tex` (`arXiv:2609.17027v1`, `2026-09-15`):
* Section 6, `\label{lem:closure}` (Lemma 6.1): `isPalindromeProd_mk_mul_returnWord`,
  `isPalindromeProd_mk_append_returnWord`.
* Section 6, `\label{prop:template-sufficient}` (Proposition 6.2):
  `isPalindromeProd_catalanTemplateWord`, `isPalindromeProd_of_isCatalanInstance`,
  `palindromicLength_le_leafCount_of_isCatalanInstance`.
* Section 6, `\label{thm:catalan}` (Theorem 6.3), first templates (`k = 1, 2, 3`), and
  `\label{rem:arbitrary-state}` (Remark 6.4): `palindromicLength_le_iff_exists_isCatalanInstance`,
  `palindromicLength_le_iff_exists_mem_treesOfNumNodesEq`, `catalan_template_characterization`,
  `palindromicLength_le_iff_exists_isCatalanInstance_toWord`,
  `palindromicLength_le_one_iff_isPalindromeWord`, `palindromicLength_le_two_iff`,
  `palindromicLength_le_three_iff`.
* Section 7, `\label{cor:frid}` (Corollary 7.1) and Section 8 finite-rank statement:
  `palindromicLength_le_four_iff_isFridFourForm`,
  `palindromicLength_le_four_iff_isFridFourForm_toWord`,
  `palindromicLength_le_four_iff_isFridFourForm_fin`.
* Section 8, Example (`w = a b a⁻¹ b⁻¹ a b`, lines 1422–1447): `exampleWord`,
  `isReduced_exampleWord`, `reverse_ne_of_infix_exampleWord`,
  `six_le_length_of_flatten_isPalindromeWord_exampleWord`,
  `palindromicLength_exampleWord_le_four`, `wordProd_exampleCoxeterWord`,
  `coxeterEncode_exampleWord`, `exampleWitnessMatching`, `minUnmatched_exampleCoxeterWord`,
  `reflectionLength_exampleWord_mul_parityInvolution`, `palindromicLength_exampleWord_eq_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

/-! ### 1. Catalan closure under parity-return wrapping -/

section CatalanClosure

variable {X : Type*}

private lemma mk_returnWord (r : ℕ) (A : List (X × Bool)) :
    FreeGroup.mk (returnWord r A) =
      if r % 2 = 0 then (FreeGroup.mk A)⁻¹ else (palindromicAut X (FreeGroup.mk A))⁻¹ := by
  rw [returnWord_def]
  split_ifs
  · exact FreeGroup.inv_mk.symm
  · rw [palindromicAut_mk, inv_inv]

private def wrapFactor (a : FreeGroup X) (i : ℕ) (p : FreeGroup X) : FreeGroup X :=
  if i % 2 = 0 then a * p * (palindromicAut X a)⁻¹ else palindromicAut X a * p * a⁻¹

private lemma isPalindrome_wrapFactor {a p : FreeGroup X} (hp : IsPalindrome p) (i : ℕ) :
    IsPalindrome (wrapFactor a i p) := by
  rw [isPalindrome_iff_palindromicAut_eq_inv] at hp ⊢
  rw [wrapFactor]
  split_ifs
  · rw [map_mul, map_mul, map_inv, hp, palindromicAut_apply_palindromicAut]
    group
  · rw [map_mul, map_mul, map_inv, hp, palindromicAut_apply_palindromicAut]
    group

private lemma prod_mapIdx_wrapFactor (a : FreeGroup X) (L : List (FreeGroup X)) :
    (L.mapIdx (wrapFactor a)).prod =
      if L = [] then 1
      else a * L.prod * (if L.length % 2 = 0 then a⁻¹ else (palindromicAut X a)⁻¹) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L p ih =>
    have hne : L ++ [p] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil p [])
    rw [List.mapIdx_append, List.prod_append, List.mapIdx_cons, List.mapIdx_nil,
      List.prod_singleton, Nat.zero_add, ite_eq_right hne, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton]
    cases L with
    | nil =>
      simp [wrapFactor]
    | cons q tl =>
      have hlne : q :: tl ≠ [] := List.cons_ne_nil q tl
      rw [ih, ite_eq_right hlne, wrapFactor]
      rcases Nat.mod_two_eq_zero_or_one (q :: tl).length with h0 | h1
      · have hmod : ((q :: tl).length + 1) % 2 = 1 := by omega
        rw [h0, hmod]
        simp
        group
      · have hmod : ((q :: tl).length + 1) % 2 = 0 := by omega
        rw [h1, hmod]
        simp
        group

/-- Catalan closure lemma: wrapping any free word `A` and its parity-determined return word
`returnWord r A` around a product `h` of `r` palindromes yields a product of `r` palindromes. -/
theorem isPalindromeProd_mk_mul_returnWord {r : ℕ} {h : FreeGroup X} (A : List (X × Bool))
    (hh : IsPalindromeProd r h) :
    IsPalindromeProd r (FreeGroup.mk A * h * FreeGroup.mk (returnWord r A)) := by
  cases r with
  | zero =>
    rw [isPalindromeProd_zero_iff] at hh ⊢
    subst hh
    rw [mk_returnWord, Nat.zero_mod, ite_eq_left rfl, mul_one, mul_inv_cancel]
  | succ n =>
    obtain ⟨L, hlen, hall, hprod⟩ := hh
    have hlne : L ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hlen
      omega
    refine ⟨L.mapIdx (wrapFactor (FreeGroup.mk A)), by simp [hlen], ?_, ?_⟩
    · intro q hq
      rw [List.mem_iff_getElem] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      rw [List.length_mapIdx] at hi
      rw [List.getElem_mapIdx]
      exact isPalindrome_wrapFactor (hall L[i] (List.getElem_mem hi)) i
    · rw [prod_mapIdx_wrapFactor, ite_eq_right hlne, hlen, hprod, mk_returnWord]

/-- Word-level Catalan closure lemma: for any words `A, B : List (X × Bool)` where `FreeGroup.mk B`
is a product of `r` palindromes, `FreeGroup.mk (A ++ B ++ returnWord r A)` is again a product of
`r` palindromes. -/
theorem isPalindromeProd_mk_append_returnWord {r : ℕ} (A B : List (X × Bool))
    (hB : IsPalindromeProd r (FreeGroup.mk B)) :
    IsPalindromeProd r (FreeGroup.mk (A ++ B ++ returnWord r A)) := by
  have hmk : FreeGroup.mk (A ++ B ++ returnWord r A) =
      FreeGroup.mk A * FreeGroup.mk B * FreeGroup.mk (returnWord r A) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  rw [hmk]
  exact isPalindromeProd_mk_mul_returnWord A hB

end CatalanClosure

/-! ### 2. Sufficiency of Catalan templates -/

section TemplateSufficiency

variable {X : Type*}

/-- Every Catalan word template `catalanTemplateWord T A P` whose leaf words `P x` represent
palindromes in `FreeGroup X` evaluates in `FreeGroup X` to a product of `leafCount T`
palindromes. -/
theorem isPalindromeProd_catalanTemplateWord_of_isPalindrome (T : BinaryTree Unit)
    (A : InternalVertex T → List (X × Bool)) (P : LeafVertex T → List (X × Bool))
    (hP : ∀ x, IsPalindrome (FreeGroup.mk (P x))) :
    IsPalindromeProd (leafCount T) (FreeGroup.mk (catalanTemplateWord T A P)) := by
  induction T with
  | nil =>
    rw [leafCount_nil, catalanTemplateWord_nil, isPalindromeProd_one_iff]
    exact hP ()
  | node _ l r ihl ihr =>
    rw [leafCount_node, catalanTemplateWord_node]
    have hl := ihl (fun x ↦ A (Sum.inr (Sum.inl x))) (fun x ↦ P (Sum.inl x))
      (fun x ↦ hP (Sum.inl x))
    have hr := ihr (fun x ↦ A (Sum.inr (Sum.inr x))) (fun x ↦ P (Sum.inr x))
      (fun x ↦ hP (Sum.inr x))
    have hmid : IsPalindromeProd (leafCount l + leafCount r)
        (FreeGroup.mk
          (catalanTemplateWord l (fun x ↦ A (Sum.inr (Sum.inl x))) (fun x ↦ P (Sum.inl x)) ++
            catalanTemplateWord r (fun x ↦ A (Sum.inr (Sum.inr x))) (fun x ↦ P (Sum.inr x)))) := by
      rw [← FreeGroup.mul_mk]
      exact hl.mul hr
    simpa [List.append_assoc] using isPalindromeProd_mk_append_returnWord (A (Sum.inl ())) _ hmid

/-- Every Catalan word template `catalanTemplateWord T A P` whose leaf assignments are
palindrome words (`IsPalindromeWord (P x)`) represents a product of `leafCount T` palindromes. -/
theorem isPalindromeProd_catalanTemplateWord (T : BinaryTree Unit)
    (A : InternalVertex T → List (X × Bool)) (P : LeafVertex T → List (X × Bool))
    (hP : ∀ x, IsPalindromeWord (P x)) :
    IsPalindromeProd (leafCount T) (FreeGroup.mk (catalanTemplateWord T A P)) :=
  isPalindromeProd_catalanTemplateWord_of_isPalindrome T A P fun x ↦ (hP x).isPalindrome_mk

/-- Every literal Catalan template instance on `T` represents a product of `leafCount T`
palindromes in `FreeGroup X`. -/
theorem isPalindromeProd_of_isCatalanInstance {T : BinaryTree Unit} {w : List (X × Bool)}
    (h : IsCatalanInstance T w) :
    IsPalindromeProd (leafCount T) (FreeGroup.mk w) := by
  obtain ⟨A, P, hP, rfl⟩ := isCatalanInstance_iff.mp h
  exact isPalindromeProd_catalanTemplateWord T A P hP

/-- Every literal instance of a `k`-leaf Catalan template represents an element of palindromic
length at most `k`. -/
theorem palindromicLength_le_leafCount_of_isCatalanInstance {T : BinaryTree Unit}
    {w : List (X × Bool)} (h : IsCatalanInstance T w) :
    palindromicLength (FreeGroup.mk w) ≤ leafCount T :=
  palindromicLength_le_of_isPalindromeProd (isPalindromeProd_of_isCatalanInstance h)

end TemplateSufficiency

/-! ### 3. Main Catalan template characterization -/

section CatalanCharacterization

private def leftComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => BinaryTree.node () (leftComb n) .nil

@[simp]
private lemma leafCount_leftComb (n : ℕ) : leafCount (leftComb n) = n + 1 := by
  induction n with
  | zero => simp [leftComb, leafCount_nil]
  | succ n ih => simp [leftComb, ih]

/-- Forward implication of the Catalan template characterization: if `w` is a freely reduced
representative of `g : FreeGroup X` with `palindromicLength g ≤ k` (`1 ≤ k`), then `w` is a literal
instance of the Catalan template of some ordered full binary tree `T` with `k` leaves. -/
theorem exists_isCatalanInstance_of_palindromicLength_le {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g)
    {k : ℕ} (hk : 1 ≤ k) (hpl : palindromicLength g ≤ k) :
    ∃ T : BinaryTree Unit, leafCount T = k ∧ IsCatalanInstance T w := by
  let cs := palindromicExtensionCoxeterSystem X
  have hM : (CoxeterMatrix.universal (Option X)).IsUniversal :=
    CoxeterMatrix.isUniversal_universal (Option X)
  let h := SemidirectProduct.inl g * parityInvolution ^ (k % 2)
  have hrl : cs.reflectionLength h ≤ k :=
    (palindromicLength_le_iff_reflectionLength_le g k).mp hpl
  obtain ⟨v, hv_red, hv_prod⟩ := cs.exists_isReduced h
  obtain ⟨P, hP⟩ := exists_unmatchedCount_eq_minUnmatched v
  have hm_eq : P.unmatchedCount = cs.reflectionLength h := by
    rw [hP, minUnmatched_eq_reflectionLength cs hM hv_red hv_prod.symm]
  have hv_rec :=
    length_mod_two_and_coxeterProject_eq_of_isReduced_mod_two hw hmk hv_red hv_prod.symm
  have hm_mod : P.unmatchedCount % 2 = k % 2 := by
    rw [P.unmatchedCount_mod_two, hv_rec.1]
  by_cases hm_pos : 0 < P.unmatchedCount
  · obtain ⟨T, U, Q, hleaf, hQ, hcontour⟩ :=
      exists_coxeterContour_of_isReduced cs hM hv_red P hm_pos
    have hcontour_red : cs.IsReduced (coxeterContourWord T U Q) := by
      rwa [hcontour]
    have hinst_v : IsCatalanInstance T (coxeterProject false v) := by
      rw [← hcontour]
      exact isCatalanInstance_coxeterContourWord_of_isReduced false hcontour_red hQ
    rw [hv_rec.2] at hinst_v
    exact hinst_v.exists_of_le_of_mod_two_eq (hleaf.trans_le (hm_eq ▸ hrl)) (hleaf ▸ hm_mod)
  · have hm0 : P.unmatchedCount = 0 := Nat.eq_zero_of_not_pos hm_pos
    have hrl0 : cs.reflectionLength h = 0 := hm_eq.symm.trans hm0
    have hh1 : h = 1 := cs.reflectionLength_eq_zero_iff.mp hrl0
    have hk_even : k % 2 = 0 := by rw [← hm_mod, hm0]
    have hg1 : g = 1 := by
      have hinl : SemidirectProduct.inl g = (1 : PalindromicExtension X) := by
        simpa [h, hk_even] using hh1
      exact SemidirectProduct.inl_injective (hinl.trans (map_one _).symm)
    have hwnil : w = [] := by
      refine eq_of_isReduced_of_mk_eq hw FreeGroup.IsReduced.nil ?_
      rw [hmk, hg1, FreeGroup.one_eq_mk]
    refine ⟨leftComb (k - 1), ?_, ?_⟩
    · rw [leafCount_leftComb]; omega
    · rw [hwnil]; exact isCatalanInstance_nil _

/-- Catalan template characterization: for a freely reduced word `w` representing `g : FreeGroup X`
and `1 ≤ k`, `palindromicLength g ≤ k` if and only if `w` is a literal instance of `T` for some
ordered full binary tree `T` with `k` leaves. -/
theorem palindromicLength_le_iff_exists_isCatalanInstance {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g)
    {k : ℕ} (hk : 1 ≤ k) :
    palindromicLength g ≤ k ↔
      ∃ T : BinaryTree Unit, leafCount T = k ∧ IsCatalanInstance T w := by
  refine ⟨exists_isCatalanInstance_of_palindromicLength_le hw hmk hk, ?_⟩
  rintro ⟨T, rfl, hinst⟩
  rw [← hmk]
  exact palindromicLength_le_leafCount_of_isCatalanInstance hinst

/-- Finset-indexed Catalan template characterization: for a freely reduced word `w` representing
`g : FreeGroup X` and `1 ≤ k`, `palindromicLength g ≤ k` if and only if `w` is a literal instance
of some ordered full binary tree `T ∈ BinaryTree.treesOfNumNodesEq (k - 1)`. -/
theorem palindromicLength_le_iff_exists_mem_treesOfNumNodesEq {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g)
    {k : ℕ} (hk : 1 ≤ k) :
    palindromicLength g ≤ k ↔
      ∃ T ∈ BinaryTree.treesOfNumNodesEq (k - 1), IsCatalanInstance T w := by
  rw [palindromicLength_le_iff_exists_isCatalanInstance hw hmk hk]
  constructor <;> rintro ⟨T, hT, hinst⟩
  · exact ⟨T, (mem_treesOfNumNodesEq_iff_leafCount hk).mpr hT, hinst⟩
  · exact ⟨T, (mem_treesOfNumNodesEq_iff_leafCount hk).mp hT, hinst⟩

/-- Full Catalan template characterization bundling the equivalence between
`palindromicLength g ≤ k` and literal `k`-leaf Catalan template membership with the explicit Catalan
enumeration `(BinaryTree.treesOfNumNodesEq (k - 1)).card = catalan (k - 1)` and
`catalan (k - 1) = (2 * k - 2).choose (k - 1) / k`. -/
theorem catalan_template_characterization {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g)
    {k : ℕ} (hk : 1 ≤ k) :
    (palindromicLength g ≤ k ↔
      ∃ T ∈ BinaryTree.treesOfNumNodesEq (k - 1), IsCatalanInstance T w) ∧
      (BinaryTree.treesOfNumNodesEq (k - 1)).card = catalan (k - 1) ∧
      catalan (k - 1) = (2 * k - 2).choose (k - 1) / k :=
  ⟨palindromicLength_le_iff_exists_mem_treesOfNumNodesEq hw hmk hk,
    card_treesOfLeafCount_eq_catalan, catalan_pred_eq_choose_div hk⟩

/-- Under `[DecidableEq X]`, `palindromicLength g ≤ k` (`1 ≤ k`) holds if and only if `g.toWord`
is a literal instance of some `k`-leaf Catalan template. -/
theorem palindromicLength_le_iff_exists_isCatalanInstance_toWord {X : Type*} [DecidableEq X]
    (g : FreeGroup X) {k : ℕ} (hk : 1 ≤ k) :
    palindromicLength g ≤ k ↔
      ∃ T : BinaryTree Unit, leafCount T = k ∧ IsCatalanInstance T g.toWord :=
  palindromicLength_le_iff_exists_isCatalanInstance
    FreeGroup.isReduced_toWord FreeGroup.mk_toWord hk

/-- Length-one specialization: for a freely reduced word `w` representing `g`,
`palindromicLength g ≤ 1` if and only if `w` is a palindrome word. -/
theorem palindromicLength_le_one_iff_isPalindromeWord {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g) :
    palindromicLength g ≤ 1 ↔ IsPalindromeWord w := by
  rw [palindromicLength_le_iff_exists_isCatalanInstance hw hmk (le_refl 1),
    exists_leafCount_eq_one_isCatalanInstance_iff]

/-- Length-two specialization: for a freely reduced word `w` representing `g`,
`palindromicLength g ≤ 2` if and only if `w` literally matches `A ++ P ++ Q ++ FreeGroup.invRev A`
for some arbitrary word `A` and palindrome words `P, Q`. -/
theorem palindromicLength_le_two_iff {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g) :
    palindromicLength g ≤ 2 ↔
      ∃ A P Q : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ w = A ++ P ++ Q ++ FreeGroup.invRev A := by
  rw [palindromicLength_le_iff_exists_isCatalanInstance hw hmk (by decide),
    exists_leafCount_eq_two_isCatalanInstance_iff]

/-- Length-three specialization: for a freely reduced word `w` representing `g`,
`palindromicLength g ≤ 3` if and only if `w` literally matches one of the two three-leaf Catalan
forms `A P B Q R B⁻¹ A.reverse` or `A B P Q B⁻¹ R A.reverse`. -/
theorem palindromicLength_le_three_iff {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g) :
    palindromicLength g ≤ 3 ↔
      ∃ A B P Q R : List (X × Bool),
        IsPalindromeWord P ∧ IsPalindromeWord Q ∧ IsPalindromeWord R ∧
          (w = A ++ P ++ B ++ Q ++ R ++ FreeGroup.invRev B ++ A.reverse ∨
            w = A ++ B ++ P ++ Q ++ FreeGroup.invRev B ++ R ++ A.reverse) := by
  rw [palindromicLength_le_iff_exists_isCatalanInstance hw hmk (by decide),
    exists_leafCount_eq_three_isCatalanInstance_iff]

end CatalanCharacterization

/-! ### 4. Frid's four-palindrome classification (`k = 4`) -/

section FourPalindromes

/-- Four-palindrome classification: for an arbitrary basis `X` and any freely reduced word
`w : List (X × Bool)` representing `g : FreeGroup X`, `palindromicLength g ≤ 4` holds if and only
if `w` is literally one of Frid's five four-leaf forms (`IsFridFourForm w`). -/
theorem palindromicLength_le_four_iff_isFridFourForm {X : Type*} {g : FreeGroup X}
    {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (hmk : FreeGroup.mk w = g) :
    palindromicLength g ≤ 4 ↔ IsFridFourForm w := by
  rw [palindromicLength_le_iff_exists_isCatalanInstance hw hmk (by decide),
    exists_leafCount_eq_four_isCatalanInstance_iff]

/-- Canonical reduced-word formulation of Frid's four-palindrome classification under
`[DecidableEq X]`: `palindromicLength g ≤ 4 ↔ IsFridFourForm g.toWord`. -/
theorem palindromicLength_le_four_iff_isFridFourForm_toWord {X : Type*} [DecidableEq X]
    (g : FreeGroup X) :
    palindromicLength g ≤ 4 ↔ IsFridFourForm g.toWord :=
  palindromicLength_le_four_iff_isFridFourForm FreeGroup.isReduced_toWord FreeGroup.mk_toWord

/-- Finite-rank four-palindrome classification: for every rank `n : ℕ` and every freely reduced
word `w : List (Fin n × Bool)`, `palindromicLength (FreeGroup.mk w) ≤ 4 ↔ IsFridFourForm w`. -/
theorem palindromicLength_le_four_iff_isFridFourForm_fin (n : ℕ) {w : List (Fin n × Bool)}
    (hw : FreeGroup.IsReduced w) :
    palindromicLength (FreeGroup.mk w) ≤ 4 ↔ IsFridFourForm w :=
  palindromicLength_le_four_iff_isFridFourForm hw rfl

end FourPalindromes

/-! ### 5. Worked example: `w = a b a⁻¹ b⁻¹ a b` has palindromic length `4` -/

section WorkedExample

/-- The six-letter word `a b a⁻¹ b⁻¹ a b` over signed generators `X × Bool`. -/
def exampleWord {X : Type*} (a b : X) : List (X × Bool) :=
  [(a, true), (b, true), (a, false), (b, false), (a, true), (b, true)]

/-- Unfolding formula for `exampleWord`. -/
theorem exampleWord_def {X : Type*} (a b : X) :
    exampleWord a b = [(a, true), (b, true), (a, false), (b, false), (a, true), (b, true)] := by
  rfl

/-- For distinct `a ≠ b`, `exampleWord a b` is freely reduced. -/
theorem isReduced_exampleWord {X : Type*} {a b : X} (hab : a ≠ b) :
    FreeGroup.IsReduced (exampleWord a b) := by
  simp [exampleWord_def, FreeGroup.isReduced_cons_cons, hab, hab.symm]

private def boolExampleWord : List (Bool × Bool) :=
  [(true, true), (false, true), (true, false), (false, false), (true, true), (false, true)]

private lemma bool_exampleWord_no_pal_infix :
    ∀ (i k : Fin 7), 2 ≤ k.1 → i.1 + k.1 ≤ 6 →
      ((boolExampleWord.drop i.1).take k.1).reverse ≠
        (boolExampleWord.drop i.1).take k.1 := by
  decide

/-- Every reversal-invariant contiguous subword of `exampleWord a b` has length at most `1`
(no nontrivial palindromic infix exists in the free monoid over `{a^{±1}, b^{±1}}`). -/
theorem reverse_ne_of_infix_exampleWord {X : Type*} {a b : X} (hab : a ≠ b)
    {u : List (X × Bool)} (hu : u <:+: exampleWord a b) (hrev : u.reverse = u) :
    u.length ≤ 1 := by
  obtain ⟨s, t, hst⟩ := hu
  have hs_le : s.length ≤ 6 := by
    have hlen := congrArg List.length hst
    simp only [List.length_append, exampleWord_def, List.length_cons, List.length_nil] at hlen
    omega
  have htake : s ++ u ++ t = exampleWord a b := hst
  have hsub : u = ((exampleWord a b).drop s.length).take u.length := by
    rw [← htake, List.append_assoc, List.drop_left, List.take_left]
  have hlen_rem : s.length + u.length ≤ 6 := by
    have hlen := congrArg List.length hst
    simp only [List.length_append, exampleWord_def, List.length_cons, List.length_nil] at hlen
    omega
  by_cases hle1 : u.length ≤ 1
  · exact hle1
  · exfalso
    classical
    let sep : X × Bool → Bool × Bool := fun p ↦ (decide (p.1 = a), p.2)
    have hmap_ex : (exampleWord a b).map sep = boolExampleWord := by
      simp [sep, exampleWord_def, hab.symm, boolExampleWord]
    have hmap_u : u.map sep = (((exampleWord a b).map sep).drop s.length).take u.length := by
      conv_lhs => rw [hsub]
      rw [List.map_take, List.map_drop]
    have hmap_rev : (u.map sep).reverse = u.map sep := by
      rw [← List.map_reverse, hrev]
    let i : Fin 7 := ⟨s.length, by omega⟩
    let k : Fin 7 := ⟨u.length, by omega⟩
    have hne := bool_exampleWord_no_pal_infix i k (by dsimp [k]; omega) (by dsimp [i, k]; omega)
    dsimp only [i, k] at hne
    rw [← hmap_ex, ← hmap_u] at hne
    exact hne hmap_rev

private lemma sum_length_le_length_of_forall_le_one {α : Type*} (qs : List (List α))
    (hq : ∀ p ∈ qs, p.length ≤ 1) : (qs.map List.length).sum ≤ qs.length := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    have hq1 := hq q List.mem_cons_self
    have hrest := ih fun r hr ↦ hq r (List.mem_cons_of_mem q hr)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Literal palindromic cutting of `exampleWord a b` (without group cancellation) requires at
least `6` factors: any decomposition of `exampleWord a b` as a concatenation of `IsPalindromeWord`
factors has at least `6` factors. -/
theorem six_le_length_of_flatten_isPalindromeWord_exampleWord {X : Type*} {a b : X}
    (hab : a ≠ b) {ps : List (List (X × Bool))} (hflat : ps.flatten = exampleWord a b)
    (hpal : ∀ p ∈ ps, IsPalindromeWord p) :
    6 ≤ ps.length := by
  have hle1 : ∀ p ∈ ps, p.length ≤ 1 := by
    intro p hp
    have hinf : p <:+: exampleWord a b := by
      rw [← hflat]
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
      exact ⟨l₁.flatten, l₂.flatten, by simp [List.append_assoc]⟩
    exact reverse_ne_of_infix_exampleWord hab hinf (hpal p hp).reverse_eq
  have hsum : (exampleWord a b).length ≤ ps.length := by
    rw [← hflat, List.length_flatten]
    exact sum_length_le_length_of_forall_le_one ps hle1
  have hlen : (exampleWord a b).length = 6 := by simp [exampleWord_def]
  omega

/-- Group-theoretic four-palindrome upper bound: in `FreeGroup X`,
`exampleWord a b = (a)(b a⁻¹ b)(b⁻³)(b a b)`, so
`palindromicLength (FreeGroup.mk (exampleWord a b)) ≤ 4`. -/
theorem palindromicLength_exampleWord_le_four {X : Type*} (a b : X) :
    palindromicLength (FreeGroup.mk (exampleWord a b)) ≤ 4 := by
  let p₁ : FreeGroup X := FreeGroup.mk [(a, true)]
  let p₂ : FreeGroup X := FreeGroup.mk [(b, true), (a, false), (b, true)]
  let p₃ : FreeGroup X := FreeGroup.mk [(b, false), (b, false), (b, false)]
  let p₄ : FreeGroup X := FreeGroup.mk [(b, true), (a, true), (b, true)]
  refine palindromicLength_le_of_isPalindromeProd ⟨[p₁, p₂, p₃, p₄], rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact isPalindrome_mk_of_reverse_eq rfl
  · have h_true : ∀ x : X, FreeGroup.mk [(x, true)] = FreeGroup.of x := fun _ ↦ rfl
    have h_false : ∀ x : X, FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := fun x ↦ by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    have hcons_ne : ∀ (c x : X × Bool) (tl : List (X × Bool)),
        FreeGroup.mk (c :: x :: tl) = FreeGroup.mk [c] * FreeGroup.mk (x :: tl) :=
      fun c x tl ↦ (FreeGroup.mul_mk (L₁ := [c]) (L₂ := x :: tl)).symm
    simp only [p₁, p₂, p₃, p₄, exampleWord_def, List.prod_cons, List.prod_nil, mul_one]
    simp only [hcons_ne, h_true, h_false]
    group

/-- The nine-letter reduced Coxeter word `(s_a s_0 s_b)^3` in `Option X`. -/
def exampleCoxeterWord {X : Type*} (a b : X) : List (Option X) :=
  [some a, none, some b, some a, none, some b, some a, none, some b]

/-- Unfolding formula for `exampleCoxeterWord`. -/
theorem exampleCoxeterWord_def {X : Type*} (a b : X) :
    exampleCoxeterWord a b =
      [some a, none, some b, some a, none, some b, some a, none, some b] := by rfl

/-- For distinct `a ≠ b`, `exampleCoxeterWord a b` is stutter-free (`IsChain (· ≠ ·)`). -/
theorem isChain_ne_exampleCoxeterWord {X : Type*} {a b : X} (hab : a ≠ b) :
    (exampleCoxeterWord a b).IsChain (· ≠ ·) := by
  simp [exampleCoxeterWord_def, hab.symm]

/-- For distinct `a ≠ b`, `exampleCoxeterWord a b` is reduced in
`palindromicExtensionCoxeterSystem X`. -/
theorem isReduced_exampleCoxeterWord {X : Type*} {a b : X} (hab : a ≠ b) :
    (palindromicExtensionCoxeterSystem X).IsReduced (exampleCoxeterWord a b) :=
  ((palindromicExtensionCoxeterSystem X).isReduced_iff_isChain_ne
    (CoxeterMatrix.isUniversal_universal (Option X))).mpr (isChain_ne_exampleCoxeterWord hab)

/-- The Coxeter word `(s_a s_0 s_b)^3` evaluates in `PalindromicExtension X` to `w t` for
`w = FreeGroup.mk (exampleWord a b)`. -/
theorem wordProd_exampleCoxeterWord {X : Type*} (a b : X) :
    (palindromicExtensionCoxeterSystem X).wordProd (exampleCoxeterWord a b) =
      SemidirectProduct.inl (FreeGroup.mk (exampleWord a b)) * parityInvolution := by
  let cs := palindromicExtensionCoxeterSystem X
  have hraw : rawCoxeterEncode true (exampleWord a b) =
      [some a, none, some b] ++ [none, none] ++
        [some a, none, some b, some a, none, some b] ++ [none, none] := by
    simp [rawCoxeterEncode_def, exampleWord_def]
  have hsq_none : cs.wordProd ([none, none] : List (Option X)) = 1 := by
    rw [cs.wordProd_cons, cs.wordProd_singleton, ← sq, cs.simple_sq]
  have hprod : cs.wordProd (rawCoxeterEncode true (exampleWord a b)) =
      cs.wordProd (exampleCoxeterWord a b) := by
    rw [hraw, cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, hsq_none, mul_one,
      mul_one, ← cs.wordProd_append]
    rfl
  rw [← hprod]
  dsimp only [cs]
  rw [wordProd_rawCoxeterEncode]
  simp

/-- Mechanical Coxeter encoding of `exampleWord a b` in the odd coset (`ε = true`) equals
`(s_a s_0 s_b)^3` when `a ≠ b`. -/
theorem coxeterEncode_exampleWord {X : Type*} [DecidableEq X] {a b : X} (hab : a ≠ b) :
    coxeterEncode true (exampleWord a b) = exampleCoxeterWord a b := by
  refine (palindromicExtensionCoxeterSystem X).eq_of_isReduced_of_wordProd_eq
    (CoxeterMatrix.isUniversal_universal (Option X))
    (isReduced_coxeterEncode true (exampleWord a b))
    (isReduced_exampleCoxeterWord hab) ?_
  rw [wordProd_coxeterEncode, wordProd_exampleCoxeterWord]
  simp

private def exampleWitnessPerm : Equiv.Perm (Fin 9) :=
  Equiv.swap 0 3 * Equiv.swap 4 7

private lemma exampleWitnessPerm_involutive :
    Function.Involutive (exampleWitnessPerm : Fin 9 → Fin 9) := by
  intro i
  fin_cases i <;> rfl

private lemma exampleWitnessPerm_noncrossing : exampleWitnessPerm.IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff]
  change ∀ ⦃i j : Fin 9⦄, i < j → j < exampleWitnessPerm i →
    ¬ exampleWitnessPerm i < exampleWitnessPerm j
  decide

private lemma exampleWitnessPerm_fixed_iff :
    ∀ i : Fin 9, exampleWitnessPerm i = i ↔ i ∈ ({1, 2, 5, 6, 8} : Finset (Fin 9)) := by
  decide

private lemma exampleWitnessPerm_fixed_card :
    ({1, 2, 5, 6, 8} : Finset (Fin 9)).card = 5 := by
  decide

/-- Optimal noncrossing equal-label matching on `(s_a s_0 s_b)^3` pairing `(0, 3)` and `(4, 7)`
(in `0`-indexed coordinates), leaving `5` unmatched positions. -/
def exampleWitnessMatching {X : Type*} (a b : X) :
    NoncrossingMatching (exampleCoxeterWord a b) where
  perm := exampleWitnessPerm
  involutive := exampleWitnessPerm_involutive
  noncrossing := exampleWitnessPerm_noncrossing
  label_eq i := by fin_cases i <;> rfl

@[simp]
theorem exampleWitnessMatching_unmatchedCount {X : Type*} (a b : X) :
    (exampleWitnessMatching a b).unmatchedCount = 5 := by
  have hunm : (exampleWitnessMatching a b).unmatchedPositions =
      ({1, 2, 5, 6, 8} : Finset (Fin 9)) := by
    ext i
    rw [PartialMatching.mem_unmatchedPositions]
    exact exampleWitnessPerm_fixed_iff i
  rw [PartialMatching.unmatchedCount_def, hunm]
  exact exampleWitnessPerm_fixed_card

private lemma exampleCoxeterWord_eq_label_span {X : Type*} {a b : X} (hab : a ≠ b)
    {e : Fin (exampleCoxeterWord a b).length × Fin (exampleCoxeterWord a b).length}
    (hlt : e.1 < e.2)
    (heq : (exampleCoxeterWord a b)[e.1.1] = (exampleCoxeterWord a b)[e.2.1]) :
    e.2.1 - e.1.1 = 3 ∨ e.2.1 - e.1.1 = 6 := by
  rcases e with ⟨i, j⟩
  dsimp at hlt heq ⊢
  fin_cases i <;> fin_cases j <;> simp_all [exampleCoxeterWord_def, hab.symm]

private lemma example_matching_arcs_le_two {X : Type*} {a b : X} (hab : a ≠ b)
    (M : NoncrossingMatching (exampleCoxeterWord a b)) : M.arcs.card ≤ 2 := by
  have hlen : (exampleCoxeterWord a b).length = 9 := rfl
  have hspan : ∀ e ∈ M.arcs, e.2.1 - e.1.1 = 3 ∨ e.2.1 - e.1.1 = 6 := fun e he ↦
    exampleCoxeterWord_eq_label_span hab
      ((PartialMatching.mem_arcs.mp he).2)
      ((isNoncrossingEqualLabelArcs_iff.mp M.isNoncrossingEqualLabelArcs_arcs).2.1 e he)
  have hlt : ∀ e ∈ M.arcs, e.1.1 < e.2.1 := fun e he ↦ (PartialMatching.mem_arcs.mp he).2
  have hnc := (isNoncrossingEqualLabelArcs_iff.mp M.isNoncrossingEqualLabelArcs_arcs).2.2
  have hdisj := (isPartialMatchingArcs_iff.mp
    (isNoncrossingEqualLabelArcs_iff.mp M.isNoncrossingEqualLabelArcs_arcs).1).2
  by_cases hex6 : ∃ e₀ ∈ M.arcs, e₀.2.1 - e₀.1.1 = 6
  · obtain ⟨e₀, he₀, h6⟩ := hex6
    have he₀_bounds : e₀.1.1 ≤ 2 ∧ 6 ≤ e₀.2.1 ∧ e₀.2.1 ≤ 8 := by
      have := e₀.2.isLt
      omega
    have hinside : ∀ e ∈ M.arcs.erase e₀, e₀.1 < e.1 ∧ e.2 < e₀.2 := by
      intro e he
      have heM := Finset.mem_of_mem_erase he
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      have hd := hdisj e heM e₀ he₀ hne
      have hlt_e := hlt e heM
      have hsp_e := hspan e heM
      have he2_lt : e.2.1 < 9 := e.2.isLt
      rcases lt_or_gt_of_ne hd.1 with h11 | h11
      · rcases lt_or_gt_of_ne hd.2.2.1 with h21 | h21
        · exfalso; omega
        · rcases lt_or_gt_of_ne hd.2.2.2 with h22 | h22
          · exact False.elim (hnc e heM e₀ he₀ ⟨h11, h21, h22⟩)
          · exfalso; omega
      · rcases lt_or_gt_of_ne hd.2.1 with h12 | h12
        · rcases lt_or_gt_of_ne hd.2.2.2 with h22 | h22
          · exact ⟨h11, h22⟩
          · exact False.elim (hnc e₀ he₀ e heM ⟨h11, h12, h22⟩)
        · exfalso; omega
    have hcard_erase : (M.arcs.erase e₀).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
      by_contra hne
      have he₁M := Finset.mem_of_mem_erase he₁
      have he₂M := Finset.mem_of_mem_erase he₂
      have hin₁ := hinside e₁ he₁
      have hin₂ := hinside e₂ he₂
      have h1 : e₁.1.1 + 3 ≤ e₁.2.1 := by have := hspan e₁ he₁M; omega
      have h2 : e₂.1.1 + 3 ≤ e₂.2.1 := by have := hspan e₂ he₂M; omega
      have hd := hdisj e₁ he₁M e₂ he₂M hne
      rcases lt_or_gt_of_ne hd.1 with h11 | h11
      · rcases lt_or_gt_of_ne hd.2.2.1 with h21 | h21
        · have : e₂.2.1 < e₀.2.1 := hin₂.2
          have : e₀.1.1 < e₁.1.1 := hin₁.1
          omega
        · rcases lt_or_gt_of_ne hd.2.2.2 with h22 | h22
          · exact hnc e₁ he₁M e₂ he₂M ⟨h11, h21, h22⟩
          · have : e₀.1.1 < e₁.1.1 := hin₁.1
            have : e₁.2.1 < e₀.2.1 := hin₁.2
            omega
      · rcases lt_or_gt_of_ne hd.2.1 with h12 | h12
        · rcases lt_or_gt_of_ne hd.2.2.2 with h22 | h22
          · have : e₀.1.1 < e₂.1.1 := hin₂.1
            have : e₂.2.1 < e₀.2.1 := hin₂.2
            omega
          · exact hnc e₂ he₂M e₁ he₁M ⟨h11, h12, h22⟩
        · have : e₁.2.1 < e₀.2.1 := hin₁.2
          have : e₀.1.1 < e₂.1.1 := hin₂.1
          omega
    have hcard_eq := Finset.card_erase_add_one he₀
    omega
  · have hspan3 : ∀ e ∈ M.arcs, e.2.1 - e.1.1 = 3 := fun e he ↦ by
      rcases hspan e he with h3 | h6
      · exact h3
      · exact False.elim (hex6 ⟨e, he, h6⟩)
    let f : Fin (exampleCoxeterWord a b).length × Fin (exampleCoxeterWord a b).length →
        Finset (Fin (exampleCoxeterWord a b).length) := fun e ↦ Finset.Icc e.1 e.2
    have hpwd : Set.PairwiseDisjoint (M.arcs : Set _) f := by
      intro e₁ he₁ e₂ he₂ hne
      have hd := hdisj e₁ he₁ e₂ he₂ hne
      have h1 := hspan3 e₁ he₁
      have h2 := hspan3 e₂ he₂
      have hlt₁ := hlt e₁ he₁
      have hlt₂ := hlt e₂ he₂
      have hdisj_lr : e₁.2 < e₂.1 ∨ e₂.2 < e₁.1 := by
        rcases lt_or_gt_of_ne hd.1 with h11 | h11
        · rcases lt_or_gt_of_ne hd.2.2.1 with h21 | h21
          · exact Or.inl h21
          · rcases lt_or_gt_of_ne hd.2.2.2 with h22 | h22
            · exact False.elim (hnc e₁ he₁ e₂ he₂ ⟨h11, h21, h22⟩)
            · exfalso; change e₁.1.1 < e₂.1.1 at h11; change e₂.2.1 < e₁.2.1 at h22; omega
        · rcases lt_or_gt_of_ne hd.2.1 with h12 | h12
          · rcases lt_or_gt_of_ne hd.2.2.2 with h22 | h22
            · exfalso; change e₂.1.1 < e₁.1.1 at h11; change e₁.2.1 < e₂.2.1 at h22; omega
            · exact False.elim (hnc e₂ he₂ e₁ he₁ ⟨h11, h12, h22⟩)
          · exact Or.inr h12
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases Finset.mem_Icc.mp hx₁ with ⟨hx₁a, hx₁b⟩
      rcases Finset.mem_Icc.mp hx₂ with ⟨hx₂a, hx₂b⟩
      rcases hdisj_lr with h | h
      · exact h.not_ge (hx₂a.trans hx₁b)
      · exact h.not_ge (hx₁a.trans hx₂b)
    have hcard_eq : ∀ e ∈ M.arcs, (f e).card = 4 := fun e he ↦ by
      have h3 := hspan3 e he
      have hlt_e := hlt e he
      simp only [f, Fin.card_Icc]
      omega
    have hsum_card : (M.arcs.biUnion f).card = 4 * M.arcs.card := by
      rw [Finset.card_biUnion hpwd, Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]
      omega
    have hle9 : (M.arcs.biUnion f).card ≤ 9 := by
      simpa [hlen] using (M.arcs.biUnion f).card_le_univ
    omega

/-- Exact minimum unmatched count for `exampleCoxeterWord a b = (s_a s_0 s_b)^3`:
`minUnmatched (exampleCoxeterWord a b) = 5` whenever `a ≠ b`. -/
@[simp]
theorem minUnmatched_exampleCoxeterWord {X : Type*} {a b : X} (hab : a ≠ b) :
    minUnmatched (exampleCoxeterWord a b) = 5 := by
  refine le_antisymm ?_ ?_
  · simpa using minUnmatched_le (exampleWitnessMatching a b)
  · rw [le_minUnmatched_iff]
    intro M
    have hsum := M.two_mul_card_arcs_add_unmatchedCount
    have hlen : (exampleCoxeterWord a b).length = 9 := rfl
    have harcs := example_matching_arcs_le_two hab M
    omega

/-- Reflection length of `w t` for `w = FreeGroup.mk (exampleWord a b)` equals `5` whenever
`a ≠ b`. -/
theorem reflectionLength_exampleWord_mul_parityInvolution {X : Type*} {a b : X} (hab : a ≠ b) :
    (palindromicExtensionCoxeterSystem X).reflectionLength
        (SemidirectProduct.inl (FreeGroup.mk (exampleWord a b)) * parityInvolution) = 5 := by
  have h := minUnmatched_eq_reflectionLength (palindromicExtensionCoxeterSystem X)
    (CoxeterMatrix.isUniversal_universal (Option X))
    (isReduced_exampleCoxeterWord hab) (wordProd_exampleCoxeterWord a b)
  rw [← h, minUnmatched_exampleCoxeterWord hab]

/-- Exact palindromic length of the Section 8 example: for distinct generators `a ≠ b`,
`palindromicLength (a b a⁻¹ b⁻¹ a b) = 4`. -/
theorem palindromicLength_exampleWord_eq_four {X : Type*} {a b : X} (hab : a ≠ b) :
    palindromicLength (FreeGroup.mk (exampleWord a b)) = 4 := by
  have hle : palindromicLength (FreeGroup.mk (exampleWord a b)) ≤ 4 :=
    palindromicLength_exampleWord_le_four a b
  have hnot3 : ¬ palindromicLength (FreeGroup.mk (exampleWord a b)) ≤ 3 := by
    rw [palindromicLength_le_iff_reflectionLength_le]
    simp [reflectionLength_exampleWord_mul_parityInvolution hab]
  omega

end WorkedExample

end Papers.arxiv_2609_17027
