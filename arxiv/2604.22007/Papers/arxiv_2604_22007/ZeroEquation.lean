module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Andrenšek, "Zero Cancellation and
   Equation Structure in Kiselman's Semigroup", arXiv:2604.22007v1,
   https://arxiv.org/abs/2604.22007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2604_22007.ZeroCancellation

/-!
# The Equation $x a_1 = f$ in Kiselman's Semigroup $K_n$

Formalization of Section 5 and the Section 2 solution-set statements of Luka Andrenšek,
*Zero Cancellation and Equation Structure in Kiselman's Semigroup* (`arXiv:2604.22007v1`), on
`KiselmanMonoid (Fin n)` and `FreeMonoid (Fin n)`. All declarations in this file live in
`namespace Papers.arxiv_2604_22007`.

## Main declarations

* `mul_of_zero_eq_zeroElem_iff_of_last_mul_tau`, `idem_tailFinset_ne_zeroElem`,
  `forall_mul_eq_zeroElem_imp_eq_iff`, `leftZeroSol_eq_singleton_iff`: antiautomorphism duality
  between $x a_1 = f$ and $a_n \tau(x) = f$, non-triviality $e_{\{2, \dots, n\}} \neq f$, and
  characterization of elements $y \in K_n$ for which $x y = f$ has only the trivial solution
  $x = f$.
* `zeroSolSet`, `nontrivialZeroSolSet`, `zeroSolSet_eq_tail_union`,
  `disjoint_tail_zeroSolSet_nontrivialZeroSolSet`,
  `eq_idem_tailFinset_of_mem_tailSubmonoid_of_mul_of_zero`, `zeroSolSet_eq_insert`,
  `zeroSolSet_eq_singleton_union`, `idem_tailFinset_notMem_nontrivialZeroSolSet`: the solution sets
  $R = \{x \in K_n \mid x a_1 = f\}$ and $T = \{x \in K_n^1 \mid x a_1 = f\}$, uniqueness of
  $e_{\{2, \dots, n\}}$, and disjoint decomposition $R = \{e_{\{2, \dots, n\}}\} \cup T$.
* `piPrefixWord`, `piMap`, `coe_piMap_of_toCanonicalWord_eq`,
  `exists_toCanonicalWord_eq_piPrefixWord`, `coe_piMap_counterexample`, `piMap_not_mul_preserving`:
  the canonical-prefix projection $\pi : K_n^1 \to \langle a_2, \dots, a_n \rangle$ and explicit
  non-homomorphism counterexample for $n \ge 2$.
* `piRestrict`, `surjective_piRestrict`, `image_piMap_nontrivialZeroSolSet`,
  `injective_piRestrict`, `bijective_piRestrict`, `piRestrictEquiv`, `card_nontrivialZeroSolSet`,
  `card_zeroSolSet`, `card_nontrivialZeroSolSet_three`, `card_zeroSolSet_three`: bijectivity of
  $\pi|_T : T \to \langle a_2, \dots, a_n \rangle$ and cardinalities $|T| = |K_{n-1}|$ and
  $|R| = 1 + |K_{n-1}|$ (with $|T| = 5$, $|R| = 6$ at $n = 3$).
* `minZeroPrefixIndex`, `minZeroPrefixIndex_eq_zero_iff`,
  `one_le_minZeroPrefixIndex_of_mem_tailSubmonoid`,
  `toCanonicalWord_mul_of_zero_mul_idem_tailPrefixFinset`,
  `mul_of_zero_mul_idem_tailPrefixFinset_mem_nontrivialZeroSolSet`, `piRestrictEquiv_symm_apply`,
  `nontrivialZeroSolSet_eq_image`: minimal prefix index $m(x)$, canonical form
  $\zeta(x a_1 e_{\{2, \dots, m(x)\}}) = \zeta(x) \mathbf{a}_1 \mathbf{e}_{\{2, \dots, m(x)\}}$,
  and explicit parametrization of $T$.
* `zeroSolSubsemigroup`, `mul_mem_zeroSolSet`, `mul_idem_tailFinset_of_mem_nontrivialZeroSolSet`,
  `mul_eq_zeroElem_of_mem_zeroSolSet_of_mem_nontrivialZeroSolSet`, `zeroSolSet_mul_eq_ite`,
  `zeroSolSet_mul_cases`, `zeroSolSet_cases_exhaustive`: subsemigroup structure and multiplication
  rule on $R$.

## Source correspondence

* `sn-article-zero.tex`, Section 5 (lines 746–754):
  `mul_of_zero_eq_zeroElem_iff_of_last_mul_tau`, `idem_tailFinset_ne_zeroElem`.
* `sn-article-zero.tex`, Proposition 5.1 (lines 755–774):
  `forall_mul_eq_zeroElem_imp_eq_iff`, `leftZeroSol_eq_singleton_iff`.
* `sn-article-zero.tex`, Section 5 (lines 776–802):
  `zeroSolSet`, `nontrivialZeroSolSet`, `zeroSolSet_eq_tail_union`,
  `disjoint_tail_zeroSolSet_nontrivialZeroSolSet`.
* `sn-article-zero.tex`, Lemma 5.2 (lines 804–816) and Equation (1)
  (lines 818–822): `eq_idem_tailFinset_of_mem_tailSubmonoid_of_mul_of_zero`, `zeroSolSet_eq_insert`,
  `zeroSolSet_eq_singleton_union`, `idem_tailFinset_notMem_nontrivialZeroSolSet`.
* `sn-article-zero.tex`, Definition 5.3 (lines 824–837):
  `piPrefixWord`, `piMap`, `coe_piMap_of_toCanonicalWord_eq`,
  `exists_toCanonicalWord_eq_piPrefixWord`, `coe_piMap_counterexample`, `piMap_not_mul_preserving`.
* `sn-article-zero.tex`, Proposition 5.4 (lines 839–869):
  `piRestrict`, `surjective_piRestrict`, `image_piMap_nontrivialZeroSolSet`.
* `sn-article-zero.tex`, Proposition 5.5 (lines 871–916):
  `injective_piRestrict`, `bijective_piRestrict`, `piRestrictEquiv`.
* `sn-article-zero.tex`, Section 2 (line 188) and Corollary 5.6
  (lines 919–934): `card_nontrivialZeroSolSet`, `card_zeroSolSet`,
  `card_nontrivialZeroSolSet_three`, `card_zeroSolSet_three`.
* `sn-article-zero.tex`, Definition 5.7 (lines 942–955):
  `minZeroPrefixIndex`, `minZeroPrefixIndex_le`, `mul_idem_prefixFinset_minZeroPrefixIndex`,
  `minZeroPrefixIndex_le_of_mul_eq`, `mul_idem_prefixFinset_ne_zeroElem_of_lt`,
  `minZeroPrefixIndex_eq_zero_iff`, `one_le_minZeroPrefixIndex_of_mem_tailSubmonoid`.
* `sn-article-zero.tex`, Theorem 5.8 (lines 957–1014):
  `toCanonicalWord_mul_of_zero_mul_idem_tailPrefixFinset`.
* `sn-article-zero.tex`, Theorem 5.9 (lines 1017–1066):
  `mul_of_zero_mul_idem_tailPrefixFinset_mem_nontrivialZeroSolSet`, `piRestrictEquiv_symm_apply`,
  `nontrivialZeroSolSet_eq_image`.
* `sn-article-zero.tex`, Section 2 (line 191) and Theorem 5.10
  (lines 1068–1145): `zeroSolSubsemigroup`, `mul_mem_zeroSolSet`,
  `mul_idem_tailFinset_of_mem_nontrivialZeroSolSet`,
  `mul_eq_zeroElem_of_mem_zeroSolSet_of_mem_nontrivialZeroSolSet`, `zeroSolSet_mul_eq_ite`,
  `zeroSolSet_mul_cases`, `zeroSolSet_cases_exhaustive`.
-/

public section

namespace Papers.arxiv_2604_22007

open PaperLib KiselmanMonoid

open scoped List

/-! ### Antiautomorphism Transport, Non-Trivial Witness, and Trivial-Solution Criterion -/

section TrivialSolutionCharacterization

/-- Applying the reversal antiautomorphism `finAntiEquiv n` transforms the right zero-generator
equation `x * of 0 = zeroElem (Fin n)` into `of (0 : Fin n).rev * τ(x) = zeroElem (Fin n)`. -/
theorem mul_of_zero_eq_zeroElem_iff_of_last_mul_tau {n : ℕ} [NeZero n]
    (x : KiselmanMonoid (Fin n)) :
    x * of 0 = zeroElem (Fin n) ↔
      of (0 : Fin n).rev * (finAntiEquiv n x).unop = zeroElem (Fin n) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      of (0 : Fin n).rev * (finAntiEquiv n x).unop
          = (finAntiEquiv n (of 0)).unop * (finAntiEquiv n x).unop := by rw [unop_finAntiEquiv_of]
      _ = (finAntiEquiv n (x * of 0)).unop := (unop_finAntiEquiv_mul n x (of 0)).symm
      _ = (finAntiEquiv n (zeroElem (Fin n))).unop := by rw [h]
      _ = zeroElem (Fin n) := finAntiEquiv_fixes_zeroElem n
  · calc
      x * of 0
          = (finAntiEquiv n (finAntiEquiv n x).unop).unop *
              (finAntiEquiv n (of (0 : Fin n).rev)).unop := by
            rw [unop_finAntiEquiv_unop_finAntiEquiv, unop_finAntiEquiv_of, Fin.rev_rev]
      _ = (finAntiEquiv n (of (0 : Fin n).rev * (finAntiEquiv n x).unop)).unop :=
            (unop_finAntiEquiv_mul n _ _).symm
      _ = (finAntiEquiv n (zeroElem (Fin n))).unop := by rw [h]
      _ = zeroElem (Fin n) := finAntiEquiv_fixes_zeroElem n

/-- For `n ≥ 1`, the tail idempotent `idem (tailFinset n)` is distinct from `zeroElem (Fin n)`. -/
theorem idem_tailFinset_ne_zeroElem (n : ℕ) [NeZero n] :
    idem (tailFinset n) ≠ zeroElem (Fin n) := fun h ↦ by
  have hc : tailFinset n = Finset.univ := by
    simpa only [content_idem, content_zeroElem] using congr_arg content h
  exact zero_notMem_tailFinset (hc ▸ Finset.mem_univ (0 : Fin n))

/-- The equation `x * y = zeroElem (Fin n)` in `KiselmanMonoid (Fin n)` admits only the trivial
solution `x = zeroElem (Fin n)` if and only if `y.content ⊆ tailFinset n`. -/
theorem forall_mul_eq_zeroElem_imp_eq_iff {n : ℕ} (y : KiselmanMonoid (Fin n)) :
    (∀ x : KiselmanMonoid (Fin n), x * y = zeroElem (Fin n) → x = zeroElem (Fin n)) ↔
      y.content ⊆ tailFinset n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨fun _ i _ ↦ isEmptyElim i, fun _ x _ ↦ Subsingleton.elim x _⟩
  · have _ : NeZero n := ⟨hn⟩
    refine ⟨fun h ↦ ?_, fun hy x hxy ↦ zero_cancel_right hxy hy⟩
    by_cases h0 : (0 : Fin n) ∈ y.content
    · exfalso
      rcases exists_eq_mul_zero_mul_of_isCanonicalWord_of_mem
          (isCanonicalWord_toCanonicalWord y) (mem_content_iff.mp h0) with
        ⟨w, u, hw, _, _, _, hy_can⟩
      let z : KiselmanMonoid (Fin n) := mk w
      let y' : KiselmanMonoid (Fin n) := mk u
      have hy_eq : y = z * of 0 * y' := by
        rw [← mk_toCanonicalWord y, hy_can]
        simp only [z, y', map_mul, mk_of]
      have hz_sub : z.content ⊆ tailFinset n :=
        mem_tailSubmonoid_iff_subset.mp (mk_mem_tailSubmonoid_iff.mpr hw)
      have hsol : idem (tailFinset n) * y = zeroElem (Fin n) := by
        calc
          idem (tailFinset n) * y
              = idem (tailFinset n) * z * of 0 * y' := by rw [hy_eq]; simp only [mul_assoc]
          _ = idem (tailFinset n) * of 0 * y' := by rw [idem_mul_of_subset hz_sub]
          _ = zeroElem (Fin n) * y' := by rw [idem_tailFinset_mul_of_zero]
          _ = zeroElem (Fin n) := zeroElem_mul y'
      exact idem_tailFinset_ne_zeroElem n (h (idem (tailFinset n)) hsol)
    · exact mem_tailSubmonoid_iff_subset.mp (mem_tailSubmonoid_iff.mpr h0)

/-- Solution-set formulation: `{x | x * y = zeroElem (Fin n)} = {zeroElem (Fin n)}` holds if and
only if `y.content ⊆ tailFinset n`. -/
theorem leftZeroSol_eq_singleton_iff {n : ℕ} (y : KiselmanMonoid (Fin n)) :
    {x : KiselmanMonoid (Fin n) | x * y = zeroElem (Fin n)} = {zeroElem (Fin n)} ↔
      y.content ⊆ tailFinset n := by
  rw [← forall_mul_eq_zeroElem_imp_eq_iff]
  refine ⟨fun h x hx ↦ Set.mem_singleton_iff.mp (h ▸ hx), fun h ↦ Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨h x, fun hx ↦ hx.symm ▸ zeroElem_mul y⟩

end TrivialSolutionCharacterization

/-! ### Solution Sets $R$ and $T$, Tail Solution Uniqueness, and Decomposition -/

section SolutionSetsAndDecomposition

/-- Solution set $R = \{x \in K_n \mid x a_1 = f\}$ of the equation `x * of 0 = zeroElem (Fin n)`
in `KiselmanMonoid (Fin n)` (`n ≥ 1`). -/
@[expose]
def zeroSolSet (n : ℕ) [NeZero n] : Set (KiselmanMonoid (Fin n)) :=
  {x | x * of 0 = zeroElem (Fin n)}
/-- Definitional unfolding of `zeroSolSet`. -/
theorem zeroSolSet_def (n : ℕ) [NeZero n] :
    zeroSolSet n = {x | x * of 0 = zeroElem (Fin n)} := rfl
@[simp, grind =] theorem mem_zeroSolSet_iff {n : ℕ} [NeZero n] {x : KiselmanMonoid (Fin n)} :
    x ∈ zeroSolSet n ↔ x * of 0 = zeroElem (Fin n) := Iff.rfl
/-- Decidable membership in `zeroSolSet n`. -/
noncomputable instance instDecidableMemZeroSolSet (n : ℕ) [NeZero n]
    (x : KiselmanMonoid (Fin n)) : Decidable (x ∈ zeroSolSet n) :=
  decidable_of_iff' (x * of 0 = zeroElem (Fin n)) mem_zeroSolSet_iff
/-- The zero element `zeroElem (Fin n)` belongs to `zeroSolSet n`. -/
theorem zeroElem_mem_zeroSolSet (n : ℕ) [NeZero n] : zeroElem (Fin n) ∈ zeroSolSet n := by simp
/-- The tail idempotent `idem (tailFinset n)` belongs to `zeroSolSet n`. -/
theorem idem_tailFinset_mem_zeroSolSet (n : ℕ) [NeZero n] :
    idem (tailFinset n) ∈ zeroSolSet n := by simp

/-- Subset $T = \{x \in K_n^1 \mid x a_1 = f\}$ of solutions in `zeroSolSet n` whose canonical form
contains `0 : Fin n`. -/
@[expose]
def nontrivialZeroSolSet (n : ℕ) [NeZero n] : Set (KiselmanMonoid (Fin n)) :=
  {x ∈ containsFirstSet n | x * of 0 = zeroElem (Fin n)}
/-- Definitional unfolding of `nontrivialZeroSolSet`. -/
theorem nontrivialZeroSolSet_def (n : ℕ) [NeZero n] :
    nontrivialZeroSolSet n = {x ∈ containsFirstSet n | x * of 0 = zeroElem (Fin n)} := rfl
@[simp, grind =]
theorem mem_nontrivialZeroSolSet_iff {n : ℕ} [NeZero n] {x : KiselmanMonoid (Fin n)} :
    x ∈ nontrivialZeroSolSet n ↔ x ∈ containsFirstSet n ∧ x * of 0 = zeroElem (Fin n) := Iff.rfl
/-- Decidable membership in `nontrivialZeroSolSet n`. -/
noncomputable instance instDecidableMemNontrivialZeroSolSet (n : ℕ) [NeZero n]
    (x : KiselmanMonoid (Fin n)) : Decidable (x ∈ nontrivialZeroSolSet n) :=
  decidable_of_iff' (x ∈ containsFirstSet n ∧ x * of 0 = zeroElem (Fin n))
    mem_nontrivialZeroSolSet_iff
/-- Every element of `nontrivialZeroSolSet n` belongs to `zeroSolSet n`. -/
theorem nontrivialZeroSolSet_subset_zeroSolSet (n : ℕ) [NeZero n] :
    nontrivialZeroSolSet n ⊆ zeroSolSet n := fun _ hx ↦ hx.2
/-- Every element of `nontrivialZeroSolSet n` belongs to `containsFirstSet n`. -/
theorem nontrivialZeroSolSet_subset_containsFirstSet (n : ℕ) [NeZero n] :
    nontrivialZeroSolSet n ⊆ containsFirstSet n := fun _ hx ↦ hx.1
/-- For `n ≥ 1`, `zeroElem (Fin n)` belongs to `nontrivialZeroSolSet n`. -/
theorem zeroElem_mem_nontrivialZeroSolSet (n : ℕ) [NeZero n] :
    zeroElem (Fin n) ∈ nontrivialZeroSolSet n :=
  ⟨zeroElem_mem_containsFirstSet, zeroElem_mem_zeroSolSet n⟩

/-- Partition of `zeroSolSet n` into solutions in `tailSubmonoid n` and `nontrivialZeroSolSet n`. -/
theorem zeroSolSet_eq_tail_union (n : ℕ) [NeZero n] :
    zeroSolSet n =
      {x ∈ (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) | x * of 0 = zeroElem (Fin n)} ∪
        nontrivialZeroSolSet n := by
  ext x
  simp only [mem_zeroSolSet_iff, Set.mem_union, Set.mem_ofPred_eq, SetLike.mem_coe,
    mem_tailSubmonoid_iff, mem_nontrivialZeroSolSet_iff, mem_containsFirstSet_iff]
  tauto
/-- Disjointness of `{x ∈ tailSubmonoid n | x * of 0 = zeroElem (Fin n)}` and
`nontrivialZeroSolSet n`. -/
theorem disjoint_tail_zeroSolSet_nontrivialZeroSolSet (n : ℕ) [NeZero n] :
    Disjoint
      {x ∈ (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) | x * of 0 = zeroElem (Fin n)}
      (nontrivialZeroSolSet n) :=
  Set.disjoint_left.mpr fun _ hxTail hxFirst ↦
    Set.disjoint_left.mp disjoint_containsFirstSet_tailSubmonoid hxFirst.1 hxTail.1

private lemma isCanonicalWord_mul_of_zero_of_mem_wordSet_tailFinset {n : ℕ} [NeZero n]
    {w : FreeMonoid (Fin n)} (hw : IsCanonicalWord w)
    (hw_mem : w ∈ wordSet (tailFinset n : Set (Fin n))) :
    IsCanonicalWord (w * FreeMonoid.of 0) := by
  have h0 : (0 : Fin n) ∉ w.toList := mem_wordSet_tailFinset_iff.mp hw_mem
  refine isCanonicalWord_iff.mpr fun i p u q heq ↦ ?_
  have hrev : 0 :: w.toList.reverse =
      q.toList.reverse ++ i :: (u.toList.reverse ++ i :: p.toList.reverse) := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_assoc] using congr_arg (fun z : FreeMonoid (Fin n) ↦ z.toList.reverse) heq
  rcases hq : q.toList.reverse with _ | ⟨c, qRev⟩
  · rw [hq, List.nil_append, List.cons.injEq] at hrev
    rcases hrev with ⟨rfl, hwRev⟩
    exact absurd (List.mem_reverse.mp (hwRev ▸ List.mem_append_right _ List.mem_cons_self)) h0
  · rw [hq, List.cons_append, List.cons.injEq] at hrev
    have hw_eq : w = p * (FreeMonoid.of i * u * FreeMonoid.of i) * FreeMonoid.ofList qRev.reverse :=
      FreeMonoid.ext (by
        simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.append_assoc, FreeMonoid.toList_mul,
          FreeMonoid.toList_of, FreeMonoid.toList_ofList] using congr_arg List.reverse hrev.2)
    exact isCanonicalWord_iff.mp hw i p u (FreeMonoid.ofList qRev.reverse) hw_eq

/-- Any element `x ∈ tailSubmonoid n` satisfying `x * of 0 = zeroElem (Fin n)` equals
`idem (tailFinset n)`. -/
theorem eq_idem_tailFinset_of_mem_tailSubmonoid_of_mul_of_zero {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} (hx : x ∈ tailSubmonoid n)
    (hsol : x * of 0 = zeroElem (Fin n)) :
    x = idem (tailFinset n) := by
  let w := x.toCanonicalWord
  have hw0_can : IsCanonicalWord (w * FreeMonoid.of 0) :=
    isCanonicalWord_mul_of_zero_of_mem_wordSet_tailFinset (isCanonicalWord_toCanonicalWord x)
      (mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet.mp hx)
  have hmk : mk (w * FreeMonoid.of 0) = mk (zeroWord (Fin n)) := by
    rw [map_mul, mk_toCanonicalWord, mk_of, mk_zeroWord]; exact hsol
  have hcan : w * FreeMonoid.of 0 = idemWord (tailFinset n) * FreeMonoid.of 0 := by
    calc
      w * FreeMonoid.of 0 = can (w * FreeMonoid.of 0) := hw0_can.can_eq_self.symm
      _ = can (zeroWord (Fin n)) := mk_eq_mk_iff_can_eq.mp hmk
      _ = zeroWord (Fin n) := can_zeroWord
      _ = idemWord (tailFinset n) * FreeMonoid.of 0 := idemWord_tailFinset_mul_of_zero.symm
  refine eq_of_toCanonicalWord_eq ?_
  rw [toCanonicalWord_idem]
  exact FreeMonoid.ext (List.append_cancel_right (by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of] using
      congr_arg FreeMonoid.toList hcan))

/-- The tail idempotent `idem (tailFinset n)` does not belong to `nontrivialZeroSolSet n`. -/
theorem idem_tailFinset_notMem_nontrivialZeroSolSet (n : ℕ) [NeZero n] :
    idem (tailFinset n) ∉ nontrivialZeroSolSet n :=
  fun h ↦ notMem_containsFirstSet_iff_mem_tailSubmonoid.mpr
    (idem_tailFinset_mem_tailSubmonoid n) h.1

/-- Decomposition `zeroSolSet n = insert (idem (tailFinset n)) (nontrivialZeroSolSet n)`. -/
theorem zeroSolSet_eq_insert (n : ℕ) [NeZero n] :
    zeroSolSet n = insert (idem (tailFinset n)) (nontrivialZeroSolSet n) := by
  rw [zeroSolSet_eq_tail_union, Set.insert_eq]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hsol⟩ ↦ eq_idem_tailFinset_of_mem_tailSubmonoid_of_mul_of_zero hx hsol,
    fun hx ↦ hx ▸ ⟨idem_tailFinset_mem_tailSubmonoid n, idem_tailFinset_mul_of_zero⟩⟩

/-- Singleton-union form `zeroSolSet n = {idem (tailFinset n)} ∪ nontrivialZeroSolSet n`. -/
theorem zeroSolSet_eq_singleton_union (n : ℕ) [NeZero n] :
    zeroSolSet n = {idem (tailFinset n)} ∪ nontrivialZeroSolSet n := by
  rw [zeroSolSet_eq_insert, Set.insert_eq]

end SolutionSetsAndDecomposition

/-! ### Prefix Projection $\pi$, Non-Homomorphism Witness, Bijection on $T$, and Cardinalities -/

section PrefixProjectionAndBijection

private lemma mem_of_mem_takeWhile {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => absurd hx List.not_mem_nil
  | a :: _, x, hx => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at hx
      exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (mem_of_mem_takeWhile p)
    · rw [List.takeWhile_cons_of_neg (by simp [Bool.eq_false_iff.mpr ha])] at hx
      exact absurd hx List.not_mem_nil

private lemma takeWhile_append_cons_of_forall {α : Type*} (p : α → Bool) :
    ∀ {l₁ : List α} {a : α} (l₂ : List α),
      (∀ x ∈ l₁, p x = true) → p a = false → (l₁ ++ a :: l₂).takeWhile p = l₁
  | [], _, _, _, ha => by simp [ha]
  | b :: _, _, l₂, h₁, ha => by
    rw [List.cons_append, List.takeWhile_cons_of_pos (h₁ b List.mem_cons_self),
      takeWhile_append_cons_of_forall p l₂ (fun x hx ↦ h₁ x (List.mem_cons_of_mem b hx)) ha]

/-- Prefix word before the first occurrence of `0 : Fin n` in `x.toCanonicalWord`. -/
@[expose]
noncomputable def piPrefixWord {n : ℕ} [NeZero n] (x : KiselmanMonoid (Fin n)) :
    FreeMonoid (Fin n) :=
  FreeMonoid.ofList (x.toCanonicalWord.toList.takeWhile (· ≠ 0))
/-- Definitional unfolding of `piPrefixWord`. -/
theorem piPrefixWord_def {n : ℕ} [NeZero n] (x : KiselmanMonoid (Fin n)) :
    piPrefixWord x = FreeMonoid.ofList (x.toCanonicalWord.toList.takeWhile (· ≠ 0)) := rfl
/-- For every `x : KiselmanMonoid (Fin n)` (`n ≥ 1`), `piPrefixWord x` avoids `0 : Fin n` and hence
belongs to `wordSet (tailFinset n)`. -/
theorem piPrefixWord_mem_wordSet_tailFinset {n : ℕ} [NeZero n] (x : KiselmanMonoid (Fin n)) :
    piPrefixWord x ∈ wordSet (tailFinset n : Set (Fin n)) := by
  refine mem_wordSet_tailFinset_iff.mpr fun h0 ↦ ?_
  rw [piPrefixWord_def, FreeMonoid.toList_ofList] at h0
  have htrue := mem_of_mem_takeWhile (· ≠ (0 : Fin n)) h0
  simp at htrue

private lemma piPrefixWord_eq_of_toCanonicalWord_eq {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} {w u : FreeMonoid (Fin n)}
    (hcan : x.toCanonicalWord = w * FreeMonoid.of 0 * u) :
    piPrefixWord x = w := by
  have hcnt := count_zero_le_one_of_isCanonicalWord (isCanonicalWord_toCanonicalWord x)
  rw [hcan] at hcnt
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
    List.append_assoc, List.count_append, List.count_cons_self] at hcnt
  have hw0 : (0 : Fin n) ∉ w.toList := List.count_eq_zero.mp (by omega)
  have hL : x.toCanonicalWord.toList = w.toList ++ (0 : Fin n) :: u.toList := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      List.append_assoc] using congr_arg FreeMonoid.toList hcan
  rw [piPrefixWord_def, hL, takeWhile_append_cons_of_forall (· ≠ (0 : Fin n)) u.toList
    (fun a ha ↦ decide_eq_true (fun ha0 ↦ hw0 (ha0 ▸ ha))) (by simp)]

/-- Prefix projection $\pi : K_n^1 \to \langle a_2, \dots, a_n \rangle$ sending an element
`x : ↥(containsFirstSet n)` with canonical form `w * FreeMonoid.of 0 * u` to `mk w`. -/
@[expose]
noncomputable def piMap (n : ℕ) [NeZero n] (x : ↥(containsFirstSet n)) : ↥(tailSubmonoid n) :=
  ⟨mk (piPrefixWord x.1), mk_mem_tailSubmonoid_iff.mpr (piPrefixWord_mem_wordSet_tailFinset x.1)⟩
/-- Definitional unfolding of `piMap`. -/
theorem piMap_def (n : ℕ) [NeZero n] (x : ↥(containsFirstSet n)) :
    piMap n x =
      ⟨mk (piPrefixWord x.1),
        mk_mem_tailSubmonoid_iff.mpr (piPrefixWord_mem_wordSet_tailFinset x.1)⟩ := rfl
@[simp, grind =] theorem coe_piMap_apply {n : ℕ} [NeZero n] (x : ↥(containsFirstSet n)) :
    (piMap n x : KiselmanMonoid (Fin n)) = mk (piPrefixWord x.1) := rfl
/-- Canonical-form characterization of `piMap`: if `x : ↥(containsFirstSet n)` has canonical form
`x.1.toCanonicalWord = w * FreeMonoid.of 0 * u`, then `(piMap n x : KiselmanMonoid (Fin n)) = mk w`.
-/
theorem coe_piMap_of_toCanonicalWord_eq {n : ℕ} [NeZero n]
    {x : ↥(containsFirstSet n)} {w u : FreeMonoid (Fin n)}
    (hcan : x.1.toCanonicalWord = w * FreeMonoid.of 0 * u) :
    (piMap n x : KiselmanMonoid (Fin n)) = mk w := by
  rw [coe_piMap_apply, piPrefixWord_eq_of_toCanonicalWord_eq hcan]

/-- Canonical splitting of `x : ↥(containsFirstSet n)` via `piPrefixWord`: `piPrefixWord x.1` is
canonical and `x.1.toCanonicalWord = piPrefixWord x.1 * FreeMonoid.of 0 * u` for some canonical
word `u ∈ wordSet (tailFinset n)`. -/
theorem exists_toCanonicalWord_eq_piPrefixWord {n : ℕ} [NeZero n] (x : ↥(containsFirstSet n)) :
    IsCanonicalWord (piPrefixWord x.1) ∧
      ∃ u ∈ wordSet (tailFinset n : Set (Fin n)),
        IsCanonicalWord u ∧
        x.1.toCanonicalWord = piPrefixWord x.1 * FreeMonoid.of 0 * u := by
  rcases exists_eq_mul_zero_mul_of_isCanonicalWord_of_mem
      (isCanonicalWord_toCanonicalWord x.1) (mem_content_iff.mp x.2) with
    ⟨w, u, _, hu_mem, hw_can, hu_can, hcan⟩
  have hpi : piPrefixWord x.1 = w := piPrefixWord_eq_of_toCanonicalWord_eq hcan
  exact ⟨hpi ▸ hw_can, u, hu_mem, hu_can, hpi.symm ▸ hcan⟩

/-- Explicit counterexample at rank `n ≥ 2` showing `piMap n` fails to preserve multiplication on
`x = of 0 * of ⟨1, hn⟩` and `y = of 0`: `piMap` maps both `x` and `y` to `1`, whereas `x * y =
of ⟨1, hn⟩ * of 0` maps to `of ⟨1, hn⟩ ≠ 1`. -/
theorem coe_piMap_counterexample {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let a₂ : Fin n := ⟨1, hn⟩
    let x : ↥(containsFirstSet n) := ⟨of 0 * of a₂, by simp [mem_containsFirstSet_iff]⟩
    let y : ↥(containsFirstSet n) := ⟨of 0, of_zero_mem_containsFirstSet⟩
    let xy : ↥(containsFirstSet n) := ⟨x.1 * y.1, by simp [x, y, mem_containsFirstSet_iff]⟩
    (piMap n x : KiselmanMonoid (Fin n)) = 1 ∧
      (piMap n y : KiselmanMonoid (Fin n)) = 1 ∧
      (piMap n xy : KiselmanMonoid (Fin n)) = of a₂ ∧
      (piMap n xy : KiselmanMonoid (Fin n)) ≠
        (piMap n x : KiselmanMonoid (Fin n)) * (piMap n y : KiselmanMonoid (Fin n)) := by
  intro a₂ x y xy
  have h02_ne : (0 : Fin n) ≠ a₂ := fun h ↦ by simpa [a₂] using congr_arg Fin.val h
  have hlt : (0 : Fin n) < a₂ := Fin.lt_def.mpr (by simp [a₂])
  have hx_can : x.1.toCanonicalWord = 1 * FreeMonoid.of 0 * FreeMonoid.of a₂ := by
    have hnodup : (FreeMonoid.of (0 : Fin n) * FreeMonoid.of a₂).toList.Nodup := by simp [h02_ne]
    calc
      (of (0 : Fin n) * of a₂).toCanonicalWord
          = can (FreeMonoid.of (0 : Fin n) * FreeMonoid.of a₂) := by
            rw [← mk_of, ← mk_of, ← map_mul, toCanonicalWord_mk]
      _ = 1 * FreeMonoid.of 0 * FreeMonoid.of a₂ := by
            rw [(isCanonicalWord_of_nodup hnodup).can_eq_self, one_mul]
  have hy_can : y.1.toCanonicalWord = 1 * FreeMonoid.of 0 * 1 := by simp [y]
  have hxy_eq : xy.1 = of a₂ * of 0 := of_mul_of_mul_of_of_lt hlt
  have hxy_can : xy.1.toCanonicalWord = FreeMonoid.of a₂ * FreeMonoid.of 0 * 1 := by
    have hnodup : (FreeMonoid.of a₂ * FreeMonoid.of (0 : Fin n)).toList.Nodup := by
      simp [h02_ne.symm]
    calc
      xy.1.toCanonicalWord = can (FreeMonoid.of a₂ * FreeMonoid.of (0 : Fin n)) := by
        rw [hxy_eq, ← mk_of, ← mk_of, ← map_mul, toCanonicalWord_mk]
      _ = FreeMonoid.of a₂ * FreeMonoid.of 0 * 1 := by
        rw [(isCanonicalWord_of_nodup hnodup).can_eq_self, mul_one]
  have hpx : (piMap n x : KiselmanMonoid (Fin n)) = 1 := by
    rw [coe_piMap_of_toCanonicalWord_eq hx_can, map_one]
  have hpy : (piMap n y : KiselmanMonoid (Fin n)) = 1 := by
    rw [coe_piMap_of_toCanonicalWord_eq hy_can, map_one]
  have hpxy : (piMap n xy : KiselmanMonoid (Fin n)) = of a₂ := by
    rw [coe_piMap_of_toCanonicalWord_eq hxy_can, mk_of]
  refine ⟨hpx, hpy, hpxy, ?_⟩
  rw [hpxy, hpx, hpy, mul_one]
  intro heq
  have hc := congr_arg content heq
  simp only [content_of, content_one] at hc
  exact Finset.singleton_ne_empty a₂ hc

/-- For `2 ≤ n`, the prefix map `piMap n` is not multiplicative on `containsFirstSet n`. -/
theorem piMap_not_mul_preserving {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ ∀ (x y : ↥(containsFirstSet n)) (hxy : x.1 * y.1 ∈ containsFirstSet n),
      piMap n ⟨x.1 * y.1, hxy⟩ = piMap n x * piMap n y := by
  intro hmul
  rcases coe_piMap_counterexample hn with ⟨_, _, _, hne⟩
  exact hne (congr_arg Subtype.val (hmul _ _ _))

/-- Restriction $\pi|_T : T \to \langle a_2, \dots, a_n \rangle$ of `piMap n` to
`nontrivialZeroSolSet n`. -/
@[expose]
noncomputable def piRestrict (n : ℕ) [NeZero n] (x : ↥(nontrivialZeroSolSet n)) :
    ↥(tailSubmonoid n) :=
  piMap n ⟨x.1, x.2.1⟩
/-- Definitional unfolding of `piRestrict`. -/
theorem piRestrict_def (n : ℕ) [NeZero n] :
    piRestrict n = fun x ↦ piMap n ⟨x.1, x.2.1⟩ := rfl
@[simp, grind =] theorem piRestrict_apply {n : ℕ} [NeZero n] (x : ↥(nontrivialZeroSolSet n)) :
    piRestrict n x = piMap n ⟨x.1, x.2.1⟩ := rfl
/-- Underlying monoid element of `piRestrict n x` is `mk (piPrefixWord x.1)`. -/
theorem coe_piRestrict_apply {n : ℕ} [NeZero n] (x : ↥(nontrivialZeroSolSet n)) :
    (piRestrict n x : KiselmanMonoid (Fin n)) = mk (piPrefixWord x.1) := rfl

/-- The restricted prefix map `piRestrict n : ↥(nontrivialZeroSolSet n) → ↥(tailSubmonoid n)` is
surjective. -/
theorem surjective_piRestrict (n : ℕ) [NeZero n] : Function.Surjective (piRestrict n) := by
  rintro ⟨x, hx⟩
  let w := x.toCanonicalWord
  have hw_can : IsCanonicalWord w := isCanonicalWord_toCanonicalWord x
  have hw_mem : w ∈ wordSet (tailFinset n : Set (Fin n)) :=
    mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet.mp hx
  have he_mem : idemWord (tailFinset n) ∈ wordSet (tailFinset n : Set (Fin n)) :=
    idemWord_mem_wordSet subset_rfl
  let v := w * FreeMonoid.of 0 * idemWord (tailFinset n)
  let z : KiselmanMonoid (Fin n) := mk v
  rcases exists_isQuasiSubword_can_mul_zero_mul hw_mem he_mem hw_can with ⟨u, _, hcan⟩
  have hz_can : z.toCanonicalWord = w * FreeMonoid.of 0 * u := by
    simpa only [z, v, toCanonicalWord_mk] using hcan
  have hz_first : z ∈ containsFirstSet n := by
    rw [mem_containsFirstSet_iff, mem_content_iff, hz_can]; simp [FreeMonoid.toList_mul]
  have hz_sol : z * of 0 = zeroElem (Fin n) := by
    calc
      z * of 0 = x * of 0 * (idem (tailFinset n) * of 0) := by
        simp only [z, v, w, map_mul, mk_toCanonicalWord, mk_of, mk_idemWord, mul_assoc]
      _ = x * of 0 * zeroElem (Fin n) := by rw [idem_tailFinset_mul_of_zero]
      _ = zeroElem (Fin n) := mul_zeroElem _
  refine ⟨⟨z, hz_first, hz_sol⟩, Subtype.ext ?_⟩
  rw [piRestrict_apply, coe_piMap_of_toCanonicalWord_eq hz_can, mk_toCanonicalWord]

/-- The image of $T \subseteq K_n^1$ under $\pi$ equals the full tail submonoid
$\langle a_2, \dots, a_n \rangle$. -/
theorem image_piMap_nontrivialZeroSolSet (n : ℕ) [NeZero n] :
    (Subtype.val ∘ piMap n) '' {x : ↥(containsFirstSet n) | x.1 ∈ nontrivialZeroSolSet n} =
      (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) := by
  ext y
  simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨by rintro ⟨x, _, rfl⟩; exact (piMap n x).2, fun hy ↦ ?_⟩
  rcases surjective_piRestrict n ⟨y, hy⟩ with ⟨z, hz⟩
  exact ⟨⟨z.1, z.2.1⟩, z.2, congr_arg Subtype.val hz⟩

private lemma mk_mul_eq_idem_tailFinset_of_mem_nontrivialZeroSolSet {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} (hx : x ∈ nontrivialZeroSolSet n) {w u : FreeMonoid (Fin n)}
    (hw_mem : w ∈ wordSet (tailFinset n : Set (Fin n)))
    (hu_mem : u ∈ wordSet (tailFinset n : Set (Fin n)))
    (hcan : x.toCanonicalWord = w * FreeMonoid.of 0 * u) :
    mk (w * u) = idem (tailFinset n) := by
  have hu_gt : u ∈ wordSet {j : Fin n | (0 : Fin n) < j} :=
    wordSet_mono (fun _ hj ↦ mem_tailFinset_iff_zero_lt.mp hj) hu_mem
  have hwu_tail : mk (w * u) ∈ tailSubmonoid n :=
    mk_mem_tailSubmonoid_iff.mpr (mul_mem_wordSet_iff.mpr ⟨hw_mem, hu_mem⟩)
  have hwu_sol : mk (w * u) * of 0 = zeroElem (Fin n) := by
    calc
      mk (w * u) * of 0 = mk w * (mk u * of 0) := by rw [map_mul, mul_assoc]
      _ = mk w * (of 0 * mk u * of 0) := by rw [← shorten_left (0 : Fin n) hu_gt]
      _ = mk (w * FreeMonoid.of 0 * u) * of 0 := by simp only [map_mul, mk_of, mul_assoc]
      _ = x * of 0 := by rw [← hcan, mk_toCanonicalWord]
      _ = zeroElem (Fin n) := hx.2
  exact eq_idem_tailFinset_of_mem_tailSubmonoid_of_mul_of_zero hwu_tail hwu_sol

/-- The restricted prefix map `piRestrict n : ↥(nontrivialZeroSolSet n) → ↥(tailSubmonoid n)` is
injective. -/
theorem injective_piRestrict (n : ℕ) [NeZero n] : Function.Injective (piRestrict n) := by
  intro x₁ x₂ hpi
  rcases exists_toCanonicalWord_eq_piPrefixWord ⟨x₁.1, x₁.2.1⟩ with
    ⟨hw₁_can, u₁, hu₁_mem, hu₁_can, hx₁_can⟩
  rcases exists_toCanonicalWord_eq_piPrefixWord ⟨x₂.1, x₂.2.1⟩ with
    ⟨hw₂_can, u₂, hu₂_mem, hu₂_can, hx₂_can⟩
  let w₁ := piPrefixWord x₁.1
  let w₂ := piPrefixWord x₂.1
  have hw₁_mem : w₁ ∈ wordSet (tailFinset n : Set (Fin n)) :=
    piPrefixWord_mem_wordSet_tailFinset x₁.1
  have hw_eq : w₁ = w₂ := by
    have hmk : mk w₁ = mk w₂ := congr_arg Subtype.val hpi
    exact hw₁_can.can_eq_self.symm.trans ((mk_eq_mk_iff_can_eq.mp hmk).trans hw₂_can.can_eq_self)
  have hx₂_can' : x₂.1.toCanonicalWord = w₁ * FreeMonoid.of 0 * u₂ := by
    simpa only [w₁, w₂, hw_eq] using hx₂_can
  have hwu₁ : mk (w₁ * u₁) = idem (tailFinset n) :=
    mk_mul_eq_idem_tailFinset_of_mem_nontrivialZeroSolSet x₁.2 hw₁_mem hu₁_mem hx₁_can
  have hwu₂ : mk (w₁ * u₂) = idem (tailFinset n) :=
    mk_mul_eq_idem_tailFinset_of_mem_nontrivialZeroSolSet x₂.2 hw₁_mem hu₂_mem hx₂_can'
  have hu_eq : u₁ = u₂ :=
    eq_of_mk_mul_eq_of_isCanonicalWord_zero hu₁_mem hu₂_mem hw₁_mem hu₁_can hu₂_can hw₁_can
      (hx₁_can ▸ isCanonicalWord_toCanonicalWord x₁.1)
      (hx₂_can' ▸ isCanonicalWord_toCanonicalWord x₂.1) (hwu₁.trans hwu₂.symm)
  refine Subtype.ext (eq_of_toCanonicalWord_eq ?_)
  rw [hx₁_can, hu_eq, hx₂_can']

/-- The restricted prefix map `piRestrict n : ↥(nontrivialZeroSolSet n) → ↥(tailSubmonoid n)` is
bijective. -/
theorem bijective_piRestrict (n : ℕ) [NeZero n] : Function.Bijective (piRestrict n) :=
  ⟨injective_piRestrict n, surjective_piRestrict n⟩
/-- Canonical bijection between `nontrivialZeroSolSet n` and `tailSubmonoid n` induced by
`piRestrict n`. -/
@[expose]
noncomputable def piRestrictEquiv (n : ℕ) [NeZero n] :
    ↥(nontrivialZeroSolSet n) ≃ ↥(tailSubmonoid n) :=
  Equiv.ofBijective (piRestrict n) (bijective_piRestrict n)
/-- Definitional unfolding of `piRestrictEquiv`. -/
theorem piRestrictEquiv_def (n : ℕ) [NeZero n] :
    piRestrictEquiv n = Equiv.ofBijective (piRestrict n) (bijective_piRestrict n) := rfl
@[simp, grind =] theorem piRestrictEquiv_apply {n : ℕ} [NeZero n] (x : ↥(nontrivialZeroSolSet n)) :
    piRestrictEquiv n x = piRestrict n x := rfl
/-- The cardinality of `nontrivialZeroSolSet n` ($T$) equals `|K_{n - 1}|`. -/
theorem card_nontrivialZeroSolSet (n : ℕ) [NeZero n] :
    Fintype.card ↥(nontrivialZeroSolSet n) = Fintype.card (KiselmanMonoid (Fin (n - 1))) := by
  rw [Fintype.card_congr (piRestrictEquiv n), card_tailSubmonoid]

/-- The cardinality of `zeroSolSet n` ($R$) equals `1 + |K_{n - 1}|`. -/
theorem card_zeroSolSet (n : ℕ) [NeZero n] :
    Fintype.card ↥(zeroSolSet n) = 1 + Fintype.card (KiselmanMonoid (Fin (n - 1))) := by
  have heq : ↥(zeroSolSet n) ≃ ↥(insert (idem (tailFinset n)) (nontrivialZeroSolSet n)) :=
    { toFun := fun x ↦ ⟨x.1, zeroSolSet_eq_insert n ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, (zeroSolSet_eq_insert n).symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_congr
    (Equiv.Set.insert (idem_tailFinset_notMem_nontrivialZeroSolSet n)),
    Fintype.card_sum, Fintype.card_punit, card_nontrivialZeroSolSet, Nat.add_comm]

end PrefixProjectionAndBijection

/-! ### Minimal Prefix Index $m(x)$, Canonical Form, and Explicit Parametrization of $T$ -/

section MinimalIndexAndExplicitT

/-- Minimal prefix-absorption index
$m(x) = \min \{i \in \{0, \dots, n\} \mid x e_{\{1, \dots, i\}} = f\}$ on
`KiselmanMonoid (Fin n)`. -/
@[expose]
noncomputable def minZeroPrefixIndex {n : ℕ} (x : KiselmanMonoid (Fin n)) : ℕ :=
  ((Finset.Iic n).filter (fun i ↦ x * idem (prefixFinset n i) = zeroElem (Fin n))).min'
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,
      by rw [prefixFinset_self, ← zeroElem_def, mul_zeroElem]⟩⟩
/-- Definitional unfolding of `minZeroPrefixIndex`. -/
theorem minZeroPrefixIndex_def {n : ℕ} (x : KiselmanMonoid (Fin n)) :
    minZeroPrefixIndex x =
      ((Finset.Iic n).filter (fun i ↦ x * idem (prefixFinset n i) = zeroElem (Fin n))).min'
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,
          by rw [prefixFinset_self, ← zeroElem_def, mul_zeroElem]⟩⟩ := rfl
/-- Upper bound `minZeroPrefixIndex x ≤ n`. -/
theorem minZeroPrefixIndex_le {n : ℕ} (x : KiselmanMonoid (Fin n)) : minZeroPrefixIndex x ≤ n := by
  let S := (Finset.Iic n).filter (fun i ↦ x * idem (prefixFinset n i) = zeroElem (Fin n))
  have hS : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,
    by rw [prefixFinset_self, ← zeroElem_def, mul_zeroElem]⟩⟩
  exact Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1
/-- Defining absorption property `x * idem (prefixFinset n (minZeroPrefixIndex x)) = zeroElem`. -/
@[simp, grind =]
theorem mul_idem_prefixFinset_minZeroPrefixIndex {n : ℕ} (x : KiselmanMonoid (Fin n)) :
    x * idem (prefixFinset n (minZeroPrefixIndex x)) = zeroElem (Fin n) := by
  let S := (Finset.Iic n).filter (fun i ↦ x * idem (prefixFinset n i) = zeroElem (Fin n))
  have hS : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,
    by rw [prefixFinset_self, ← zeroElem_def, mul_zeroElem]⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
/-- Minimality of `minZeroPrefixIndex x` among indices `i ≤ n` satisfying
`x * idem (prefixFinset n i) = zeroElem (Fin n)`. -/
theorem minZeroPrefixIndex_le_of_mul_eq {n : ℕ} {x : KiselmanMonoid (Fin n)} {i : ℕ}
    (hi : i ≤ n) (h : x * idem (prefixFinset n i) = zeroElem (Fin n)) :
    minZeroPrefixIndex x ≤ i := by
  rw [minZeroPrefixIndex_def]
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hi, h⟩)
/-- For every `i < minZeroPrefixIndex x`, `x * idem (prefixFinset n i) ≠ zeroElem (Fin n)`. -/
theorem mul_idem_prefixFinset_ne_zeroElem_of_lt {n : ℕ} {x : KiselmanMonoid (Fin n)} {i : ℕ}
    (hi : i < minZeroPrefixIndex x) :
    x * idem (prefixFinset n i) ≠ zeroElem (Fin n) := fun h ↦
  Nat.not_le_of_gt hi (minZeroPrefixIndex_le_of_mul_eq
    (Nat.le_of_lt (Nat.lt_of_lt_of_le hi (minZeroPrefixIndex_le x))) h)
/-- `minZeroPrefixIndex x = 0` holds if and only if `x = zeroElem (Fin n)`. -/
@[simp, grind =]
theorem minZeroPrefixIndex_eq_zero_iff {n : ℕ} {x : KiselmanMonoid (Fin n)} :
    minZeroPrefixIndex x = 0 ↔ x = zeroElem (Fin n) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hmul := mul_idem_prefixFinset_minZeroPrefixIndex x
    rwa [h0, prefixFinset_zero, idem_empty, mul_one] at hmul
  · rintro rfl
    exact Nat.eq_zero_of_le_zero
      (minZeroPrefixIndex_le_of_mul_eq (Nat.zero_le n) (zeroElem_mul _))
/-- Every element `x ∈ tailSubmonoid n` (`n ≥ 1`) satisfies `1 ≤ minZeroPrefixIndex x`. -/
theorem one_le_minZeroPrefixIndex_of_mem_tailSubmonoid {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} (hx : x ∈ tailSubmonoid n) :
    1 ≤ minZeroPrefixIndex x := by
  refine Nat.pos_of_ne_zero fun h0 ↦ zeroElem_notMem_tailSubmonoid (n := n) ?_
  rwa [← minZeroPrefixIndex_eq_zero_iff.mp h0]

private lemma mul_of_zero_mul_idem_tailPrefixFinset_mul_of_zero {n : ℕ} [NeZero n]
    (x : KiselmanMonoid (Fin n)) {m : ℕ} (hm : 1 ≤ m) :
    x * of 0 * idem (tailPrefixFinset n m) * of 0 = x * idem (prefixFinset n m) := by
  have he_gt : idemWord (tailPrefixFinset n m) ∈ wordSet {j : Fin n | (0 : Fin n) < j} :=
    idemWord_mem_wordSet fun _ hj ↦
      mem_tailFinset_iff_zero_lt.mp (tailPrefixFinset_subset_tailFinset hj)
  calc
    x * of 0 * idem (tailPrefixFinset n m) * of 0
        = x * (of 0 * mk (idemWord (tailPrefixFinset n m)) * of 0) := by
          simp only [mk_idemWord, mul_assoc]
    _ = x * (idem (tailPrefixFinset n m) * of 0) := by
          rw [shorten_left (0 : Fin n) he_gt, mk_idemWord]
    _ = x * idem (prefixFinset n m) := by rw [idem_tailPrefixFinset_mul_of_zero hm]

private lemma idemWord_tailPrefixFinset_eq_of_mul_pred {n k : ℕ} (hk₂ : 2 ≤ k) (hkn : k ≤ n) :
    idemWord (tailPrefixFinset n k) =
      FreeMonoid.of ⟨k - 1, by omega⟩ * idemWord (tailPrefixFinset n (k - 1)) := by
  have hins : tailPrefixFinset n k = insert ⟨k - 1, by omega⟩ (tailPrefixFinset n (k - 1)) := by
    ext j; simp only [mem_tailPrefixFinset_iff, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hins]
  exact idemWord_insert_of_forall_lt fun j hj ↦ Fin.lt_def.mpr (mem_tailPrefixFinset_iff.mp hj).2

private lemma append_split_of_eq {α : Type*} {a₁ b₁ a₂ b₂ : List α}
    (h : a₁ ++ b₁ = a₂ ++ b₂) :
    (∃ m : List α, a₂ = a₁ ++ m ∧ b₁ = m ++ b₂) ∨
      (∃ m : List α, m ≠ [] ∧ a₁ = a₂ ++ m ∧ b₂ = m ++ b₁) := by
  rcases List.append_eq_append_iff.mp h with ⟨m, ha₂, hb₁⟩ | ⟨m, ha₁, hb₂⟩
  · exact Or.inl ⟨m, ha₂, hb₁⟩
  · cases m with
    | nil =>
      rw [List.append_nil] at ha₁; rw [List.nil_append] at hb₂
      exact Or.inl ⟨[], by simp [ha₁], by simp [hb₂]⟩
    | cons c tl => exact Or.inr ⟨c :: tl, List.cons_ne_nil c tl, ha₁, hb₂⟩

private lemma isCanonicalWord_toCanonicalWord_mul_of_zero_mul_idemWord {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} (hx : x ∈ tailSubmonoid n) :
    IsCanonicalWord
      (x.toCanonicalWord * FreeMonoid.of 0 *
        idemWord (tailPrefixFinset n (minZeroPrefixIndex x))) := by
  let k := minZeroPrefixIndex x
  have hk₁ : 1 ≤ k := one_le_minZeroPrefixIndex_of_mem_tailSubmonoid hx
  have hkn : k ≤ n := minZeroPrefixIndex_le x
  rcases eq_or_lt_of_le hk₁ with hk_eq | hk₂
  · have hk1 : k = 1 := hk_eq.symm
    have hsol : x * of 0 = zeroElem (Fin n) := by
      have hm := mul_idem_prefixFinset_minZeroPrefixIndex x
      rwa [show minZeroPrefixIndex x = 1 from hk1, prefixFinset_one, idem_singleton] at hm
    have hx_eq := eq_idem_tailFinset_of_mem_tailSubmonoid_of_mul_of_zero hx hsol
    rw [show minZeroPrefixIndex x = 1 from hk1, hx_eq, toCanonicalWord_idem,
      tailPrefixFinset_one, idemWord_empty, mul_one, idemWord_tailFinset_mul_of_zero]
    exact isCanonicalWord_zeroWord
  · let w := x.toCanonicalWord
    let e_k := idemWord (tailPrefixFinset n k)
    let W := w * FreeMonoid.of 0 * e_k
    have hw_can : IsCanonicalWord w := isCanonicalWord_toCanonicalWord x
    have hw_mem : w ∈ wordSet (tailFinset n : Set (Fin n)) :=
      mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet.mp hx
    have hsteps : PaperLib.FreeMonoid.RewritesTo (StepRule (Fin n)) W (can W) := by
      rw [← stepsTo_def (α := Fin n)]; exact stepsTo_can W
    rcases PaperLib.FreeMonoid.RewritesTo.cases_head hsteps with heq | ⟨v, hstep_raw, _⟩
    · change IsCanonicalWord W; rw [heq]; exact isCanonicalWord_can W
    · exfalso
      have hstep : Step (Fin n) W v := by rwa [step_def]
      rcases step_iff.mp hstep with ⟨i, p, s, q, hW, hbranch⟩
      have hL : w.toList ++ (0 : Fin n) :: e_k.toList =
          p.toList ++ i :: (s.toList ++ i :: q.toList) := by
        simpa only [W, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
          List.nil_append, List.append_assoc] using congr_arg FreeMonoid.toList hW
      have hnodup_rhs : ((0 : Fin n) :: e_k.toList).Nodup :=
        List.nodup_cons.mpr ⟨fun h0 ↦ by simpa [e_k] using mem_toList_idemWord_iff.mp h0,
          nodup_toList_idemWord _⟩
      rcases append_split_of_eq hL with ⟨_, _, h0e⟩ | ⟨m, hm_ne, hw_eq, hrest⟩
      · rw [h0e] at hnodup_rhs
        exact (List.nodup_cons.mp (List.nodup_append.mp hnodup_rhs).2.1).1
          (List.mem_append_right _ List.mem_cons_self)
      · cases m with
        | nil => exact absurd rfl hm_ne
        | cons d wRem =>
          rw [List.cons_append, List.cons.injEq] at hrest
          rcases hrest with ⟨hdi, hRem⟩; subst hdi
          have hi_pos : (0 : Fin n) < i :=
            mem_tailFinset_iff_zero_lt.mp (mem_wordSet_iff.mp hw_mem i
              (hw_eq ▸ List.mem_append_right _ List.mem_cons_self))
          rcases append_split_of_eq hRem.symm with
            ⟨sRem, hs_eq, h0e⟩ | ⟨wRem₂, hw₂_ne, hwRem_eq, h0e⟩
          · cases sRem with
            | nil =>
              rw [List.nil_append, List.cons.injEq] at h0e; exact ne_of_lt hi_pos h0e.1
            | cons c sRem' =>
              rw [List.cons_append, List.cons.injEq] at h0e
              rcases h0e with ⟨hc0, he_eq⟩; subst hc0
              have h0_in_s : (0 : Fin n) ∈ s.toList :=
                hs_eq ▸ List.mem_append_right _ List.mem_cons_self
              rcases hbranch with ⟨hs_lt, hv_eq⟩ | ⟨hs_gt, _⟩
              · let topIdx : Fin n := ⟨k - 1, by omega⟩
                have he_split : e_k.toList =
                    topIdx :: (idemWord (tailPrefixFinset n (k - 1))).toList := by
                  simpa only [e_k, FreeMonoid.toList_mul, FreeMonoid.toList_of,
                    List.singleton_append] using
                    congr_arg FreeMonoid.toList (idemWord_tailPrefixFinset_eq_of_mul_pred hk₂ hkn)
                have hd_in_ek : i ∈ tailPrefixFinset n k :=
                  mem_toList_idemWord_iff.mp
                    (he_eq ▸ List.mem_append_right _ List.mem_cons_self)
                have hd_le_top : i ≤ topIdx := by
                  have hdk := (mem_tailPrefixFinset_iff.mp hd_in_ek).2
                  exact Fin.le_def.mpr (by dsimp only [topIdx]; omega)
                cases sRem' with
                | nil =>
                  rw [he_split, List.nil_append, List.cons.injEq] at he_eq
                  have hps_eq : p * (FreeMonoid.of i * s) = w * FreeMonoid.of 0 :=
                    FreeMonoid.ext (by simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
                      hw_eq, hs_eq, List.cons_append, List.nil_append, List.append_assoc])
                  have hv_form : v = w * FreeMonoid.of 0 * idemWord (tailPrefixFinset n (k - 1)) :=
                    by rw [hv_eq, hps_eq, FreeMonoid.ext he_eq.2.symm]
                  have hmk_eq : x * of 0 * idem (tailPrefixFinset n k) =
                      x * of 0 * idem (tailPrefixFinset n (k - 1)) := by
                    have hstep_mk := mk_eq_of_step hstep; rw [hv_form] at hstep_mk
                    simpa only [W, w, e_k, map_mul, mk_toCanonicalWord, mk_of,
                      mk_idemWord] using hstep_mk
                  have hprev_zero : x * idem (prefixFinset n (k - 1)) = zeroElem (Fin n) := by
                    calc
                      x * idem (prefixFinset n (k - 1))
                          = x * of 0 * idem (tailPrefixFinset n (k - 1)) * of 0 :=
                            (mul_of_zero_mul_idem_tailPrefixFinset_mul_of_zero x
                              (by omega : 1 ≤ k - 1)).symm
                      _ = x * of 0 * idem (tailPrefixFinset n k) * of 0 := by rw [← hmk_eq]
                      _ = x * idem (prefixFinset n k) :=
                            mul_of_zero_mul_idem_tailPrefixFinset_mul_of_zero x hk₁
                      _ = zeroElem (Fin n) := mul_idem_prefixFinset_minZeroPrefixIndex x
                  exact mul_idem_prefixFinset_ne_zeroElem_of_lt (by omega : k - 1 < k) hprev_zero
                | cons b sRem'' =>
                  rw [he_split, List.cons_append, List.cons.injEq] at he_eq
                  have htop_in_s : topIdx ∈ s.toList :=
                    he_eq.1 ▸ hs_eq ▸ List.mem_append_right _
                      (List.mem_cons_of_mem _ List.mem_cons_self)
                  exact not_lt_of_ge hd_le_top (hs_lt topIdx htop_in_s)
              · exact lt_asymm hi_pos (hs_gt 0 h0_in_s)
          · cases wRem₂ with
            | nil => exact absurd rfl hw₂_ne
            | cons c wRem₃ =>
              rw [List.cons_append, List.cons.injEq] at h0e
              rcases h0e with ⟨hcd, _⟩; subst hcd
              have hw_fac : w = p * (FreeMonoid.of i * s * FreeMonoid.of i) *
                  FreeMonoid.ofList wRem₃ :=
                FreeMonoid.ext (by simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
                  hw_eq, hwRem_eq, List.cons_append, List.nil_append, List.append_assoc])
              rcases isCanonicalWord_iff.mp hw_can i p s (FreeMonoid.ofList wRem₃) hw_fac with
                ⟨⟨j, hj, hcj⟩, ⟨l, hl, hlc⟩⟩
              exact hbranch.elim (fun ⟨hs_lt, _⟩ ↦ lt_asymm hcj (hs_lt j hj))
                (fun ⟨hs_gt, _⟩ ↦ lt_asymm hlc (hs_gt l hl))

/-- For every `x ∈ tailSubmonoid n` (`n ≥ 1`), the canonical word of
`x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x))` is
`x.toCanonicalWord * FreeMonoid.of 0 * idemWord (tailPrefixFinset n (minZeroPrefixIndex x))`. -/
theorem toCanonicalWord_mul_of_zero_mul_idem_tailPrefixFinset {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} (hx : x ∈ tailSubmonoid n) :
    (x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x))).toCanonicalWord =
      x.toCanonicalWord * FreeMonoid.of 0 *
        idemWord (tailPrefixFinset n (minZeroPrefixIndex x)) := by
  have hcan := isCanonicalWord_toCanonicalWord_mul_of_zero_mul_idemWord hx
  calc
    (x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x))).toCanonicalWord
        = (mk (x.toCanonicalWord * FreeMonoid.of 0 *
            idemWord (tailPrefixFinset n (minZeroPrefixIndex x)))).toCanonicalWord := by
          simp only [map_mul, mk_toCanonicalWord, mk_of, mk_idemWord]
    _ = can (x.toCanonicalWord * FreeMonoid.of 0 *
          idemWord (tailPrefixFinset n (minZeroPrefixIndex x))) := toCanonicalWord_mk _
    _ = x.toCanonicalWord * FreeMonoid.of 0 *
          idemWord (tailPrefixFinset n (minZeroPrefixIndex x)) := hcan.can_eq_self

/-- For every `x ∈ tailSubmonoid n` (`n ≥ 1`),
`x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x))` belongs to
`nontrivialZeroSolSet n`. -/
theorem mul_of_zero_mul_idem_tailPrefixFinset_mem_nontrivialZeroSolSet {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} (hx : x ∈ tailSubmonoid n) :
    x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x)) ∈ nontrivialZeroSolSet n := by
  refine ⟨?_, ?_⟩
  · rw [mem_containsFirstSet_iff, mem_content_iff,
      toCanonicalWord_mul_of_zero_mul_idem_tailPrefixFinset hx]
    simp [FreeMonoid.toList_mul]
  · rw [mul_of_zero_mul_idem_tailPrefixFinset_mul_of_zero x
      (one_le_minZeroPrefixIndex_of_mem_tailSubmonoid hx),
      mul_idem_prefixFinset_minZeroPrefixIndex]

/-- Explicit inverse formula for `piRestrictEquiv n`: it sends `⟨x, hx⟩ : ↥(tailSubmonoid n)` to
`x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x))`. -/
@[simp, grind =]
theorem piRestrictEquiv_symm_apply {n : ℕ} [NeZero n] (x : ↥(tailSubmonoid n)) :
    (piRestrictEquiv n).symm x =
      ⟨x.1 * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x.1)),
        mul_of_zero_mul_idem_tailPrefixFinset_mem_nontrivialZeroSolSet x.2⟩ := by
  apply (piRestrictEquiv n).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (by
    rw [piRestrictEquiv_apply, piRestrict_apply,
      coe_piMap_of_toCanonicalWord_eq (toCanonicalWord_mul_of_zero_mul_idem_tailPrefixFinset x.2),
      mk_toCanonicalWord])

/-- Explicit description of $T$:
`nontrivialZeroSolSet n = {x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x)) |
  x ∈ tailSubmonoid n}`. -/
theorem nontrivialZeroSolSet_eq_image (n : ℕ) [NeZero n] :
    nontrivialZeroSolSet n =
      {y : KiselmanMonoid (Fin n) |
        ∃ x ∈ tailSubmonoid n,
          y = x * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex x))} := by
  ext y; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, h⟩ ↦ h ▸
    mul_of_zero_mul_idem_tailPrefixFinset_mem_nontrivialZeroSolSet hx⟩
  let x := piRestrictEquiv n ⟨y, hy⟩
  have hsymm : ⟨y, hy⟩ = (piRestrictEquiv n).symm x :=
    ((piRestrictEquiv n).symm_apply_apply ⟨y, hy⟩).symm
  rw [piRestrictEquiv_symm_apply] at hsymm
  exact ⟨x.1, x.2, congr_arg Subtype.val hsymm⟩

end MinimalIndexAndExplicitT

/-! ### Subsemigroup Structure, Multiplication Rule on $R$, and Rank-3 Benchmark -/

section MultiplicationLawAndBenchmark

/-- Subsemigroup $R = \{x \in K_n \mid x a_1 = f\}$ of `KiselmanMonoid (Fin n)` (`n ≥ 1`)
consisting of all solutions to `x * of 0 = zeroElem (Fin n)`. -/
@[expose]
def zeroSolSubsemigroup (n : ℕ) [NeZero n] : Subsemigroup (KiselmanMonoid (Fin n)) where
  carrier := zeroSolSet n
  mul_mem' _ hy := by rw [mem_zeroSolSet_iff] at hy ⊢; rw [mul_assoc, hy, mul_zeroElem]
/-- Definitional unfolding of the carrier of `zeroSolSubsemigroup`. -/
theorem zeroSolSubsemigroup_def (n : ℕ) [NeZero n] :
    (zeroSolSubsemigroup n).carrier = zeroSolSet n := rfl
@[simp] theorem coe_zeroSolSubsemigroup (n : ℕ) [NeZero n] :
    (zeroSolSubsemigroup n : Set (KiselmanMonoid (Fin n))) = zeroSolSet n := rfl
@[simp, grind =] theorem mem_zeroSolSubsemigroup_iff {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} :
    x ∈ zeroSolSubsemigroup n ↔ x * of 0 = zeroElem (Fin n) := Iff.rfl
/-- Decidable membership in `zeroSolSubsemigroup n`. -/
noncomputable instance instDecidableMemZeroSolSubsemigroup (n : ℕ) [NeZero n]
    (x : KiselmanMonoid (Fin n)) : Decidable (x ∈ zeroSolSubsemigroup n) :=
  decidable_of_iff' (x * of 0 = zeroElem (Fin n)) mem_zeroSolSubsemigroup_iff
/-- Closure of `zeroSolSet n` under multiplication in `KiselmanMonoid (Fin n)`. -/
theorem mul_mem_zeroSolSet {n : ℕ} [NeZero n] {x y : KiselmanMonoid (Fin n)}
    (hx : x ∈ zeroSolSet n) (hy : y ∈ zeroSolSet n) :
    x * y ∈ zeroSolSet n :=
  (zeroSolSubsemigroup n).mul_mem hx hy

/-- Right identity action of `idem (tailFinset n)` on `nontrivialZeroSolSet n`: for every `x ∈ T`,
`x * idem (tailFinset n) = x`. -/
theorem mul_idem_tailFinset_of_mem_nontrivialZeroSolSet {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} (hx : x ∈ nontrivialZeroSolSet n) :
    x * idem (tailFinset n) = x := by
  rcases (Set.ext_iff.mp (nontrivialZeroSolSet_eq_image n) x).mp hx with ⟨z, hz, rfl⟩
  let y := z * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex z)) * idem (tailFinset n)
  have hy_eq : y = z * of 0 * idem (tailFinset n) := by
    change z * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex z)) * idem (tailFinset n) = _
    rw [mul_assoc (z * of 0), idem_mul_idem_of_subset_left tailPrefixFinset_subset_tailFinset]
  have hz_mem : z.toCanonicalWord ∈ wordSet (tailFinset n : Set (Fin n)) :=
    mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet.mp hz
  rcases exists_isQuasiSubword_can_mul_zero_mul hz_mem (idemWord_mem_wordSet subset_rfl)
      (isCanonicalWord_toCanonicalWord z) with ⟨u, _, hcan⟩
  have hy_can : y.toCanonicalWord = z.toCanonicalWord * FreeMonoid.of 0 * u := by
    calc
      y.toCanonicalWord = (mk (z.toCanonicalWord * FreeMonoid.of 0 *
          idemWord (tailFinset n))).toCanonicalWord := by
        rw [hy_eq]; simp only [map_mul, mk_toCanonicalWord, mk_of, mk_idemWord]
      _ = z.toCanonicalWord * FreeMonoid.of 0 * u := by rw [toCanonicalWord_mk, hcan]
  have hy_first : y ∈ containsFirstSet n := by
    rw [mem_containsFirstSet_iff, mem_content_iff, hy_can]; simp [FreeMonoid.toList_mul]
  have hy_T : y ∈ nontrivialZeroSolSet n :=
    ⟨hy_first, mul_mem_zeroSolSet hx.2 (idem_tailFinset_mem_zeroSolSet n)⟩
  have hpi : piRestrict n ⟨y, hy_T⟩ =
      piRestrict n ⟨z * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex z)), hx⟩ :=
    Subtype.ext (by
      rw [piRestrict_apply, piRestrict_apply, coe_piMap_of_toCanonicalWord_eq hy_can,
        coe_piMap_of_toCanonicalWord_eq (toCanonicalWord_mul_of_zero_mul_idem_tailPrefixFinset hz)])
  exact congr_arg Subtype.val (injective_piRestrict n hpi)

/-- Right zero-absorption by `nontrivialZeroSolSet n` inside `zeroSolSet n`: whenever `x ∈ R` and
`y ∈ T`, `x * y = zeroElem (Fin n)`. -/
theorem mul_eq_zeroElem_of_mem_zeroSolSet_of_mem_nontrivialZeroSolSet {n : ℕ} [NeZero n]
    {x y : KiselmanMonoid (Fin n)} (hx : x ∈ zeroSolSet n) (hy : y ∈ nontrivialZeroSolSet n) :
    x * y = zeroElem (Fin n) := by
  rcases (Set.ext_iff.mp (nontrivialZeroSolSet_eq_image n) y).mp hy with ⟨z, hz, rfl⟩
  have hz_gt : z.toCanonicalWord ∈ wordSet {j : Fin n | (0 : Fin n) < j} :=
    wordSet_mono (fun _ hj ↦ mem_tailFinset_iff_zero_lt.mp hj)
      (mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet.mp hz)
  have hz_short : of 0 * z * of 0 = z * of 0 := by
    simpa only [mk_toCanonicalWord] using shorten_left (0 : Fin n) hz_gt
  calc
    x * (z * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex z)))
        = x * (of 0 * z * of 0) * idem (tailPrefixFinset n (minZeroPrefixIndex z)) := by
          rw [← hz_short]; simp only [mul_assoc]
    _ = (x * of 0) * z * of 0 * idem (tailPrefixFinset n (minZeroPrefixIndex z)) := by
          simp only [mul_assoc]
    _ = zeroElem (Fin n) := by rw [mem_zeroSolSet_iff.mp hx]; simp only [zeroElem_mul]

/-- Explicit piecewise multiplication law on `zeroSolSet n` ($R$). -/
theorem zeroSolSet_mul_eq_ite {n : ℕ} [NeZero n] {x y : KiselmanMonoid (Fin n)}
    (hx : x ∈ zeroSolSet n) (hy : y ∈ zeroSolSet n) :
    x * y =
      if y ∈ nontrivialZeroSolSet n then zeroElem (Fin n)
      else if x ∈ nontrivialZeroSolSet n then x
      else idem (tailFinset n) := by
  split_ifs with hyT hxT
  · exact mul_eq_zeroElem_of_mem_zeroSolSet_of_mem_nontrivialZeroSolSet hx hyT
  · rw [((Set.mem_insert_iff.mp (zeroSolSet_eq_insert n ▸ hy)).resolve_right hyT)]
    exact mul_idem_tailFinset_of_mem_nontrivialZeroSolSet hxT
  · rw [((Set.mem_insert_iff.mp (zeroSolSet_eq_insert n ▸ hx)).resolve_right hxT),
      ((Set.mem_insert_iff.mp (zeroSolSet_eq_insert n ▸ hy)).resolve_right hyT), idem_mul_self]

/-- Three-branch multiplication cases on `zeroSolSet n`:
(1) `idem (tailFinset n) * idem (tailFinset n) = idem (tailFinset n)`;
(2) `x * idem (tailFinset n) = x` for `x ∈ nontrivialZeroSolSet n`;
(3) `x * y = zeroElem (Fin n)` for `y ∈ nontrivialZeroSolSet n`. -/
theorem zeroSolSet_mul_cases {n : ℕ} [NeZero n] {x y : KiselmanMonoid (Fin n)}
    (hx : x ∈ zeroSolSet n) (hy : y ∈ zeroSolSet n) :
    (x = idem (tailFinset n) ∧ y = idem (tailFinset n) → x * y = idem (tailFinset n)) ∧
      (x ∈ nontrivialZeroSolSet n ∧ y = idem (tailFinset n) → x * y = x) ∧
      (y ∈ nontrivialZeroSolSet n → x * y = zeroElem (Fin n)) := by
  rw [zeroSolSet_mul_eq_ite hx hy]
  exact ⟨by rintro ⟨rfl, rfl⟩; simp, by rintro ⟨hxT, rfl⟩; simp [hxT], fun hyT ↦ by simp [hyT]⟩

/-- Exhaustiveness of the three multiplication cases on `zeroSolSet n`. -/
theorem zeroSolSet_cases_exhaustive {n : ℕ} [NeZero n] {x y : KiselmanMonoid (Fin n)}
    (hx : x ∈ zeroSolSet n) (hy : y ∈ zeroSolSet n) :
    (x = idem (tailFinset n) ∧ y = idem (tailFinset n)) ∨
      (x ∈ nontrivialZeroSolSet n ∧ y = idem (tailFinset n)) ∨
      y ∈ nontrivialZeroSolSet n := by
  rw [zeroSolSet_eq_insert, Set.mem_insert_iff] at hx hy
  rcases hy with rfl | hyT
  · exact hx.elim (fun hxI ↦ Or.inl ⟨hxI, rfl⟩) (fun hxT ↦ Or.inr (Or.inl ⟨hxT, rfl⟩))
  · exact Or.inr (Or.inr hyT)

/-- Rank-`3` benchmark: `nontrivialZeroSolSet 3` has cardinality `5`. -/
theorem card_nontrivialZeroSolSet_three : Fintype.card ↥(nontrivialZeroSolSet 3) = 5 := by
  rw [card_nontrivialZeroSolSet 3]; exact card_fin_two

/-- Rank-`3` benchmark: `zeroSolSet 3` has cardinality `6`. -/
theorem card_zeroSolSet_three : Fintype.card ↥(zeroSolSet 3) = 6 := by
  rw [card_zeroSolSet 3, show 3 - 1 = 2 from rfl, card_fin_two]

end MultiplicationLawAndBenchmark

end Papers.arxiv_2604_22007
