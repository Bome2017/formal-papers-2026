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

public import Papers.arxiv_2604_22007.Preliminaries

/-!
# Parity of $|K_n|$

Formalization of Section 6 and the Section 2 parity main result of Luka Andrenšek,
*Zero Cancellation and Equation Structure in Kiselman's Semigroup* (`arXiv:2604.22007v1`), on
`KiselmanMonoid (Fin n)` and `FreeMonoid (Fin n)`. All declarations in this file live in
`namespace Papers.arxiv_2604_22007`.

## Main declarations

* `contentSuperset`, `mem_contentSuperset_iff`, `instDecidableMemContentSuperset`,
  `instFintypeContentSuperset`, `contentSuperset_univ_singleton_zero`: the content-superset filter
  $S^X = \{x \in S \mid X \subseteq c(x)\}$ and $K_n^{\{1\}} = K_n^1$.
* `lastGen`, `val_lastGen`, `rev_lastGen`, `zero_ne_lastGen`, `interiorFinset`,
  `mem_interiorFinset_iff`, `card_interiorFinset`, `rev_mem_interiorFinset_iff`,
  `interiorSubmonoid`, `interiorSubmonoidEquiv`, `card_interiorSubmonoid`: the last generator index
  $a_n$, interior index set $\{2, \dots, n - 1\}$, and
  $\langle a_2, \dots, a_{n-1} \rangle \simeq K_{n-2}$.
* `wordRev`, `wordRev_of`, `wordRev_wordRev`, `wordRev_symm`, `bijective_wordRev`,
  `wordRev_mem_wordSet_iff`, `isCanonicalWord_wordRev_iff`: the letter-complement word automorphism
  $t : W(A) \simeq_* W(A)$ and preservation of canonical words.
* `canonicalWordRev`, `toCanonicalWord_canonicalWordRev`, `canonicalWordRev_canonicalWordRev`,
  `content_canonicalWordRev`, `initContainsFirstEquivTailContainsLast`, `fourPart_union_eq_univ`,
  `fourPart_pairwise_disjoint`, `card_fin_mono`, `card_fin_le_succ`, `card_containsFirstSet`,
  `card_initSubmonoid_containsFirst`, `card_fin_eq_fourPart_sum`,
  `card_fin_eq_add_two_mul_add_extremal`: the involution $\varphi \circ t \circ \zeta$, the
  bijection $\langle a_1, \dots, a_{n-1} \rangle^{\{1\}} \simeq
  \langle a_2, \dots, a_n \rangle^{\{n\}}$, monotonicity of $|K_n|$, and the 4-part partition.
* `extremalCanonicalWords`, `firstBeforeLastWords`, `lastBeforeFirstWords`,
  `extremalContentEquiv`, `extremalCanonicalWords_eq_union`,
  `disjoint_firstBeforeLastWords_lastBeforeFirstWords`, `firstBeforeLastEquiv`,
  `card_extremalCanonicalWords`, `card_contentSuperset_zero_lastGen`,
  `firstBeforeLastWords_nonempty`, `card_fin_recurrence`, `two_dvd_card_fin_sub`,
  `card_fin_modEq_two`: extremal canonical word sets $V = V_1 \sqcup V_2$,
  $t|_{V_1} : V_1 \simeq V_2$, recurrence, and parity period $2$.
* `even_card_fin_two_mul_add_one`, `odd_card_fin_two_mul`, `parity_card_fin`, `even_card_fin_iff`,
  `odd_card_fin_iff`: the **Parity Theorem** for $|K_n|$.

## Source correspondence

* `sn-article-zero.tex`, Section 6 (lines 1228–1233):
  `contentSuperset`, `contentSuperset_def`, `mem_contentSuperset_iff`,
  `instDecidableMemContentSuperset`, `instFintypeContentSuperset`, `contentSuperset_subset`,
  `contentSuperset_empty`, `contentSuperset_mono_left`, `contentSuperset_anti_right`,
  `contentSuperset_univ_singleton_zero`.
* `sn-article-zero.tex`, Section 6 (lines 1235–1240) and Lemma 6.2
  (lines 1242–1260): `wordRev`, `wordRev_def`, `wordRev_apply`, `wordRev_of`, `wordRev_one`,
  `wordRev_mul`, `wordRev_wordRev`, `wordRev_symm`, `bijective_wordRev`, `wordRev_mem_wordSet_iff`,
  `wordRev_mem_wordSet_tailFinset_iff`, `wordRev_mem_wordSet_initFinset_iff`,
  `wordRev_mem_wordSet_interiorFinset_iff`, `isCanonicalWord_wordRev_iff`.
* `sn-article-zero.tex`, Section 6 (Equation (10), lines 1219,
  1263–1298): `lastGen`, `val_lastGen`, `rev_lastGen`, `zero_ne_lastGen`, `interiorFinset`,
  `mem_interiorFinset_iff`, `card_interiorFinset`, `rev_mem_interiorFinset_iff`,
  `interiorSubmonoid`, `interiorSubmonoidEquiv`, `card_interiorSubmonoid`, `canonicalWordRev`,
  `toCanonicalWord_canonicalWordRev`, `canonicalWordRev_canonicalWordRev`,
  `content_canonicalWordRev`, `initContainsFirstEquivTailContainsLast`, `fourPart_union_eq_univ`,
  `fourPart_pairwise_disjoint`, `card_fin_mono`, `card_fin_le_succ`,
  `card_eq_card_tailSubmonoid_add_card_containsFirstSet`, `card_containsFirstSet`,
  `card_initSubmonoid_containsFirst_succ`, `card_initSubmonoid_containsFirst`,
  `card_fin_eq_fourPart_sum`, `card_fin_eq_add_two_mul_add_extremal`.
* `sn-article-zero.tex`, Section 6 (Equations (11)–(12),
  lines 1300–1346): `extremalCanonicalWords`, `firstBeforeLastWords`, `lastBeforeFirstWords`,
  `extremalContentEquiv`, `extremalCanonicalWords_eq_union`,
  `disjoint_firstBeforeLastWords_lastBeforeFirstWords`, `firstBeforeLastEquiv`,
  `card_firstBeforeLastWords_eq_card_lastBeforeFirstWords`, `card_extremalCanonicalWords`,
  `card_contentSuperset_zero_lastGen`, `firstBeforeLastWords_nonempty`, `card_fin_recurrence`,
  `two_dvd_card_fin_sub`, `card_fin_modEq_two`.
* `sn-article-zero.tex`, Section 2 (line 196) and Theorem 6.1
  (lines 1224–1226, 1348–1352): `even_card_fin_two_mul_add_one`, `odd_card_fin_two_mul`,
  `parity_card_fin`, `even_card_fin_iff`, `odd_card_fin_iff`.
-/

public section

namespace Papers.arxiv_2604_22007

open PaperLib KiselmanMonoid

open scoped List

/-! ### Disjoint Set-Union Cardinality Helpers -/

section DisjointUnionHelpers

private def subtypeOfSetEq {α : Type*} {s t : Set α} (h : s = t) : ↥s ≃ ↥t :=
  ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private noncomputable def setUnionEquivSum {α : Type*} {A B : Set α} (h : Disjoint A B) :
    ↥(A ∪ B) ≃ ↥A ⊕ ↥B where
  toFun x := by
    classical
    exact if hxA : x.1 ∈ A then Sum.inl ⟨x.1, hxA⟩ else Sum.inr ⟨x.1, x.2.resolve_left hxA⟩
  invFun | Sum.inl a => ⟨a.1, Or.inl a.2⟩ | Sum.inr b => ⟨b.1, Or.inr b.2⟩
  left_inv x := by classical dsimp only; split_ifs with hxA <;> rfl
  right_inv := by
    classical rintro (a | b); exacts [by simp [a.2], by simp [Set.disjoint_right.mp h b.2]]
private lemma natCard_union_of_disjoint {α : Type*} {A B : Set α}
    [Finite ↥A] [Finite ↥B] (h : Disjoint A B) :
    Nat.card ↥(A ∪ B) = Nat.card ↥A + Nat.card ↥B := by
  rw [Nat.card_congr (setUnionEquivSum h), Nat.card_sum]
private lemma natCard_eq_add_of_disjoint_union_univ {α : Type*} [Finite α] {A B : Set α}
    (hd : Disjoint A B) (hu : A ∪ B = Set.univ) :
    Nat.card α = Nat.card ↥A + Nat.card ↥B := by
  rw [← Nat.card_congr (Equiv.Set.univ α), ← Nat.card_congr (subtypeOfSetEq hu),
    natCard_union_of_disjoint hd]
private lemma natCard_coe_submonoid {α : Type*} [Monoid α] (M : Submonoid α) :
    Nat.card ↥(M : Set α) = Nat.card ↥M :=
  Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma list_split_first_mem {α : Type*} (a : α) :
    ∀ {L : List α}, a ∈ L → ∃ p q : List α, L = p ++ a :: q ∧ a ∉ p
  | [], h => absurd h List.not_mem_nil
  | b :: tl, h => by
    classical
    by_cases hba : b = a
    · subst hba; exact ⟨[], tl, rfl, List.not_mem_nil⟩
    · rcases list_split_first_mem a ((List.mem_cons.mp h).resolve_left (Ne.symm hba)) with
        ⟨p, q, rfl, hp⟩
      exact ⟨b :: p, q, rfl, fun hm ↦ (List.mem_cons.mp hm).elim (fun hab ↦ hba hab.symm) hp⟩

end DisjointUnionHelpers

/-! ### Content-Superset Filter $S^X = \{x \in S \mid X \subseteq c(x)\}$ -/

section ContentSuperset

/-- Content-superset filter $S^X = \{x \in S \mid X \subseteq c(x)\}$ on subsets `S` of
`KiselmanMonoid (Fin n)` for a required generator set `X : Finset (Fin n)`. -/
@[expose]
def contentSuperset {n : ℕ} (S : Set (KiselmanMonoid (Fin n))) (X : Finset (Fin n)) :
    Set (KiselmanMonoid (Fin n)) :=
  {x ∈ S | X ⊆ x.content}
/-- Definitional unfolding of `contentSuperset`. -/
theorem contentSuperset_def {n : ℕ} (S : Set (KiselmanMonoid (Fin n))) (X : Finset (Fin n)) :
    contentSuperset S X = {x ∈ S | X ⊆ x.content} := rfl
@[simp, grind =] theorem mem_contentSuperset_iff {n : ℕ} {S : Set (KiselmanMonoid (Fin n))}
    {X : Finset (Fin n)} {x : KiselmanMonoid (Fin n)} :
    x ∈ contentSuperset S X ↔ x ∈ S ∧ X ⊆ x.content := Iff.rfl
/-- Decidable membership in `contentSuperset S X` whenever membership in `S` is decidable. -/
noncomputable instance instDecidableMemContentSuperset {n : ℕ}
    (S : Set (KiselmanMonoid (Fin n))) [DecidablePred (· ∈ S)] (X : Finset (Fin n))
    (x : KiselmanMonoid (Fin n)) : Decidable (x ∈ contentSuperset S X) :=
  decidable_of_iff' (x ∈ S ∧ X ⊆ x.content) mem_contentSuperset_iff
/-- `Fintype` instance on `↥(contentSuperset S X)` inherited from finiteness of
`KiselmanMonoid (Fin n)`. -/
noncomputable instance instFintypeContentSuperset {n : ℕ}
    (S : Set (KiselmanMonoid (Fin n))) (X : Finset (Fin n)) :
    Fintype ↥(contentSuperset S X) :=
  Fintype.ofFinite ↥(contentSuperset S X)
/-- `contentSuperset S X` is always contained in `S`. -/
theorem contentSuperset_subset {n : ℕ} (S : Set (KiselmanMonoid (Fin n))) (X : Finset (Fin n)) :
    contentSuperset S X ⊆ S := fun _ hx ↦ hx.1
/-- Filtering `S` by the empty generator subset `∅` recovers `S`. -/
@[simp, grind =] theorem contentSuperset_empty {n : ℕ} (S : Set (KiselmanMonoid (Fin n))) :
    contentSuperset S ∅ = S := by ext x; simp
/-- Monotonicity of `contentSuperset S X` in the ambient set `S`. -/
theorem contentSuperset_mono_left {n : ℕ} {S T : Set (KiselmanMonoid (Fin n))}
    (X : Finset (Fin n)) (h : S ⊆ T) : contentSuperset S X ⊆ contentSuperset T X :=
  fun _ hx ↦ ⟨h hx.1, hx.2⟩
/-- Antitonicity of `contentSuperset S X` in the required content subset `X`. -/
theorem contentSuperset_anti_right {n : ℕ} (S : Set (KiselmanMonoid (Fin n)))
    {X Y : Finset (Fin n)} (h : X ⊆ Y) : contentSuperset S Y ⊆ contentSuperset S X :=
  fun _ hx ↦ ⟨hx.1, h.trans hx.2⟩
/-- Identity $K_n^{\{1\}} = K_n^1$: filtering `Set.univ` on `KiselmanMonoid (Fin n)` (`n ≥ 1`) by
the singleton `{0}` yields `containsFirstSet n`. -/
@[simp, grind =] theorem contentSuperset_univ_singleton_zero (n : ℕ) [NeZero n] :
    contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0} = containsFirstSet n := by
  ext x; simp

end ContentSuperset

/-! ### Last Generator $a_n$, Interior Index Set $\{2, \dots, n - 1\}$, and Interior Submonoid -/

section LastGenAndInterior

/-- The last generator index `(0 : Fin n).rev` of `Fin n` (`n ≥ 1`), corresponding to $a_n$ under
1-based generator indexing. -/
@[expose]
def lastGen (n : ℕ) [NeZero n] : Fin n := (0 : Fin n).rev
/-- Definitional unfolding of `lastGen`. -/
theorem lastGen_def (n : ℕ) [NeZero n] : lastGen n = (0 : Fin n).rev := rfl
/-- Underlying natural-number value `(lastGen n : ℕ) = n - 1` for `n ≥ 1`. -/
@[simp, grind =] theorem val_lastGen (n : ℕ) [NeZero n] : (lastGen n : ℕ) = n - 1 := by
  rw [lastGen_def, Fin.val_rev, Fin.val_zero]
/-- Order reversal sends `lastGen n` back to `0 : Fin n`. -/
@[simp, grind =] theorem rev_lastGen (n : ℕ) [NeZero n] : (lastGen n).rev = 0 := by
  rw [lastGen_def, Fin.rev_rev]
/-- For `2 ≤ n`, the first generator index `0 : Fin n` and `lastGen n` are distinct. -/
theorem zero_ne_lastGen {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (0 : Fin n) ≠ lastGen n := by
  intro h; have hv := congr_arg Fin.val h; rw [Fin.val_zero, val_lastGen] at hv; omega
/-- Every index `i : Fin n` (`n ≥ 1`) satisfies `i ≤ lastGen n`. -/
theorem le_lastGen {n : ℕ} [NeZero n] (i : Fin n) : i ≤ lastGen n := by
  rw [Fin.le_def, val_lastGen]; have hi := i.isLt; omega
/-- In any canonical word over `Fin n` (`n ≥ 1`), `lastGen n` occurs at most once. -/
theorem count_lastGen_le_one_of_isCanonicalWord {n : ℕ} [NeZero n] {w : FreeMonoid (Fin n)}
    (hw : IsCanonicalWord w) : w.toList.count (lastGen n) ≤ 1 :=
  count_eq_zero_or_one_of_forall_ge hw fun i _ ↦ le_lastGen i
/-- For `n ≥ 1`, an index `i : Fin n` belongs to `tailFinset n` iff `i ≠ 0`. -/
theorem mem_tailFinset_iff_ne_zero {n : ℕ} [NeZero n] {i : Fin n} :
    i ∈ tailFinset n ↔ i ≠ 0 := by
  rw [mem_tailFinset_iff]
  exact ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0)⟩
/-- For `n ≥ 1`, an index `i : Fin n` belongs to `initFinset n` iff `i ≠ lastGen n`. -/
theorem mem_initFinset_iff_ne_lastGen {n : ℕ} [NeZero n] {i : Fin n} :
    i ∈ initFinset n ↔ i ≠ lastGen n := by
  rw [mem_initFinset_iff]; have hi := i.isLt
  refine ⟨fun h hL ↦ ?_, fun h ↦ ?_⟩
  · rw [hL, val_lastGen] at h; omega
  · have hne : (i : ℕ) ≠ n - 1 := fun hv ↦ h (Fin.ext (hv.trans (val_lastGen n).symm))
    omega

/-- The interior generator index subset `tailFinset n ∩ initFinset n` of `Fin n` (corresponding to
$\{2, \dots, n - 1\}$ under 1-based generator indexing, empty when $n \le 2$). -/
@[expose]
def interiorFinset (n : ℕ) : Finset (Fin n) := tailFinset n ∩ initFinset n
/-- Definitional unfolding of `interiorFinset`. -/
theorem interiorFinset_def (n : ℕ) : interiorFinset n = tailFinset n ∩ initFinset n := rfl
@[simp, grind =] theorem mem_interiorFinset_iff {n : ℕ} {i : Fin n} :
    i ∈ interiorFinset n ↔ 0 < (i : ℕ) ∧ (i : ℕ) + 1 < n := by
  rw [interiorFinset_def, Finset.mem_inter, mem_tailFinset_iff, mem_initFinset_iff]
/-- Every index in `interiorFinset n` belongs to `tailFinset n`. -/
theorem interiorFinset_subset_tailFinset (n : ℕ) : interiorFinset n ⊆ tailFinset n :=
  Finset.inter_subset_left
/-- Every index in `interiorFinset n` belongs to `initFinset n`. -/
theorem interiorFinset_subset_initFinset (n : ℕ) : interiorFinset n ⊆ initFinset n :=
  Finset.inter_subset_right
/-- For `n ≥ 1`, an index `i : Fin n` belongs to `interiorFinset n` iff `i ≠ 0` and
`i ≠ lastGen n`. -/
theorem mem_interiorFinset_iff_ne {n : ℕ} [NeZero n] {i : Fin n} :
    i ∈ interiorFinset n ↔ i ≠ 0 ∧ i ≠ lastGen n := by
  rw [interiorFinset_def, Finset.mem_inter, mem_tailFinset_iff_ne_zero,
    mem_initFinset_iff_ne_lastGen]
/-- Order reversal `Fin.rev` maps `interiorFinset n` onto itself. -/
@[grind =] theorem rev_mem_interiorFinset_iff {n : ℕ} {i : Fin n} :
    i.rev ∈ interiorFinset n ↔ i ∈ interiorFinset n := by
  rw [interiorFinset_def, Finset.mem_inter, Finset.mem_inter,
    rev_mem_tailFinset_iff_mem_initFinset, rev_mem_initFinset_iff_mem_tailFinset, and_comm]

/-- The cardinality of `interiorFinset n` is `n - 2`. -/
@[simp, grind =] theorem card_interiorFinset (n : ℕ) : (interiorFinset n).card = n - 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · have hempty : interiorFinset n = ∅ := by
      ext i; simp only [mem_interiorFinset_iff, Finset.notMem_empty, iff_false]
      have hi := i.isLt; omega
    rw [hempty, Finset.card_empty]; omega
  · let f : Fin (n - 2) → Fin n := fun k ↦ ⟨k.1 + 1, by omega⟩
    have hf : Function.Injective f := fun a b h ↦
      Fin.ext (by have hv := congr_arg Fin.val h; dsimp only [f] at hv; omega)
    have hmap : (Finset.univ : Finset (Fin (n - 2))).map ⟨f, hf⟩ = interiorFinset n := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_interiorFinset_iff,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, fun ⟨h0, h1⟩ ↦ ⟨⟨(i : ℕ) - 1, by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩⟩
      rintro ⟨k, rfl⟩; have hk := k.isLt; dsimp only [f]; exact ⟨by omega, by omega⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `n ≥ 1`, a word `w : FreeMonoid (Fin n)` lies in `wordSet (interiorFinset n)` if and only
if neither `0` nor `lastGen n` occurs in `w`. -/
theorem mem_wordSet_interiorFinset_iff {n : ℕ} [NeZero n] {w : FreeMonoid (Fin n)} :
    w ∈ wordSet (interiorFinset n : Set (Fin n)) ↔
      (0 : Fin n) ∉ w.toList ∧ lastGen n ∉ w.toList := by
  simp only [mem_wordSet_iff, Finset.mem_coe, mem_interiorFinset_iff_ne]
  exact ⟨fun h ↦ ⟨fun h0 ↦ (h 0 h0).1 rfl, fun hL ↦ (h (lastGen n) hL).2 rfl⟩,
    fun ⟨h0, hL⟩ i hi ↦ ⟨fun hi0 ↦ h0 (hi0 ▸ hi), fun hiL ↦ hL (hiL ▸ hi)⟩⟩

/-- Interior submonoid $\langle a_2, \dots, a_{n-1} \rangle$ of `KiselmanMonoid (Fin n)` generated
by `interiorFinset n`. -/
@[expose]
def interiorSubmonoid (n : ℕ) : Submonoid (KiselmanMonoid (Fin n)) :=
  genSubmonoid (interiorFinset n)
/-- Definitional unfolding of `interiorSubmonoid`. -/
theorem interiorSubmonoid_def (n : ℕ) : interiorSubmonoid n = genSubmonoid (interiorFinset n) := rfl
/-- Unconditional subset characterization `x ∈ interiorSubmonoid n` via
`x.content ⊆ interiorFinset n`. -/
theorem mem_interiorSubmonoid_iff_subset {n : ℕ} {x : KiselmanMonoid (Fin n)} :
    x ∈ interiorSubmonoid n ↔ x.content ⊆ interiorFinset n := by
  rw [interiorSubmonoid_def, mem_genSubmonoid_iff]
/-- For `n ≥ 1`, an element lies in `interiorSubmonoid n` iff neither `0` nor `lastGen n` belongs
to its content. -/
@[simp, grind =] theorem mem_interiorSubmonoid_iff {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} :
    x ∈ interiorSubmonoid n ↔ (0 : Fin n) ∉ x.content ∧ lastGen n ∉ x.content := by
  rw [mem_interiorSubmonoid_iff_subset, Finset.subset_iff]
  simp only [mem_interiorFinset_iff_ne]
  exact ⟨fun h ↦ ⟨fun h0 ↦ (h h0).1 rfl, fun hL ↦ (h hL).2 rfl⟩,
    fun ⟨h0, hL⟩ i hi ↦ ⟨fun hi0 ↦ h0 (hi0 ▸ hi), fun hiL ↦ hL (hiL ▸ hi)⟩⟩
/-- Membership in `interiorSubmonoid n` is equivalent to
`x.toCanonicalWord ∈ wordSet (interiorFinset n)`. -/
theorem mem_interiorSubmonoid_iff_toCanonicalWord_mem_wordSet {n : ℕ}
    {x : KiselmanMonoid (Fin n)} :
    x ∈ interiorSubmonoid n ↔ x.toCanonicalWord ∈ wordSet (interiorFinset n : Set (Fin n)) := by
  rw [interiorSubmonoid_def, mem_genSubmonoid_iff_toCanonicalWord_mem_wordSet]
/-- Decidable membership in `interiorSubmonoid n` via `x.content ⊆ interiorFinset n`. -/
noncomputable instance instDecidableMemInteriorSubmonoid (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    Decidable (x ∈ interiorSubmonoid n) :=
  decidable_of_iff' (x.content ⊆ interiorFinset n) mem_interiorSubmonoid_iff_subset
/-- Canonical monoid isomorphism between `interiorSubmonoid n` and
`KiselmanMonoid (Fin (n - 2))`. -/
@[expose]
noncomputable def interiorSubmonoidEquiv (n : ℕ) :
    ↥(interiorSubmonoid n) ≃* KiselmanMonoid (Fin (n - 2)) :=
  (genSubmonoidEquiv (interiorFinset n)).trans
    (mapOrderIso (Fin.castOrderIso (card_interiorFinset n)))
/-- Definitional unfolding of `interiorSubmonoidEquiv`. -/
theorem interiorSubmonoidEquiv_def (n : ℕ) :
    interiorSubmonoidEquiv n =
      (genSubmonoidEquiv (interiorFinset n)).trans
        (mapOrderIso (Fin.castOrderIso (card_interiorFinset n))) := rfl
/-- The cardinality of `interiorSubmonoid n` equals `|K_{n - 2}|`. -/
theorem card_interiorSubmonoid (n : ℕ) :
    Fintype.card ↥(interiorSubmonoid n) = Fintype.card (KiselmanMonoid (Fin (n - 2))) :=
  Fintype.card_congr (interiorSubmonoidEquiv n).toEquiv
/-- For `n ≥ 1`, an element `x` lies in `genSubmonoid (initFinset n)` iff
`lastGen n ∉ x.content`. -/
theorem mem_genSubmonoid_initFinset_iff {n : ℕ} [NeZero n] {x : KiselmanMonoid (Fin n)} :
    x ∈ genSubmonoid (initFinset n) ↔ lastGen n ∉ x.content := by
  rw [mem_genSubmonoid_iff, Finset.subset_iff]
  simp only [mem_initFinset_iff_ne_lastGen]
  exact ⟨fun h hL ↦ h hL rfl, fun hL i hi hiL ↦ hL (hiL ▸ hi)⟩
/-- Generating `KiselmanMonoid (Fin n)` by the full index set `Finset.univ` recovers `⊤`. -/
@[simp, grind =] theorem genSubmonoid_univ (n : ℕ) :
    genSubmonoid (Finset.univ : Finset (Fin n)) = ⊤ := by ext x; simp

end LastGenAndInterior

/-! ### Letter-Complement Word Automorphism $t : W(A) \to W(A)$ -/

section WordRev

/-- Involutive monoid automorphism $t : W(A) \simeq_* W(A)$ on `FreeMonoid (Fin n)` replacing each
letter `FreeMonoid.of i` with `FreeMonoid.of i.rev` ($a_r \mapsto a_{n - r + 1}$) while preserving
word order. -/
@[expose]
def wordRev (n : ℕ) : FreeMonoid (Fin n) ≃* FreeMonoid (Fin n) :=
  MonoidHom.toMulEquiv (FreeMonoid.map Fin.rev) (FreeMonoid.map Fin.rev)
    (by ext i; simp) (by ext i; simp)
/-- Definitional unfolding of the underlying `MonoidHom` of `wordRev`. -/
theorem wordRev_def (n : ℕ) : (wordRev n).toMonoidHom = FreeMonoid.map Fin.rev := rfl
/-- Pointwise evaluation of `wordRev n` as `FreeMonoid.map Fin.rev`. -/
theorem wordRev_apply (n : ℕ) (w : FreeMonoid (Fin n)) :
    wordRev n w = FreeMonoid.map Fin.rev w := rfl
@[simp, grind =] theorem wordRev_of (n : ℕ) (i : Fin n) :
    wordRev n (FreeMonoid.of i) = FreeMonoid.of i.rev := rfl
/-- `wordRev n` maps the empty word `1` to `1`. -/
@[grind =] theorem wordRev_one (n : ℕ) : wordRev n 1 = 1 := rfl
/-- `wordRev n` preserves word concatenation. -/
@[grind =] theorem wordRev_mul (n : ℕ) (u v : FreeMonoid (Fin n)) :
    wordRev n (u * v) = wordRev n u * wordRev n v := map_mul (wordRev n) u v
/-- Underlying letter list of `wordRev n w` is `w.toList.map Fin.rev`. -/
theorem toList_wordRev (n : ℕ) (w : FreeMonoid (Fin n)) :
    (wordRev n w).toList = w.toList.map Fin.rev := FreeMonoid.toList_map Fin.rev w
/-- A letter `i` occurs in `wordRev n w` if and only if `i.rev` occurs in `w`. -/
@[simp, grind =] theorem mem_toList_wordRev_iff {n : ℕ} {w : FreeMonoid (Fin n)} {i : Fin n} :
    i ∈ (wordRev n w).toList ↔ i.rev ∈ w.toList := by
  rw [toList_wordRev, List.mem_map]
  exact ⟨by rintro ⟨j, hj, rfl⟩; simpa using hj, fun h ↦ ⟨i.rev, h, Fin.rev_rev i⟩⟩
/-- Involutivity $t(t(\mathbf{w})) = \mathbf{w}$ of `wordRev n` on `FreeMonoid (Fin n)`. -/
@[simp, grind =] theorem wordRev_wordRev (n : ℕ) (w : FreeMonoid (Fin n)) :
    wordRev n (wordRev n w) = w := (wordRev n).symm_apply_apply w
/-- Self-inverse identity $t^{-1} = t$ for the `MulEquiv` `wordRev n`. -/
@[simp] theorem wordRev_symm (n : ℕ) : (wordRev n).symm = wordRev n := by ext w; rfl
/-- Bijectivity of the word-level involution `wordRev n`. -/
theorem bijective_wordRev (n : ℕ) : Function.Bijective (wordRev n) := (wordRev n).bijective
/-- Restricted-alphabet transport for `wordRev n`: `wordRev n w ∈ wordSet S` iff
`w ∈ wordSet (Fin.rev ⁻¹' S)`. -/
@[grind =] theorem wordRev_mem_wordSet_iff {n : ℕ} {S : Set (Fin n)} {w : FreeMonoid (Fin n)} :
    wordRev n w ∈ wordSet S ↔ w ∈ wordSet (Fin.rev ⁻¹' S) := by
  simp only [mem_wordSet_iff, mem_toList_wordRev_iff, Set.mem_preimage]
  exact ⟨fun h a ha ↦ h a.rev (by simpa using ha), fun h a ha ↦ by simpa using h a.rev ha⟩
/-- `wordRev n` maps `wordSet (initFinset n)` bijectively onto `wordSet (tailFinset n)`. -/
@[simp, grind =] theorem wordRev_mem_wordSet_tailFinset_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    wordRev n w ∈ wordSet (tailFinset n : Set (Fin n)) ↔
      w ∈ wordSet (initFinset n : Set (Fin n)) := by
  rw [wordRev_mem_wordSet_iff]
  simp only [mem_wordSet_iff, Set.mem_preimage, Finset.mem_coe,
    rev_mem_tailFinset_iff_mem_initFinset]
/-- `wordRev n` maps `wordSet (tailFinset n)` bijectively onto `wordSet (initFinset n)`. -/
@[simp, grind =] theorem wordRev_mem_wordSet_initFinset_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    wordRev n w ∈ wordSet (initFinset n : Set (Fin n)) ↔
      w ∈ wordSet (tailFinset n : Set (Fin n)) := by
  rw [wordRev_mem_wordSet_iff]
  simp only [mem_wordSet_iff, Set.mem_preimage, Finset.mem_coe,
    rev_mem_initFinset_iff_mem_tailFinset]
/-- `wordRev n` preserves membership in `wordSet (interiorFinset n)`. -/
@[simp, grind =] theorem wordRev_mem_wordSet_interiorFinset_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    wordRev n w ∈ wordSet (interiorFinset n : Set (Fin n)) ↔
      w ∈ wordSet (interiorFinset n : Set (Fin n)) := by
  rw [wordRev_mem_wordSet_iff]
  simp only [mem_wordSet_iff, Set.mem_preimage, Finset.mem_coe, rev_mem_interiorFinset_iff]
/-- `wordRev n` preserves and reflects canonical words on `FreeMonoid (Fin n)`. -/
@[simp, grind =] theorem isCanonicalWord_wordRev_iff {n : ℕ} (w : FreeMonoid (Fin n)) :
    IsCanonicalWord (wordRev n w) ↔ IsCanonicalWord w :=
  isCanonicalWord_map_finRev_iff

end WordRev

/-! ### Monoid Involution $\varphi \circ t \circ \zeta$, Monotonicity, and Decomposition -/

section FourPartDecomposition

/-- Monoid-level involution $(\varphi \circ t \circ \zeta)(x) = \mathrm{mk}(t(\zeta(x)))$ on
`KiselmanMonoid (Fin n)`. -/
@[expose]
noncomputable def canonicalWordRev (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    KiselmanMonoid (Fin n) := mk (wordRev n x.toCanonicalWord)
/-- Definitional unfolding of `canonicalWordRev`. -/
theorem canonicalWordRev_def (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    canonicalWordRev n x = mk (wordRev n x.toCanonicalWord) := rfl
/-- Canonical word of `canonicalWordRev n x` equals `wordRev n x.toCanonicalWord`. -/
@[simp, grind =] theorem toCanonicalWord_canonicalWordRev (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    (canonicalWordRev n x).toCanonicalWord = wordRev n x.toCanonicalWord := by
  rw [canonicalWordRev_def, toCanonicalWord_mk]
  exact ((isCanonicalWord_wordRev_iff x.toCanonicalWord).mpr
    (isCanonicalWord_toCanonicalWord x)).can_eq_self
/-- Involutivity of `canonicalWordRev n` on `KiselmanMonoid (Fin n)`. -/
@[simp, grind =] theorem canonicalWordRev_canonicalWordRev (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    canonicalWordRev n (canonicalWordRev n x) = x := by
  rw [canonicalWordRev_def, toCanonicalWord_canonicalWordRev, wordRev_wordRev, mk_toCanonicalWord]
/-- `canonicalWordRev n` transports `content` along `Fin.rev`. -/
@[simp, grind =] theorem content_canonicalWordRev (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    (canonicalWordRev n x).content = x.content.map ⟨Fin.rev, Fin.rev_injective⟩ := by
  ext i
  simp only [canonicalWordRev_def, content_mk, List.mem_toFinset, mem_toList_wordRev_iff,
    Finset.mem_map, Function.Embedding.coeFn_mk, mem_content_iff]
  exact ⟨fun h ↦ ⟨i.rev, h, Fin.rev_rev i⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩

/-- `canonicalWordRev n` maps $\langle a_1, \dots, a_{n-1} \rangle^{\{1\}}$ into
$\langle a_2, \dots, a_n \rangle^{\{n\}}$. -/
theorem canonicalWordRev_mem_tailContainsLast {n : ℕ} [NeZero n] {x : KiselmanMonoid (Fin n)}
    (hx : x ∈ contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}) :
    canonicalWordRev n x ∈
      contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n} := by
  rcases mem_contentSuperset_iff.mp hx with ⟨hxInit, hx0⟩
  rw [SetLike.mem_coe, mem_genSubmonoid_iff] at hxInit; rw [Finset.singleton_subset_iff] at hx0
  refine mem_contentSuperset_iff.mpr ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, mem_tailSubmonoid_iff_subset, content_canonicalWordRev]
    intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact rev_mem_tailFinset_iff_mem_initFinset.mpr (hxInit hi)
  · rw [Finset.singleton_subset_iff, content_canonicalWordRev, Finset.mem_map]
    exact ⟨0, hx0, rfl⟩

/-- `canonicalWordRev n` maps $\langle a_2, \dots, a_n \rangle^{\{n\}}$ into
$\langle a_1, \dots, a_{n-1} \rangle^{\{1\}}$. -/
theorem canonicalWordRev_mem_initContainsFirst {n : ℕ} [NeZero n] {y : KiselmanMonoid (Fin n)}
    (hy : y ∈ contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n}) :
    canonicalWordRev n y ∈
      contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0} := by
  rcases mem_contentSuperset_iff.mp hy with ⟨hyTail, hyL⟩
  rw [SetLike.mem_coe, mem_tailSubmonoid_iff_subset] at hyTail
  rw [Finset.singleton_subset_iff] at hyL
  refine mem_contentSuperset_iff.mpr ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, mem_genSubmonoid_iff, content_canonicalWordRev]
    intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact rev_mem_initFinset_iff_mem_tailFinset.mpr (hyTail hi)
  · rw [Finset.singleton_subset_iff, content_canonicalWordRev, Finset.mem_map]
    exact ⟨lastGen n, hyL, rev_lastGen n⟩

/-- Bijection $\varphi \circ t \circ \zeta$ between
$\langle a_1, \dots, a_{n-1} \rangle^{\{1\}}$
(`contentSuperset (genSubmonoid (initFinset n)) {0}`) and
$\langle a_2, \dots, a_n \rangle^{\{n\}}$ (`contentSuperset (tailSubmonoid n) {lastGen n}`). -/
@[expose]
noncomputable def initContainsFirstEquivTailContainsLast (n : ℕ) [NeZero n] :
    ↥(contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}) ≃
      ↥(contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n}) where
  toFun x := ⟨canonicalWordRev n x.1, canonicalWordRev_mem_tailContainsLast x.2⟩
  invFun y := ⟨canonicalWordRev n y.1, canonicalWordRev_mem_initContainsFirst y.2⟩
  left_inv x := Subtype.ext (canonicalWordRev_canonicalWordRev n x.1)
  right_inv y := Subtype.ext (canonicalWordRev_canonicalWordRev n y.1)
/-- Definitional unfolding of `initContainsFirstEquivTailContainsLast`. -/
theorem initContainsFirstEquivTailContainsLast_def (n : ℕ) [NeZero n]
    (x : ↥(contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0})) :
    (initContainsFirstEquivTailContainsLast n x : KiselmanMonoid (Fin n)) =
      canonicalWordRev n x.1 := rfl
@[simp, grind =] theorem coe_initContainsFirstEquivTailContainsLast_apply (n : ℕ) [NeZero n]
    (x : ↥(contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0})) :
    (initContainsFirstEquivTailContainsLast n x : KiselmanMonoid (Fin n)) =
      canonicalWordRev n x.1 := rfl
@[simp, grind =] theorem coe_initContainsFirstEquivTailContainsLast_symm_apply (n : ℕ) [NeZero n]
    (y : ↥(contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n})) :
    ((initContainsFirstEquivTailContainsLast n).symm y : KiselmanMonoid (Fin n)) =
      canonicalWordRev n y.1 := rfl
/-- Equal cardinalities $|\langle a_1, \dots, a_{n-1} \rangle^{\{1\}}| =
|\langle a_2, \dots, a_n \rangle^{\{n\}}|$ for `n ≥ 1`. -/
theorem card_initContainsFirst_eq_card_tailContainsLast (n : ℕ) [NeZero n] :
    Fintype.card
        ↥(contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}) =
      Fintype.card
        ↥(contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n}) :=
  Fintype.card_congr (initContainsFirstEquivTailContainsLast n)

/-- Monotonicity of Kiselman monoid cardinalities: `m ≤ n` implies `|K_m| ≤ |K_n|`. -/
theorem card_fin_mono {m n : ℕ} (h : m ≤ n) :
    Fintype.card (KiselmanMonoid (Fin m)) ≤ Fintype.card (KiselmanMonoid (Fin n)) :=
  Fintype.card_le_of_injective (mapEmb (Fin.castLEOrderEmb h))
    (mapEmb_injective (Fin.castLEOrderEmb h))
/-- Stepwise monotonicity `|K_n| ≤ |K_{n + 1}|` for all `n : ℕ`. -/
theorem card_fin_le_succ (n : ℕ) :
    Fintype.card (KiselmanMonoid (Fin n)) ≤ Fintype.card (KiselmanMonoid (Fin (n + 1))) :=
  card_fin_mono (Nat.le_succ n)

/-- Additive partition identity `|K_n| = |K_{n - 1}| + |K_n^1|` for `n ≥ 1`. -/
theorem card_eq_card_tailSubmonoid_add_card_containsFirstSet (n : ℕ) [NeZero n] :
    Fintype.card (KiselmanMonoid (Fin n)) =
      Fintype.card (KiselmanMonoid (Fin (n - 1))) + Fintype.card ↥(containsFirstSet n) := by
  have h := natCard_eq_add_of_disjoint_union_univ
    (disjoint_containsFirstSet_tailSubmonoid (n := n)).symm
    (tailSubmonoid_union_containsFirstSet (n := n))
  rw [natCard_coe_submonoid, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, card_tailSubmonoid] at h
  exact h
/-- Exact cardinality `|K_n^1| = |K_n| - |K_{n - 1}|` of `containsFirstSet n` for `n ≥ 1`. -/
theorem card_containsFirstSet (n : ℕ) [NeZero n] :
    Fintype.card ↥(containsFirstSet n) =
      Fintype.card (KiselmanMonoid (Fin n)) - Fintype.card (KiselmanMonoid (Fin (n - 1))) := by
  have h := card_eq_card_tailSubmonoid_add_card_containsFirstSet n; omega

private lemma card_genSubmonoid_initFinset (n : ℕ) :
    Fintype.card ↥(genSubmonoid (initFinset n)) =
      Fintype.card (KiselmanMonoid (Fin (n - 1))) := by
  rw [card_genSubmonoid]
  exact Fintype.card_congr (mapOrderIso (Fin.castOrderIso (card_initFinset n))).toEquiv
private lemma initSubmonoid_eq_interior_union (n : ℕ) [NeZero n] :
    (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) =
      (interiorSubmonoid n : Set (KiselmanMonoid (Fin n))) ∪
        contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0} := by
  ext x
  simp only [SetLike.mem_coe, mem_genSubmonoid_initFinset_iff, Set.mem_union,
    mem_interiorSubmonoid_iff, mem_contentSuperset_iff, Finset.singleton_subset_iff]
  by_cases h0 : (0 : Fin n) ∈ x.content <;> simp [h0]
private lemma disjoint_interior_initContainsFirst (n : ℕ) [NeZero n] :
    Disjoint (interiorSubmonoid n : Set (KiselmanMonoid (Fin n)))
      (contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}) := by
  refine Set.disjoint_left.mpr fun x hxInt hxInit ↦ ?_
  rw [SetLike.mem_coe, mem_interiorSubmonoid_iff] at hxInt
  rw [mem_contentSuperset_iff, Finset.singleton_subset_iff] at hxInit; exact hxInt.1 hxInit.2
/-- Successor-rank identity $|\langle a_1, \dots, a_n \rangle^{\{1\}}| = |K_n^1|$ in
`KiselmanMonoid (Fin (n + 1))` for `n ≥ 1`. -/
theorem card_initSubmonoid_containsFirst_succ (n : ℕ) [NeZero n] :
    Fintype.card
        ↥(contentSuperset
          (genSubmonoid (initFinset (n + 1)) : Set (KiselmanMonoid (Fin (n + 1)))) {0}) =
      Fintype.card ↥(containsFirstSet n) := by
  have hunion :
      Nat.card ↥(genSubmonoid (initFinset (n + 1)) : Set (KiselmanMonoid (Fin (n + 1)))) =
        Nat.card ↥(interiorSubmonoid (n + 1) : Set (KiselmanMonoid (Fin (n + 1)))) +
          Nat.card ↥(contentSuperset
            (genSubmonoid (initFinset (n + 1)) : Set (KiselmanMonoid (Fin (n + 1)))) {0}) := by
    rw [Nat.card_congr (subtypeOfSetEq (initSubmonoid_eq_interior_union (n + 1))),
      natCard_union_of_disjoint (disjoint_interior_initContainsFirst (n + 1))]
  have hsub : n + 1 - 2 = n - 1 := by omega
  rw [natCard_coe_submonoid, natCard_coe_submonoid, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_genSubmonoid_initFinset,
    card_interiorSubmonoid, Nat.add_sub_cancel, hsub] at hunion
  have hc := card_eq_card_tailSubmonoid_add_card_containsFirstSet n; omega
/-- Exact cardinality $|\langle a_1, \dots, a_{n-1} \rangle^{\{1\}}| = |K_{n-1}| - |K_{n-2}|$ for
`2 ≤ n`. -/
theorem card_initSubmonoid_containsFirst {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Fintype.card
        ↥(contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}) =
      Fintype.card (KiselmanMonoid (Fin (n - 1))) -
        Fintype.card (KiselmanMonoid (Fin (n - 2))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have _ : NeZero m := ⟨by omega⟩
  rw [card_initSubmonoid_containsFirst_succ m, card_containsFirstSet m, Nat.add_sub_cancel]; rfl

/-- Four-part decomposition of `KiselmanMonoid (Fin n)` (`n ≥ 1`):
$K_n = \langle a_2, \dots, a_{n-1} \rangle \cup \langle a_1, \dots, a_{n-1} \rangle^{\{1\}}
\cup \langle a_2, \dots, a_n \rangle^{\{n\}} \cup K_n^{\{1, n\}}$. -/
theorem fourPart_union_eq_univ (n : ℕ) [NeZero n] :
    (interiorSubmonoid n : Set (KiselmanMonoid (Fin n))) ∪
        contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0} ∪
        contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n} ∪
        contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n} =
      Set.univ := by
  ext x
  simp only [Set.mem_union, SetLike.mem_coe, mem_interiorSubmonoid_iff, mem_contentSuperset_iff,
    mem_genSubmonoid_initFinset_iff, Finset.singleton_subset_iff, mem_tailSubmonoid_iff,
    Set.mem_univ, true_and, Finset.insert_subset_iff, iff_true]
  by_cases h0 : (0 : Fin n) ∈ x.content <;> by_cases hL : lastGen n ∈ x.content <;> simp [h0, hL]

/-- Pairwise disjointness of the four pieces in `fourPart_union_eq_univ`. -/
theorem fourPart_pairwise_disjoint (n : ℕ) [NeZero n] :
    Disjoint (interiorSubmonoid n : Set (KiselmanMonoid (Fin n)))
        (contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}) ∧
      Disjoint (interiorSubmonoid n : Set (KiselmanMonoid (Fin n)))
        (contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n}) ∧
      Disjoint (interiorSubmonoid n : Set (KiselmanMonoid (Fin n)))
        (contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}) ∧
      Disjoint
        (contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0})
        (contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n}) ∧
      Disjoint
        (contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0})
        (contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}) ∧
      Disjoint
        (contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n})
        (contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}) := by
  refine ⟨disjoint_interior_initContainsFirst n, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  · rw [SetLike.mem_coe, mem_interiorSubmonoid_iff] at hx₁
    rw [mem_contentSuperset_iff, Finset.singleton_subset_iff] at hx₂; exact hx₁.2 hx₂.2
  · rw [SetLike.mem_coe, mem_interiorSubmonoid_iff] at hx₁
    rw [mem_contentSuperset_iff, Finset.insert_subset_iff] at hx₂; exact hx₁.1 hx₂.2.1
  · rw [mem_contentSuperset_iff, Finset.singleton_subset_iff] at hx₁
    rw [mem_contentSuperset_iff, SetLike.mem_coe, mem_tailSubmonoid_iff] at hx₂; exact hx₂.1 hx₁.2
  · rw [mem_contentSuperset_iff, SetLike.mem_coe, mem_genSubmonoid_initFinset_iff] at hx₁
    rw [mem_contentSuperset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hx₂
    exact hx₁.1 hx₂.2.2
  · rw [mem_contentSuperset_iff, SetLike.mem_coe, mem_tailSubmonoid_iff] at hx₁
    rw [mem_contentSuperset_iff, Finset.insert_subset_iff] at hx₂; exact hx₁.1 hx₂.2.1

/-- Four-term additive cardinality formula induced by `fourPart_union_eq_univ`. -/
theorem card_fin_eq_fourPart_sum (n : ℕ) [NeZero n] :
    Fintype.card (KiselmanMonoid (Fin n)) =
      Fintype.card ↥(interiorSubmonoid n) +
        Fintype.card
          ↥(contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}) +
        Fintype.card
          ↥(contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n}) +
        Fintype.card
          ↥(contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}) := by
  rcases fourPart_pairwise_disjoint n with ⟨hd₁₂, hd₁₃, hd₁₄, hd₂₃, hd₂₄, hd₃₄⟩
  set P₁ : Set (KiselmanMonoid (Fin n)) := (interiorSubmonoid n : Set (KiselmanMonoid (Fin n)))
  set P₂ := contentSuperset (genSubmonoid (initFinset n) : Set (KiselmanMonoid (Fin n))) {0}
  set P₃ := contentSuperset (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) {lastGen n}
  set P₄ := contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}
  have hd_12_3 : Disjoint (P₁ ∪ P₂) P₃ := Disjoint.union_left hd₁₃ hd₂₃
  have hd_123_4 : Disjoint (P₁ ∪ P₂ ∪ P₃) P₄ :=
    Disjoint.union_left (Disjoint.union_left hd₁₄ hd₂₄) hd₃₄
  have hsum := natCard_eq_add_of_disjoint_union_univ hd_123_4 (fourPart_union_eq_univ n)
  rw [natCard_union_of_disjoint hd_12_3, natCard_union_of_disjoint hd₁₂,
    natCard_coe_submonoid (interiorSubmonoid n)] at hsum
  simpa only [Nat.card_eq_fintype_card] using hsum

/-- Intermediate reduction $|K_n| = |K_{n-2}| + 2(|K_{n-1}| - |K_{n-2}|) + |K_n^{\{1, n\}}|$ for
`2 ≤ n`. -/
theorem card_fin_eq_add_two_mul_add_extremal {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Fintype.card (KiselmanMonoid (Fin n)) =
      Fintype.card (KiselmanMonoid (Fin (n - 2))) +
        2 * (Fintype.card (KiselmanMonoid (Fin (n - 1))) -
          Fintype.card (KiselmanMonoid (Fin (n - 2)))) +
        Fintype.card
          ↥(contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}) := by
  rw [card_fin_eq_fourPart_sum n, card_interiorSubmonoid n,
    ← card_initContainsFirst_eq_card_tailContainsLast n, card_initSubmonoid_containsFirst hn]
  omega

end FourPartDecomposition

/-! ### Extremal-Letter Canonical Word Sets $V, V_1, V_2$ and Recurrence Mod $2$ -/

section ExtremalWordsAndRecurrence

/-- Set $V$ of canonical words in `FreeMonoid (Fin n)` (`n ≥ 1`) containing both extremal letters
`0` ($a_1$) and `lastGen n` ($a_n$). -/
@[expose]
def extremalCanonicalWords (n : ℕ) [NeZero n] : Set (FreeMonoid (Fin n)) :=
  {z | IsCanonicalWord z ∧ (0 : Fin n) ∈ z.toList ∧ lastGen n ∈ z.toList}
/-- Definitional unfolding of `extremalCanonicalWords`. -/
theorem extremalCanonicalWords_def (n : ℕ) [NeZero n] :
    extremalCanonicalWords n =
      {z | IsCanonicalWord z ∧ (0 : Fin n) ∈ z.toList ∧ lastGen n ∈ z.toList} := rfl
@[simp, grind =] theorem mem_extremalCanonicalWords_iff {n : ℕ} [NeZero n]
    {z : FreeMonoid (Fin n)} :
    z ∈ extremalCanonicalWords n ↔
      IsCanonicalWord z ∧ (0 : Fin n) ∈ z.toList ∧ lastGen n ∈ z.toList := Iff.rfl

/-- Set $V_1$ of canonical words of the form $\mathbf{u} \mathbf{a}_1 \mathbf{v} \mathbf{a}_n
\mathbf{w}$ with $\mathbf{u}, \mathbf{v}, \mathbf{w} \in W(\{\mathbf{a}_2, \dots,
\mathbf{a}_{n-1}\})$. -/
@[expose]
def firstBeforeLastWords (n : ℕ) [NeZero n] : Set (FreeMonoid (Fin n)) :=
  {z | IsCanonicalWord z ∧ ∃ u v w : FreeMonoid (Fin n),
    u ∈ wordSet (interiorFinset n : Set (Fin n)) ∧ v ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
    w ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
    z = u * FreeMonoid.of 0 * v * FreeMonoid.of (lastGen n) * w}
/-- Definitional unfolding of `firstBeforeLastWords`. -/
theorem firstBeforeLastWords_def (n : ℕ) [NeZero n] :
    firstBeforeLastWords n = {z | IsCanonicalWord z ∧ ∃ u v w : FreeMonoid (Fin n),
      u ∈ wordSet (interiorFinset n : Set (Fin n)) ∧ v ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      w ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      z = u * FreeMonoid.of 0 * v * FreeMonoid.of (lastGen n) * w} := rfl
@[simp, grind =] theorem mem_firstBeforeLastWords_iff {n : ℕ} [NeZero n] {z : FreeMonoid (Fin n)} :
    z ∈ firstBeforeLastWords n ↔ IsCanonicalWord z ∧ ∃ u v w : FreeMonoid (Fin n),
      u ∈ wordSet (interiorFinset n : Set (Fin n)) ∧ v ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      w ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      z = u * FreeMonoid.of 0 * v * FreeMonoid.of (lastGen n) * w := Iff.rfl
/-- Set $V_2$ of canonical words of the form $\mathbf{u} \mathbf{a}_n \mathbf{v} \mathbf{a}_1
\mathbf{w}$ with $\mathbf{u}, \mathbf{v}, \mathbf{w} \in W(\{\mathbf{a}_2, \dots,
\mathbf{a}_{n-1}\})$. -/
@[expose]
def lastBeforeFirstWords (n : ℕ) [NeZero n] : Set (FreeMonoid (Fin n)) :=
  {z | IsCanonicalWord z ∧ ∃ u v w : FreeMonoid (Fin n),
    u ∈ wordSet (interiorFinset n : Set (Fin n)) ∧ v ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
    w ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
    z = u * FreeMonoid.of (lastGen n) * v * FreeMonoid.of 0 * w}
/-- Definitional unfolding of `lastBeforeFirstWords`. -/
theorem lastBeforeFirstWords_def (n : ℕ) [NeZero n] :
    lastBeforeFirstWords n = {z | IsCanonicalWord z ∧ ∃ u v w : FreeMonoid (Fin n),
      u ∈ wordSet (interiorFinset n : Set (Fin n)) ∧ v ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      w ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      z = u * FreeMonoid.of (lastGen n) * v * FreeMonoid.of 0 * w} := rfl
@[simp, grind =] theorem mem_lastBeforeFirstWords_iff {n : ℕ} [NeZero n] {z : FreeMonoid (Fin n)} :
    z ∈ lastBeforeFirstWords n ↔ IsCanonicalWord z ∧ ∃ u v w : FreeMonoid (Fin n),
      u ∈ wordSet (interiorFinset n : Set (Fin n)) ∧ v ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      w ∈ wordSet (interiorFinset n : Set (Fin n)) ∧
      z = u * FreeMonoid.of (lastGen n) * v * FreeMonoid.of 0 * w := Iff.rfl

/-- `Fintype` instance on `↥(extremalCanonicalWords n)` via the finite subtype of canonical
words. -/
noncomputable instance instFintypeExtremalCanonicalWords (n : ℕ) [NeZero n] :
    Fintype ↥(extremalCanonicalWords n) :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun w : ↥(extremalCanonicalWords n) ↦
      (⟨w.1, w.2.1⟩ : {w : FreeMonoid (Fin n) // IsCanonicalWord w}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
/-- `Fintype` instance on `↥(firstBeforeLastWords n)` via the finite subtype of canonical words. -/
noncomputable instance instFintypeFirstBeforeLastWords (n : ℕ) [NeZero n] :
    Fintype ↥(firstBeforeLastWords n) :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun w : ↥(firstBeforeLastWords n) ↦
      (⟨w.1, w.2.1⟩ : {w : FreeMonoid (Fin n) // IsCanonicalWord w}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
/-- `Fintype` instance on `↥(lastBeforeFirstWords n)` via the finite subtype of canonical words. -/
noncomputable instance instFintypeLastBeforeFirstWords (n : ℕ) [NeZero n] :
    Fintype ↥(lastBeforeFirstWords n) :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun w : ↥(lastBeforeFirstWords n) ↦
      (⟨w.1, w.2.1⟩ : {w : FreeMonoid (Fin n) // IsCanonicalWord w}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- Canonical-form bijection between $K_n^{\{1, n\}}$
(`contentSuperset Set.univ {0, lastGen n}`) and $V$ (`extremalCanonicalWords n`). -/
@[expose]
noncomputable def extremalContentEquiv (n : ℕ) [NeZero n] :
    ↥(contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}) ≃
      ↥(extremalCanonicalWords n) where
  toFun x := ⟨x.1.toCanonicalWord, isCanonicalWord_toCanonicalWord x.1, by
    rcases mem_contentSuperset_iff.mp x.2 with ⟨_, hsub⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    exact ⟨mem_content_iff.mp hsub.1, mem_content_iff.mp hsub.2⟩⟩
  invFun w := ⟨mk w.1, mem_contentSuperset_iff.mpr ⟨trivial, by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, content_mk, List.mem_toFinset,
      List.mem_toFinset]
    exact ⟨w.2.2.1, w.2.2.2⟩⟩⟩
  left_inv x := Subtype.ext (mk_toCanonicalWord x.1)
  right_inv w := Subtype.ext w.2.1.can_eq_self
/-- Definitional unfolding of `extremalContentEquiv`. -/
theorem extremalContentEquiv_def (n : ℕ) [NeZero n]
    (x : ↥(contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n})) :
    (extremalContentEquiv n x : FreeMonoid (Fin n)) = x.1.toCanonicalWord := rfl
@[simp, grind =] theorem coe_extremalContentEquiv_apply (n : ℕ) [NeZero n]
    (x : ↥(contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n})) :
    (extremalContentEquiv n x : FreeMonoid (Fin n)) = x.1.toCanonicalWord := rfl
@[simp, grind =] theorem coe_extremalContentEquiv_symm_apply (n : ℕ) [NeZero n]
    (w : ↥(extremalCanonicalWords n)) :
    ((extremalContentEquiv n).symm w : KiselmanMonoid (Fin n)) = mk w.1 := rfl

/-- Decomposition $V = V_1 \cup V_2$ of `extremalCanonicalWords n` for `2 ≤ n`. -/
theorem extremalCanonicalWords_eq_union {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    extremalCanonicalWords n = firstBeforeLastWords n ∪ lastBeforeFirstWords n := by
  have hne0L : (0 : Fin n) ≠ lastGen n := zero_ne_lastGen hn
  ext z
  simp only [mem_extremalCanonicalWords_iff, Set.mem_union, mem_firstBeforeLastWords_iff,
    mem_lastBeforeFirstWords_iff]
  refine ⟨fun ⟨hz, h0, hL⟩ ↦ ?_, ?_⟩
  · have hcnt0 := count_zero_le_one_of_isCanonicalWord hz
    have hcntL := count_lastGen_le_one_of_isCanonicalWord hz
    rcases list_split_first_mem (0 : Fin n) h0 with ⟨p, q, hzL, hp0⟩
    have hq0 : (0 : Fin n) ∉ q := by
      apply List.count_eq_zero.mp; rw [hzL] at hcnt0
      have hp0' : p.count (0 : Fin n) = 0 := List.count_eq_zero.mpr hp0
      simp only [List.count_append, List.count_cons_self, hp0', zero_add] at hcnt0; omega
    have hL_pq : lastGen n ∈ p ∨ lastGen n ∈ q := by
      rw [hzL, List.mem_append, List.mem_cons] at hL
      exact hL.elim Or.inl fun h ↦ Or.inr (h.resolve_left hne0L.symm)
    rcases hL_pq with hLp | hLq
    · right
      rcases list_split_first_mem (lastGen n) hLp with ⟨uL, vL, hp_eq, huL_notL⟩
      have hcnt_rest : vL.count (lastGen n) + q.count (lastGen n) = 0 := by
        rw [hzL, hp_eq] at hcntL
        have hu0 : uL.count (lastGen n) = 0 := List.count_eq_zero.mpr huL_notL
        have hcons : (0 :: q).count (lastGen n) = q.count (lastGen n) :=
          List.count_cons_of_ne hne0L
        simp only [List.count_append, List.count_cons_self, hu0, hcons] at hcntL; omega
      have hvL_notL : lastGen n ∉ vL := List.count_eq_zero.mp (by omega)
      have hq_notL : lastGen n ∉ q := List.count_eq_zero.mp (by omega)
      have huL_not0 : (0 : Fin n) ∉ uL := fun hm ↦ hp0 (hp_eq ▸ List.mem_append_left _ hm)
      have hvL_not0 : (0 : Fin n) ∉ vL :=
        fun hm ↦ hp0 (hp_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      refine ⟨hz, FreeMonoid.ofList uL, FreeMonoid.ofList vL, FreeMonoid.ofList q,
        mem_wordSet_interiorFinset_iff.mpr ⟨huL_not0, huL_notL⟩,
        mem_wordSet_interiorFinset_iff.mpr ⟨hvL_not0, hvL_notL⟩,
        mem_wordSet_interiorFinset_iff.mpr ⟨hq0, hq_notL⟩, FreeMonoid.ext ?_⟩
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
        hp_eq, List.cons_append, List.nil_append, List.append_assoc] using hzL
    · left
      rcases list_split_first_mem (lastGen n) hLq with ⟨vL, wL, hq_eq, hvL_notL⟩
      have hcnt_rest : p.count (lastGen n) + wL.count (lastGen n) = 0 := by
        rw [hzL, hq_eq] at hcntL
        have hv0 : vL.count (lastGen n) = 0 := List.count_eq_zero.mpr hvL_notL
        have hcons : (0 :: (vL ++ lastGen n :: wL)).count (lastGen n) =
            (vL ++ lastGen n :: wL).count (lastGen n) := List.count_cons_of_ne hne0L
        simp only [List.count_append, hcons, List.count_cons_self, hv0] at hcntL; omega
      have hp_notL : lastGen n ∉ p := List.count_eq_zero.mp (by omega)
      have hwL_notL : lastGen n ∉ wL := List.count_eq_zero.mp (by omega)
      have hvL_not0 : (0 : Fin n) ∉ vL := fun hm ↦ hq0 (hq_eq ▸ List.mem_append_left _ hm)
      have hwL_not0 : (0 : Fin n) ∉ wL :=
        fun hm ↦ hq0 (hq_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      refine ⟨hz, FreeMonoid.ofList p, FreeMonoid.ofList vL, FreeMonoid.ofList wL,
        mem_wordSet_interiorFinset_iff.mpr ⟨hp0, hp_notL⟩,
        mem_wordSet_interiorFinset_iff.mpr ⟨hvL_not0, hvL_notL⟩,
        mem_wordSet_interiorFinset_iff.mpr ⟨hwL_not0, hwL_notL⟩, FreeMonoid.ext ?_⟩
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
        hq_eq, List.cons_append, List.nil_append, List.append_assoc] using hzL
  · rintro (⟨hz, u, v, w, _, _, _, rfl⟩ | ⟨hz, u, v, w, _, _, _, rfl⟩) <;>
      exact ⟨hz, by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of],
        by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]⟩

/-- Disjointness $V_1 \cap V_2 = \emptyset$ of `firstBeforeLastWords n` and
`lastBeforeFirstWords n`. -/
theorem disjoint_firstBeforeLastWords_lastBeforeFirstWords (n : ℕ) [NeZero n] :
    Disjoint (firstBeforeLastWords n) (lastBeforeFirstWords n) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  rcases hz₁ with ⟨hzCan, u₁, v₁, w₁, hu₁, _, _, rfl⟩
  rcases hz₂ with ⟨_, u₂, v₂, w₂, hu₂, hv₂, _, heq⟩
  rcases lt_or_ge n 2 with hn1 | hn2
  · have hL0 : lastGen n = 0 := Fin.ext (by rw [val_lastGen, Fin.val_zero]; omega)
    have hcnt := count_zero_le_one_of_isCanonicalWord hzCan; rw [hL0] at hcnt
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.count_append,
      List.count_singleton_self] at hcnt; omega
  · have hne0L : (0 : Fin n) ≠ lastGen n := zero_ne_lastGen hn2
    have hsub := Finset.coe_subset.mpr (interiorFinset_subset_tailFinset n)
    have hprefix_tail :
        u₂ * FreeMonoid.of (lastGen n) * v₂ ∈ wordSet (tailFinset n : Set (Fin n)) := by
      rw [mul_mem_wordSet_iff, mul_mem_wordSet_iff, of_mem_wordSet_iff, Finset.mem_coe,
        mem_tailFinset_iff_ne_zero]
      exact ⟨⟨wordSet_mono hsub hu₂, hne0L.symm⟩, wordSet_mono hsub hv₂⟩
    have heq' :
        u₁ * FreeMonoid.of 0 * (v₁ * FreeMonoid.of (lastGen n) * w₁) =
          (u₂ * FreeMonoid.of (lastGen n) * v₂) * FreeMonoid.of 0 * w₂ := by
      simpa only [mul_assoc] using heq
    have hu_eq : u₁ = u₂ * FreeMonoid.of (lastGen n) * v₂ :=
      (mul_zero_mul_eq_iff (wordSet_mono hsub hu₁) hprefix_tail).mp heq' |>.1
    exact (mem_wordSet_interiorFinset_iff.mp hu₁).2
      (hu_eq ▸ by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of])

/-- `wordRev n` maps `firstBeforeLastWords n` into `lastBeforeFirstWords n`. -/
theorem wordRev_mem_lastBeforeFirstWords {n : ℕ} [NeZero n] {z : FreeMonoid (Fin n)}
    (hz : z ∈ firstBeforeLastWords n) : wordRev n z ∈ lastBeforeFirstWords n := by
  rcases hz with ⟨hzCan, u, v, w, hu, hv, hw, rfl⟩
  exact ⟨(isCanonicalWord_wordRev_iff _).mpr hzCan, wordRev n u, wordRev n v, wordRev n w,
    wordRev_mem_wordSet_interiorFinset_iff.mpr hu, wordRev_mem_wordSet_interiorFinset_iff.mpr hv,
    wordRev_mem_wordSet_interiorFinset_iff.mpr hw,
    by simp only [map_mul, wordRev_of, rev_lastGen]; rfl⟩
/-- `wordRev n` maps `lastBeforeFirstWords n` into `firstBeforeLastWords n`. -/
theorem wordRev_mem_firstBeforeLastWords {n : ℕ} [NeZero n] {z : FreeMonoid (Fin n)}
    (hz : z ∈ lastBeforeFirstWords n) : wordRev n z ∈ firstBeforeLastWords n := by
  rcases hz with ⟨hzCan, u, v, w, hu, hv, hw, rfl⟩
  exact ⟨(isCanonicalWord_wordRev_iff _).mpr hzCan, wordRev n u, wordRev n v, wordRev n w,
    wordRev_mem_wordSet_interiorFinset_iff.mpr hu, wordRev_mem_wordSet_interiorFinset_iff.mpr hv,
    wordRev_mem_wordSet_interiorFinset_iff.mpr hw,
    by simp only [map_mul, wordRev_of, rev_lastGen]; rfl⟩

/-- Bijection $t|_{V_1} : V_1 \simeq V_2$ between `firstBeforeLastWords n` and
`lastBeforeFirstWords n` induced by `wordRev n`. -/
@[expose]
def firstBeforeLastEquiv (n : ℕ) [NeZero n] :
    ↥(firstBeforeLastWords n) ≃ ↥(lastBeforeFirstWords n) where
  toFun z := ⟨wordRev n z.1, wordRev_mem_lastBeforeFirstWords z.2⟩
  invFun z := ⟨wordRev n z.1, wordRev_mem_firstBeforeLastWords z.2⟩
  left_inv z := Subtype.ext (wordRev_wordRev n z.1)
  right_inv z := Subtype.ext (wordRev_wordRev n z.1)
/-- Definitional unfolding of `firstBeforeLastEquiv`. -/
theorem firstBeforeLastEquiv_def (n : ℕ) [NeZero n] (z : ↥(firstBeforeLastWords n)) :
    (firstBeforeLastEquiv n z : FreeMonoid (Fin n)) = wordRev n z.1 := rfl
@[simp, grind =] theorem coe_firstBeforeLastEquiv_apply (n : ℕ) [NeZero n]
    (z : ↥(firstBeforeLastWords n)) :
    (firstBeforeLastEquiv n z : FreeMonoid (Fin n)) = wordRev n z.1 := rfl
@[simp, grind =] theorem coe_firstBeforeLastEquiv_symm_apply (n : ℕ) [NeZero n]
    (z : ↥(lastBeforeFirstWords n)) :
    ((firstBeforeLastEquiv n).symm z : FreeMonoid (Fin n)) = wordRev n z.1 := rfl
/-- Equal cardinalities $|V_1| = |V_2|$ for `n ≥ 1`. -/
theorem card_firstBeforeLastWords_eq_card_lastBeforeFirstWords (n : ℕ) [NeZero n] :
    Fintype.card ↥(firstBeforeLastWords n) = Fintype.card ↥(lastBeforeFirstWords n) :=
  Fintype.card_congr (firstBeforeLastEquiv n)

/-- For `2 ≤ n`, `firstBeforeLastWords n` is nonempty (witnessed by `a_1 * a_n`). -/
theorem firstBeforeLastWords_nonempty {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (firstBeforeLastWords n).Nonempty := by
  refine ⟨FreeMonoid.of 0 * FreeMonoid.of (lastGen n), ?_⟩
  have hnodup : (FreeMonoid.of (0 : Fin n) * FreeMonoid.of (lastGen n)).toList.Nodup := by
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, zero_ne_lastGen hn]
  exact ⟨isCanonicalWord_of_nodup hnodup, 1, 1, 1, one_mem_wordSet _, one_mem_wordSet _,
    one_mem_wordSet _, by simp⟩

/-- Exact cardinality $|V| = 2|V_1|$ of `extremalCanonicalWords n` for `2 ≤ n`. -/
theorem card_extremalCanonicalWords {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Fintype.card ↥(extremalCanonicalWords n) = 2 * Fintype.card ↥(firstBeforeLastWords n) := by
  have hunion :
      Nat.card ↥(extremalCanonicalWords n) =
        Nat.card ↥(firstBeforeLastWords n) + Nat.card ↥(lastBeforeFirstWords n) := by
    rw [Nat.card_congr (subtypeOfSetEq (extremalCanonicalWords_eq_union hn)),
      natCard_union_of_disjoint (disjoint_firstBeforeLastWords_lastBeforeFirstWords n)]
  simp only [Nat.card_eq_fintype_card,
    ← card_firstBeforeLastWords_eq_card_lastBeforeFirstWords n] at hunion
  omega
/-- Exact cardinality $|K_n^{\{1, n\}}| = 2|V_1|$ for `2 ≤ n`. -/
theorem card_contentSuperset_zero_lastGen {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Fintype.card ↥(contentSuperset (Set.univ : Set (KiselmanMonoid (Fin n))) {0, lastGen n}) =
      2 * Fintype.card ↥(firstBeforeLastWords n) := by
  rw [Fintype.card_congr (extremalContentEquiv n), card_extremalCanonicalWords hn]
/-- Exact cardinality recurrence $|K_n| = |K_{n-2}| + 2(|K_{n-1}| - |K_{n-2}|) + 2|V_1|$ for
`2 ≤ n`. -/
theorem card_fin_recurrence {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Fintype.card (KiselmanMonoid (Fin n)) =
      Fintype.card (KiselmanMonoid (Fin (n - 2))) +
        2 * (Fintype.card (KiselmanMonoid (Fin (n - 1))) -
          Fintype.card (KiselmanMonoid (Fin (n - 2)))) +
        2 * Fintype.card ↥(firstBeforeLastWords n) := by
  rw [card_fin_eq_add_two_mul_add_extremal hn, card_contentSuperset_zero_lastGen hn]
/-- Divisibility $2 \mid |K_n| - |K_{n-2}|$ for `2 ≤ n` (paired with `card_fin_mono` ensuring
$|K_{n-2}| \le |K_n|$). -/
theorem two_dvd_card_fin_sub {n : ℕ} (hn : 2 ≤ n) :
    2 ∣ Fintype.card (KiselmanMonoid (Fin n)) -
      Fintype.card (KiselmanMonoid (Fin (n - 2))) := by
  have _ : NeZero n := ⟨by omega⟩
  have hrec := card_fin_recurrence hn
  exact ⟨(Fintype.card (KiselmanMonoid (Fin (n - 1))) -
      Fintype.card (KiselmanMonoid (Fin (n - 2)))) +
      Fintype.card ↥(firstBeforeLastWords n), by omega⟩
/-- Congruence $|K_n| \equiv |K_{n-2}| \pmod{2}$ for `2 ≤ n`. -/
theorem card_fin_modEq_two {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (KiselmanMonoid (Fin n)) ≡
      Fintype.card (KiselmanMonoid (Fin (n - 2))) [MOD 2] := by
  have _ : NeZero n := ⟨by omega⟩
  have hrec := card_fin_recurrence hn
  change Fintype.card (KiselmanMonoid (Fin n)) % 2 =
    Fintype.card (KiselmanMonoid (Fin (n - 2))) % 2
  omega

end ExtremalWordsAndRecurrence

/-! ### Main Parity Theorem for $|K_n|$ -/

section MainParityTheorem

/-- For every `k : ℕ`, the odd-rank Kiselman monoid `KiselmanMonoid (Fin (2 * k + 1))` has even
cardinality. -/
theorem even_card_fin_two_mul_add_one (k : ℕ) :
    Even (Fintype.card (KiselmanMonoid (Fin (2 * k + 1)))) := by
  rw [Nat.even_iff]
  induction k with
  | zero => simp [card_fin_one]
  | succ k ih =>
    have hmod := card_fin_modEq_two (n := 2 * (k + 1) + 1) (by omega)
    have hsub : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
    rw [Nat.ModEq, hsub] at hmod; exact hmod.trans ih

/-- For every `k : ℕ`, the even-rank Kiselman monoid `KiselmanMonoid (Fin (2 * k))` has odd
cardinality. -/
theorem odd_card_fin_two_mul (k : ℕ) :
    Odd (Fintype.card (KiselmanMonoid (Fin (2 * k)))) := by
  rw [Nat.odd_iff]
  induction k with
  | zero => simp
  | succ k ih =>
    have hmod := card_fin_modEq_two (n := 2 * (k + 1)) (by omega)
    have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
    rw [Nat.ModEq, hsub] at hmod; exact hmod.trans ih

/-- **Parity Theorem for Kiselman's Semigroup**: for every `k : ℕ`, `|K_{2k + 1}|` is even and
`|K_{2k}|` is odd. -/
theorem parity_card_fin (k : ℕ) :
    Even (Fintype.card (KiselmanMonoid (Fin (2 * k + 1)))) ∧
      Odd (Fintype.card (KiselmanMonoid (Fin (2 * k)))) :=
  ⟨even_card_fin_two_mul_add_one k, odd_card_fin_two_mul k⟩

/-- `|K_n|` is even if and only if `n` is odd. -/
@[simp] theorem even_card_fin_iff (n : ℕ) :
    Even (Fintype.card (KiselmanMonoid (Fin n))) ↔ Odd n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    exact iff_of_false (Nat.not_even_iff_odd.mpr (odd_card_fin_two_mul k))
      (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩)
  · exact iff_of_true (even_card_fin_two_mul_add_one k) ⟨k, rfl⟩

/-- `|K_n|` is odd if and only if `n` is even. -/
@[simp] theorem odd_card_fin_iff (n : ℕ) :
    Odd (Fintype.card (KiselmanMonoid (Fin n))) ↔ Even n := by
  rw [← Nat.not_even_iff_odd, even_card_fin_iff, Nat.not_odd_iff_even]

end MainParityTheorem

end Papers.arxiv_2604_22007
