module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Zero-Sum Sequences, Minimal Zero-Sum Atoms, and Subsequence Sums

Foundational sequence and zero-sum definitions over additive commutative monoids and abelian
groups (both finite and infinite), representing unordered finite sequences in the free
commutative monoid $\mathcal{F}(G)$ by `Multiset G`. All declarations are isolated inside
`Papers.arxiv_2607_02132`.

## Main declarations

* **Tuple multisets and combinatorial helpers**: `ofFn`, `ofFn_def`, `card_ofFn`, `mem_ofFn`,
  `ofFn_zero`, `ofFn_one`, `ofFn_succ`, `map_ofFn`, `ofFn_eq_univ_val_map`, `sum_ofFn`,
  `exists_ofFn_eq_of_card_eq`, `exists_le_and_map_eq`, `exists_add_of_le_add`,
  `exists_le_card_eq`, `le_ofFn_iff`, `ofFn_sum_elim_finSumFinEquiv`,
  `finset_val_map_eq_ofFn_equivFin`, `exists_perm_of_ofFn_eq`.
* **Subsequence sums $\Sigma(T)$**: `subseqSums`, `subseqSums_def`, `mem_subseqSums`,
  `subseqSums_zero`, `subseqSums_singleton`, `subseqSums_mono`, `subseqSums_map`,
  `subseqSums_add`, `subseqSums_cons`.
* **Zero-sum sequences, minimal zero-sum atoms $\mathcal{A}(G)$, and zero-sum-free multisets**:
  `IsZeroSum`, `IsMinimalZeroSum`, `exists_minimalZeroSum_le`, `IsZeroSumFreeSeq`,
  `isZeroSumFreeSeq_ofFn_iff`, `isMinimalZeroSum_map_val_iff`,
  `isMinimalZeroSum_map_subtype_iff`, `zeroSumSubmonoid`, `minimalZeroSumSequences`,
  `zero_singleton_mem_minimalZeroSumSequences`, `minimalZeroSumSequences_nonempty`,
  `minimalZeroSumSequences_subset_zeroSumSubmonoid`.

## Source correspondence

Section 2 (`Notation`) of `UniversalZeroSumInvariantII.tex`
(`arXiv:2607.02132v1`):
* Unordered finite sequences $\mathcal{F}(G)$, sums $\sigma(T)$, nonempty subsequence sums
  $\Sigma(T)$ — `ofFn`, `subseqSums`.
* Zero-sum sequences, zero-sum submonoid $\mathcal{B}(G)$, minimal zero-sum sequences
  $\mathcal{A}(G)$, and zero-sum-free sequences — `IsZeroSum`, `zeroSumSubmonoid`,
  `IsMinimalZeroSum`, `minimalZeroSumSequences`, `IsZeroSumFreeSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup
open scoped Pointwise

/-! ### 1. Tuple multisets, combinatorial helpers, and subsequence sums -/

section OfFnAndHelpers

/-- The unordered finite sequence (multiset) associated to an indexed tuple `f : Fin n → α`. -/
def ofFn {α : Type*} {n : ℕ} (f : Fin n → α) : Multiset α :=
  (List.ofFn f : Multiset α)

/-- Definitional equality for `ofFn`. -/
theorem ofFn_def {α : Type*} {n : ℕ} (f : Fin n → α) :
    ofFn f = (List.ofFn f : Multiset α) := by rfl

@[simp, grind =]
theorem card_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) : (ofFn f).card = n := by
  simp [ofFn_def]

@[simp, grind =]
theorem mem_ofFn {α : Type*} {n : ℕ} {f : Fin n → α} {x : α} :
    x ∈ ofFn f ↔ ∃ i : Fin n, f i = x := by simp [ofFn_def]

@[simp]
theorem ofFn_zero {α : Type*} (f : Fin 0 → α) : ofFn f = 0 := by simp [ofFn_def]

@[simp]
theorem ofFn_one {α : Type*} (f : Fin 1 → α) : ofFn f = {f 0} := by simp [ofFn_def]

/-- `ofFn` on `Fin (n + 1)` splits off the head element `f 0`. -/
theorem ofFn_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    ofFn f = f 0 ::ₘ ofFn (f ∘ Fin.succ) := by
  rw [ofFn_def, ofFn_def, List.ofFn_succ]; rfl

@[simp]
theorem map_ofFn {α β : Type*} {n : ℕ} (g : α → β) (f : Fin n → α) :
    (ofFn f).map g = ofFn (g ∘ f) := by simp [ofFn_def, List.map_ofFn]

/-- `ofFn g` equals `(Finset.univ : Finset (Fin n)).val.map g`. -/
theorem ofFn_eq_univ_val_map {α : Type*} {n : ℕ} (g : Fin n → α) :
    ofFn g = (Finset.univ : Finset (Fin n)).val.map g := by
  rw [ofFn_def]
  change (List.ofFn g : Multiset α) = ((List.finRange n : Multiset (Fin n)).map g)
  rw [Multiset.map_coe]
  exact congrArg (fun l : List α ↦ (l : Multiset α)) (List.ext_getElem (by simp) (by simp))

@[simp]
theorem sum_ofFn {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    (ofFn f).sum = ∑ i : Fin n, f i := by rw [ofFn_eq_univ_val_map]; rfl

/-- Every multiset `T` of cardinality `n` arises as `ofFn g` for some tuple `g : Fin n → α`. -/
theorem exists_ofFn_eq_of_card_eq {α : Type*} {T : Multiset α} {n : ℕ} (h : T.card = n) :
    ∃ g : Fin n → α, ofFn g = T := by
  induction T using Multiset.induction_on generalizing n with
  | empty =>
    have hn : n = 0 := by simpa using h.symm
    subst hn
    exact ⟨Fin.elim0, ofFn_zero _⟩
  | cons a s ih =>
    cases n with
    | zero => simp at h
    | succ m =>
      obtain ⟨g, rfl⟩ := ih (Nat.succ.inj (by simpa using h))
      refine ⟨Fin.cons a g, ?_⟩
      rw [ofFn_succ]
      simp

/-- Any submultiset of `T.map f` is the `f`-image of a submultiset of `T`. -/
theorem exists_le_and_map_eq {α β : Type*} {f : α → β} {T : Multiset α} :
    ∀ {V : Multiset β}, V ≤ T.map f → ∃ U ≤ T, U.map f = V := by
  classical
  induction T using Multiset.induction_on with
  | empty =>
    intro V hV
    rw [Multiset.map_zero, nonpos_iff_eq_zero] at hV
    exact ⟨0, le_rfl, by simp [hV]⟩
  | cons a T ih =>
    intro V hV
    rw [Multiset.map_cons] at hV
    by_cases ha : f a ∈ V
    · obtain ⟨V', rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨U', hU', rfl⟩ := ih ((Multiset.cons_le_cons_iff _).mp hV)
      exact ⟨a ::ₘ U', Multiset.cons_le_cons a hU', Multiset.map_cons f a U'⟩
    · obtain ⟨U, hU, rfl⟩ := ih ((Multiset.le_cons_of_notMem ha).mp hV)
      exact ⟨U, le_trans hU (Multiset.le_cons_self T a), rfl⟩

/-- Any submultiset of `S + T` splits as `U₁ + U₂` with `U₁ ≤ S` and `U₂ ≤ T`. -/
theorem exists_add_of_le_add {α : Type*} {S T U : Multiset α} (h : U ≤ S + T) :
    ∃ U₁ ≤ S, ∃ U₂ ≤ T, U = U₁ + U₂ := by
  classical
  refine ⟨U ∩ S, Multiset.inter_le_right, U - (U ∩ S), ?_, ?_⟩
  · rw [Multiset.le_iff_count]
    intro x
    have hx := (Multiset.le_iff_count.mp h) x
    simp only [Multiset.count_sub, Multiset.count_inter, Multiset.count_add] at hx ⊢
    omega
  · ext x; simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]; omega

/-- Any multiset of cardinality at least `n` admits a submultiset of cardinality `n`. -/
theorem exists_le_card_eq {α : Type*} {T : Multiset α} {n : ℕ} (hn : n ≤ T.card) :
    ∃ S ≤ T, S.card = n := by
  induction T using Multiset.induction_on generalizing n with
  | empty =>
    have hn0 : n = 0 := by simpa using hn
    exact ⟨0, le_rfl, by simp [hn0]⟩
  | cons a s ih =>
    cases n with
    | zero => exact ⟨0, Multiset.zero_le _, Multiset.card_zero⟩
    | succ m =>
      obtain ⟨S, hS, hcard⟩ := ih (Nat.le_of_succ_le_succ (by simpa using hn))
      exact ⟨a ::ₘ S, Multiset.cons_le_cons a hS, by simp [hcard]⟩

/-- Submultisets of `ofFn g` correspond to images of index subsets `S : Finset (Fin n)`. -/
theorem le_ofFn_iff {α : Type*} {n : ℕ} {g : Fin n → α} {U : Multiset α} :
    U ≤ ofFn g ↔ ∃ S : Finset (Fin n), S.val.map g = U := by
  rw [ofFn_eq_univ_val_map]
  refine ⟨fun h ↦ ?_,
    fun ⟨S, hS⟩ ↦ hS.symm.trans_le (Multiset.map_le_map (Finset.val_le_iff.mpr S.subset_univ))⟩
  obtain ⟨I, hI, rfl⟩ := exists_le_and_map_eq h
  exact ⟨⟨I, Multiset.nodup_of_le hI Finset.univ.nodup⟩, rfl⟩

/-- Concatenation of two `ofFn` multisets via `Sum.elim` and `finSumFinEquiv`. -/
theorem ofFn_sum_elim_finSumFinEquiv {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    ofFn (Sum.elim f g ∘ finSumFinEquiv.symm) = ofFn f + ofFn g := by
  rw [ofFn_eq_univ_val_map, ofFn_eq_univ_val_map, ofFn_eq_univ_val_map]
  let embL : Fin m ↪ Fin (m + n) :=
    ⟨finSumFinEquiv ∘ Sum.inl, finSumFinEquiv.injective.comp Sum.inl_injective⟩
  let embR : Fin n ↪ Fin (m + n) :=
    ⟨finSumFinEquiv ∘ Sum.inr, finSumFinEquiv.injective.comp Sum.inr_injective⟩
  let A : Finset (Fin (m + n)) := Finset.univ.map embL
  let B : Finset (Fin (m + n)) := Finset.univ.map embR
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨b, -, hab⟩ := Finset.mem_map.mp hxB
    exact Sum.inl_ne_inr (finSumFinEquiv.injective hab.symm)
  have huniv : A.disjUnion B hdisj = Finset.univ := by
    ext i
    simp only [Finset.mem_disjUnion, Finset.mem_univ, iff_true, A, B, Finset.mem_map, true_and]
    rcases h : finSumFinEquiv.symm i with a | b
    · exact Or.inl ⟨a, by simp [embL, ← h]⟩
    · exact Or.inr ⟨b, by simp [embR, ← h]⟩
  have hval : (Finset.univ : Finset (Fin (m + n))).val = A.val + B.val :=
    (congrArg Finset.val huniv).symm
  rw [hval, Multiset.map_add]
  have hL : A.val.map (Sum.elim f g ∘ finSumFinEquiv.symm) = Finset.univ.val.map f := by
    change (Finset.univ.val.map embL).map (Sum.elim f g ∘ finSumFinEquiv.symm) = _
    rw [Multiset.map_map]
    exact congrArg (fun h ↦ Multiset.map h Finset.univ.val) (funext fun a ↦ by simp [embL])
  have hR : B.val.map (Sum.elim f g ∘ finSumFinEquiv.symm) = Finset.univ.val.map g := by
    change (Finset.univ.val.map embR).map (Sum.elim f g ∘ finSumFinEquiv.symm) = _
    rw [Multiset.map_map]
    exact congrArg (fun h ↦ Multiset.map h Finset.univ.val) (funext fun b ↦ by simp [embR])
  rw [hL, hR]

/-- Expresses `S.val.map f` for a `Finset` in `ofFn` form via `S.equivFin`. -/
theorem finset_val_map_eq_ofFn_equivFin {α β : Type*} (S : Finset α) (f : α → β) :
    S.val.map f = ofFn (fun j : Fin S.card ↦ f (S.equivFin.symm j)) := by
  rw [ofFn_eq_univ_val_map]
  have hval : S.val = (Finset.univ : Finset (Fin S.card)).val.map
      (Subtype.val ∘ S.equivFin.symm) := by
    have hfin : S = (Finset.univ : Finset (Fin S.card)).map
        ⟨Subtype.val ∘ S.equivFin.symm, Subtype.val_injective.comp S.equivFin.symm.injective⟩ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        Function.comp_apply, true_and]
      exact ⟨fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (S.equivFin.symm j).2⟩
    exact congrArg Finset.val hfin
  nth_rw 1 [hval]
  rw [Multiset.map_map]
  rfl

/-- Two tuples defining the same `ofFn` multiset differ by a permutation of `Fin k`. -/
theorem exists_perm_of_ofFn_eq {α : Type*} :
    ∀ {k : ℕ} {u v : Fin k → α}, ofFn u = ofFn v →
      ∃ σ : Equiv.Perm (Fin k), v ∘ σ = u
  | 0, u, v, _ => ⟨1, funext fun i ↦ i.elim0⟩
  | k + 1, u, v, huv => by
    obtain ⟨j, hj⟩ := mem_ofFn.mp (huv ▸ mem_ofFn.mpr ⟨0, rfl⟩)
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
    have hvτ_ofFn : ofFn (v ∘ τ) = ofFn v := by
      have huniv : (Finset.univ : Finset (Fin (k + 1))).val.map τ =
          (Finset.univ : Finset (Fin (k + 1))).val :=
        congrArg Finset.val (Finset.map_univ_equiv τ)
      rw [ofFn_eq_univ_val_map, ofFn_eq_univ_val_map, ← Multiset.map_map, huniv]
    have hvτ0 : (v ∘ τ) 0 = u 0 := by simp [τ, hj]
    have htail : ofFn (u ∘ Fin.succ) = ofFn ((v ∘ τ) ∘ Fin.succ) := by
      refine (Multiset.cons_inj_right (u 0)).mp ?_
      rw [← ofFn_succ u, huv, ← hvτ_ofFn, ofFn_succ (v ∘ τ), hvτ0]
    obtain ⟨σ', hσ'⟩ := exists_perm_of_ofFn_eq htail
    let liftPerm : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases 0 (Fin.succ ∘ σ')
        invFun := Fin.cases 0 (Fin.succ ∘ σ'.symm)
        left_inv := fun i ↦ Fin.cases rfl (fun r ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun r ↦ by simp) i }
    refine ⟨τ * liftPerm, funext fun i ↦ Fin.cases (by simpa [liftPerm] using hvτ0) (fun r ↦ ?_) i⟩
    simpa [liftPerm, Function.comp_apply] using congrFun hσ' r

end OfFnAndHelpers

section SubseqSums

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- The set $\Sigma(T)$ of all elements representable as the sum of a nonempty submultiset of
$T$. -/
def subseqSums (T : Multiset G) : Set G :=
  {g | ∃ U ≤ T, U ≠ 0 ∧ U.sum = g}

theorem subseqSums_def (T : Multiset G) :
    subseqSums T = {g | ∃ U ≤ T, U ≠ 0 ∧ U.sum = g} := by rfl

@[simp, grind =]
theorem mem_subseqSums {T : Multiset G} {g : G} :
    g ∈ subseqSums T ↔ ∃ U ≤ T, U ≠ 0 ∧ U.sum = g := by rfl

/-- The empty multiset has no nonempty submultisets, so $\Sigma(0) = \emptyset$. -/
@[simp]
theorem subseqSums_zero : subseqSums (0 : Multiset G) = ∅ := by
  ext g
  simp only [mem_subseqSums, nonpos_iff_eq_zero, ne_eq, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro U rfl hne
  exact (hne rfl).elim

/-- The nonempty submultiset sums of a singleton multiset $\{a\}$ form $\{a\}$. -/
@[simp]
theorem subseqSums_singleton (a : G) : subseqSums ({a} : Multiset G) = {a} := by
  ext g
  simp only [mem_subseqSums, Set.mem_singleton_iff]
  refine ⟨?_, fun hg ↦ ⟨{a}, le_rfl, Multiset.singleton_ne_zero a, by simp [hg]⟩⟩
  rintro ⟨U, hU, hne, rfl⟩
  have hcard : U.card ≤ 1 := (Multiset.card_le_card hU).trans_eq (Multiset.card_singleton a)
  have hpos : 0 < U.card := Multiset.card_pos.mpr hne
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (by omega : U.card = 1)
  simp [Multiset.mem_singleton.mp (Multiset.singleton_le.mp hU)]

/-- Monotonicity of $\Sigma(T)$ with respect to submultiset inclusion. -/
theorem subseqSums_mono {S T : Multiset G} (h : S ≤ T) : subseqSums S ⊆ subseqSums T :=
  fun _ ⟨U, hU, hne, hsum⟩ ↦ ⟨U, hU.trans h, hne, hsum⟩

/-- Pushing a multiset forward along an additive monoid homomorphism maps $\Sigma(T)$ to
$f(\Sigma(T))$. -/
theorem subseqSums_map (f : G →+ H) (T : Multiset G) :
    subseqSums (T.map f) = f '' subseqSums T := by
  ext y
  simp only [mem_subseqSums, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨V, hV, hVne, rfl⟩
    obtain ⟨U, hU, rfl⟩ := exists_le_and_map_eq hV
    exact ⟨U.sum, ⟨U, hU, fun h0 ↦ hVne (by simp [h0]), rfl⟩, map_multiset_sum f U⟩
  · rintro ⟨g, ⟨U, hU, hUne, rfl⟩, rfl⟩
    exact ⟨U.map f, Multiset.map_le_map hU, by simpa using hUne, (map_multiset_sum f U).symm⟩

/-- Nonempty submultiset sums of a concatenation $S + T$ decompose into $\Sigma(S)$, $\Sigma(T)$,
and $\Sigma(S) + \Sigma(T)$. -/
theorem subseqSums_add (S T : Multiset G) :
    subseqSums (S + T) = subseqSums S ∪ subseqSums T ∪ (subseqSums S + subseqSums T) := by
  ext g
  simp only [mem_subseqSums, Set.mem_union, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, hUne, rfl⟩
    obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := exists_add_of_le_add hU
    by_cases h1 : U₁ = 0
    · subst h1
      exact Or.inl (Or.inr ⟨U₂, hU₂, by simpa using hUne, by simp⟩)
    · by_cases h2 : U₂ = 0
      · subst h2; exact Or.inl (Or.inl ⟨U₁, hU₁, h1, by simp⟩)
      · exact Or.inr ⟨U₁.sum, ⟨U₁, hU₁, h1, rfl⟩, U₂.sum, ⟨U₂, hU₂, h2, rfl⟩,
          (Multiset.sum_add U₁ U₂).symm⟩
  · rintro ((⟨U, hU, hne, rfl⟩ | ⟨U, hU, hne, rfl⟩) |
      ⟨_, ⟨U₁, hU₁, h1, rfl⟩, _, ⟨U₂, hU₂, h2, rfl⟩, rfl⟩)
    · exact ⟨U, le_trans hU (Multiset.le_add_right S T), hne, rfl⟩
    · exact ⟨U, le_trans hU (Multiset.le_add_left T S), hne, rfl⟩
    · exact ⟨U₁ + U₂, add_le_add hU₁ hU₂, fun h0 ↦ h1 (add_eq_zero.mp h0).1,
        Multiset.sum_add U₁ U₂⟩

/-- Nonempty submultiset sums after adjoining one element `a ::ₘ T`. -/
theorem subseqSums_cons (a : G) (T : Multiset G) :
    subseqSums (a ::ₘ T) = insert a (subseqSums T ∪ ((a + ·) '' subseqSums T)) := by
  rw [← Multiset.singleton_add, subseqSums_add, subseqSums_singleton, Set.singleton_add]
  ext x; simp [or_assoc]

end SubseqSums

/-! ### 2. Zero-sum sequences, minimal zero-sum atoms, and zero-sum-free multisets -/

section ZeroSum

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- A multiset $T$ over an additive commutative monoid $G$ is *zero-sum* if $\sigma(T) = 0$. -/
def IsZeroSum (T : Multiset G) : Prop := T.sum = 0

theorem isZeroSum_def (T : Multiset G) : IsZeroSum T = (T.sum = 0) := by rfl

@[simp, grind =]
theorem isZeroSum_iff {T : Multiset G} : IsZeroSum T ↔ T.sum = 0 := by rfl

/-- The empty multiset is zero-sum. -/
theorem isZeroSum_zero : IsZeroSum (0 : Multiset G) := by simp

/-- A singleton multiset $\{a\}$ is zero-sum if and only if $a = 0$. -/
theorem isZeroSum_singleton {a : G} : IsZeroSum ({a} : Multiset G) ↔ a = 0 := by simp

/-- Concatenation preserves the zero-sum property. -/
theorem IsZeroSum.add {S T : Multiset G} (hS : IsZeroSum S) (hT : IsZeroSum T) :
    IsZeroSum (S + T) := by
  rw [isZeroSum_iff] at hS hT ⊢; simp [hS, hT]

/-- Pushing forward along an additive monoid homomorphism preserves the zero-sum property. -/
theorem IsZeroSum.map {T : Multiset G} (hT : IsZeroSum T) (f : G →+ H) :
    IsZeroSum (T.map f) := by
  rw [isZeroSum_iff, ← map_multiset_sum f T, isZeroSum_iff.mp hT, _root_.map_zero]

/-- A multiset $T$ is a *minimal zero-sum* sequence (atom of $\mathcal{B}(G)$) if $T$ is nonempty,
has sum $0$, and has no nonempty proper zero-sum submultiset. -/
def IsMinimalZeroSum (T : Multiset G) : Prop :=
  T ≠ 0 ∧ T.sum = 0 ∧ ∀ U ≤ T, U ≠ 0 → U.sum = 0 → U = T

theorem isMinimalZeroSum_def (T : Multiset G) :
    IsMinimalZeroSum T = (T ≠ 0 ∧ T.sum = 0 ∧ ∀ U ≤ T, U ≠ 0 → U.sum = 0 → U = T) := by rfl

@[grind =]
theorem isMinimalZeroSum_iff {T : Multiset G} :
    IsMinimalZeroSum T ↔ T ≠ 0 ∧ T.sum = 0 ∧ ∀ U ≤ T, U ≠ 0 → U.sum = 0 → U = T := by rfl

@[simp]
theorem not_isMinimalZeroSum_zero : ¬ IsMinimalZeroSum (0 : Multiset G) := fun h ↦ h.1 rfl

/-- A singleton multiset $\{a\}$ is minimal zero-sum if and only if $a = 0$. -/
@[simp]
theorem isMinimalZeroSum_singleton_iff {a : G} :
    IsMinimalZeroSum ({a} : Multiset G) ↔ a = 0 := by
  rw [isMinimalZeroSum_iff]
  refine ⟨fun h ↦ by simpa using h.2.1, fun ha ↦ ?_⟩
  subst ha
  refine ⟨Multiset.singleton_ne_zero 0, by simp, fun U hU hne _ ↦ ?_⟩
  have hcard : U.card ≤ 1 := (Multiset.card_le_card hU).trans_eq (Multiset.card_singleton 0)
  have hpos : 0 < U.card := Multiset.card_pos.mpr hne
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (by omega : U.card = 1)
  exact congrArg (fun x : G ↦ ({x} : Multiset G))
    (Multiset.mem_singleton.mp (Multiset.singleton_le.mp hU))

/-- Every minimal zero-sum sequence is nonempty. -/
theorem IsMinimalZeroSum.ne_zero {T : Multiset G} (h : IsMinimalZeroSum T) : T ≠ 0 := h.1

/-- Every minimal zero-sum sequence has strictly positive cardinality. -/
theorem IsMinimalZeroSum.card_pos {T : Multiset G} (h : IsMinimalZeroSum T) : 0 < T.card :=
  Multiset.card_pos.mpr h.1

/-- Every minimal zero-sum sequence sums to $0$. -/
theorem IsMinimalZeroSum.sum_eq_zero {T : Multiset G} (h : IsMinimalZeroSum T) : T.sum = 0 := h.2.1

/-- Every minimal zero-sum sequence is zero-sum. -/
theorem IsMinimalZeroSum.isZeroSum {T : Multiset G} (h : IsMinimalZeroSum T) : IsZeroSum T :=
  isZeroSum_iff.mpr h.2.1

/-- Any nonempty zero-sum submultiset of a minimal zero-sum sequence equals the whole sequence. -/
theorem IsMinimalZeroSum.eq_of_le {T U : Multiset G} (h : IsMinimalZeroSum T) (hU : U ≤ T)
    (hUne : U ≠ 0) (hUsum : U.sum = 0) : U = T :=
  h.2.2 U hU hUne hUsum

/-- No minimal zero-sum sequence of length strictly greater than $1$ contains $0$. -/
theorem IsMinimalZeroSum.zero_not_mem_of_one_lt_card {T : Multiset G} (h : IsMinimalZeroSum T)
    (hcard : 1 < T.card) : (0 : G) ∉ T := by
  intro h0
  have heq : ({0} : Multiset G) = T :=
    h.eq_of_le (Multiset.singleton_le.mpr h0) (Multiset.singleton_ne_zero 0) (by simp)
  rw [← heq, Multiset.card_singleton] at hcard
  exact lt_irrefl 1 hcard

/-- Injective additive monoid homomorphisms reflect and preserve minimal zero-sum sequences. -/
theorem isMinimalZeroSum_map_injective_iff (f : G →+ H) (hf : Function.Injective f)
    {W : Multiset G} : IsMinimalZeroSum (W.map f) ↔ IsMinimalZeroSum W := by
  rw [isMinimalZeroSum_iff, isMinimalZeroSum_iff, ne_eq, Multiset.map_eq_zero,
    ← map_multiset_sum f W]
  have hf0 : f W.sum = 0 ↔ W.sum = 0 :=
    ⟨fun h ↦ hf (h.trans (_root_.map_zero f).symm), fun h ↦ by simp [h]⟩
  rw [hf0]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hmin U hU hUne hUsum ↦ ?_,
    fun hmin V hV hVne hVsum ↦ ?_⟩
  · have hmap := hmin (U.map f) (Multiset.map_le_map hU) (by simpa using hUne)
      (by rw [← map_multiset_sum f U, hUsum, _root_.map_zero])
    exact Multiset.map_injective hf hmap
  · obtain ⟨U, hU, rfl⟩ := exists_le_and_map_eq hV
    have hUne : U ≠ 0 := fun h0 ↦ hVne (by simp [h0])
    have hUsum : U.sum = 0 := hf (by rw [map_multiset_sum f U, hVsum, _root_.map_zero])
    rw [hmin U hU hUne hUsum]

/-- Mapping along an additive equivalence preserves minimal zero-sum sequences. -/
@[simp]
theorem isMinimalZeroSum_map_addEquiv_iff (e : G ≃+ H) {W : Multiset G} :
    IsMinimalZeroSum (W.map e) ↔ IsMinimalZeroSum W :=
  isMinimalZeroSum_map_injective_iff e.toAddMonoidHom e.injective

/-- Every nonempty zero-sum multiset contains a minimal zero-sum submultiset. -/
theorem exists_minimalZeroSum_le {T : Multiset G} (hT : T ≠ 0) (hsum : T.sum = 0) :
    ∃ U ≤ T, IsMinimalZeroSum U := by
  suffices ∀ (n : ℕ) (S : Multiset G), S.card = n → S ≠ 0 → S.sum = 0 →
      ∃ U ≤ S, IsMinimalZeroSum U from this T.card T rfl hT hsum
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hcard hSne hSsum
    by_cases hmin : ∀ V ≤ S, V ≠ 0 → V.sum = 0 → V = S
    · exact ⟨S, le_rfl, isMinimalZeroSum_iff.mpr ⟨hSne, hSsum, hmin⟩⟩
    · push Not at hmin
      obtain ⟨V, hVle, hVne, hVsum, hVlt_ne⟩ := hmin
      have hVlt : V.card < n := hcard ▸ Multiset.card_lt_card (lt_of_le_of_ne hVle hVlt_ne)
      obtain ⟨U, hUle, hUmin⟩ := ih V.card hVlt V rfl hVne hVsum
      exact ⟨U, hUle.trans hVle, hUmin⟩

/-- A multiset $T$ is *zero-sum-free* if no nonempty submultiset of $T$ sums to $0$. -/
def IsZeroSumFreeSeq (T : Multiset G) : Prop :=
  ∀ U ≤ T, U ≠ 0 → U.sum ≠ 0

theorem isZeroSumFreeSeq_def (T : Multiset G) :
    IsZeroSumFreeSeq T = ∀ U ≤ T, U ≠ 0 → U.sum ≠ 0 := by rfl

@[grind =]
theorem isZeroSumFreeSeq_iff {T : Multiset G} :
    IsZeroSumFreeSeq T ↔ ∀ U ≤ T, U ≠ 0 → U.sum ≠ 0 := by rfl

@[simp]
theorem isZeroSumFreeSeq_zero : IsZeroSumFreeSeq (0 : Multiset G) :=
  isZeroSumFreeSeq_iff.mpr fun _ hU hne ↦ (hne (nonpos_iff_eq_zero.mp hU)).elim

@[simp]
theorem isZeroSumFreeSeq_singleton_iff {a : G} :
    IsZeroSumFreeSeq ({a} : Multiset G) ↔ a ≠ 0 := by
  rw [isZeroSumFreeSeq_iff]
  refine ⟨fun h ↦ by simpa using h {a} le_rfl (Multiset.singleton_ne_zero a),
    fun ha U hU hUne ↦ ?_⟩
  have hmem : U.sum ∈ subseqSums ({a} : Multiset G) := ⟨U, hU, hUne, rfl⟩
  rw [subseqSums_singleton, Set.mem_singleton_iff] at hmem
  exact hmem ▸ ha

/-- A multiset $T$ is zero-sum-free if and only if $0 \notin \Sigma(T)$. -/
theorem isZeroSumFreeSeq_iff_zero_not_mem_subseqSums {T : Multiset G} :
    IsZeroSumFreeSeq T ↔ (0 : G) ∉ subseqSums T := by simp [isZeroSumFreeSeq_iff]

/-- A multiset fails to be zero-sum-free if and only if it contains a minimal zero-sum
submultiset. -/
theorem not_isZeroSumFreeSeq_iff_exists_minimalZeroSum {T : Multiset G} :
    ¬ IsZeroSumFreeSeq T ↔ ∃ U ≤ T, IsMinimalZeroSum U := by
  rw [isZeroSumFreeSeq_iff]
  push Not
  refine ⟨fun ⟨V, hVle, hVne, hVsum⟩ ↦ ?_,
    fun ⟨U, hUle, hUmin⟩ ↦ ⟨U, hUle, hUmin.ne_zero, hUmin.sum_eq_zero⟩⟩
  obtain ⟨U, hUle, hUmin⟩ := exists_minimalZeroSum_le hVne hVsum
  exact ⟨U, hUle.trans hVle, hUmin⟩

/-- Bridge between multiset zero-sum-freeness of `ofFn g` and tuple zero-sum-freeness
`AddCommMonoid.IsZeroSumFree g`. -/
@[simp]
theorem isZeroSumFreeSeq_ofFn_iff {n : ℕ} {g : Fin n → G} :
    IsZeroSumFreeSeq (ofFn g) ↔ AddCommMonoid.IsZeroSumFree g := by
  rw [isZeroSumFreeSeq_iff, AddCommMonoid.isZeroSumFree_iff]
  refine ⟨fun h S hSne ↦ ?_, fun h U hU hUne ↦ ?_⟩
  · exact h (S.val.map g) (le_ofFn_iff.mpr ⟨S, rfl⟩)
      (by simpa [Finset.val_eq_zero] using hSne.ne_empty)
  · obtain ⟨S, rfl⟩ := le_ofFn_iff.mp hU
    exact h S (Finset.nonempty_iff_ne_empty.mpr (by simpa using hUne))

end ZeroSum

section SubgroupSubtype

variable {G : Type*} [AddCommGroup G]

/-- Viewing a multiset over an additive subgroup $H \le G$ as a multiset over $G$ via `Subtype.val`
preserves and reflects minimal zero-sum sequences. -/
@[simp]
theorem isMinimalZeroSum_map_val_iff {H : AddSubgroup G} {W : Multiset H} :
    IsMinimalZeroSum (W.map Subtype.val) ↔ IsMinimalZeroSum W :=
  isMinimalZeroSum_map_injective_iff H.subtype H.subtype_injective

/-- Viewing a multiset over an additive subgroup $H \le G$ as a multiset over $G$ via `H.subtype`
preserves and reflects minimal zero-sum sequences. -/
theorem isMinimalZeroSum_map_subtype_iff (H : AddSubgroup G) {W : Multiset H} :
    IsMinimalZeroSum (W.map H.subtype) ↔ IsMinimalZeroSum W :=
  isMinimalZeroSum_map_injective_iff H.subtype H.subtype_injective

end SubgroupSubtype

section SubmonoidAndAtoms

variable (G : Type*) [AddCommMonoid G]

/-- The additive submonoid $\mathcal{B}(G) \le \mathcal{F}(G)$ consisting of all zero-sum
multisets over $G$. -/
def zeroSumSubmonoid : AddSubmonoid (Multiset G) where
  carrier := {T | IsZeroSum T}
  zero_mem' := isZeroSum_zero
  add_mem' hS hT := hS.add hT

theorem coe_zeroSumSubmonoid :
    (zeroSumSubmonoid G : Set (Multiset G)) = {T | IsZeroSum T} := by rfl

/-- The set $\mathcal{A}(G)$ of all minimal zero-sum sequences (atoms of $\mathcal{B}(G)$) over
$G$. -/
def minimalZeroSumSequences : Set (Multiset G) :=
  {T | IsMinimalZeroSum T}

theorem minimalZeroSumSequences_def :
    minimalZeroSumSequences G = {T | IsMinimalZeroSum T} := by rfl

/-- The one-term zero sequence $\{0\}$ is always a minimal zero-sum sequence. -/
theorem zero_singleton_mem_minimalZeroSumSequences :
    ({0} : Multiset G) ∈ minimalZeroSumSequences G := by
  rw [minimalZeroSumSequences_def]
  exact isMinimalZeroSum_singleton_iff.mpr rfl

/-- The set $\mathcal{A}(G)$ of minimal zero-sum sequences is always nonempty, witnessed by
$\{0\}$. -/
theorem minimalZeroSumSequences_nonempty : (minimalZeroSumSequences G).Nonempty :=
  ⟨{0}, zero_singleton_mem_minimalZeroSumSequences G⟩

/-- Every minimal zero-sum sequence belongs to the zero-sum submonoid $\mathcal{B}(G)$. -/
theorem minimalZeroSumSequences_subset_zeroSumSubmonoid :
    minimalZeroSumSequences G ⊆ (zeroSumSubmonoid G : Set (Multiset G)) := by
  rw [minimalZeroSumSequences_def, coe_zeroSumSubmonoid]
  exact fun _ hT ↦ hT.isZeroSum

variable {G}

@[simp, grind =]
theorem mem_zeroSumSubmonoid {T : Multiset G} :
    T ∈ zeroSumSubmonoid G ↔ T.sum = 0 := by rfl

@[simp, grind =]
theorem mem_minimalZeroSumSequences {T : Multiset G} :
    T ∈ minimalZeroSumSequences G ↔ IsMinimalZeroSum T := by rfl

end SubmonoidAndAtoms

end Papers.arxiv_2607_02132
