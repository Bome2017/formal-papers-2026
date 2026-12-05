module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyue Liu, Taihei Oki, Chao Xu, "Proximity
   Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases", arXiv:2610.32798,
   https://arxiv.org/abs/2610.32798v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32798.Preliminaries
import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Exchangeable Sets, Schrijver Exchange Lemma, and Auxiliary Digraph

This module formalizes Section 4.3.1 (`Preparation`, lines 1029–1105) of Siyue Liu, Taihei Oki,
and Chao Xu, *Proximity Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases*
(`arXiv:2610.32798v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_32798.IsExchangeable`: exchangeable subsets `Z` for a base `A` of `M`,
  meaning `M.IsBase (symmDiff A Z)`.
- `Papers.arxiv_2610_32798.exists_counterexample_unbalanced_schrijver_exchange`,
  `Papers.arxiv_2610_32798.not_schrijver_exchange_unbalanced`: counterexample witnessing the
  omitted cardinality balance hypothesis in the compiled statement of Schrijver's exchange lemma.
- `Papers.arxiv_2610_32798.isExchangeable_union_iff_of_ncard_le`,
  `Papers.arxiv_2610_32798.isExchangeable_union_iff`: sharp repaired Schrijver exchange lemma.
- `Papers.arxiv_2610_32798.pairSet`, `Papers.arxiv_2610_32798.auxArc`,
  `Papers.arxiv_2610_32798.IsAuxSCC`,
  `Papers.arxiv_2610_32798.isExchangeable_iff_forall_isAuxSCC`: the auxiliary digraph `D^π(A)`
  on paired elements and its strongly connected component factorization lemma.

## Source correspondence

In `main.tex` (Section 4.3, lines 1029–1105):

- Exchangeable sets (line 1030): `IsExchangeable`, `IsExchangeable.subset_ground`,
  `IsExchangeable.ncard_inter_eq_ncard_sdiff`.
- Lemma 18 (`\label{lem:fpt-schrijver}`, lines 1037–1064):
  `exists_counterexample_unbalanced_schrijver_exchange`, `not_schrijver_exchange_unbalanced`
  (compiled-statement discrepancy witness) and `isExchangeable_union_iff_of_ncard_le`,
  `isExchangeable_union_iff` (sharp repaired lemma).
- Auxiliary digraph `D^π(A)` and Lemma 19 (`\label{lem:fpt-scc-factorization}`, lines 1068–1105):
  `pairSet`, `pairLeft`, `pairRight`, `pairSupport`, `auxArc`, `AuxReachable`,
  `AuxMutuallyReachable`, `IsAuxSCC`, `isExchangeable_iff_forall_isAuxSCC`.

## Formalization Notes

- Lemma 18 (`\label{lem:fpt-schrijver}`, compiled lines 1037–1041 of `arXiv:2610.32798v1`): the
  compiled statement omits the cardinality balance assumption `|Z₁ ∩ A| = |Z₁ \ A|` (implicitly
  used on line 1050 of the paper's proof). Without this condition (or at least
  `|Z₁ \ A| ≤ |Z₁ ∩ A|`), `Z₁ ∪ Z₂` can be exchangeable even when neither `Z₁` nor `Z₂` is
  exchangeable, as witnessed by `exists_counterexample_unbalanced_schrijver_exchange` and
  `not_schrijver_exchange_unbalanced`. The sharp repaired statement holds under
  `(Z₁ \ A).ncard ≤ (Z₁ ∩ A).ncard` (`isExchangeable_union_iff_of_ncard_le`) and in particular
  under `(Z₁ ∩ A).ncard = (Z₁ \ A).ncard` (`isExchangeable_union_iff`).
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2610_32798

/-! ### 1. Exchangeable Sets -/

/-- A subset `Z : Set α` is *exchangeable* for a base `A` of `M` if the symmetric difference
`symmDiff A Z` is a base of `M`. -/
def IsExchangeable {α : Type*} (M : Matroid α) (A Z : Set α) : Prop :=
  M.IsBase (symmDiff A Z)

/-- Unfolded definition of `IsExchangeable`. -/
theorem isExchangeable_def {α : Type*} (M : Matroid α) (A Z : Set α) :
    IsExchangeable M A Z ↔ M.IsBase (symmDiff A Z) := Iff.rfl

/-- Simp/grind characterization of `IsExchangeable`. -/
@[simp, grind =] theorem isExchangeable_iff {α : Type*} {M : Matroid α} {A Z : Set α} :
    IsExchangeable M A Z ↔ M.IsBase (symmDiff A Z) := Iff.rfl

/-- Symmetric difference rewritten as `(A \ (Z ∩ A)) ∪ (Z \ A)`. -/
theorem symmDiff_eq_sdiff_union {α : Type*} (A Z : Set α) :
    symmDiff A Z = (A \ (Z ∩ A)) ∪ (Z \ A) := by
  ext x
  simp only [symmDiff_def, mem_union, mem_sdiff, mem_inter_iff]
  tauto

/-- Every set `Z` exchangeable for a base `A` of `M` is contained in the ground set `M.E`. -/
theorem IsExchangeable.subset_ground {α : Type*} {M : Matroid α} {A Z : Set α}
    (hA : M.IsBase A) (hZ : IsExchangeable M A Z) : Z ⊆ M.E := fun z hz ↦
  (em (z ∈ A)).elim (fun hzA ↦ hA.subset_ground hzA)
    (fun hzA ↦ Matroid.IsBase.subset_ground hZ (Or.inr ⟨hz, hzA⟩))

/-- For any exchangeable set `Z` of a base `A` in a matroid `M`, the deleted part `Z ∩ A` and
inserted part `Z \ A` have equal cardinality. -/
theorem IsExchangeable.ncard_inter_eq_ncard_sdiff {α : Type*} {M : Matroid α}
    {A Z : Set α} (hA : M.IsBase A) (hZ : IsExchangeable M A Z) :
    (Z ∩ A).ncard = (Z \ A).ncard := by
  have h₁ : A \ symmDiff A Z = Z ∩ A := by
    ext x; simp only [symmDiff_def, mem_sdiff, mem_union, mem_inter_iff]; tauto
  have h₂ : symmDiff A Z \ A = Z \ A := by
    ext x; simp only [symmDiff_def, mem_sdiff, mem_union]; tauto
  rw [← h₁, ← h₂]
  exact hA.ncard_sdiff_eq hZ

/-- The empty set is exchangeable for every base `A` of `M`. -/
theorem isExchangeable_empty {α : Type*} {M : Matroid α} {A : Set α}
    (hA : M.IsBase A) : IsExchangeable M A ∅ := by
  simpa [IsExchangeable, show symmDiff A ∅ = A from symmDiff_bot A] using hA

/-- For any base `B` of `M` and any subset `A : Set α`, `symmDiff A B` is exchangeable for `A`. -/
theorem isExchangeable_symmDiff_self {α : Type*} {M : Matroid α} {A B : Set α}
    (hB : M.IsBase B) : IsExchangeable M A (symmDiff A B) := by
  simpa [IsExchangeable] using hB

/-! ### 2. Schrijver Exchange Lemma: Unbalanced Counterexample and Repaired Theorem -/

/-- Upper bound `∑ k ∈ s, 2 ^ k < 2 ^ n` for any `s : Finset ℕ` with elements `< n`. -/
lemma sum_two_pow_lt_of_subset_range (n : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k < n) :
    ∑ k ∈ s, 2 ^ k < 2 ^ n := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ Nat.not_lt_zero k (hs k hk)
    simp [hs0]
  | succ n ih =>
    have hs' : ∀ k ∈ s.erase n, k < n := fun k hk ↦ by
      have hk_s := Finset.mem_erase.mp hk
      have hlt := hs k hk_s.2
      omega
    have ih_lt := ih (s.erase n) hs'
    by_cases hn : n ∈ s
    · rw [← Finset.add_sum_erase s (fun k ↦ 2 ^ k) hn, pow_succ]
      omega
    · rw [Finset.erase_eq_of_notMem hn] at ih_lt
      exact lt_of_lt_of_le ih_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))

/-- Binary representation uniqueness on `Finset ℕ` bounded above by `n`. -/
lemma sum_two_pow_inj (n : ℕ) :
    ∀ {s₁ s₂ : Finset ℕ}, (∀ k ∈ s₁, k < n) → (∀ k ∈ s₂, k < n) →
      (∑ k ∈ s₁, 2 ^ k) = (∑ k ∈ s₂, 2 ^ k) → s₁ = s₂ := by
  induction n with
  | zero =>
    intro s₁ s₂ hs₁ hs₂ _
    have h₁ : s₁ = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ Nat.not_lt_zero k (hs₁ k hk)
    have h₂ : s₂ = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ Nat.not_lt_zero k (hs₂ k hk)
    exact h₁.trans h₂.symm
  | succ n ih =>
    intro s₁ s₂ hs₁ hs₂ heq
    have hlt₁ : ∀ (s : Finset ℕ), (∀ k ∈ s, k < n + 1) → n ∉ s → ∑ k ∈ s, 2 ^ k < 2 ^ n :=
      fun s hs hn ↦ sum_two_pow_lt_of_subset_range n s fun k hk ↦ by
        have := hs k hk; have : k ≠ n := fun h ↦ hn (h ▸ hk); omega
    have hge₁ : ∀ (s : Finset ℕ), n ∈ s → 2 ^ n ≤ ∑ k ∈ s, 2 ^ k := fun s hn ↦ by
      rw [← Finset.add_sum_erase s (fun k ↦ 2 ^ k) hn]
      exact Nat.le_add_right _ _
    have hiff_mem : n ∈ s₁ ↔ n ∈ s₂ := by
      constructor <;> intro hn
      · by_contra hn₂; have := hge₁ s₁ hn; have := hlt₁ s₂ hs₂ hn₂; omega
      · by_contra hn₁; have := hge₁ s₂ hn; have := hlt₁ s₁ hs₁ hn₁; omega
    have hs₁' : ∀ k ∈ s₁.erase n, k < n := fun k hk ↦ by
      have hk' := Finset.mem_erase.mp hk
      have := hs₁ k hk'.2; omega
    have hs₂' : ∀ k ∈ s₂.erase n, k < n := fun k hk ↦ by
      have hk' := Finset.mem_erase.mp hk
      have := hs₂ k hk'.2; omega
    by_cases hn : n ∈ s₁
    · have hn₂ := hiff_mem.mp hn
      have hsum_er : ∑ k ∈ s₁.erase n, 2 ^ k = ∑ k ∈ s₂.erase n, 2 ^ k := by
        have e₁ := Finset.add_sum_erase s₁ (fun k ↦ 2 ^ k) hn
        have e₂ := Finset.add_sum_erase s₂ (fun k ↦ 2 ^ k) hn₂
        omega
      have heq_er := ih hs₁' hs₂' hsum_er
      rw [← Finset.insert_erase hn, ← Finset.insert_erase hn₂, heq_er]
    · have hn₂ := hiff_mem.not.mp hn
      rw [← Finset.erase_eq_of_notMem hn, ← Finset.erase_eq_of_notMem hn₂]
      exact ih hs₁' hs₂'
        (by simpa [Finset.erase_eq_of_notMem hn, Finset.erase_eq_of_notMem hn₂] using heq)

/-- Cast of a natural-number `Finset` sum to `ℝ`. -/
lemma natCast_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℝ) = ∑ x ∈ s, (f x : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Binary representation uniqueness in `ℝ` for subsets of `Fin n`. -/
lemma sum_two_pow_fin_inj {n : ℕ} {s₁ s₂ : Finset (Fin n)}
    (heq : ∑ x ∈ s₁, (2 : ℝ) ^ x.val = ∑ x ∈ s₂, (2 : ℝ) ^ x.val) : s₁ = s₂ := by
  have hnat : (∑ x ∈ s₁, 2 ^ x.val) = ∑ x ∈ s₂, 2 ^ x.val := by
    refine Nat.cast_injective (R := ℝ) ?_
    simpa [natCast_sum_real] using heq
  have himg₁ : ∑ k ∈ s₁.image Fin.val, 2 ^ k = ∑ x ∈ s₁, 2 ^ x.val :=
    Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h
  have himg₂ : ∑ k ∈ s₂.image Fin.val, 2 ^ k = ∑ x ∈ s₂, 2 ^ x.val :=
    Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h
  have himg_eq := sum_two_pow_inj n
    (fun k hk ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk; exact x.isLt)
    (fun k hk ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk; exact x.isLt)
    (himg₁.trans (hnat.trans himg₂.symm))
  exact Finset.image_injective Fin.val_injective himg_eq

private def ceBlocks (i : Fin 3) : Set (Fin 6) := {x : Fin 6 | x.val / 2 = i.val}

private theorem ceBlocks_pairwiseDisjoint : Pairwise (Disjoint on ceBlocks) := by
  intro i j hij
  rw [Function.onFun, disjoint_left]
  intro x hxi hxj
  exact hij (Fin.ext (hxi.symm.trans hxj))

private noncomputable def ceMatroid : Matroid (Fin 6) :=
  Matroid.partitionMatroid Set.univ ceBlocks (fun _ ↦ 1) ceBlocks_pairwiseDisjoint

private theorem ceMatroid_isBase_iff {B : Set (Fin 6)} :
    ceMatroid.IsBase B ↔ (B ∩ ceBlocks 0).ncard = 1 ∧ (B ∩ ceBlocks 1).ncard = 1 ∧
      (B ∩ ceBlocks 2).ncard = 1 := by
  classical
  have hcov : Set.univ ⊆ ⋃ i : Fin 3, ceBlocks i := fun x _ ↦
    mem_iUnion.mpr ⟨⟨x.val / 2, by omega⟩, rfl⟩
  have hB_ind_iff : ∀ S : Set (Fin 6),
      ceMatroid.Indep S ↔ ∀ i : Fin 3, (S ∩ ceBlocks i).ncard ≤ 1 := by
    intro S
    rw [ceMatroid, partitionMatroid_indep_iff_of_subset hcov, and_iff_right (subset_univ S)]
    refine forall_congr' fun i ↦ ?_
    have hfin : (S ∩ ceBlocks i).Finite := Set.toFinite _
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le
  rw [isBase_iff_maximal_indep, maximal_iff_forall_insert]
  · constructor
    · rintro ⟨hB, hmax⟩
      have hBi := (hB_ind_iff B).mp hB
      have h_eq : ∀ i : Fin 3, (B ∩ ceBlocks i).ncard = 1 := fun i ↦ by
        by_contra hne
        have h0 : (B ∩ ceBlocks i).ncard = 0 := by have := hBi i; omega
        have hBint : B ∩ ceBlocks i = ∅ := (ncard_eq_zero (Set.toFinite _)).mp h0
        let x : Fin 6 := ⟨2 * i.val, by omega⟩
        have hx_block : x ∈ ceBlocks i := by simp [ceBlocks, x]
        have hxB : x ∉ B := fun hx ↦ (Set.eq_empty_iff_forall_notMem.mp hBint) x ⟨hx, hx_block⟩
        have hins : ceMatroid.Indep (insert x B) := (hB_ind_iff (insert x B)).mpr fun j ↦ by
          by_cases hji : j = i
          · subst hji
            have hsub : insert x B ∩ ceBlocks j = {x} := by
              ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
              refine ⟨fun ⟨hz, hzj⟩ ↦ hz.elim id fun hzB ↦ ?_, fun h ↦ ?_⟩
              · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hBint) z ⟨hzB, hzj⟩)
              · subst h; exact ⟨Or.inl rfl, hx_block⟩
            rw [hsub, ncard_singleton]
          · have hx_notj : x ∉ ceBlocks j := fun hxj ↦
              (ceBlocks_pairwiseDisjoint (Ne.symm hji)).le_bot ⟨hx_block, hxj⟩
            have hsub : insert x B ∩ ceBlocks j = B ∩ ceBlocks j := by
              ext z; simp only [mem_inter_iff, mem_insert_iff]
              exact ⟨fun ⟨hz, hzj⟩ ↦ ⟨hz.elim (fun h ↦ (hx_notj (h ▸ hzj)).elim) id, hzj⟩,
                fun h ↦ ⟨Or.inr h.1, h.2⟩⟩
            rw [hsub]; exact hBi j
        exact hmax x hxB hins
      exact ⟨h_eq 0, h_eq 1, h_eq 2⟩
    · rintro ⟨h0, h1, h2⟩
      have h_all : ∀ i : Fin 3, (B ∩ ceBlocks i).ncard = 1 := fun ⟨k, hk⟩ ↦ by
        match k, hk with
        | 0, _ => exact h0
        | 1, _ => exact h1
        | 2, _ => exact h2
      have hB : ceMatroid.Indep B := (hB_ind_iff B).mpr fun i ↦ (h_all i).le
      refine ⟨hB, fun x hxB hins ↦ ?_⟩
      let i : Fin 3 := ⟨x.val / 2, by omega⟩
      have hx_block : x ∈ ceBlocks i := rfl
      have hle := (hB_ind_iff (insert x B)).mp hins i
      have hcard_one : (B ∩ ceBlocks i).ncard = 1 := h_all i
      have hssub : B ∩ ceBlocks i ⊂ insert x B ∩ ceBlocks i :=
        ssubset_iff_subset_ne.mpr ⟨inter_subset_inter_left _ (subset_insert x B), fun h_eq ↦
          hxB (h_eq ▸ mem_inter (mem_insert x B) hx_block : x ∈ B ∩ ceBlocks i).1⟩
      have hlt := ncard_lt_ncard hssub (Set.toFinite _)
      omega
  · intro s t ht hst
    exact (hB_ind_iff s).mpr fun i ↦
      (ncard_le_ncard (inter_subset_inter_left _ hst) (Set.toFinite _)).trans
        ((hB_ind_iff t).mp ht i)

/-- Witnessing a concrete 6-element loopless, coloopless partition matroid `M` with distinct base
costs where `Z₁` and `Z₂` are disjoint, no single exchange crosses from `Z₁ ∩ A` to `Z₂ \ A`,
`Z₁ ∪ Z₂` is exchangeable for `A`, yet neither `Z₁` nor `Z₂` is exchangeable for `A`. -/
theorem exists_counterexample_unbalanced_schrijver_exchange :
    ∃ (M : Matroid (Fin 6)) (A Z₁ Z₂ : Set (Fin 6)) (c : Fin 6 → ℝ),
      M.Finite ∧ (∀ e ∈ M.E, ¬ M.IsLoop e) ∧ (∀ e ∈ M.E, ¬ M.IsColoop e) ∧
      (∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ → setSum c B₁ = setSum c B₂ → B₁ = B₂) ∧
      M.IsBase A ∧ Z₁ ⊆ M.E ∧ Z₂ ⊆ M.E ∧ Disjoint Z₁ Z₂ ∧
      (Z₁ ∩ A).Nonempty ∧ (Z₁ \ A).Nonempty ∧ (Z₂ ∩ A).Nonempty ∧ (Z₂ \ A).Nonempty ∧
      (∀ x ∈ Z₁ ∩ A, ∀ y ∈ Z₂ \ A, ¬ M.IsBase (insert y (A \ {x}))) ∧
      IsExchangeable M A (Z₁ ∪ Z₂) ∧ ¬ IsExchangeable M A Z₁ ∧ ¬ IsExchangeable M A Z₂ := by
  classical
  let A : Set (Fin 6) := {0, 2, 4}
  let Z₁ : Set (Fin 6) := {0, 1, 3}
  let Z₂ : Set (Fin 6) := {2, 4, 5}
  let c : Fin 6 → ℝ := fun x ↦ (2 : ℝ) ^ x.val
  have hfin : ceMatroid.Finite := ⟨Set.toFinite _⟩
  have hnoloop : ∀ e ∈ ceMatroid.E, ¬ ceMatroid.IsLoop e := fun e _ hloop ↦ by
    have hind : ceMatroid.Indep {e} := by
      have hj : ({e} : Set (Fin 6)) ⊆ ⋃ i : Fin 3, ceBlocks i := fun z _ ↦
        mem_iUnion.mpr ⟨⟨z.val / 2, by omega⟩, rfl⟩
      rw [ceMatroid, partitionMatroid_indep_iff]
      refine ⟨subset_univ _, hj, fun i ↦ ?_⟩
      exact (encard_le_encard inter_subset_left).trans (by simp)
    exact hind.not_dep hloop.dep
  have hbaseA : ceMatroid.IsBase A := by
    rw [ceMatroid_isBase_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h0 : A ∩ ceBlocks 0 = {0} := by
        ext ⟨k, hk⟩
        simp only [A, ceBlocks, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
          Fin.ext_iff, Fin.val_zero]
        omega
      rw [h0, ncard_singleton]
    · have h1 : A ∩ ceBlocks 1 = {2} := by
        ext ⟨k, hk⟩
        simp only [A, ceBlocks, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
          Fin.ext_iff, Fin.val_zero]
        omega
      rw [h1, ncard_singleton]
    · have h2 : A ∩ ceBlocks 2 = {4} := by
        ext ⟨k, hk⟩
        simp only [A, ceBlocks, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
          Fin.ext_iff, Fin.val_zero]
        omega
      rw [h2, ncard_singleton]
  have hbaseB : ceMatroid.IsBase ({1, 3, 5} : Set (Fin 6)) := by
    rw [ceMatroid_isBase_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h0 : ({1, 3, 5} : Set (Fin 6)) ∩ ceBlocks 0 = {1} := by
        ext ⟨k, hk⟩
        simp only [ceBlocks, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
          Fin.ext_iff, Fin.val_zero, Fin.val_one]
        omega
      rw [h0, ncard_singleton]
    · have h1 : ({1, 3, 5} : Set (Fin 6)) ∩ ceBlocks 1 = {3} := by
        ext ⟨k, hk⟩
        simp only [ceBlocks, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
          Fin.ext_iff, Fin.val_one]
        omega
      rw [h1, ncard_singleton]
    · have h2 : ({1, 3, 5} : Set (Fin 6)) ∩ ceBlocks 2 = {5} := by
        ext ⟨k, hk⟩
        simp only [ceBlocks, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
          Fin.ext_iff, Fin.val_one]
        omega
      rw [h2, ncard_singleton]
  have hnocoloop : ∀ e ∈ ceMatroid.E, ¬ ceMatroid.IsColoop e := fun ⟨k, hk⟩ _ hcol ↦ by
    have heA := isColoop_iff_forall_mem_isBase.mp hcol hbaseA
    have heB := isColoop_iff_forall_mem_isBase.mp hcol hbaseB
    simp only [A, mem_insert_iff, mem_singleton_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      at heA heB
    omega
  have hdist : ∀ B₁ B₂, ceMatroid.IsBase B₁ → ceMatroid.IsBase B₂ →
      setSum c B₁ = setSum c B₂ → B₁ = B₂ := fun B₁ B₂ _ _ hsum ↦ by
    have hb₁ : B₁ = ((Finset.univ.filter (· ∈ B₁) : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; simp
    have hb₂ : B₂ = ((Finset.univ.filter (· ∈ B₂) : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; simp
    rw [hb₁, hb₂, setSum_coe_finset, setSum_coe_finset] at hsum
    rw [hb₁, hb₂, sum_two_pow_fin_inj hsum]
  refine ⟨ceMatroid, A, Z₁, Z₂, c, hfin, hnoloop, hnocoloop, hdist, hbaseA, subset_univ Z₁,
    subset_univ Z₂, ?_, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨2, ?_⟩, ⟨5, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro ⟨k, hk⟩ h₁ h₂
    simp only [Z₁, Z₂, mem_insert_iff, mem_singleton_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      at h₁ h₂
    omega
  · simp [Z₁, A]
  · simp [Z₁, A]
  · simp [Z₂, A]
  · simp [Z₂, A]
  · rintro ⟨kx, hkx⟩ hx ⟨ky, hky⟩ hy hbase
    simp only [Z₁, A, mem_inter_iff, mem_insert_iff, mem_singleton_iff, Fin.ext_iff,
      Fin.val_zero, Fin.val_one] at hx
    simp only [Z₂, A, mem_sdiff, mem_insert_iff, mem_singleton_iff, Fin.ext_iff,
      Fin.val_zero] at hy
    have hkx0 : kx = 0 := by dsimp at hx; omega
    have hky5 : ky = 5 := by dsimp at hy; omega
    have hx0 : (⟨kx, hkx⟩ : Fin 6) = 0 := Fin.ext hkx0
    have hy5 : (⟨ky, hky⟩ : Fin 6) = 5 := Fin.ext hky5
    rw [hx0, hy5, ceMatroid_isBase_iff] at hbase
    have h0 : insert (5 : Fin 6) (A \ {0}) ∩ ceBlocks 0 = ∅ := by
      ext ⟨k, hk⟩
      simp only [A, ceBlocks, mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff,
        mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, Fin.ext_iff, Fin.val_zero]
      omega
    rw [h0, ncard_empty] at hbase
    exact absurd hbase.1 (by omega)
  · rw [isExchangeable_iff]
    have hsymm : symmDiff A (Z₁ ∪ Z₂) = {1, 3, 5} := by
      ext ⟨k, hk⟩
      simp only [A, Z₁, Z₂, symmDiff_def, mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff,
        Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rwa [hsymm]
  · rw [isExchangeable_iff, ceMatroid_isBase_iff]
    intro h
    have h1 : symmDiff A Z₁ ∩ ceBlocks 1 = {2, 3} := by
      ext ⟨k, hk⟩
      simp only [A, Z₁, ceBlocks, symmDiff_def, mem_inter_iff, mem_union, mem_sdiff,
        mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rw [h1, ncard_pair (by decide)] at h
    exact absurd h.2.1 (by omega)
  · rw [isExchangeable_iff, ceMatroid_isBase_iff]
    intro h
    have h1 : symmDiff A Z₂ ∩ ceBlocks 1 = ∅ := by
      ext ⟨k, hk⟩
      simp only [A, Z₂, ceBlocks, symmDiff_def, mem_inter_iff, mem_union, mem_sdiff,
        mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        Fin.ext_iff, Fin.val_zero]
      omega
    rw [h1, ncard_empty] at h
    exact absurd h.2.1 (by omega)

/-- Negation of the unbalanced Schrijver exchange statement on `Fin 6`: there exist a finite
matroid `M`, base `A`, and disjoint subsets `Z₁, Z₂ ⊆ M.E` with no exchange from `Z₁ ∩ A` to
`Z₂ \ A` such that `IsExchangeable M A (Z₁ ∪ Z₂)` holds while `IsExchangeable M A Z₁ ∧
IsExchangeable M A Z₂` fails. -/
theorem not_schrijver_exchange_unbalanced :
    ¬ (∀ (M : Matroid (Fin 6)) (A Z₁ Z₂ : Set (Fin 6)),
      M.IsBase A → Z₁ ⊆ M.E → Z₂ ⊆ M.E → Disjoint Z₁ Z₂ →
      (∀ x ∈ Z₁ ∩ A, ∀ y ∈ Z₂ \ A, ¬ M.IsBase (insert y (A \ {x}))) →
      (IsExchangeable M A (Z₁ ∪ Z₂) ↔ IsExchangeable M A Z₁ ∧ IsExchangeable M A Z₂)) := by
  intro hall
  obtain ⟨M, A, Z₁, Z₂, _, _, _, _, _, hA, hZ₁, hZ₂, hdisj, _, _, _, _, hno, hU, hn₁, _⟩ :=
    exists_counterexample_unbalanced_schrijver_exchange
  exact hn₁ ((hall M A Z₁ Z₂ hA hZ₁ hZ₂ hdisj hno).mp hU).1

private lemma symmDiff_union_eq_sdiff_union_sdiff {α : Type*} {A Z₁ Z₂ : Set α}
    (hdisj : Disjoint Z₁ Z₂) :
    symmDiff A (Z₁ ∪ Z₂) = (A \ ((Z₁ ∩ A) ∪ (Z₂ ∩ A))) ∪ ((Z₁ \ A) ∪ (Z₂ \ A)) := by
  ext x
  have hx : ¬ (x ∈ Z₁ ∧ x ∈ Z₂) := fun ⟨h₁, h₂⟩ ↦ hdisj.le_bot ⟨h₁, h₂⟩
  simp only [symmDiff_def, mem_union, mem_sdiff, mem_inter_iff]
  tauto

/-- Sharp repaired Schrijver exchange lemma: if `A` is a base of a finite matroid `M`, `Z₁` and
`Z₂` are disjoint subsets with `(Z₁ \ A).ncard ≤ (Z₁ ∩ A).ncard`, and `insert y (A \ {x})` is not
a base for any `x ∈ Z₁ ∩ A` and `y ∈ Z₂ \ A`, then `Z₁ ∪ Z₂` is exchangeable for `A` if and only
if both `Z₁` and `Z₂` are exchangeable for `A`. -/
theorem isExchangeable_union_iff_of_ncard_le {α : Type*} {M : Matroid α} [M.Finite]
    {A Z₁ Z₂ : Set α} (hA : M.IsBase A) (hdisj : Disjoint Z₁ Z₂)
    (hbal : (Z₁ \ A).ncard ≤ (Z₁ ∩ A).ncard)
    (hno : ∀ x ∈ Z₁ ∩ A, ∀ y ∈ Z₂ \ A, ¬ M.IsBase (insert y (A \ {x}))) :
    IsExchangeable M A (Z₁ ∪ Z₂) ↔ IsExchangeable M A Z₁ ∧ IsExchangeable M A Z₂ := by
  classical
  let X₁ : Set α := Z₁ ∩ A
  let X₂ : Set α := Z₂ ∩ A
  let Y₁ : Set α := Z₁ \ A
  let Y₂ : Set α := Z₂ \ A
  have hX₁_fin : X₁.Finite := hA.finite.inter_of_right Z₁
  have hX₂_fin : X₂.Finite := hA.finite.inter_of_right Z₂
  have hdisjX : Disjoint X₁ X₂ := hdisj.mono inter_subset_left inter_subset_left
  have hdisjY : Disjoint Y₁ Y₂ := hdisj.mono sdiff_subset sdiff_subset
  constructor
  · intro hU
    let B : Set α := symmDiff A (Z₁ ∪ Z₂)
    have hB : M.IsBase B := hU
    have hX₁_sub : X₁ ⊆ A \ B := fun x ⟨hxZ₁, hxA⟩ ↦
      ⟨hxA, fun hxB ↦ hxB.elim (fun h ↦ h.2 (Or.inl hxZ₁)) (fun h ↦ h.2 hxA)⟩
    obtain ⟨Y₀, hY₀_sub, hbase₁, hbase₂⟩ := exists_multiple_exchange hA hB hX₁_sub
    have hY₀_eq_sdiff : Y₀ ⊆ Y₁ ∪ Y₂ := fun y hy ↦ by
      have hyBA := hY₀_sub hy
      rcases hyBA with ⟨(⟨hyA', _⟩ | ⟨hyU, _⟩), hyA⟩
      · exact (hyA hyA').elim
      · exact hyU.elim (fun hy₁ ↦ Or.inl ⟨hy₁, hyA⟩) (fun hy₂ ↦ Or.inr ⟨hy₂, hyA⟩)
    obtain ⟨π, hπ⟩ := exists_perfect_matching_exchange hA hbase₁
    have hA_diff : A \ ((A \ X₁) ∪ Y₀) = X₁ := by
      ext x
      simp only [mem_sdiff, mem_union]
      refine ⟨fun ⟨hxA, hnot⟩ ↦ ?_, fun hxX₁ ↦ ⟨hxX₁.2, fun h ↦ h.elim (fun h' ↦ h'.2 hxX₁)
        fun hyY₀ ↦ (hY₀_sub hyY₀).2 hxX₁.2⟩⟩
      by_contra hxX₁
      exact hnot (Or.inl ⟨hxA, hxX₁⟩)
    have hB₁_diff : ((A \ X₁) ∪ Y₀) \ A = Y₀ := by
      ext y
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hyA⟩ ↦ h.elim (fun h' ↦ (hyA h'.1).elim) id,
        fun hyY₀ ↦ ⟨Or.inr hyY₀, (hY₀_sub hyY₀).2⟩⟩
    have hY₀_sub_Y₁ : Y₀ ⊆ Y₁ := fun y hyY₀ ↦ by
      rcases hY₀_eq_sdiff hyY₀ with hy₁ | hy₂
      · exact hy₁
      · exfalso
        have hy_diff : y ∈ ((A \ X₁) ∪ Y₀) \ A := hB₁_diff.symm ▸ hyY₀
        let x : α := (π.symm ⟨y, hy_diff⟩).1
        have hx_mem : x ∈ A \ ((A \ X₁) ∪ Y₀) := (π.symm ⟨y, hy_diff⟩).2
        have hxX₁ : x ∈ X₁ := hA_diff ▸ hx_mem
        have hπ_eq : (π (π.symm ⟨y, hy_diff⟩)).1 = y := by simp
        have hbase_ex := hπ (π.symm ⟨y, hy_diff⟩)
        rw [hπ_eq] at hbase_ex
        exact hno x hxX₁ y hy₂ hbase_ex
    have hY₀_card : Y₀.ncard = X₁.ncard := by
      rw [← hA_diff]
      calc Y₀.ncard = (((A \ X₁) ∪ Y₀) \ A).ncard := by rw [hB₁_diff]
        _ = (A \ ((A \ X₁) ∪ Y₀)).ncard := (hA.ncard_sdiff_eq hbase₁).symm
    have hY₁_fin : Y₁.Finite :=
      M.set_finite Y₁ (fun y hy ↦ Matroid.IsBase.subset_ground hU (Or.inr ⟨Or.inl hy.1, hy.2⟩))
    have hY₀_eq_Y₁ : Y₀ = Y₁ :=
      eq_of_subset_of_ncard_le hY₀_sub_Y₁ (by rw [hY₀_card]; exact hbal) hY₁_fin
    have hZ₁_ex : IsExchangeable M A Z₁ := by
      rw [isExchangeable_iff, symmDiff_eq_sdiff_union]
      simpa [X₁, Y₁, ← hY₀_eq_Y₁] using hbase₁
    have hZ₂_ex : IsExchangeable M A Z₂ := by
      rw [isExchangeable_iff, symmDiff_eq_sdiff_union]
      have hset : (B \ Y₀) ∪ X₁ = (A \ X₂) ∪ Y₂ := by
        rw [hY₀_eq_Y₁]
        ext z
        have hzx : ¬ (z ∈ Z₁ ∧ z ∈ Z₂) := fun ⟨h₁, h₂⟩ ↦ hdisj.le_bot ⟨h₁, h₂⟩
        simp only [B, symmDiff_def, X₁, X₂, Y₁, Y₂, mem_union, mem_sdiff, mem_inter_iff]
        tauto
      rwa [← hset]
    exact ⟨hZ₁_ex, hZ₂_ex⟩
  · rintro ⟨hZ₁, hZ₂⟩
    let D₁ : Set α := symmDiff A Z₁
    let D₂ : Set α := symmDiff A Z₂
    let B : Set α := symmDiff A (Z₁ ∪ Z₂)
    let I : Set α := A ∩ B
    have hD₁ : M.IsBase D₁ := hZ₁
    have hD₂ : M.IsBase D₂ := hZ₂
    have hIY₂_sub_D₂ : I ∪ Y₂ ⊆ D₂ := by
      intro z hz
      have hzx : ¬ (z ∈ Z₁ ∧ z ∈ Z₂) := fun ⟨h₁, h₂⟩ ↦ hdisj.le_bot ⟨h₁, h₂⟩
      simp only [I, B, D₂, Y₂, symmDiff_def, mem_union, mem_inter_iff, mem_sdiff] at hz ⊢
      tauto
    have hIY₂_ind : M.Indep (I ∪ Y₂) := hD₂.indep.subset hIY₂_sub_D₂
    have hD₁_sub : D₁ ⊆ I ∪ Y₂ ∪ X₂ ∪ Y₁ := by
      intro z hz
      have hzx : ¬ (z ∈ Z₁ ∧ z ∈ Z₂) := fun ⟨h₁, h₂⟩ ↦ hdisj.le_bot ⟨h₁, h₂⟩
      simp only [D₁, I, B, X₂, Y₁, Y₂, symmDiff_def, mem_union, mem_inter_iff, mem_sdiff] at hz ⊢
      tauto
    have hS_sub : I ∪ Y₂ ∪ X₂ ∪ Y₁ ⊆ M.E := by
      refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
      · exact inter_subset_left.trans hA.subset_ground
      · exact fun y hy ↦ hD₂.subset_ground (Or.inr hy)
      · exact inter_subset_right.trans hA.subset_ground
      · exact fun y hy ↦ hD₁.subset_ground (Or.inr hy)
    have hIY₂_sub_S : I ∪ Y₂ ⊆ I ∪ Y₂ ∪ X₂ ∪ Y₁ :=
      subset_union_left.trans subset_union_left
    obtain ⟨D, hD_basis, hIY₂_D⟩ := hIY₂_ind.subset_isBasis_of_subset hIY₂_sub_S hS_sub
    have hcl_S : M.closure (I ∪ Y₂ ∪ X₂ ∪ Y₁) = M.E := hD₁.closure_of_superset hD₁_sub
    have hD : M.IsBase D := isBase_iff_indep_closure_eq.mpr
      ⟨hD_basis.indep, hD_basis.closure_eq_closure.trans hcl_S⟩
    have hX₁_disj_D : Disjoint X₁ D := disjoint_left.mpr fun x hxX₁ hxD ↦ by
      have hxS := hD_basis.subset hxD
      have hx_not : x ∉ I ∪ Y₂ ∪ X₂ ∪ Y₁ := fun hx ↦ by
        have hzx : ¬ (x ∈ Z₁ ∧ x ∈ Z₂) := fun ⟨h₁, h₂⟩ ↦ hdisj.le_bot ⟨h₁, h₂⟩
        simp only [I, B, X₁, X₂, Y₁, Y₂, symmDiff_def, mem_union, mem_inter_iff, mem_sdiff]
          at hxX₁ hx
        tauto
      exact hx_not hxS
    have hD_sub_cov : D ⊆ (A \ X₁) ∪ (Y₁ ∪ Y₂) := fun z hzD ↦ by
      have hzS := hD_basis.subset hzD
      have hzx : ¬ (z ∈ Z₁ ∧ z ∈ Z₂) := fun ⟨h₁, h₂⟩ ↦ hdisj.le_bot ⟨h₁, h₂⟩
      simp only [I, B, X₁, X₂, Y₁, Y₂, symmDiff_def, mem_union, mem_inter_iff, mem_sdiff]
        at hzS ⊢
      tauto
    let X₀ : Set α := A \ D
    let Y₀ : Set α := D \ A
    have hX₁_sub_X₀ : X₁ ⊆ X₀ := fun x hxX₁ ↦ ⟨hxX₁.2, fun hxD ↦ hX₁_disj_D.le_bot ⟨hxX₁, hxD⟩⟩
    have hX₀_sub : X₀ ⊆ X₁ ∪ X₂ := fun x hxX₀ ↦ by
      rcases hxX₀ with ⟨hxA, hxD⟩
      by_contra hx_not
      have hxB : x ∈ B := by
        left
        refine ⟨hxA, fun hxU ↦ hx_not ?_⟩
        exact hxU.elim (fun h ↦ Or.inl ⟨h, hxA⟩) (fun h ↦ Or.inr ⟨h, hxA⟩)
      exact hxD (hIY₂_D (Or.inl ⟨hxA, hxB⟩))
    have hY₂_sub_Y₀ : Y₂ ⊆ Y₀ := fun y hyY₂ ↦ ⟨hIY₂_D (Or.inr hyY₂), hyY₂.2⟩
    have hY₀_sub : Y₀ ⊆ Y₁ ∪ Y₂ := fun y hyY₀ ↦ by
      rcases hD_sub_cov hyY₀.1 with hA' | hY
      · exact (hyY₀.2 hA'.1).elim
      · exact hY
    obtain ⟨π, hπ⟩ := exists_perfect_matching_exchange hA hD
    have hY₂_maps : ∀ y : Y₂, (π.symm ⟨y.1, hY₂_sub_Y₀ y.2⟩).1 ∈ X₂ := fun y ↦ by
      let x := π.symm ⟨y.1, hY₂_sub_Y₀ y.2⟩
      have hxX₀ : x.1 ∈ X₀ := x.2
      rcases hX₀_sub hxX₀ with hx₁ | hx₂
      · exfalso
        have hbase_ex := hπ x
        have hπ_eq : (π x).1 = y.1 := by simp [x]
        rw [hπ_eq] at hbase_ex
        exact hno x.1 hx₁ y.1 y.2 hbase_ex
      · exact hx₂
    let f : Y₂ → X₂ := fun y ↦ ⟨(π.symm ⟨y.1, hY₂_sub_Y₀ y.2⟩).1, hY₂_maps y⟩
    have hf_inj : Injective f := fun y₁ y₂ heq ↦ by
      have h1 : (π.symm ⟨y₁.1, hY₂_sub_Y₀ y₁.2⟩).1 = (π.symm ⟨y₂.1, hY₂_sub_Y₀ y₂.2⟩).1 :=
        Subtype.mk.inj heq
      have h2 := π.symm.injective (Subtype.ext h1)
      exact Subtype.ext (Subtype.mk.inj h2)
    have hY₂_fin : Y₂.Finite := M.set_finite Y₂ (fun y hy ↦ hD₂.subset_ground (Or.inr hy))
    have hY₂_eq_X₂ : Y₂.ncard = X₂.ncard := by
      have hcard₂ : (D₂ \ A).ncard = (A \ D₂).ncard := (hA.ncard_sdiff_eq hD₂).symm
      have h₁ : D₂ \ A = Y₂ := by
        ext z; simp only [D₂, Y₂, symmDiff_def, mem_sdiff, mem_union]; tauto
      have h₂ : A \ D₂ = X₂ := by
        ext z; simp only [D₂, X₂, symmDiff_def, mem_sdiff, mem_union, mem_inter_iff]; tauto
      rwa [h₁, h₂] at hcard₂
    have hY₁_eq_X₁ : Y₁.ncard = X₁.ncard := by
      have hcard₁ : (D₁ \ A).ncard = (A \ D₁).ncard := (hA.ncard_sdiff_eq hD₁).symm
      have h₁ : D₁ \ A = Y₁ := by
        ext z; simp only [D₁, Y₁, symmDiff_def, mem_sdiff, mem_union]; tauto
      have h₂ : A \ D₁ = X₁ := by
        ext z; simp only [D₁, X₁, symmDiff_def, mem_sdiff, mem_union, mem_inter_iff]; tauto
      rwa [h₁, h₂] at hcard₁
    have hX₀_sdiff_sub : X₀ \ X₁ ⊆ X₂ := fun x hx ↦
      (hX₀_sub hx.1).elim (fun h ↦ (hx.2 h).elim) id
    have hY₂_le_X₀_sdiff : Y₂.ncard ≤ (X₀ \ X₁).ncard := by
      let _ : Fintype Y₂ := hY₂_fin.fintype
      let _ : Fintype ↑(X₀ \ X₁) := (hX₂_fin.subset hX₀_sdiff_sub).fintype
      let g : Y₂ → ↑(X₀ \ X₁) := fun y ↦
        ⟨(π.symm ⟨y.1, hY₂_sub_Y₀ y.2⟩).1,
          ⟨(π.symm ⟨y.1, hY₂_sub_Y₀ y.2⟩).2, fun h ↦ by
            have hbase_ex := hπ (π.symm ⟨y.1, hY₂_sub_Y₀ y.2⟩)
            have hπ_eq : (π (π.symm ⟨y.1, hY₂_sub_Y₀ y.2⟩)).1 = y.1 := by simp
            rw [hπ_eq] at hbase_ex
            exact hno _ h y.1 y.2 hbase_ex⟩⟩
      have hg_inj : Injective g := fun y₁ y₂ h ↦ by
        have h1 : (π.symm ⟨y₁.1, hY₂_sub_Y₀ y₁.2⟩).1 = (π.symm ⟨y₂.1, hY₂_sub_Y₀ y₂.2⟩).1 :=
          Subtype.mk.inj h
        exact Subtype.ext (Subtype.mk.inj (π.symm.injective (Subtype.ext h1)))
      rw [ncard_eq_toFinset_card _ hY₂_fin, ncard_eq_toFinset_card _ (hX₂_fin.subset hX₀_sdiff_sub)]
      simpa using Fintype.card_le_of_injective g hg_inj
    have hX₀_sdiff_eq_X₂ : X₀ \ X₁ = X₂ :=
      eq_of_subset_of_ncard_le hX₀_sdiff_sub (by omega) hX₂_fin
    have hX₀_eq_union : X₀ = X₁ ∪ X₂ := by
      rw [← hX₀_sdiff_eq_X₂]
      ext z; simp only [mem_union, mem_sdiff]
      exact ⟨fun hz ↦ (em (z ∈ X₁)).elim Or.inl fun h ↦ Or.inr ⟨hz, h⟩,
        fun h ↦ h.elim (fun hz ↦ hX₁_sub_X₀ hz) And.left⟩
    have hY₀_card : Y₀.ncard = X₀.ncard := (hA.ncard_sdiff_eq hD).symm
    have hY₁_fin : Y₁.Finite := M.set_finite Y₁ (fun y hy ↦ hD₁.subset_ground (Or.inr hy))
    have hX₁₂_card : (X₁ ∪ X₂).ncard = X₁.ncard + X₂.ncard :=
      ncard_union_eq hdisjX hX₁_fin hX₂_fin
    have hY₁₂_card : (Y₁ ∪ Y₂).ncard = Y₁.ncard + Y₂.ncard :=
      ncard_union_eq hdisjY hY₁_fin hY₂_fin
    have hY₀_eq_union : Y₀ = Y₁ ∪ Y₂ :=
      eq_of_subset_of_ncard_le hY₀_sub (by rw [hY₀_card, hX₀_eq_union, hX₁₂_card, hY₁₂_card]; omega)
        (hY₁_fin.union hY₂_fin)
    have hDB : D = B := by
      calc D = (A \ X₀) ∪ Y₀ := by
              ext z; simp only [X₀, Y₀, mem_union, mem_sdiff]; tauto
        _ = (A \ (X₁ ∪ X₂)) ∪ (Y₁ ∪ Y₂) := by rw [hX₀_eq_union, hY₀_eq_union]
        _ = B := (symmDiff_union_eq_sdiff_union_sdiff hdisj).symm
    change M.IsBase B
    rwa [← hDB]

/-- Sharp repaired Schrijver exchange lemma under the exact cardinality balance condition
`(Z₁ ∩ A).ncard = (Z₁ \ A).ncard`: if `A` is a base of a finite matroid `M`, `Z₁` and `Z₂`
are disjoint subsets with `(Z₁ ∩ A).ncard = (Z₁ \ A).ncard`, and `insert y (A \ {x})` is not a
base for any `x ∈ Z₁ ∩ A` and `y ∈ Z₂ \ A`, then `Z₁ ∪ Z₂` is exchangeable for `A` if and only
if both `Z₁` and `Z₂` are exchangeable for `A`. -/
theorem isExchangeable_union_iff {α : Type*} {M : Matroid α} [M.Finite]
    {A Z₁ Z₂ : Set α} (hA : M.IsBase A) (hdisj : Disjoint Z₁ Z₂)
    (hbal : (Z₁ ∩ A).ncard = (Z₁ \ A).ncard)
    (hno : ∀ x ∈ Z₁ ∩ A, ∀ y ∈ Z₂ \ A, ¬ M.IsBase (insert y (A \ {x}))) :
    IsExchangeable M A (Z₁ ∪ Z₂) ↔ IsExchangeable M A Z₁ ∧ IsExchangeable M A Z₂ :=
  isExchangeable_union_iff_of_ncard_le hA hdisj hbal.ge hno

/-! ### 3. Auxiliary Digraph and Strongly Connected Component Factorization -/

/-- Set of paired exchange elements `{(x, π x) | x ∈ Z ∩ A}` determined by a bijection `π`
mapping `Z ∩ A` onto `Z \ A`. -/
def pairSet {α : Type*} (A Z : Set α) (π : α → α) : Set (α × α) :=
  {e | ∃ x ∈ Z ∩ A, e = (x, π x)}

/-- Unfolded definition of `pairSet`. -/
theorem pairSet_def {α : Type*} (A Z : Set α) (π : α → α) :
    pairSet A Z π = {e | ∃ x ∈ Z ∩ A, e = (x, π x)} := rfl

/-- Simp/grind characterization of membership in `pairSet A Z π`. -/
@[simp, grind =] theorem mem_pairSet_iff {α : Type*} {A Z : Set α} {π : α → α} {e : α × α} :
    e ∈ pairSet A Z π ↔ ∃ x ∈ Z ∩ A, e = (x, π x) := Iff.rfl

/-- Left projection `X(Q) = Prod.fst '' Q` of a set of pairs `Q : Set (α × α)`. -/
def pairLeft {α : Type*} (Q : Set (α × α)) : Set α := Prod.fst '' Q

/-- Unfolded definition of `pairLeft`. -/
theorem pairLeft_def {α : Type*} (Q : Set (α × α)) : pairLeft Q = Prod.fst '' Q := rfl

/-- Simp/grind characterization of membership in `pairLeft Q`. -/
@[simp, grind =] theorem mem_pairLeft_iff {α : Type*} {Q : Set (α × α)} {x : α} :
    x ∈ pairLeft Q ↔ ∃ e ∈ Q, e.1 = x := Iff.rfl

/-- Right projection `Y(Q) = Prod.snd '' Q` of a set of pairs `Q : Set (α × α)`. -/
def pairRight {α : Type*} (Q : Set (α × α)) : Set α := Prod.snd '' Q

/-- Unfolded definition of `pairRight`. -/
theorem pairRight_def {α : Type*} (Q : Set (α × α)) : pairRight Q = Prod.snd '' Q := rfl

/-- Simp/grind characterization of membership in `pairRight Q`. -/
@[simp, grind =] theorem mem_pairRight_iff {α : Type*} {Q : Set (α × α)} {y : α} :
    y ∈ pairRight Q ↔ ∃ e ∈ Q, e.2 = y := Iff.rfl

/-- Support `Z(Q) = pairLeft Q ∪ pairRight Q` of a set of pairs `Q : Set (α × α)`. -/
def pairSupport {α : Type*} (Q : Set (α × α)) : Set α := pairLeft Q ∪ pairRight Q

/-- Unfolded definition of `pairSupport`. -/
theorem pairSupport_def {α : Type*} (Q : Set (α × α)) :
    pairSupport Q = pairLeft Q ∪ pairRight Q := rfl

/-- Simp/grind characterization of membership in `pairSupport Q`. -/
@[simp, grind =] theorem mem_pairSupport_iff {α : Type*} {Q : Set (α × α)} {z : α} :
    z ∈ pairSupport Q ↔ z ∈ pairLeft Q ∨ z ∈ pairRight Q := Iff.rfl

/-- Directed arc relation of the auxiliary digraph `D^π(A)`: there is an arc from `e = (x, y)`
to `e' = (x', y')` in `pairSet A Z π` if and only if `e ≠ e'` and `insert y (A \ {x'})` is a
base of `M`. -/
def auxArc {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α) (e e' : α × α) : Prop :=
  e ∈ pairSet A Z π ∧ e' ∈ pairSet A Z π ∧ e ≠ e' ∧ M.IsBase (insert e.2 (A \ {e'.1}))

/-- Unfolded definition of `auxArc`. -/
theorem auxArc_def {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α) (e e' : α × α) :
    auxArc M A Z π e e' ↔
      e ∈ pairSet A Z π ∧ e' ∈ pairSet A Z π ∧ e ≠ e' ∧ M.IsBase (insert e.2 (A \ {e'.1})) :=
  Iff.rfl

/-- Simp/grind characterization of `auxArc`. -/
@[simp, grind =] theorem auxArc_iff {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {e e' : α × α} :
    auxArc M A Z π e e' ↔
      e ∈ pairSet A Z π ∧ e' ∈ pairSet A Z π ∧ e ≠ e' ∧ M.IsBase (insert e.2 (A \ {e'.1})) :=
  Iff.rfl

/-- Directed reachability in the auxiliary digraph `D^π(A)` restricted to vertices of
`pairSet A Z π`. -/
def AuxReachable {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α) (e e' : α × α) : Prop :=
  e ∈ pairSet A Z π ∧ e' ∈ pairSet A Z π ∧ Relation.ReflTransGen (auxArc M A Z π) e e'

/-- Unfolded definition of `AuxReachable`. -/
theorem auxReachable_def {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α)
    (e e' : α × α) :
    AuxReachable M A Z π e e' ↔
      e ∈ pairSet A Z π ∧ e' ∈ pairSet A Z π ∧ Relation.ReflTransGen (auxArc M A Z π) e e' :=
  Iff.rfl

/-- Mutual reachability in the auxiliary digraph `D^π(A)`. -/
def AuxMutuallyReachable {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α)
    (e e' : α × α) : Prop :=
  AuxReachable M A Z π e e' ∧ AuxReachable M A Z π e' e

/-- Unfolded definition of `AuxMutuallyReachable`. -/
theorem auxMutuallyReachable_def {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α)
    (e e' : α × α) :
    AuxMutuallyReachable M A Z π e e' ↔
      AuxReachable M A Z π e e' ∧ AuxReachable M A Z π e' e := Iff.rfl

/-- Strongly connected component `Q` of the auxiliary digraph `D^π(A)`. -/
def IsAuxSCC {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α) (Q : Set (α × α)) : Prop :=
  ∃ e ∈ pairSet A Z π, Q = {e' ∈ pairSet A Z π | AuxMutuallyReachable M A Z π e e'}

/-- Unfolded definition of `IsAuxSCC`. -/
theorem isAuxSCC_def {α : Type*} (M : Matroid α) (A Z : Set α) (π : α → α) (Q : Set (α × α)) :
    IsAuxSCC M A Z π Q ↔
      ∃ e ∈ pairSet A Z π, Q = {e' ∈ pairSet A Z π | AuxMutuallyReachable M A Z π e e'} :=
  Iff.rfl

/-- Reflexivity of `AuxReachable` on `pairSet A Z π`. -/
theorem auxReachable_refl {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α} {e : α × α}
    (he : e ∈ pairSet A Z π) : AuxReachable M A Z π e e :=
  ⟨he, he, Relation.ReflTransGen.refl⟩

/-- Transitivity of `AuxReachable`. -/
theorem AuxReachable.trans {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {e₁ e₂ e₃ : α × α} (h₁₂ : AuxReachable M A Z π e₁ e₂)
    (h₂₃ : AuxReachable M A Z π e₂ e₃) : AuxReachable M A Z π e₁ e₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

/-- A single `auxArc` implies `AuxReachable`. -/
theorem AuxReachable.single {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {e₁ e₂ : α × α} (h : auxArc M A Z π e₁ e₂) : AuxReachable M A Z π e₁ e₂ :=
  ⟨h.1, h.2.1, Relation.ReflTransGen.single h⟩

/-- Reflexivity of `AuxMutuallyReachable` on `pairSet A Z π`. -/
theorem auxMutuallyReachable_refl {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {e : α × α} (he : e ∈ pairSet A Z π) : AuxMutuallyReachable M A Z π e e :=
  ⟨auxReachable_refl he, auxReachable_refl he⟩

/-- Symmetry of `AuxMutuallyReachable`. -/
theorem AuxMutuallyReachable.symm {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {e₁ e₂ : α × α} (h : AuxMutuallyReachable M A Z π e₁ e₂) :
    AuxMutuallyReachable M A Z π e₂ e₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `AuxMutuallyReachable`. -/
theorem AuxMutuallyReachable.trans {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {e₁ e₂ e₃ : α × α} (h₁₂ : AuxMutuallyReachable M A Z π e₁ e₂)
    (h₂₃ : AuxMutuallyReachable M A Z π e₂ e₃) : AuxMutuallyReachable M A Z π e₁ e₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Every strongly connected component of `D^π(A)` is nonempty. -/
theorem IsAuxSCC.nonempty {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {Q : Set (α × α)} (hQ : IsAuxSCC M A Z π Q) : Q.Nonempty := by
  obtain ⟨e, he, rfl⟩ := hQ
  exact ⟨e, he, auxMutuallyReachable_refl he⟩

/-- Every strongly connected component of `D^π(A)` is contained in `pairSet A Z π`. -/
theorem IsAuxSCC.subset_pairSet {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {Q : Set (α × α)} (hQ : IsAuxSCC M A Z π Q) : Q ⊆ pairSet A Z π := by
  obtain ⟨_, _, rfl⟩ := hQ
  exact fun _ h ↦ h.1

/-- Any two elements of the same strongly connected component are mutually reachable. -/
theorem IsAuxSCC.mutuallyReachable {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {Q : Set (α × α)} (hQ : IsAuxSCC M A Z π Q) {e₁ e₂ : α × α}
    (he₁ : e₁ ∈ Q) (he₂ : e₂ ∈ Q) : AuxMutuallyReachable M A Z π e₁ e₂ := by
  obtain ⟨e, _, rfl⟩ := hQ
  exact he₁.2.symm.trans he₂.2

/-- If `e ∈ Q` in a strongly connected component `Q` and `e'` is mutually reachable with `e`,
then `e' ∈ Q`. -/
theorem IsAuxSCC.mem_of_mutuallyReachable {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {Q : Set (α × α)} (hQ : IsAuxSCC M A Z π Q) {e e' : α × α} (he : e ∈ Q)
    (hmut : AuxMutuallyReachable M A Z π e e') : e' ∈ Q := by
  obtain ⟨e₀, _, rfl⟩ := hQ
  exact ⟨hmut.1.2.1, he.2.trans hmut⟩

/-- Two strongly connected components of `D^π(A)` are either equal or disjoint. -/
theorem isAuxSCC_eq_or_disjoint {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {Q₁ Q₂ : Set (α × α)} (h₁ : IsAuxSCC M A Z π Q₁) (h₂ : IsAuxSCC M A Z π Q₂) :
    Q₁ = Q₂ ∨ Disjoint Q₁ Q₂ := by
  by_cases hdj : Disjoint Q₁ Q₂
  · exact Or.inr hdj
  · obtain ⟨x, hx₁, hx₂⟩ := not_disjoint_iff.mp hdj
    left
    ext y
    exact ⟨fun hy ↦ h₂.mem_of_mutuallyReachable hx₂ (h₁.mutuallyReachable hx₁ hy),
      fun hy ↦ h₁.mem_of_mutuallyReachable hx₁ (h₂.mutuallyReachable hx₂ hy)⟩

/-- Every element of `pairSet A Z π` belongs to a strongly connected component of `D^π(A)`. -/
theorem exists_isAuxSCC_mem {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    {e : α × α} (he : e ∈ pairSet A Z π) :
    ∃ Q, IsAuxSCC M A Z π Q ∧ e ∈ Q :=
  ⟨{e' ∈ pairSet A Z π | AuxMutuallyReachable M A Z π e e'}, ⟨e, he, rfl⟩,
    he, auxMutuallyReachable_refl he⟩

/-- If `Q ⊆ pairSet A Z π` is a strongly connected component, `pairSupport Q` splits cleanly into
`pairLeft Q` inside `A` and `pairRight Q` outside `A`. -/
theorem pairSupport_inter_eq_pairLeft {α : Type*} {A Z : Set α} {π : α → α}
    (hπ : Set.BijOn π (Z ∩ A) (Z \ A)) {Q : Set (α × α)} (hQ : Q ⊆ pairSet A Z π) :
    pairSupport Q ∩ A = pairLeft Q := by
  ext x
  simp only [mem_inter_iff, mem_pairSupport_iff, mem_pairLeft_iff, mem_pairRight_iff]
  constructor
  · rintro ⟨hx, hxA⟩
    rcases hx with hL | ⟨e, heQ, rfl⟩
    · exact hL
    · obtain ⟨u, hu, rfl⟩ := hQ heQ
      exact absurd hxA (hπ.mapsTo hu).2
  · rintro ⟨e, heQ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hQ heQ
    exact ⟨Or.inl ⟨(u, π u), heQ, rfl⟩, hu.2⟩

/-- Complementary projection identity: `pairSupport Q \ A = pairRight Q`. -/
theorem pairSupport_sdiff_eq_pairRight {α : Type*} {A Z : Set α} {π : α → α}
    (hπ : Set.BijOn π (Z ∩ A) (Z \ A)) {Q : Set (α × α)} (hQ : Q ⊆ pairSet A Z π) :
    pairSupport Q \ A = pairRight Q := by
  ext y
  simp only [mem_sdiff, mem_pairSupport_iff, mem_pairLeft_iff, mem_pairRight_iff]
  constructor
  · rintro ⟨hy, hyA⟩
    rcases hy with ⟨e, heQ, rfl⟩ | hR
    · obtain ⟨u, hu, rfl⟩ := hQ heQ
      exact absurd hu.2 hyA
    · exact hR
  · rintro ⟨e, heQ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hQ heQ
    exact ⟨Or.inr ⟨(u, π u), heQ, rfl⟩, (hπ.mapsTo hu).2⟩

/-- If `hπ : Set.BijOn π (Z ∩ A) (Z \ A)`, then `pairSupport (pairSet A Z π) = Z`. -/
theorem pairSupport_pairSet_eq {α : Type*} {A Z : Set α} {π : α → α}
    (hπ : Set.BijOn π (Z ∩ A) (Z \ A)) :
    pairSupport (pairSet A Z π) = Z := by
  ext z
  simp only [mem_pairSupport_iff, mem_pairLeft_iff, mem_pairRight_iff, mem_pairSet_iff]
  constructor
  · rintro (⟨e, ⟨x, hx, rfl⟩, rfl⟩ | ⟨e, ⟨x, hx, rfl⟩, rfl⟩)
    · exact hx.1
    · exact (hπ.mapsTo hx).1
  · intro hz
    by_cases hzA : z ∈ A
    · exact Or.inl ⟨(z, π z), ⟨z, ⟨hz, hzA⟩, rfl⟩, rfl⟩
    · obtain ⟨x, hx, hxz⟩ := hπ.surjOn ⟨hz, hzA⟩
      exact Or.inr ⟨(x, z), ⟨x, hx, hxz ▸ rfl⟩, rfl⟩

/-- Disjoint subsets `Q₁, Q₂ ⊆ pairSet A Z π` have disjoint `pairSupport`s when `hπ` is a
bijection from `Z ∩ A` to `Z \ A`. -/
theorem disjoint_pairSupport_of_disjoint {α : Type*} {A Z : Set α} {π : α → α}
    (hπ : Set.BijOn π (Z ∩ A) (Z \ A)) {Q₁ Q₂ : Set (α × α)}
    (hQ₁ : Q₁ ⊆ pairSet A Z π) (hQ₂ : Q₂ ⊆ pairSet A Z π) (hdj : Disjoint Q₁ Q₂) :
    Disjoint (pairSupport Q₁) (pairSupport Q₂) := by
  rw [disjoint_left]
  intro z hz₁ hz₂
  by_cases hzA : z ∈ A
  · obtain ⟨e₁, he₁, h₁⟩ := (pairSupport_inter_eq_pairLeft hπ hQ₁ ▸ ⟨hz₁, hzA⟩ : z ∈ pairLeft Q₁)
    obtain ⟨e₂, he₂, h₂⟩ := (pairSupport_inter_eq_pairLeft hπ hQ₂ ▸ ⟨hz₂, hzA⟩ : z ∈ pairLeft Q₂)
    obtain ⟨x₁, hx₁, rfl⟩ := hQ₁ he₁
    obtain ⟨x₂, hx₂, rfl⟩ := hQ₂ he₂
    have hx : x₁ = x₂ := h₁.trans h₂.symm
    subst hx
    exact hdj.le_bot ⟨he₁, he₂⟩
  · obtain ⟨e₁, he₁, h₁⟩ := (pairSupport_sdiff_eq_pairRight hπ hQ₁ ▸ ⟨hz₁, hzA⟩ : z ∈ pairRight Q₁)
    obtain ⟨e₂, he₂, h₂⟩ := (pairSupport_sdiff_eq_pairRight hπ hQ₂ ▸ ⟨hz₂, hzA⟩ : z ∈ pairRight Q₂)
    obtain ⟨x₁, hx₁, rfl⟩ := hQ₁ he₁
    obtain ⟨x₂, hx₂, rfl⟩ := hQ₂ he₂
    have hx : x₁ = x₂ := hπ.injOn hx₁ hx₂ (h₁.trans h₂.symm)
    subst hx
    exact hdj.le_bot ⟨he₁, he₂⟩

/-- If `Q ⊆ pairSet A Z π`, `(pairSupport Q ∩ A).ncard = Q.ncard` and
`(pairSupport Q \ A).ncard = Q.ncard`. -/
theorem pairSupport_ncard_inter_eq_sdiff {α : Type*} {A Z : Set α} {π : α → α}
    (hπ : Set.BijOn π (Z ∩ A) (Z \ A)) {Q : Set (α × α)} (hQ : Q ⊆ pairSet A Z π) :
    (pairSupport Q ∩ A).ncard = Q.ncard ∧ (pairSupport Q \ A).ncard = Q.ncard := by
  rw [pairSupport_inter_eq_pairLeft hπ hQ, pairSupport_sdiff_eq_pairRight hπ hQ]
  have hinjL : InjOn Prod.fst Q := fun e₁ he₁ e₂ he₂ heq ↦ by
    obtain ⟨x₁, hx₁, rfl⟩ := hQ he₁
    obtain ⟨x₂, hx₂, rfl⟩ := hQ he₂
    have hx : x₁ = x₂ := heq
    subst hx; rfl
  have hinjR : InjOn Prod.snd Q := fun e₁ he₁ e₂ he₂ heq ↦ by
    obtain ⟨x₁, hx₁, rfl⟩ := hQ he₁
    obtain ⟨x₂, hx₂, rfl⟩ := hQ he₂
    have hx : x₁ = x₂ := hπ.injOn hx₁ hx₂ heq
    subst hx; rfl
  exact ⟨hinjL.ncard_image, hinjR.ncard_image⟩

/-- Existence of a sink strongly connected component in any nonempty finite auxiliary digraph
`D^π(A)`. -/
theorem exists_sink_isAuxSCC {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    (hPfin : (pairSet A Z π).Finite) (hPne : (pairSet A Z π).Nonempty) :
    ∃ Q, IsAuxSCC M A Z π Q ∧ ∀ e ∈ Q, ∀ e' ∈ pairSet A Z π \ Q, ¬ auxArc M A Z π e e' := by
  classical
  let reachSet : α × α → Finset (α × α) := fun e ↦
    hPfin.toFinset.filter (fun e' ↦ AuxReachable M A Z π e e')
  obtain ⟨e₀, he₀_mem, hmin⟩ :=
    Finset.exists_min_image hPfin.toFinset (fun e ↦ (reachSet e).card)
      ⟨hPne.some, hPfin.mem_toFinset.mpr hPne.some_mem⟩
  have he₀ : e₀ ∈ pairSet A Z π := hPfin.mem_toFinset.mp he₀_mem
  let Q : Set (α × α) := {e' ∈ pairSet A Z π | AuxMutuallyReachable M A Z π e₀ e'}
  refine ⟨Q, ⟨e₀, he₀, rfl⟩, fun e heQ e' he' harc ↦ ?_⟩
  have he_reach : AuxReachable M A Z π e₀ e := heQ.2.1
  have he'_reach : AuxReachable M A Z π e₀ e' := he_reach.trans (AuxReachable.single harc)
  have he'_not_reach : ¬ AuxReachable M A Z π e' e₀ := fun hback ↦
    he'.2 ⟨he'.1, he'_reach, hback⟩
  have hssub : reachSet e' ⊂ reachSet e₀ := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e₀, ?_, ?_⟩
      · simp only [reachSet, Finset.mem_filter, Finite.mem_toFinset]
        exact ⟨he₀, auxReachable_refl he₀⟩
      · simp [reachSet, he'_not_reach]
    · intro x hx
      simp only [reachSet, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, he'_reach.trans hx.2⟩
  have hlt : (reachSet e').card < (reachSet e₀).card := Finset.card_lt_card hssub
  have hle := hmin e' (hPfin.mem_toFinset.mpr he'.1)
  omega

/-- If `U ⊆ pairSet A Z π` is a union of strongly connected components of `D^π(A)` and
`Z' := pairSupport U`, then `π` restricts to a bijection `Set.BijOn π (Z' ∩ A) (Z' \ A)`,
`pairSet A Z' π = U`, and the strongly connected components of `(M, A, Z', π)` are precisely the
strongly connected components `Q` of `(M, A, Z, π)` contained in `U`. -/
theorem auxSCC_restrict_union {α : Type*} {M : Matroid α} {A Z : Set α} {π : α → α}
    (hπ : Set.BijOn π (Z ∩ A) (Z \ A)) {U : Set (α × α)} (hU : U ⊆ pairSet A Z π)
    (hclosed : ∀ e ∈ U, ∀ e' ∈ pairSet A Z π, AuxMutuallyReachable M A Z π e e' → e' ∈ U) :
    Set.BijOn π (pairSupport U ∩ A) (pairSupport U \ A) ∧
      pairSet A (pairSupport U) π = U ∧
      ∀ Q, IsAuxSCC M A (pairSupport U) π Q ↔ IsAuxSCC M A Z π Q ∧ Q ⊆ U := by
  have hleft : pairSupport U ∩ A = pairLeft U := pairSupport_inter_eq_pairLeft hπ hU
  have hright : pairSupport U \ A = pairRight U := pairSupport_sdiff_eq_pairRight hπ hU
  have hBij : Set.BijOn π (pairSupport U ∩ A) (pairSupport U \ A) := by
    rw [hleft, hright]
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨e, heU, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hU heU
      exact ⟨(u, π u), heU, rfl⟩
    · rintro x₁ ⟨e₁, he₁, rfl⟩ x₂ ⟨e₂, he₂, rfl⟩ heq
      obtain ⟨u₁, hu₁, rfl⟩ := hU he₁
      obtain ⟨u₂, hu₂, rfl⟩ := hU he₂
      exact hπ.injOn hu₁ hu₂ heq
    · rintro y ⟨e, heU, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hU heU
      exact ⟨u, ⟨(u, π u), heU, rfl⟩, rfl⟩
  have hpair_eq : pairSet A (pairSupport U) π = U := by
    ext e
    simp only [mem_pairSet_iff, hleft, mem_pairLeft_iff]
    constructor
    · rintro ⟨x, ⟨e', he'U, rfl⟩, rfl⟩
      obtain ⟨u, _, rfl⟩ := hU he'U
      exact he'U
    · intro heU
      obtain ⟨u, _, rfl⟩ := hU heU
      exact ⟨u, ⟨(u, π u), heU, rfl⟩, rfl⟩
  have harc_iff : ∀ {e₁ e₂ : α × α}, e₁ ∈ U → e₂ ∈ U →
      (auxArc M A (pairSupport U) π e₁ e₂ ↔ auxArc M A Z π e₁ e₂) := by
    intro e₁ e₂ he₁ he₂
    simp only [auxArc_iff, hpair_eq]
    exact ⟨fun ⟨_, _, hne, hb⟩ ↦ ⟨hU he₁, hU he₂, hne, hb⟩,
      fun ⟨_, _, hne, hb⟩ ↦ ⟨he₁, he₂, hne, hb⟩⟩
  have hreach_U : ∀ {a b : α × α}, Relation.ReflTransGen (auxArc M A (pairSupport U) π) a b →
      Relation.ReflTransGen (auxArc M A Z π) a b := fun hab ↦ by
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact ih.tail ((harc_iff (hpair_eq ▸ hbc.1) (hpair_eq ▸ hbc.2.1)).mp hbc)
  have hreach_cycle : ∀ {e₁ e₂ : α × α}, e₁ ∈ U →
      AuxMutuallyReachable M A Z π e₁ e₂ → AuxReachable M A (pairSupport U) π e₁ e₂ := by
    intro e₁ e₂ he₁ hmut
    have he₂ : e₂ ∈ U := hclosed e₁ he₁ e₂ hmut.1.2.1 hmut
    refine ⟨hpair_eq.symm ▸ he₁, hpair_eq.symm ▸ he₂, ?_⟩
    have hstep : ∀ {a b : α × α}, Relation.ReflTransGen (auxArc M A Z π) a b →
        AuxReachable M A Z π e₁ a → AuxReachable M A Z π b e₁ →
        Relation.ReflTransGen (auxArc M A (pairSupport U) π) a b := by
      intro a b hab
      induction hab with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | @tail b c hab hbc ih =>
        intro ha_from hc_to
        have hb_from : AuxReachable M A Z π e₁ b :=
          ha_from.trans ⟨ha_from.2.1, hbc.1, hab⟩
        have hb_to : AuxReachable M A Z π b e₁ := (AuxReachable.single hbc).trans hc_to
        have hbU : b ∈ U := hclosed e₁ he₁ b hbc.1 ⟨hb_from, hb_to⟩
        have hcU : c ∈ U :=
          hclosed e₁ he₁ c hbc.2.1 ⟨hb_from.trans (AuxReachable.single hbc), hc_to⟩
        exact (ih ha_from hb_to).tail ((harc_iff hbU hcU).mpr hbc)
    exact hstep hmut.1.2.2 (auxReachable_refl (hU he₁)) hmut.2
  have hmut_iff : ∀ {e₁ e₂ : α × α}, e₁ ∈ U →
      (AuxMutuallyReachable M A (pairSupport U) π e₁ e₂ ↔
        e₂ ∈ U ∧ AuxMutuallyReachable M A Z π e₁ e₂) := by
    intro e₁ e₂ he₁
    constructor
    · rintro ⟨h₁₂, h₂₁⟩
      have he₂ : e₂ ∈ U := hpair_eq ▸ h₁₂.2.1
      exact ⟨he₂, ⟨hU he₁, hU he₂, hreach_U h₁₂.2.2⟩, ⟨hU he₂, hU he₁, hreach_U h₂₁.2.2⟩⟩
    · rintro ⟨he₂, hmut⟩
      exact ⟨hreach_cycle he₁ hmut, hreach_cycle he₂ hmut.symm⟩
  refine ⟨hBij, hpair_eq, fun Q ↦ ?_⟩
  constructor
  · rintro ⟨e, he, rfl⟩
    have heU : e ∈ U := hpair_eq ▸ he
    refine ⟨⟨e, hU heU, ?_⟩, ?_⟩
    · ext e'
      simp only [mem_ofPred_eq, hpair_eq]
      exact ⟨fun ⟨he'U, hmut⟩ ↦ ⟨hU he'U, (hmut_iff heU).mp hmut |>.2⟩,
        fun ⟨he'P, hmut⟩ ↦ let he'U := hclosed e heU e' he'P hmut
          ⟨he'U, (hmut_iff heU).mpr ⟨he'U, hmut⟩⟩⟩
    · intro e' ⟨he'U, _⟩; exact hpair_eq ▸ he'U
  · rintro ⟨⟨e, heP, rfl⟩, hQU⟩
    have heU : e ∈ U := hQU ⟨heP, auxMutuallyReachable_refl heP⟩
    refine ⟨e, hpair_eq.symm ▸ heU, ?_⟩
    ext e'
    simp only [mem_ofPred_eq, hpair_eq]
    exact ⟨fun ⟨he'P, hmut⟩ ↦ ⟨hQU ⟨he'P, hmut⟩, (hmut_iff heU).mpr ⟨hQU ⟨he'P, hmut⟩, hmut⟩⟩,
      fun ⟨he'U, hmut⟩ ↦ ⟨hU he'U, (hmut_iff heU).mp hmut |>.2⟩⟩

/-- **Strongly connected component factorization**: for any base `A` of a finite
matroid `M`, subset `Z : Set α`, and bijection `π` from `Z ∩ A` onto `Z \ A`, `Z` is
exchangeable for `A` if and only if `pairSupport Q` is exchangeable for `A` for every strongly
connected component `Q` of `D^π(A)`. -/
theorem isExchangeable_iff_forall_isAuxSCC {α : Type*} {M : Matroid α} [M.Finite]
    {A Z : Set α} {π : α → α} (hA : M.IsBase A) (hπ : Set.BijOn π (Z ∩ A) (Z \ A)) :
    IsExchangeable M A Z ↔
      ∀ Q, IsAuxSCC M A Z π Q → IsExchangeable M A (pairSupport Q) := by
  classical
  have hcard_rec : ∀ n : ℕ, ∀ Z : Set α, Set.BijOn π (Z ∩ A) (Z \ A) →
      (pairSet A Z π).Finite → (pairSet A Z π).ncard ≤ n →
      (IsExchangeable M A Z ↔
        ∀ Q, IsAuxSCC M A Z π Q → IsExchangeable M A (pairSupport Q)) := by
    intro n
    induction n with
    | zero =>
      intro Z hπZ hPfin hn
      have hP0 : pairSet A Z π = ∅ := (ncard_eq_zero hPfin).mp (Nat.eq_zero_of_le_zero hn)
      have hZ0 : Z = ∅ := by
        rw [← pairSupport_pairSet_eq hπZ, hP0]
        ext z; simp
      subst hZ0
      simp only [isExchangeable_empty hA, true_iff]
      intro Q hQ
      obtain ⟨e, he, _⟩ := hQ
      rw [hP0] at he
      exact he.elim
    | succ n ih =>
      intro Z hπZ hPfin hn
      by_cases hPne : (pairSet A Z π).Nonempty
      · obtain ⟨Q, hQ, hQsink⟩ := exists_sink_isAuxSCC (M := M) hPfin hPne
        let P' : Set (α × α) := pairSet A Z π \ Q
        have hP'_sub : P' ⊆ pairSet A Z π := sdiff_subset
        have hQ_sub : Q ⊆ pairSet A Z π := hQ.subset_pairSet
        have hP'_closed : ∀ e ∈ P', ∀ e' ∈ pairSet A Z π,
            AuxMutuallyReachable M A Z π e e' → e' ∈ P' := by
          intro e he e' he'P hmut
          refine ⟨he'P, fun he'Q ↦ he.2 (hQ.mem_of_mutuallyReachable he'Q hmut.symm)⟩
        obtain ⟨hπ', hpair', hSCC'⟩ := auxSCC_restrict_union hπZ hP'_sub hP'_closed
        let Z₁ : Set α := pairSupport P'
        let Z₂ : Set α := pairSupport Q
        have hdisj : Disjoint Z₁ Z₂ :=
          disjoint_pairSupport_of_disjoint hπZ hP'_sub hQ_sub disjoint_sdiff_self_left
        have hU_eq : Z₁ ∪ Z₂ = Z := by
          rw [← pairSupport_pairSet_eq hπZ]
          ext z
          simp only [Z₁, Z₂, P', mem_union, mem_pairSupport_iff, mem_pairLeft_iff,
            mem_pairRight_iff, mem_sdiff]
          constructor
          · rintro ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩))
            · exact Or.inl ⟨e, he.1, rfl⟩
            · exact Or.inr ⟨e, he.1, rfl⟩
            · exact Or.inl ⟨e, hQ_sub he, rfl⟩
            · exact Or.inr ⟨e, hQ_sub he, rfl⟩
          · rintro (⟨e, heP, rfl⟩ | ⟨e, heP, rfl⟩)
            · exact (em (e ∈ Q)).elim (fun heQ ↦ Or.inr (Or.inl ⟨e, heQ, rfl⟩))
                (fun heQ ↦ Or.inl (Or.inl ⟨e, ⟨heP, heQ⟩, rfl⟩))
            · exact (em (e ∈ Q)).elim (fun heQ ↦ Or.inr (Or.inr ⟨e, heQ, rfl⟩))
                (fun heQ ↦ Or.inl (Or.inr ⟨e, ⟨heP, heQ⟩, rfl⟩))
        have hbal : (Z₁ ∩ A).ncard = (Z₁ \ A).ncard := by
          have hcard := pairSupport_ncard_inter_eq_sdiff hπZ hP'_sub
          exact hcard.1.trans hcard.2.symm
        have hno : ∀ x ∈ Z₁ ∩ A, ∀ y ∈ Z₂ \ A, ¬ M.IsBase (insert y (A \ {x})) := by
          intro x hx y hy hbase
          rw [pairSupport_inter_eq_pairLeft hπZ hP'_sub] at hx
          rw [pairSupport_sdiff_eq_pairRight hπZ hQ_sub] at hy
          obtain ⟨e', he'P', rfl⟩ := hx
          obtain ⟨e, heQ, rfl⟩ := hy
          have hne : e ≠ e' := fun h ↦ he'P'.2 (h ▸ heQ)
          exact hQsink e heQ e' he'P' ⟨hQ_sub heQ, he'P'.1, hne, hbase⟩
        have hsplit : IsExchangeable M A Z ↔
            IsExchangeable M A Z₁ ∧ IsExchangeable M A Z₂ := by
          rw [← hU_eq]
          exact isExchangeable_union_iff hA hdisj hbal hno
        have hP'_fin : (pairSet A Z₁ π).Finite := by rw [hpair']; exact hPfin.subset hP'_sub
        have hP'_lt : (pairSet A Z₁ π).ncard < (pairSet A Z π).ncard := by
          rw [hpair']
          obtain ⟨e₀, he₀⟩ := hQ.nonempty
          exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hP'_sub, fun h_eq ↦ by
            have : e₀ ∈ P' := h_eq.symm ▸ hQ_sub he₀
            exact this.2 he₀⟩) hPfin
        have hih := ih Z₁ hπ' hP'_fin (by omega)
        rw [hsplit, hih]
        constructor
        · rintro ⟨h₁, h₂⟩ Q' hQ'
          rcases isAuxSCC_eq_or_disjoint hQ' hQ with rfl | hdj
          · exact h₂
          · have hQ'_sub_P' : Q' ⊆ P' := fun e he ↦ ⟨hQ'.subset_pairSet he, fun heQ ↦
              hdj.le_bot ⟨he, heQ⟩⟩
            exact h₁ Q' ((hSCC' Q').mpr ⟨hQ', hQ'_sub_P'⟩)
        · intro hall
          refine ⟨fun Q' hQ' ↦ ?_, hall Q hQ⟩
          exact hall Q' ((hSCC' Q').mp hQ').1
      · have hP0 : pairSet A Z π = ∅ := Set.not_nonempty_iff_eq_empty.mp hPne
        have hZ0 : Z = ∅ := by
          rw [← pairSupport_pairSet_eq hπZ, hP0]
          ext z; simp
        subst hZ0
        simp only [isExchangeable_empty hA, true_iff]
        intro Q hQ
        obtain ⟨e, he, _⟩ := hQ
        rw [hP0] at he
        exact he.elim
  have hZ_sub_A : (Z ∩ A).Finite := hA.finite.inter_of_right Z
  have hPfin : (pairSet A Z π).Finite := by
    have himg : pairSet A Z π = (fun x ↦ (x, π x)) '' (Z ∩ A) := by
      ext e; simp only [mem_pairSet_iff, mem_image]; tauto
    rw [himg]
    exact hZ_sub_A.image _
  exact hcard_rec (pairSet A Z π).ncard Z hπ hPfin le_rfl

end Papers.arxiv_2610_32798
