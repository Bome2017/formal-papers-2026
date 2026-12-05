module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Alejandro B.
   Galván, Michaela A. Polley, David Shuster, "Enumerating separable derangements",
   arXiv:2608.27583, https://arxiv.org/abs/2608.27583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27583.Defs

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Unique Decompositions, Diagonal Generating Function System, and Explicit Recurrences

Formalization of the structural decompositions, generating function systems, and explicit
counting recurrences for separable permutations and their occupied and empty diagonals from
Robert Dougherty-Bliss, Alejandro B. Galván, Michaela A. Polley, and David Shuster,
*Enumerating separable derangements* (`arXiv:2608.27583`):

- Unique sum and skew-sum decompositions of separable permutations (`existsUnique_sum_decomp`,
  `existsUnique_skew_decomp`) and the background 1D recurrences and OGF system (`sumSepCount_rec`,
  `skewSepCount_rec`, `sepCount_rec`, `ogf_system`).
- Diagonal shift and disjointness identities for skew sums and inclusion-exclusion identities for
  direct sums, yielding the bivariate DGF system (`dgf_system`) in
  `PowerSeries (LaurentPolynomial ℤ)`.
- Explicit bivariate recurrences (`sepDiagCount_rec`, `sumSepDiagCount_rec`,
  `skewSepDiagCount_rec`) and the empty-diagonal reformulation (`emptyDiagCount`,
  `emptySepDiagCount`, `emptySumSepDiagCount`, `emptySkewSepDiagCount`,
  `emptySumSepDiagCount_rec`, `emptySkewSepDiagCount_rec`) avoiding inclusion-exclusion.

## Source correspondence

- Section 2 (`\label{sec:background}`, `\label{fig:decomposition}`,
  `\label{background-system}`): `existsUnique_sum_decomp`, `existsUnique_skew_decomp`,
  `ogf_system`.
- Section 4 (`\label{sec:sepder-gf}`, `\label{eq:separable}`, `\label{eq:skew-sum}`,
  `\label{eq:sum}`, `\label{system}`): `dgf_system` and diagonal decomposition lemmas.
- Section 5 (`\label{sec:recurrences}`, `\label{recurrences}`, and Section 5.1):
  `sumSepCount_rec`, `skewSepCount_rec`, `sepCount_rec`, `sepDiagCount_rec`,
  `sumSepDiagCount_rec`, `skewSepDiagCount_rec`, `emptyDiagCount`, `emptySepDiagCount`,
  `emptySumSepDiagCount`, `emptySkewSepDiagCount`, `emptySumSepDiagCount_rec`,
  `emptySkewSepDiagCount_rec`.
-/

public section

namespace Papers.arxiv_2608_27583

open PatternPerm

/-! ### Unique decompositions of separable permutations -/

section UniqueDecompositions

/-- Three-way structural partition: every separable permutation is `1`, sum-reducible, or
skew-sum-reducible. -/
theorem separable_eq_perm1_or_isSumReducible_or_isSkewReducible {σ : PatternPerm}
    (hsep : σ.IsSeparablePerm) :
    σ = perm1 ∨ σ.IsSumReducible ∨ σ.IsSkewReducible := by
  by_cases h1 : σ.size = 1
  · exact Or.inl (eq_perm1_of_size_eq_one h1)
  · exact Or.inr (isSumReducible_or_isSkewReducible_of_isSeparablePerm hsep
      (by have := σ.size_pos; omega))

/-- Every sum-decomposable separable permutation `σ` decomposes uniquely as `ρ ⊕ τ` where
`τ` is separable and either `ρ = 1` or `ρ` is skew-sum-decomposable separable. -/
theorem existsUnique_sum_decomp {σ : PatternPerm}
    (hsep : σ.IsSeparablePerm) (hsum : σ.IsSumReducible) :
    ∃! p : PatternPerm × PatternPerm,
      (p.1 = perm1 ∨ (p.1.IsSeparablePerm ∧ p.1.IsSkewReducible)) ∧
        p.2.IsSeparablePerm ∧ σ = p.1.directSum p.2 := by
  let q := sumFirstSplitEquiv ⟨σ, hsum⟩
  have hqeq : q.1.1.directSum q.1.2 = σ := directSum_sumFirstSplitEquiv ⟨σ, hsum⟩
  obtain ⟨hq1sep, hq2sep⟩ := (isSeparablePerm_directSum_iff q.1.1 q.1.2).mp (hqeq.symm ▸ hsep)
  have hq1_or : q.1.1 = perm1 ∨ q.1.1.IsSkewReducible :=
    (isSumIrreducible_iff_eq_perm1_or_isSkewReducible_of_isSeparablePerm hq1sep).mp q.2
  refine ⟨q.1, ⟨hq1_or.imp id (fun h ↦ ⟨hq1sep, h⟩), hq2sep, hqeq.symm⟩, fun p hp ↦ ?_⟩
  rcases hp with ⟨hp1, _, hσ⟩
  have hp1sep : p.1.IsSeparablePerm := by
    rcases hp1 with hp1 | h
    · rw [hp1]; exact isSeparablePerm_increasingPerm 1 (by decide)
    · exact h.1
  have hp1irr : p.1.IsSumIrreducible :=
    (isSumIrreducible_iff_eq_perm1_or_isSkewReducible_of_isSeparablePerm hp1sep).mpr
      (hp1.imp id And.right)
  have hsub : (⟨p.1.directSum p.2, isSumReducible_directSum p.1 p.2⟩ :
      {π : PatternPerm // π.IsSumReducible}) = ⟨σ, hsum⟩ := Subtype.ext hσ.symm
  have hsplit := congrArg (fun x ↦ (sumFirstSplitEquiv x).1) hsub
  rw [sumFirstSplitEquiv_directSum hp1irr] at hsplit
  exact hsplit

/-- Every skew-sum-decomposable separable permutation `σ` decomposes uniquely as `ρ ⊖ τ` where
`τ` is separable and either `ρ = 1` or `ρ` is sum-decomposable separable. -/
theorem existsUnique_skew_decomp {σ : PatternPerm}
    (hsep : σ.IsSeparablePerm) (hskew : σ.IsSkewReducible) :
    ∃! p : PatternPerm × PatternPerm,
      (p.1 = perm1 ∨ (p.1.IsSeparablePerm ∧ p.1.IsSumReducible)) ∧
        p.2.IsSeparablePerm ∧ σ = p.1.skewSum p.2 := by
  let q := skewFirstSplitEquiv ⟨σ, hskew⟩
  have hqeq : q.1.1.skewSum q.1.2 = σ := skewSum_skewFirstSplitEquiv ⟨σ, hskew⟩
  obtain ⟨hq1sep, hq2sep⟩ := (isSeparablePerm_skewSum_iff q.1.1 q.1.2).mp (hqeq.symm ▸ hsep)
  have hq1_or : q.1.1 = perm1 ∨ q.1.1.IsSumReducible :=
    (isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm hq1sep).mp q.2
  refine ⟨q.1, ⟨hq1_or.imp id (fun h ↦ ⟨hq1sep, h⟩), hq2sep, hqeq.symm⟩, fun p hp ↦ ?_⟩
  rcases hp with ⟨hp1, _, hσ⟩
  have hp1sep : p.1.IsSeparablePerm := by
    rcases hp1 with hp1 | h
    · rw [hp1]; exact isSeparablePerm_increasingPerm 1 (by decide)
    · exact h.1
  have hp1irr : p.1.IsSkewIrreducible :=
    (isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm hp1sep).mpr
      (hp1.imp id And.right)
  have hsub : (⟨p.1.skewSum p.2, isSkewReducible_skewSum p.1 p.2⟩ :
      {π : PatternPerm // π.IsSkewReducible}) = ⟨σ, hskew⟩ := Subtype.ext hσ.symm
  have hsplit := congrArg (fun x ↦ (skewFirstSplitEquiv x).1) hsub
  rw [skewFirstSplitEquiv_skewSum hp1irr] at hsplit
  exact hsplit

end UniqueDecompositions

/-! ### Skew-irreducible finsets and filtered decomposition bijections -/

section DecompositionBijections

/-- The finset of skew-irreducible separable permutations of size `n`. -/
def skewIrrSepPermsOfSize (n : ℕ) : Finset PatternPerm :=
  (separablePermsOfSize n).filter IsSkewIrreducible

theorem skewIrrSepPermsOfSize_def (n : ℕ) :
    skewIrrSepPermsOfSize n = (separablePermsOfSize n).filter IsSkewIrreducible := by rfl

@[simp, grind =] theorem mem_skewIrrSepPermsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ skewIrrSepPermsOfSize n ↔ π.size = n ∧ π.IsSeparablePerm ∧ π.IsSkewIrreducible := by
  rw [skewIrrSepPermsOfSize_def, Finset.mem_filter, mem_separablePermsOfSize, and_assoc]

@[simp] theorem skewIrrSepPermsOfSize_zero : skewIrrSepPermsOfSize 0 = ∅ := by
  simp [skewIrrSepPermsOfSize_def]

@[simp] theorem skewIrrSepPermsOfSize_one : skewIrrSepPermsOfSize 1 = {perm1} := by
  ext π
  simp only [skewIrrSepPermsOfSize_def, Finset.mem_filter, separablePermsOfSize_one,
    Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ isSkewIrreducible_perm1⟩⟩

/-- For `n ≥ 2`, skew-irreducible separable permutations coincide with sum-reducible separable
permutations. -/
theorem skewIrrSepPermsOfSize_eq_red {n : ℕ} (hn : 2 ≤ n) :
    skewIrrSepPermsOfSize n = redSeparablePermsOfSize n := by
  ext π
  simp only [mem_skewIrrSepPermsOfSize, mem_redSeparablePermsOfSize]
  constructor
  · rintro ⟨hsz, hsep, hirr⟩
    have hne : π ≠ perm1 := fun heq ↦ by rw [heq, size_perm1] at hsz; omega
    have hcases :=
      (isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm hsep).mp hirr
    exact ⟨hsz, hsep, hcases.resolve_left hne⟩
  · rintro ⟨hsz, hsep, hred⟩
    exact ⟨hsz, hsep,
      (isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm hsep).mpr
        (Or.inr hred)⟩

/-- Filtered cardinality decomposition for sum-decomposable separable permutations via
`sumFirstSplitEquiv`. -/
theorem card_redSeparablePermsOfSize_filter (n : ℕ) (P : PatternPerm → Prop) [DecidablePred P] :
    ((redSeparablePermsOfSize n).filter P).card =
      ∑ i ∈ Finset.Ico 1 n,
        ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ P (p.1.directSum p.2)).card := by
  let T := (Finset.Ico 1 n).sigma fun i ↦
    (irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
      fun p ↦ P (p.1.directSum p.2)
  have hT : T.card = ∑ i ∈ Finset.Ico 1 n,
      ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
        fun p ↦ P (p.1.directSum p.2)).card := Finset.card_sigma _ _
  rw [← hT]
  symm
  refine Finset.card_bij (fun p _ ↦ p.2.1.directSum p.2.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun π hπ ↦ ?_)
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
      mem_irrSeparablePermsOfSize, mem_separablePermsOfSize] at hp
    rcases hp with ⟨⟨hi1, hin⟩, ⟨⟨hσsz, hσsep, _⟩, ⟨hτsz, hτsep⟩⟩, hP⟩
    exact Finset.mem_filter.mpr ⟨mem_redSeparablePermsOfSize.mpr
      ⟨by rw [size_directSum, hσsz, hτsz]; omega,
        (isSeparablePerm_directSum_iff _ _).mpr ⟨hσsep, hτsep⟩,
        isSumReducible_directSum _ _⟩, hP⟩
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
      mem_irrSeparablePermsOfSize, mem_separablePermsOfSize] at hp₁ hp₂
    rcases p₁ with ⟨i₁, σ₁, τ₁⟩
    rcases p₂ with ⟨i₂, σ₂, τ₂⟩
    have hsub : (⟨σ₁.directSum τ₁, isSumReducible_directSum σ₁ τ₁⟩ :
        {π : PatternPerm // π.IsSumReducible}) =
        ⟨σ₂.directSum τ₂, isSumReducible_directSum σ₂ τ₂⟩ := Subtype.ext heq
    have hsplit := congrArg (fun x ↦ (sumFirstSplitEquiv x).1) hsub
    rw [sumFirstSplitEquiv_directSum hp₁.2.1.1.2.2,
      sumFirstSplitEquiv_directSum hp₂.2.1.1.2.2] at hsplit
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hsplit
    dsimp only at h1 h2
    subst h1; subst h2
    have hi : i₁ = i₂ := hp₁.2.1.1.1.symm.trans hp₂.2.1.1.1
    subst hi; rfl
  · obtain ⟨hmem, hP⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hmem
    let q := sumFirstSplitEquiv ⟨π, hred⟩
    have heq : q.1.1.directSum q.1.2 = π := directSum_sumFirstSplitEquiv ⟨π, hred⟩
    have htot : q.1.1.size + q.1.2.size = n := by rw [← size_directSum, heq, hsz]
    obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_directSum_iff q.1.1 q.1.2).mp (heq.symm ▸ hsep)
    refine ⟨⟨q.1.1.size, q.1.1, q.1.2⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Ico.mpr ⟨q.1.1.size_pos, by dsimp only; have := q.1.2.size_pos; omega⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
         ⟨mem_irrSeparablePermsOfSize.mpr ⟨rfl, hσsep, q.2⟩,
          mem_separablePermsOfSize.mpr ⟨by dsimp only; omega, hτsep⟩⟩,
         by dsimp only; rwa [heq]⟩⟩, heq⟩

/-- Filtered cardinality decomposition for skew-sum-decomposable separable permutations via
`skewFirstSplitEquiv`. -/
theorem card_skewSepPermsOfSize_filter (n : ℕ) (P : PatternPerm → Prop) [DecidablePred P] :
    ((skewSepPermsOfSize n).filter P).card =
      ∑ i ∈ Finset.Ico 1 n,
        ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ P (p.1.skewSum p.2)).card := by
  let T := (Finset.Ico 1 n).sigma fun i ↦
    (skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
      fun p ↦ P (p.1.skewSum p.2)
  have hT : T.card = ∑ i ∈ Finset.Ico 1 n,
      ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
        fun p ↦ P (p.1.skewSum p.2)).card := Finset.card_sigma _ _
  rw [← hT]
  symm
  refine Finset.card_bij (fun p _ ↦ p.2.1.skewSum p.2.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun π hπ ↦ ?_)
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
      mem_skewIrrSepPermsOfSize, mem_separablePermsOfSize] at hp
    rcases hp with ⟨⟨hi1, hin⟩, ⟨⟨hσsz, hσsep, _⟩, ⟨hτsz, hτsep⟩⟩, hP⟩
    exact Finset.mem_filter.mpr ⟨mem_skewSepPermsOfSize.mpr
      ⟨by rw [size_skewSum, hσsz, hτsz]; omega,
        (isSeparablePerm_skewSum_iff _ _).mpr ⟨hσsep, hτsep⟩,
        isSkewReducible_skewSum _ _⟩, hP⟩
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
      mem_skewIrrSepPermsOfSize, mem_separablePermsOfSize] at hp₁ hp₂
    rcases p₁ with ⟨i₁, σ₁, τ₁⟩
    rcases p₂ with ⟨i₂, σ₂, τ₂⟩
    have hsub : (⟨σ₁.skewSum τ₁, isSkewReducible_skewSum σ₁ τ₁⟩ :
        {π : PatternPerm // π.IsSkewReducible}) =
        ⟨σ₂.skewSum τ₂, isSkewReducible_skewSum σ₂ τ₂⟩ := Subtype.ext heq
    have hsplit := congrArg (fun x ↦ (skewFirstSplitEquiv x).1) hsub
    rw [skewFirstSplitEquiv_skewSum hp₁.2.1.1.2.2,
      skewFirstSplitEquiv_skewSum hp₂.2.1.1.2.2] at hsplit
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hsplit
    dsimp only at h1 h2
    subst h1; subst h2
    have hi : i₁ = i₂ := hp₁.2.1.1.1.symm.trans hp₂.2.1.1.1
    subst hi; rfl
  · obtain ⟨hmem, hP⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hsz, hsep, hskew⟩ := mem_skewSepPermsOfSize.mp hmem
    let q := skewFirstSplitEquiv ⟨π, hskew⟩
    have heq : q.1.1.skewSum q.1.2 = π := skewSum_skewFirstSplitEquiv ⟨π, hskew⟩
    have htot : q.1.1.size + q.1.2.size = n := by rw [← size_skewSum, heq, hsz]
    obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_skewSum_iff q.1.1 q.1.2).mp (heq.symm ▸ hsep)
    refine ⟨⟨q.1.1.size, q.1.1, q.1.2⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Ico.mpr ⟨q.1.1.size_pos, by dsimp only; have := q.1.2.size_pos; omega⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
         ⟨mem_skewIrrSepPermsOfSize.mpr ⟨rfl, hσsep, q.2⟩,
          mem_separablePermsOfSize.mpr ⟨by dsimp only; omega, hτsep⟩⟩,
         by dsimp only; rwa [heq]⟩⟩, heq⟩

private lemma card_irrSeparablePermsOfSize {i : ℕ} (hi : 1 ≤ i) :
    (irrSeparablePermsOfSize i).card = (if i = 1 then 1 else 0) + skewSepCount i := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, skewSepCount_def,
      skewSepPermsOfSize_eq_irr hi2]

private lemma card_skewIrrSepPermsOfSize {i : ℕ} (hi : 1 ≤ i) :
    (skewIrrSepPermsOfSize i).card = (if i = 1 then 1 else 0) + sumSepCount i := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, sumSepCount_def,
      skewIrrSepPermsOfSize_eq_red hi2]

private lemma card_irrSeparablePermsOfSize_filter_diag {i : ℕ} (hi : 1 ≤ i) (k : ℤ) :
    ((irrSeparablePermsOfSize i).filter fun π ↦ HasOccupiedDiag π k).card =
      (if i = 1 ∧ k = 0 then 1 else 0) + skewSepDiagCount i k := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [irrSeparablePermsOfSize_one, Finset.filter_singleton, skewSepDiagCount_one, add_zero]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hasOccupiedDiag_perm1_iff, hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, skewSepDiagCount_eq_card,
      skewSepPermsOfSize_eq_irr hi2]

private lemma card_skewIrrSepPermsOfSize_filter_diag {i : ℕ} (hi : 1 ≤ i) (k : ℤ) :
    ((skewIrrSepPermsOfSize i).filter fun π ↦ HasOccupiedDiag π k).card =
      (if i = 1 ∧ k = 0 then 1 else 0) + sumSepDiagCount i k := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [skewIrrSepPermsOfSize_one, Finset.filter_singleton, sumSepDiagCount_one, add_zero]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hasOccupiedDiag_perm1_iff, hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, sumSepDiagCount_eq_card,
      skewIrrSepPermsOfSize_eq_red hi2]

private lemma card_product_filter_or {α β : Type*}
    (A : Finset α) (B : Finset β) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] :
    ((A ×ˢ B).filter fun x ↦ p x.1 ∨ q x.2).card =
      (A.filter p).card * (B.card - (B.filter q).card) + A.card * (B.filter q).card := by
  classical
  have heq : (A ×ˢ B).filter (fun x ↦ p x.1 ∨ q x.2) =
      (A.filter p ×ˢ B.filter fun b ↦ ¬ q b) ∪ (A ×ˢ B.filter q) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  have hdisj : Disjoint (A.filter p ×ˢ B.filter fun b ↦ ¬ q b) (A ×ˢ B.filter q) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact h1.2.2 h2.2.2
  have hsub : (B.filter fun b ↦ ¬ q b).card = B.card - (B.filter q).card := by
    have h := B.card_filter_add_card_filter_not q
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, hsub]

private lemma card_product_filter_or_disjoint {α β : Type*}
    (A : Finset α) (B : Finset β) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q]
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ¬ (p a ∧ q b)) :
    ((A ×ˢ B).filter fun x ↦ p x.1 ∨ q x.2).card =
      (A.filter p).card * B.card + A.card * (B.filter q).card := by
  classical
  have heq : (A ×ˢ B).filter (fun x ↦ p x.1 ∨ q x.2) =
      (A.filter p ×ˢ B) ∪ (A ×ˢ B.filter q) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  have hdj : Disjoint (A.filter p ×ˢ B) (A ×ˢ B.filter q) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact hdisj a h2.1 b h1.2 ⟨h1.1.2, h2.2.2⟩
  rw [heq, Finset.card_union_of_disjoint hdj, Finset.card_product, Finset.card_product]

private lemma card_product_filter_and_not {α β : Type*}
    (A : Finset α) (B : Finset β) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] :
    ((A ×ˢ B).filter fun x ↦ ¬ p x.1 ∧ ¬ q x.2).card =
      (A.filter fun a ↦ ¬ p a).card * (B.filter fun b ↦ ¬ q b).card := by
  have heq : (A ×ˢ B).filter (fun x ↦ ¬ p x.1 ∧ ¬ q x.2) =
      (A.filter fun a ↦ ¬ p a) ×ˢ (B.filter fun b ↦ ¬ q b) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [heq, Finset.card_product]

private lemma not_hasOccupiedDiag_both_skewSum (σ τ : PatternPerm) (k : ℤ) :
    ¬ (HasOccupiedDiag σ (k + (τ.size : ℤ)) ∧ HasOccupiedDiag τ (k - (σ.size : ℤ))) := by
  rintro ⟨h1, h2⟩
  have h1' := abs_lt.mp (abs_lt_size_of_hasOccupiedDiag h1)
  have h2' := abs_lt.mp (abs_lt_size_of_hasOccupiedDiag h2)
  omega

end DecompositionBijections

/-! ### 1D recurrences and background OGF system -/

section BackgroundSystem

/-- Recurrence for `s^+_n` when `n ≥ 2`:
`s^+_n = ∑_{i=1}^{n-1} ([i = 1] + s^-_i) s_{n - i}`. -/
theorem sumSepCount_rec {n : ℕ} (hn : 2 ≤ n) :
    sumSepCount n =
      ∑ i ∈ Finset.Ico 1 n, ((if i = 1 then 1 else 0) + skewSepCount i) * sepCount (n - i) := by
  have h1n : 1 < n := by omega
  have h := card_redSeparablePermsOfSize_filter n (fun _ ↦ True)
  simp only [Finset.filter_true] at h
  rw [sumSepCount_def, h, Finset.sum_eq_sum_Ico_succ_bot h1n, Finset.sum_eq_sum_Ico_succ_bot h1n]
  congr 1
  · rw [Finset.card_product, card_irrSeparablePermsOfSize le_rfl, sepCount_def]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.card_product,
      card_irrSeparablePermsOfSize (by have := (Finset.mem_Ico.mp hi).1; omega), sepCount_def]

/-- Recurrence for `s^-_n` when `n ≥ 2`:
`s^-_n = ∑_{i=1}^{n-1} ([i = 1] + s^+_i) s_{n - i}`. -/
theorem skewSepCount_rec {n : ℕ} (hn : 2 ≤ n) :
    skewSepCount n =
      ∑ i ∈ Finset.Ico 1 n, ((if i = 1 then 1 else 0) + sumSepCount i) * sepCount (n - i) := by
  have h1n : 1 < n := by omega
  have h := card_skewSepPermsOfSize_filter n (fun _ ↦ True)
  simp only [Finset.filter_true] at h
  rw [skewSepCount_def, h, Finset.sum_eq_sum_Ico_succ_bot h1n, Finset.sum_eq_sum_Ico_succ_bot h1n]
  congr 1
  · rw [Finset.card_product, card_skewIrrSepPermsOfSize le_rfl, sepCount_def]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.card_product,
      card_skewIrrSepPermsOfSize (by have := (Finset.mem_Ico.mp hi).1; omega), sepCount_def]

/-- Recurrence for `s_n` when `n ≥ 2`: `s_n = s^+_n + s^-_n`. -/
theorem sepCount_rec {n : ℕ} (hn : 2 ≤ n) :
    sepCount n = sumSepCount n + skewSepCount n :=
  sepCount_eq_add hn

/-- The background system of ordinary generating functions:
`T(x) = x + T^⊕(x) + T^⊖(x)`, `T^⊕(x) = (x + T^⊖(x)) T(x)`, `T^⊖(x) = (x + T^⊕(x)) T(x)`. -/
theorem ogf_system :
    ogfT = PowerSeries.X + ogfTPlus + ogfTMinus ∧
    ogfTPlus = (PowerSeries.X + ogfTMinus) * ogfT ∧
    ogfTMinus = (PowerSeries.X + ogfTPlus) * ogfT := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [map_add, coeff_ogfT, PowerSeries.coeff_X, coeff_ogfTPlus, coeff_ogfTMinus]
    rcases lt_or_ge n 2 with hn | hn
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, sepCount_eq_add hn, Nat.cast_add]
  · ext n
    rw [coeff_ogfTPlus, PowerSeries.coeff_mul]
    simp_rw [map_add, PowerSeries.coeff_X, coeff_ogfTMinus, coeff_ogfT]
    rcases lt_or_ge n 2 with hn | hn
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [Finset.Nat.antidiagonal_succ]
    · rw [sumSepCount_rec hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ ((if i = 1 then (1 : ℤ) else 0) + (skewSepCount i : ℤ)) * (sepCount j : ℤ))]
      rw [Finset.sum_range_succ, Nat.sub_self, sepCount_zero, Nat.cast_zero, mul_zero, add_zero,
        ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n),
        ite_eq_right_iff.mpr (fun h ↦ by omega), skewSepCount_zero, Nat.cast_zero, add_zero,
        zero_mul, zero_add]
      push_cast
      rfl
  · ext n
    rw [coeff_ogfTMinus, PowerSeries.coeff_mul]
    simp_rw [map_add, PowerSeries.coeff_X, coeff_ogfTPlus, coeff_ogfT]
    rcases lt_or_ge n 2 with hn | hn
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [Finset.Nat.antidiagonal_succ]
    · rw [skewSepCount_rec hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ ((if i = 1 then (1 : ℤ) else 0) + (sumSepCount i : ℤ)) * (sepCount j : ℤ))]
      rw [Finset.sum_range_succ, Nat.sub_self, sepCount_zero, Nat.cast_zero, mul_zero, add_zero,
        ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n),
        ite_eq_right_iff.mpr (fun h ↦ by omega), sumSepCount_zero, Nat.cast_zero, add_zero,
        zero_mul, zero_add]
      push_cast
      rfl

end BackgroundSystem

/-! ### Explicit bivariate recurrences and bivariate DGF system -/

section BivariateRecurrencesAndSystem

/-- For `n ≥ 2`, `a_{n,k} = a^+_{n,k} + a^-_{n,k}`. -/
theorem sepDiagCount_rec {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    sepDiagCount n k = sumSepDiagCount n k + skewSepDiagCount n k :=
  sepDiagCount_eq_sumSepDiagCount_add_skewSepDiagCount hn k

/-- Explicit bivariate recurrence for `a^+_{n,k}` (`n ≥ 2`) via inclusion-exclusion on direct
sums. -/
theorem sumSepDiagCount_rec {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    sumSepDiagCount n k =
      ∑ i ∈ Finset.Ico 1 n,
        (((if i = 1 ∧ k = 0 then 1 else 0) + skewSepDiagCount i k) *
            (sepCount (n - i) - sepDiagCount (n - i) k) +
          ((if i = 1 then 1 else 0) + skewSepCount i) * sepDiagCount (n - i) k) := by
  have h1n : 1 < n := by omega
  rw [sumSepDiagCount_eq_card, card_redSeparablePermsOfSize_filter,
    Finset.sum_eq_sum_Ico_succ_bot h1n, Finset.sum_eq_sum_Ico_succ_bot h1n]
  have hstep : ∀ i : ℕ, 1 ≤ i →
      ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ HasOccupiedDiag (p.1.directSum p.2) k).card =
        ((if i = 1 ∧ k = 0 then 1 else 0) + skewSepDiagCount i k) *
            (sepCount (n - i) - sepDiagCount (n - i) k) +
          ((if i = 1 then 1 else 0) + skewSepCount i) * sepDiagCount (n - i) k := fun i hi ↦ by
    have hiff : ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
        fun p ↦ HasOccupiedDiag (p.1.directSum p.2) k) =
        ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ HasOccupiedDiag p.1 k ∨ HasOccupiedDiag p.2 k) := by
      congr 1; ext ⟨ρ, τ⟩; exact hasOccupiedDiag_directSum_iff ρ τ k
    rw [hiff, card_product_filter_or (irrSeparablePermsOfSize i) (separablePermsOfSize (n - i))
      (fun ρ ↦ HasOccupiedDiag ρ k) (fun τ ↦ HasOccupiedDiag τ k),
      card_irrSeparablePermsOfSize_filter_diag hi k, card_irrSeparablePermsOfSize hi,
      ← sepCount_def, ← sepDiagCount_eq_card]
  congr 1
  · exact hstep 1 le_rfl
  · refine Finset.sum_congr rfl fun i hi ↦ hstep i (by have := (Finset.mem_Ico.mp hi).1; omega)

/-- Explicit bivariate recurrence for `a^-_{n,k}` (`n ≥ 2`) via disjoint diagonal shifts on skew
sums. -/
theorem skewSepDiagCount_rec {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    skewSepDiagCount n k =
      ∑ i ∈ Finset.Ico 1 n,
        (((if i = 1 ∧ k + (n : ℤ) - (i : ℤ) = 0 then 1 else 0) +
            sumSepDiagCount i (k + (n : ℤ) - (i : ℤ))) * sepCount (n - i) +
          ((if i = 1 then 1 else 0) + sumSepCount i) * sepDiagCount (n - i) (k - (i : ℤ))) := by
  have h1n : 1 < n := by omega
  rw [skewSepDiagCount_eq_card, card_skewSepPermsOfSize_filter,
    Finset.sum_eq_sum_Ico_succ_bot h1n, Finset.sum_eq_sum_Ico_succ_bot h1n]
  have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ HasOccupiedDiag (p.1.skewSum p.2) k).card =
        ((if i = 1 ∧ k + (n : ℤ) - (i : ℤ) = 0 then 1 else 0) +
            sumSepDiagCount i (k + (n : ℤ) - (i : ℤ))) * sepCount (n - i) +
          ((if i = 1 then 1 else 0) + sumSepCount i) *
            sepDiagCount (n - i) (k - (i : ℤ)) := fun i hi1 hin ↦ by
    have hiff : ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
        fun p ↦ HasOccupiedDiag (p.1.skewSum p.2) k) =
        ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ HasOccupiedDiag p.1 (k + (n : ℤ) - (i : ℤ)) ∨
            HasOccupiedDiag p.2 (k - (i : ℤ))) := by
      ext ⟨ρ, τ⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_skewIrrSepPermsOfSize,
        mem_separablePermsOfSize]
      refine and_congr_right fun hmem ↦ ?_
      rw [hasOccupiedDiag_skewSum_iff, hmem.1.1, hmem.2.1, Int.ofNat_sub hin, add_sub_assoc]
    have hdisj : ∀ ρ ∈ skewIrrSepPermsOfSize i, ∀ τ ∈ separablePermsOfSize (n - i),
        ¬ (HasOccupiedDiag ρ (k + (n : ℤ) - (i : ℤ)) ∧ HasOccupiedDiag τ (k - (i : ℤ))) := by
      intro ρ hρ τ hτ
      have hρsz : ρ.size = i := (mem_skewIrrSepPermsOfSize.mp hρ).1
      have hτsz : τ.size = n - i := (mem_separablePermsOfSize.mp hτ).1
      have h := not_hasOccupiedDiag_both_skewSum ρ τ k
      rwa [hρsz, hτsz, Int.ofNat_sub hin, ← add_sub_assoc] at h
    rw [hiff, card_product_filter_or_disjoint _ _ _ _ hdisj,
      card_skewIrrSepPermsOfSize_filter_diag hi1 _,
      card_skewIrrSepPermsOfSize hi1, ← sepCount_def, ← sepDiagCount_eq_card]
  congr 1
  · exact hstep 1 le_rfl (by omega)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.mp hi
    exact hstep i (by omega) hi'.2.le

private lemma coeff_coeff_mul_rescale_map_C
    (F : PowerSeries (LaurentPolynomial ℤ)) (d : ℤ) (g : PowerSeries ℤ)
    (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n (F * PowerSeries.rescale (LaurentPolynomial.T d)
        (PowerSeries.map LaurentPolynomial.C g))).coeff k =
      ∑ ab ∈ Finset.antidiagonal n,
        (PowerSeries.coeff ab.1 F).coeff (k - (ab.2 : ℤ) * d) * PowerSeries.coeff ab.2 g := by
  rw [PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, LaurentPolynomial.T_pow,
    mul_comm (PowerSeries.coeff ab.1 F), mul_assoc, LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_C_mul, mul_comm]

private lemma coeff_coeff_rescale_map_C_mul
    (d : ℤ) (g : PowerSeries ℤ) (F : PowerSeries (LaurentPolynomial ℤ))
    (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n (PowerSeries.rescale (LaurentPolynomial.T d)
        (PowerSeries.map LaurentPolynomial.C g) * F)).coeff k =
      ∑ ab ∈ Finset.antidiagonal n,
        PowerSeries.coeff ab.1 g * (PowerSeries.coeff ab.2 F).coeff (k - (ab.1 : ℤ) * d) := by
  rw [PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, LaurentPolynomial.T_pow, mul_assoc,
    LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_C_mul]

private lemma rescale_T_zero_map_C (g : PowerSeries ℤ) :
    PowerSeries.rescale (LaurentPolynomial.T (0 : ℤ))
        (PowerSeries.map LaurentPolynomial.C g) =
      PowerSeries.map LaurentPolynomial.C g := by
  rw [LaurentPolynomial.T_zero, PowerSeries.rescale_one, RingHom.id_apply]

private lemma sum_antidiagonal_eq_sum_Ico {α : Type*} [AddCommMonoid α]
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ → α)
    (h0 : ∀ j, f 0 j = 0) (hn0 : ∀ i, f i 0 = 0) :
    ∑ ab ∈ Finset.antidiagonal n, f ab.1 ab.2 =
      ∑ i ∈ Finset.Ico 1 n, f i (n - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f, Finset.sum_range_succ,
    Nat.sub_self, hn0 n, add_zero, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hn, Nat.sub_zero, h0 n, zero_add]

private lemma coeff_coeff_X_plus (F : PowerSeries (LaurentPolynomial ℤ))
    (i : ℕ) (k : ℤ) :
    (PowerSeries.coeff i (PowerSeries.X + F)).coeff k =
      (if i = 1 ∧ k = 0 then (1 : ℤ) else 0) + (PowerSeries.coeff i F).coeff k := by
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, PowerSeries.coeff_X]
  congr 1
  by_cases hi : i = 1
  · simp [hi, LaurentPolynomial.coeff_one]
  · simp [hi]

/-- The bivariate diagonal generating function system:
`T(x,q) = x q^0 + T^⊕(x,q) + T^⊖(x,q)`,
`T^⊖(x,q) = (x q^0 + T^⊕(x,q)) T(x/q) + (x q + T^⊕(x q)) T(x,q)`,
`T^⊕(x,q) = (x q^0 + T^⊖(x,q)) T(x) + (x + T^⊖(x)) T(x,q) - (x q^0 + T^⊖(x,q)) ⊙_q T(x,q)`. -/
theorem dgf_system :
    dgfT = PowerSeries.X + dgfTPlus + dgfTMinus ∧
    dgfTMinus =
      (PowerSeries.X + dgfTPlus) *
          PowerSeries.rescale (LaurentPolynomial.T (-1))
            (PowerSeries.map LaurentPolynomial.C ogfT) +
        (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X +
            PowerSeries.rescale (LaurentPolynomial.T 1)
              (PowerSeries.map LaurentPolynomial.C ogfTPlus)) *
          dgfT ∧
    dgfTPlus =
      (PowerSeries.X + dgfTMinus) * PowerSeries.map LaurentPolynomial.C ogfT +
        (PowerSeries.X + PowerSeries.map LaurentPolynomial.C ogfTMinus) * dgfT -
        hadamardQ (PowerSeries.X + dgfTMinus) dgfT := by
  refine ⟨?_, ?_, ?_⟩
  · ext n k
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_coeff_dgfT,
      PowerSeries.coeff_X, coeff_coeff_dgfTPlus, coeff_coeff_dgfTMinus]
    rcases lt_or_ge n 2 with hn | hn
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · simp
      · simp [LaurentPolynomial.coeff_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, zero_add, sepDiagCount_rec hn k, Nat.cast_add]
  · have hleft :
        PowerSeries.C (LaurentPolynomial.T (1 : ℤ)) * PowerSeries.X +
          PowerSeries.rescale (LaurentPolynomial.T 1)
            (PowerSeries.map LaurentPolynomial.C ogfTPlus) =
          PowerSeries.rescale (LaurentPolynomial.T 1)
            (PowerSeries.map LaurentPolynomial.C (PowerSeries.X + ogfTPlus)) := by
      ext m d
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_ogfTPlus]
      split_ifs with hm
      · subst hm; simp [pow_one]
      · simp
    rw [hleft]
    ext n k
    rw [coeff_coeff_dgfTMinus, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_coeff_mul_rescale_map_C, coeff_coeff_rescale_map_C_mul]
    have hsum1 :
        ∑ ab ∈ Finset.antidiagonal n,
          (PowerSeries.coeff ab.1 (PowerSeries.X + dgfTPlus)).coeff (k - (ab.2 : ℤ) * (-1)) *
            PowerSeries.coeff ab.2 ogfT =
        ∑ ab ∈ Finset.antidiagonal n,
          (((if ab.1 = 1 ∧ k + (ab.2 : ℤ) = 0 then (1 : ℤ) else 0) +
              (sumSepDiagCount ab.1 (k + (ab.2 : ℤ)) : ℤ)) * (sepCount ab.2 : ℤ)) := by
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [mul_neg_one, sub_neg_eq_add, coeff_coeff_X_plus, coeff_coeff_dgfTPlus, coeff_ogfT]
    have hsum2 :
        ∑ ab ∈ Finset.antidiagonal n,
          PowerSeries.coeff ab.1 (PowerSeries.X + ogfTPlus) *
            (PowerSeries.coeff ab.2 dgfT).coeff (k - (ab.1 : ℤ) * 1) =
        ∑ ab ∈ Finset.antidiagonal n,
          (((if ab.1 = 1 then (1 : ℤ) else 0) + (sumSepCount ab.1 : ℤ)) *
            (sepDiagCount ab.2 (k - (ab.1 : ℤ)) : ℤ)) := by
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [map_add, PowerSeries.coeff_X, coeff_ogfTPlus, coeff_coeff_dgfT, mul_one]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    rcases lt_or_ge n 2 with hn | hn
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [Finset.Nat.antidiagonal_succ]
    · rw [sum_antidiagonal_eq_sum_Ico (by omega : 1 ≤ n)
        (fun i j ↦
          ((if i = 1 ∧ k + (j : ℤ) = 0 then (1 : ℤ) else 0) +
              (sumSepDiagCount i (k + (j : ℤ)) : ℤ)) * (sepCount j : ℤ) +
            ((if i = 1 then (1 : ℤ) else 0) + (sumSepCount i : ℤ)) *
              (sepDiagCount j (k - (i : ℤ)) : ℤ))
        (fun j ↦ by simp) (fun i ↦ by simp)]
      rw [skewSepDiagCount_rec hn k]
      push_cast
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := (Finset.mem_Ico.mp hi).2.le
      rw [Int.ofNat_sub hin, ← add_sub_assoc]
  · have hL : PowerSeries.X + PowerSeries.map LaurentPolynomial.C ogfTMinus =
        PowerSeries.map LaurentPolynomial.C (PowerSeries.X + ogfTMinus) := by
      ext m d
      simp [PowerSeries.coeff_X, coeff_ogfTMinus]
    rw [hL, ← rescale_T_zero_map_C ogfT, ← rescale_T_zero_map_C (PowerSeries.X + ogfTMinus)]
    ext n k
    rw [coeff_coeff_dgfTPlus, map_sub, map_add, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_coeff_mul_rescale_map_C,
      coeff_coeff_rescale_map_C_mul, coeff_coeff_hadamardQ]
    have hsum1 :
        ∑ ab ∈ Finset.antidiagonal n,
          (PowerSeries.coeff ab.1 (PowerSeries.X + dgfTMinus)).coeff (k - (ab.2 : ℤ) * 0) *
            PowerSeries.coeff ab.2 ogfT =
        ∑ ab ∈ Finset.antidiagonal n,
          (((if ab.1 = 1 ∧ k = 0 then (1 : ℤ) else 0) + (skewSepDiagCount ab.1 k : ℤ)) *
            (sepCount ab.2 : ℤ)) := by
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [mul_zero, sub_zero, coeff_coeff_X_plus, coeff_coeff_dgfTMinus, coeff_ogfT]
    have hsum2 :
        ∑ ab ∈ Finset.antidiagonal n,
          PowerSeries.coeff ab.1 (PowerSeries.X + ogfTMinus) *
            (PowerSeries.coeff ab.2 dgfT).coeff (k - (ab.1 : ℤ) * 0) =
        ∑ ab ∈ Finset.antidiagonal n,
          (((if ab.1 = 1 then (1 : ℤ) else 0) + (skewSepCount ab.1 : ℤ)) *
            (sepDiagCount ab.2 k : ℤ)) := by
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [mul_zero, sub_zero, map_add, PowerSeries.coeff_X, coeff_ogfTMinus, coeff_coeff_dgfT]
    have hsum3 :
        ∑ ab ∈ Finset.antidiagonal n,
          (PowerSeries.coeff ab.1 (PowerSeries.X + dgfTMinus)).coeff k *
            (PowerSeries.coeff ab.2 dgfT).coeff k =
        ∑ ab ∈ Finset.antidiagonal n,
          (((if ab.1 = 1 ∧ k = 0 then (1 : ℤ) else 0) + (skewSepDiagCount ab.1 k : ℤ)) *
            (sepDiagCount ab.2 k : ℤ)) := by
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [coeff_coeff_X_plus, coeff_coeff_dgfTMinus, coeff_coeff_dgfT]
    rw [hsum1, hsum2, hsum3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rcases lt_or_ge n 2 with hn | hn
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [Finset.Nat.antidiagonal_succ]
    · rw [sum_antidiagonal_eq_sum_Ico (by omega : 1 ≤ n)
        (fun i j ↦
          ((if i = 1 ∧ k = 0 then (1 : ℤ) else 0) + (skewSepDiagCount i k : ℤ)) *
              (sepCount j : ℤ) +
            ((if i = 1 then (1 : ℤ) else 0) + (skewSepCount i : ℤ)) * (sepDiagCount j k : ℤ) -
            ((if i = 1 ∧ k = 0 then (1 : ℤ) else 0) + (skewSepDiagCount i k : ℤ)) *
              (sepDiagCount j k : ℤ))
        (fun j ↦ by simp) (fun i ↦ by simp)]
      rw [sumSepDiagCount_rec hn k]
      push_cast
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : sepDiagCount (n - i) k ≤ sepCount (n - i) := sepDiagCount_le_sepCount (n - i) k
      rw [Int.ofNat_sub hle]
      ring

end BivariateRecurrencesAndSystem

/-! ### Empty-diagonal reformulation -/

section EmptyDiagonals

/-- Number of permutations `π` of size `n` satisfying `C π` whose `k`-th diagonal is empty. -/
def emptyDiagCount (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) (k : ℤ) : ℕ :=
  ((permsOfSize n).filter fun π ↦ C π ∧ ¬ HasOccupiedDiag π k).card

theorem emptyDiagCount_def (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) (k : ℤ) :
    emptyDiagCount C n k =
      ((permsOfSize n).filter fun π ↦ C π ∧ ¬ HasOccupiedDiag π k).card := by rfl

/-- Number of separable permutations of length `n` with an empty `k`-th diagonal. -/
def emptySepDiagCount (n : ℕ) (k : ℤ) : ℕ :=
  emptyDiagCount IsSeparablePerm n k

theorem emptySepDiagCount_def (n : ℕ) (k : ℤ) :
    emptySepDiagCount n k = emptyDiagCount IsSeparablePerm n k := by rfl

/-- Number of sum-decomposable separable permutations of length `n` with an empty `k`-th
diagonal. -/
def emptySumSepDiagCount (n : ℕ) (k : ℤ) : ℕ :=
  emptyDiagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSumReducible) n k

theorem emptySumSepDiagCount_def (n : ℕ) (k : ℤ) :
    emptySumSepDiagCount n k =
      emptyDiagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSumReducible) n k := by rfl

/-- Number of skew-sum-decomposable separable permutations of length `n` with an empty `k`-th
diagonal. -/
def emptySkewSepDiagCount (n : ℕ) (k : ℤ) : ℕ :=
  emptyDiagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSkewReducible) n k

theorem emptySkewSepDiagCount_def (n : ℕ) (k : ℤ) :
    emptySkewSepDiagCount n k =
      emptyDiagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSkewReducible) n k := by rfl

/-- Cardinality characterization of `emptySepDiagCount n k` over `separablePermsOfSize n`. -/
theorem emptySepDiagCount_eq_card (n : ℕ) (k : ℤ) :
    emptySepDiagCount n k =
      ((separablePermsOfSize n).filter fun π ↦ ¬ HasOccupiedDiag π k).card := by
  rw [emptySepDiagCount_def, emptyDiagCount_def]
  congr 1; ext π; simp [and_assoc]

/-- Cardinality characterization of `emptySumSepDiagCount n k` over
`redSeparablePermsOfSize n`. -/
theorem emptySumSepDiagCount_eq_card (n : ℕ) (k : ℤ) :
    emptySumSepDiagCount n k =
      ((redSeparablePermsOfSize n).filter fun π ↦ ¬ HasOccupiedDiag π k).card := by
  rw [emptySumSepDiagCount_def, emptyDiagCount_def]
  congr 1; ext π; simp [and_assoc]

/-- Cardinality characterization of `emptySkewSepDiagCount n k` over `skewSepPermsOfSize n`. -/
theorem emptySkewSepDiagCount_eq_card (n : ℕ) (k : ℤ) :
    emptySkewSepDiagCount n k =
      ((skewSepPermsOfSize n).filter fun π ↦ ¬ HasOccupiedDiag π k).card := by
  rw [emptySkewSepDiagCount_def, emptyDiagCount_def]
  congr 1; ext π; simp [and_assoc]

@[simp] theorem emptyDiagCount_zero (C : PatternPerm → Prop) [DecidablePred C] (k : ℤ) :
    emptyDiagCount C 0 k = 0 := by
  simp [emptyDiagCount_def]

@[simp] theorem emptySepDiagCount_zero (k : ℤ) : emptySepDiagCount 0 k = 0 :=
  emptyDiagCount_zero _ k

@[simp] theorem emptySumSepDiagCount_zero (k : ℤ) : emptySumSepDiagCount 0 k = 0 :=
  emptyDiagCount_zero _ k

@[simp] theorem emptySkewSepDiagCount_zero (k : ℤ) : emptySkewSepDiagCount 0 k = 0 :=
  emptyDiagCount_zero _ k

@[simp] theorem emptySepDiagCount_one (k : ℤ) :
    emptySepDiagCount 1 k = if k = 0 then 0 else 1 := by
  rw [emptySepDiagCount_eq_card, separablePermsOfSize_one, Finset.filter_singleton]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hasOccupiedDiag_perm1_iff, hk]

@[simp] theorem emptySumSepDiagCount_one (k : ℤ) : emptySumSepDiagCount 1 k = 0 := by
  rw [emptySumSepDiagCount_eq_card, redSeparablePermsOfSize_one, Finset.filter_empty,
    Finset.card_empty]

@[simp] theorem emptySkewSepDiagCount_one (k : ℤ) : emptySkewSepDiagCount 1 k = 0 := by
  rw [emptySkewSepDiagCount_eq_card, skewSepPermsOfSize_one, Finset.filter_empty,
    Finset.card_empty]

/-- Complementing occupied diagonals: `e_{n,k} = s_n - a_{n,k}`. -/
theorem emptySepDiagCount_eq_sepCount_sub (n : ℕ) (k : ℤ) :
    emptySepDiagCount n k = sepCount n - sepDiagCount n k := by
  rw [emptySepDiagCount_eq_card, sepCount_def, sepDiagCount_eq_card]
  have h := (separablePermsOfSize n).card_filter_add_card_filter_not (fun π ↦ HasOccupiedDiag π k)
  omega

/-- Complementing occupied diagonals for sum-decomposable separable permutations:
`e^+_{n,k} = s^+_n - a^+_{n,k}`. -/
theorem emptySumSepDiagCount_eq (n : ℕ) (k : ℤ) :
    emptySumSepDiagCount n k = sumSepCount n - sumSepDiagCount n k := by
  rw [emptySumSepDiagCount_eq_card, sumSepCount_def, sumSepDiagCount_eq_card]
  have h :=
    (redSeparablePermsOfSize n).card_filter_add_card_filter_not (fun π ↦ HasOccupiedDiag π k)
  omega

/-- Complementing occupied diagonals for skew-sum-decomposable separable permutations:
`e^-_{n,k} = s^-_n - a^-_{n,k}`. -/
theorem emptySkewSepDiagCount_eq (n : ℕ) (k : ℤ) :
    emptySkewSepDiagCount n k = skewSepCount n - skewSepDiagCount n k := by
  rw [emptySkewSepDiagCount_eq_card, skewSepCount_def, skewSepDiagCount_eq_card]
  have h :=
    (skewSepPermsOfSize n).card_filter_add_card_filter_not (fun π ↦ HasOccupiedDiag π k)
  omega

/-- Empty main diagonals coincide with separable derangements: `e_{n,0} = b_n`. -/
theorem emptySepDiagCount_zero_eq_sepDerCount (n : ℕ) :
    emptySepDiagCount n 0 = sepDerCount n := by
  rw [emptySepDiagCount_eq_sepCount_sub, sepDerCount_eq_sepCount_sub_sepDiagCount_zero]

/-- For `n ≥ 2`, `e_{n,k} = e^+_{n,k} + e^-_{n,k}`. -/
theorem emptySepDiagCount_rec {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    emptySepDiagCount n k = emptySumSepDiagCount n k + emptySkewSepDiagCount n k := by
  rw [emptySepDiagCount_eq_sepCount_sub, emptySumSepDiagCount_eq, emptySkewSepDiagCount_eq,
    sepCount_eq_add hn, sepDiagCount_rec hn k]
  have h1 := sumSepDiagCount_le_sumSepCount n k
  have h2 := skewSepDiagCount_le_skewSepCount n k
  omega

private lemma card_irrSeparablePermsOfSize_filter_not_diag {i : ℕ} (hi : 1 ≤ i) (k : ℤ) :
    ((irrSeparablePermsOfSize i).filter fun π ↦ ¬ HasOccupiedDiag π k).card =
      (if i = 1 ∧ k ≠ 0 then 1 else 0) + emptySkewSepDiagCount i k := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [irrSeparablePermsOfSize_one, Finset.filter_singleton, emptySkewSepDiagCount_one, add_zero]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hasOccupiedDiag_perm1_iff, hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, emptySkewSepDiagCount_eq_card,
      skewSepPermsOfSize_eq_irr hi2]

private lemma card_skewIrrSepPermsOfSize_filter_not_diag {i : ℕ} (hi : 1 ≤ i) (k : ℤ) :
    ((skewIrrSepPermsOfSize i).filter fun π ↦ ¬ HasOccupiedDiag π k).card =
      (if i = 1 ∧ k ≠ 0 then 1 else 0) + emptySumSepDiagCount i k := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [skewIrrSepPermsOfSize_one, Finset.filter_singleton, emptySumSepDiagCount_one, add_zero]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hasOccupiedDiag_perm1_iff, hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, emptySumSepDiagCount_eq_card,
      skewIrrSepPermsOfSize_eq_red hi2]

/-- Pure multiplicative recurrence for `e^+_{n,k}` (`n ≥ 2`) without inclusion-exclusion. -/
theorem emptySumSepDiagCount_rec {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    emptySumSepDiagCount n k =
      ∑ i ∈ Finset.Ico 1 n,
        ((if i = 1 ∧ k ≠ 0 then 1 else 0) + emptySkewSepDiagCount i k) *
          emptySepDiagCount (n - i) k := by
  have h1n : 1 < n := by omega
  rw [emptySumSepDiagCount_eq_card, card_redSeparablePermsOfSize_filter,
    Finset.sum_eq_sum_Ico_succ_bot h1n, Finset.sum_eq_sum_Ico_succ_bot h1n]
  have hstep : ∀ i : ℕ, 1 ≤ i →
      ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ ¬ HasOccupiedDiag (p.1.directSum p.2) k).card =
        ((if i = 1 ∧ k ≠ 0 then 1 else 0) + emptySkewSepDiagCount i k) *
          emptySepDiagCount (n - i) k := fun i hi ↦ by
    have hiff : ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
        fun p ↦ ¬ HasOccupiedDiag (p.1.directSum p.2) k) =
        ((irrSeparablePermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ ¬ HasOccupiedDiag p.1 k ∧ ¬ HasOccupiedDiag p.2 k) := by
      congr 1; ext ⟨ρ, τ⟩
      simp only [hasOccupiedDiag_directSum_iff, not_or]
    rw [hiff, card_product_filter_and_not (irrSeparablePermsOfSize i)
      (separablePermsOfSize (n - i)) (fun ρ ↦ HasOccupiedDiag ρ k) (fun τ ↦ HasOccupiedDiag τ k),
      card_irrSeparablePermsOfSize_filter_not_diag hi k, ← emptySepDiagCount_eq_card]
  congr 1
  · exact hstep 1 le_rfl
  · refine Finset.sum_congr rfl fun i hi ↦ hstep i (by have := (Finset.mem_Ico.mp hi).1; omega)

/-- Pure multiplicative recurrence for `e^-_{n,k}` (`n ≥ 2`). -/
theorem emptySkewSepDiagCount_rec {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    emptySkewSepDiagCount n k =
      ∑ i ∈ Finset.Ico 1 n,
        ((if i = 1 ∧ k + (n : ℤ) - (i : ℤ) ≠ 0 then 1 else 0) +
            emptySumSepDiagCount i (k + (n : ℤ) - (i : ℤ))) *
          emptySepDiagCount (n - i) (k - (i : ℤ)) := by
  have h1n : 1 < n := by omega
  rw [emptySkewSepDiagCount_eq_card, card_skewSepPermsOfSize_filter,
    Finset.sum_eq_sum_Ico_succ_bot h1n, Finset.sum_eq_sum_Ico_succ_bot h1n]
  have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ ¬ HasOccupiedDiag (p.1.skewSum p.2) k).card =
        ((if i = 1 ∧ k + (n : ℤ) - (i : ℤ) ≠ 0 then 1 else 0) +
            emptySumSepDiagCount i (k + (n : ℤ) - (i : ℤ))) *
          emptySepDiagCount (n - i) (k - (i : ℤ)) := fun i hi1 hin ↦ by
    have hiff : ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
        fun p ↦ ¬ HasOccupiedDiag (p.1.skewSum p.2) k) =
        ((skewIrrSepPermsOfSize i ×ˢ separablePermsOfSize (n - i)).filter
          fun p ↦ ¬ HasOccupiedDiag p.1 (k + (n : ℤ) - (i : ℤ)) ∧
            ¬ HasOccupiedDiag p.2 (k - (i : ℤ))) := by
      ext ⟨ρ, τ⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_skewIrrSepPermsOfSize,
        mem_separablePermsOfSize]
      refine and_congr_right fun hmem ↦ ?_
      rw [hasOccupiedDiag_skewSum_iff, not_or, hmem.1.1, hmem.2.1, Int.ofNat_sub hin,
        add_sub_assoc]
    rw [hiff, card_product_filter_and_not (skewIrrSepPermsOfSize i)
      (separablePermsOfSize (n - i)) (fun ρ ↦ HasOccupiedDiag ρ (k + (n : ℤ) - (i : ℤ)))
      (fun τ ↦ HasOccupiedDiag τ (k - (i : ℤ))),
      card_skewIrrSepPermsOfSize_filter_not_diag hi1 _, ← emptySepDiagCount_eq_card]
  congr 1
  · exact hstep 1 le_rfl (by omega)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.mp hi
    exact hstep i (by omega) hi'.2.le

/-- Inversion symmetry for empty diagonals: `e_{n,-k} = e_{n,k}`. -/
theorem emptySepDiagCount_neg (n : ℕ) (k : ℤ) :
    emptySepDiagCount n (-k) = emptySepDiagCount n k := by
  rw [emptySepDiagCount_eq_sepCount_sub, emptySepDiagCount_eq_sepCount_sub, sepDiagCount_neg]

/-- Inversion symmetry for sum-decomposable empty diagonals: `e^+_{n,-k} = e^+_{n,k}`. -/
theorem emptySumSepDiagCount_neg (n : ℕ) (k : ℤ) :
    emptySumSepDiagCount n (-k) = emptySumSepDiagCount n k := by
  rw [emptySumSepDiagCount_eq, emptySumSepDiagCount_eq, sumSepDiagCount_neg]

/-- Inversion symmetry for skew-decomposable empty diagonals: `e^-_{n,-k} = e^-_{n,k}`. -/
theorem emptySkewSepDiagCount_neg (n : ℕ) (k : ℤ) :
    emptySkewSepDiagCount n (-k) = emptySkewSepDiagCount n k := by
  rw [emptySkewSepDiagCount_eq, emptySkewSepDiagCount_eq, skewSepDiagCount_neg]

end EmptyDiagonals

end Papers.arxiv_2608_27583
