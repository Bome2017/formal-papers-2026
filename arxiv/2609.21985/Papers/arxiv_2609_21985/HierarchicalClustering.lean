module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.SingleLinkage
public import PaperLib.Statistics.Hierarchical.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Hierarchical Agglomerative Clustering and Bracketed Linkage Recovery

Latent mixture partitions, Hierarchical Agglomerative Clustering (HAC) sequences, bracketed
linkages (single, complete, and average linkage), and deterministic recovery of the true
cluster partition under uniform within/between dissimilarity bounds.

## Main declarations

- `clusterClass`, `truePartition`, `isClusterPartition_truePartition`,
  `card_truePartition_of_nonempty`, `wMin_le_half_of_isProbDist`: latent mixture classes
  `G_k = {i : Z_i = k}` and the true partition `\mathcal{P}^\star` of nonempty classes.
- `IsHACSequence`, `hacSequence_invariants`, `hacSequence_refines`, `hacStep`, `hacSequence`,
  `isHACSequence_hacSequence`, `hacPartitionOfLinkage`, `hacPartition`: hierarchical
  agglomerative clustering sequence and `K`-cluster dendrogram cut.
- `IsBracketedLinkage`, `isBracketedLinkage_iff_inf'_le_sup'`, `singleLinkage`,
  `averageLinkage`, `isBracketedLinkage_singleLinkage`,
  `isBracketedLinkage_completeLinkageDist`, `isBracketedLinkage_averageLinkage`: bracketed linkage
  predicate and verification for single, complete (`ProbabilityTheory.completeLinkageDist`), and
  average linkages.
- `hac_eq_truePartition_of_bounds`, `singleLinkPartition_eq_truePartition_of_bounds`:
  deterministic recovery of `\mathcal{P}^\star` under within/between separation.

## Source correspondence

- `main.tex` (Sections 3.1 and 3.2):
  - Latent classes `G_k` and `\mathcal{P}^\star`: `clusterClass`, `truePartition`.
  - `def:HAC`: `IsHACSequence`, `hacSequence`, `hacPartition`.
  - `thm:SL` and `rmk:other-linkages`: `IsBracketedLinkage`, `hac_eq_truePartition_of_bounds`,
    `singleLinkPartition_eq_truePartition_of_bounds`.

-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_21985

/-! ### 1. Latent Clusters and True Partition -/

section TruePartition

/-- Latent cluster `G_k = {i \in \mathrm{Fin}\,N : Z_i = k}` induced by label assignment `Z`.
-/
def clusterClass {N K : ℕ} (Z : Fin N → Fin K) (k : Fin K) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ Z i = k)

/-- Unfolding formula for `clusterClass`. -/
lemma clusterClass_def {N K : ℕ} (Z : Fin N → Fin K) (k : Fin K) :
    clusterClass Z k = Finset.univ.filter (fun i ↦ Z i = k) := rfl

/-- Membership characterization for `clusterClass`. -/
@[simp, grind =]
lemma mem_clusterClass {N K : ℕ} (Z : Fin N → Fin K) (k : Fin K) (i : Fin N) :
    i ∈ clusterClass Z k ↔ Z i = k := by simp [clusterClass_def]

/-- Distinct component labels induce disjoint latent clusters. -/
lemma clusterClass_disjoint {N K : ℕ} (Z : Fin N → Fin K) {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    Disjoint (clusterClass Z k₁) (clusterClass Z k₂) :=
  Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
    hne (((mem_clusterClass Z k₁ i).mp hi₁).symm.trans ((mem_clusterClass Z k₂ i).mp hi₂))

/-- The latent clusters `G_k` cover `\mathrm{Fin}\,N`. -/
lemma biUnion_clusterClass {N K : ℕ} (Z : Fin N → Fin K) :
    Finset.univ.biUnion (clusterClass Z) = Finset.univ := by ext i; simp

/-- The cardinalities of the latent clusters sum to `N`. -/
lemma sum_card_clusterClass {N K : ℕ} (Z : Fin N → Fin K) :
    ∑ k : Fin K, (clusterClass Z k).card = N := by
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ clusterClass_disjoint Z hne),
    biUnion_clusterClass, Finset.card_univ, Fintype.card_fin]

/-- True latent partition `\mathcal{P}^\star = \{G_k : G_k \neq \emptyset\}` of nonempty classes.
-/
def truePartition {N K : ℕ} (Z : Fin N → Fin K) : Finset (Finset (Fin N)) :=
  (Finset.univ.image (clusterClass Z)).filter Finset.Nonempty

/-- Unfolding formula for `truePartition`. -/
lemma truePartition_def {N K : ℕ} (Z : Fin N → Fin K) :
    truePartition Z = (Finset.univ.image (clusterClass Z)).filter Finset.Nonempty := rfl

/-- Membership characterization for `truePartition`. -/
@[simp, grind =]
lemma mem_truePartition {N K : ℕ} (Z : Fin N → Fin K) (C : Finset (Fin N)) :
    C ∈ truePartition Z ↔ ∃ k : Fin K, C.Nonempty ∧ clusterClass Z k = C := by
  rw [truePartition_def, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨⟨k, _, hk⟩, hne⟩ ↦ ⟨k, hne, hk⟩,
    fun ⟨k, hne, hk⟩ ↦ ⟨⟨k, Finset.mem_univ k, hk⟩, hne⟩⟩

/-- Every block in `truePartition Z` is nonempty. -/
lemma nonempty_of_mem_truePartition {N K : ℕ} {Z : Fin N → Fin K} {C : Finset (Fin N)}
    (hC : C ∈ truePartition Z) : C.Nonempty :=
  ((mem_truePartition Z C).mp hC).choose_spec.1

/-- When every latent class `G_k` is nonempty, `truePartition Z` is the image of `clusterClass Z`.
-/
lemma truePartition_eq_image_of_nonempty {N K : ℕ} (Z : Fin N → Fin K)
    (hne : ∀ k : Fin K, (clusterClass Z k).Nonempty) :
    truePartition Z = Finset.univ.image (clusterClass Z) := by
  ext C; simp only [mem_truePartition, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ hne k, hk⟩⟩

/-- When every latent class `G_k` is nonempty, `truePartition Z` has cardinality `K`. -/
lemma card_truePartition_of_nonempty {N K : ℕ} (Z : Fin N → Fin K)
    (hne : ∀ k : Fin K, (clusterClass Z k).Nonempty) :
    (truePartition Z).card = K := by
  rw [truePartition_eq_image_of_nonempty Z hne, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ heq; by_contra hne_k; obtain ⟨i, hi⟩ := hne k₁
    exact Finset.disjoint_left.mp (clusterClass_disjoint Z hne_k) hi (heq ▸ hi)

/-- `truePartition Z` is a valid `ProbabilityTheory.IsClusterPartition` of `\mathrm{Fin}\,N$. -/
theorem isClusterPartition_truePartition {N K : ℕ} (Z : Fin N → Fin K) :
    ProbabilityTheory.IsClusterPartition Finset.univ (truePartition Z) id := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun i ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩
  · simp only [Finset.mem_biUnion, mem_truePartition, id_eq, Finset.mem_univ, iff_true]
    exact ⟨clusterClass Z (Z i), ⟨Z i, ⟨i, (mem_clusterClass Z (Z i) i).mpr rfl⟩, rfl⟩,
      (mem_clusterClass Z (Z i) i).mpr rfl⟩
  · obtain ⟨k₁, _, rfl⟩ := (mem_truePartition Z C₁).mp hC₁
    obtain ⟨k₂, _, rfl⟩ := (mem_truePartition Z C₂).mp hC₂
    exact clusterClass_disjoint Z (fun hk ↦ hne (congrArg (clusterClass Z) hk))

/-- For `K ≥ 2` mixture weights summing to `1`, the minimum weight is at most `1 / 2`. -/
lemma wMin_le_half_of_isProbDist {K : ℕ} (hK : 2 ≤ K) {w : Fin K → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) w ≤ 1 / 2 := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set wMin := Finset.univ.inf' hne w
  have hsum : (K : ℝ) * wMin ≤ 1 := by
    calc (K : ℝ) * wMin
        = ∑ _k ∈ (Finset.univ : Finset (Fin K)), wMin := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)), w k :=
          Finset.sum_le_sum fun k _ ↦ Finset.inf'_le w (Finset.mem_univ k)
      _ = 1 := hw.sum_eq_one
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hwMin_nonneg : 0 ≤ wMin := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hne w
    exact le_trans (hw.nonneg k) hk.symm.le
  nlinarith

end TruePartition

/-! ### 2. Hierarchical Agglomerative Clustering and Bracketed Linkages -/

section HierarchicalClustering

/-- Predicate characterizing a valid hierarchical agglomerative clustering (HAC) sequence
`(\mathcal{P}_\ell)_{\ell=0}^{N-1}` with linkage `L`: starting from singletons, each step
merges a pair of distinct blocks minimizing `L`, and terminating at `\{\mathrm{Fin}\,N\}`. -/
def IsHACSequence {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ)
    (P : Fin N → Finset (Finset (Fin N))) : Prop :=
  ∀ hN : 1 ≤ N,
    P ⟨0, hN⟩ = Finset.univ.image (fun i : Fin N ↦ ({i} : Finset (Fin N))) ∧
    (∀ ℓ : ℕ, ∀ hℓ : ℓ + 1 < N,
      ∃ A ∈ P ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩, ∃ B ∈ P ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩,
        A ≠ B ∧
        (∀ C ∈ P ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩,
          ∀ D ∈ P ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩, C ≠ D → L A B ≤ L C D) ∧
        P ⟨ℓ + 1, hℓ⟩ =
          insert (A ∪ B) (((P ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩).erase A).erase B)) ∧
    P ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = {Finset.univ}

private lemma hac_step_invariants {N : ℕ} {P_cur : Finset (Finset (Fin N))}
    {A B : Finset (Fin N)} {m : ℕ}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P_cur id)
    (hne : ∀ C ∈ P_cur, C.Nonempty) (hcard : P_cur.card = N - m)
    (hA : A ∈ P_cur) (hB : B ∈ P_cur) (hAB : A ≠ B) :
    ProbabilityTheory.IsClusterPartition Finset.univ
        (insert (A ∪ B) ((P_cur.erase A).erase B)) id ∧
      (∀ C ∈ insert (A ∪ B) ((P_cur.erase A).erase B), C.Nonempty) ∧
      (insert (A ∪ B) ((P_cur.erase A).erase B)).card = N - (m + 1) := by
  have hnotmem : A ∪ B ∉ (P_cur.erase A).erase B := fun hmem ↦ by
    obtain ⟨a, ha⟩ := hne A hA
    exact Finset.disjoint_left.mp (hpart.disjoint
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)) hA
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem))) (Finset.mem_union_left B ha) ha
  refine ⟨?_, fun C hC ↦ ?_, ?_⟩
  · rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨Finset.ext fun i ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne12 ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, id_eq, Finset.mem_univ,
        iff_true]
      obtain ⟨C, hC, hiC⟩ := hpart.exists_mem_of_mem (Finset.mem_univ i)
      by_cases hCA : C = A
      · exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_left B (hCA ▸ hiC)⟩
      · by_cases hCB : C = B
        · exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_right A (hCB ▸ hiC)⟩
        · exact ⟨C, Or.inr ⟨hCB, hCA, hC⟩, hiC⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hC₁ hC₂
      dsimp only [Function.onFun, id_eq]
      rcases hC₁ with rfl | ⟨h₁B, h₁A, h₁P⟩ <;> rcases hC₂ with rfl | ⟨h₂B, h₂A, h₂P⟩
      · exact absurd rfl hne12
      · exact Finset.disjoint_union_left.mpr
          ⟨hpart.disjoint hA h₂P h₂A.symm, hpart.disjoint hB h₂P h₂B.symm⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨hpart.disjoint h₁P hA h₁A, hpart.disjoint h₁P hB h₁B⟩
      · exact hpart.disjoint h₁P h₂P hne12
  · rcases Finset.mem_insert.mp hC with rfl | hCer
    · exact (hne A hA).inl
    · exact hne C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCer))
  · have hcard_ge : 2 ≤ P_cur.card := Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB⟩
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩),
      Finset.card_erase_of_mem hA, hcard]; omega

private lemma hac_zero_invariants {N : ℕ} :
    ProbabilityTheory.IsClusterPartition Finset.univ
        (Finset.univ.image (fun i : Fin N ↦ ({i} : Finset (Fin N)))) id ∧
      (∀ C ∈ Finset.univ.image (fun i : Fin N ↦ ({i} : Finset (Fin N))), C.Nonempty) ∧
      (Finset.univ.image (fun i : Fin N ↦ ({i} : Finset (Fin N)))).card = N - 0 := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨⟨by ext i; simp, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩, fun C hC ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
    obtain ⟨i₁, rfl⟩ := hC₁; obtain ⟨i₂, rfl⟩ := hC₂
    exact Finset.disjoint_singleton.mpr (fun hi ↦ hne (congrArg _ hi))
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exact Finset.singleton_nonempty i
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin, Nat.sub_zero]

/-- Invariant properties of any HAC sequence at step `\ell < N`: partition of `\mathrm{Fin}\,N`,
nonempty blocks, and block count `N - \ell`. -/
theorem hacSequence_invariants {N : ℕ} {L : Finset (Fin N) → Finset (Fin N) → ℝ}
    {P : Fin N → Finset (Finset (Fin N))} (hP : IsHACSequence L P) {ℓ : ℕ} (hℓ : ℓ < N) :
    ProbabilityTheory.IsClusterPartition Finset.univ (P ⟨ℓ, hℓ⟩) id ∧
      (∀ C ∈ P ⟨ℓ, hℓ⟩, C.Nonempty) ∧ (P ⟨ℓ, hℓ⟩).card = N - ℓ := by
  have hN : 1 ≤ N := by omega
  induction ℓ with
  | zero => rw [(hP hN).1]; exact hac_zero_invariants
  | succ k ih =>
    obtain ⟨hpart_k, hne_k, hcard_k⟩ := ih (Nat.lt_of_succ_lt hℓ)
    obtain ⟨A, hA, B, hB, hAB, _, hPsucc⟩ := (hP hN).2.1 k hℓ
    rw [hPsucc]; exact hac_step_invariants hpart_k hne_k hcard_k hA hB hAB

/-- Partition refinement along any HAC sequence: for `\ell_1 \le \ell_2 < N`, every block of
`\mathcal{P}_{\ell_1}` is contained in some block of `\mathcal{P}_{\ell_2}`. -/
theorem hacSequence_refines {N : ℕ} {L : Finset (Fin N) → Finset (Fin N) → ℝ}
    {P : Fin N → Finset (Finset (Fin N))} (hP : IsHACSequence L P)
    {ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) (hℓ₂ : ℓ₂ < N)
    {C : Finset (Fin N)} (hC : C ∈ P ⟨ℓ₁, lt_of_le_of_lt hle hℓ₂⟩) :
    ∃ C' ∈ P ⟨ℓ₂, hℓ₂⟩, C ⊆ C' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact ⟨C, hC, Finset.Subset.rfl⟩
  | succ k ih =>
    obtain ⟨C', hC', hsub⟩ := ih (Nat.le_add_right ℓ₁ k) (Nat.lt_of_succ_lt hℓ₂) hC
    obtain ⟨A, _, B, _, _, _, hPsucc⟩ := (hP (by omega)).2.1 (ℓ₁ + k) hℓ₂
    rw [show P ⟨ℓ₁ + (k + 1), hℓ₂⟩ = _ from hPsucc]
    by_cases hCA : C' = A
    · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hsub.trans (hCA ▸ Finset.subset_union_left)⟩
    · by_cases hCB : C' = B
      · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hsub.trans (hCB ▸ Finset.subset_union_right)⟩
      · exact ⟨C', Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC'⟩⟩), hsub⟩

/-- Single greedy merge step in hierarchical agglomerative clustering. -/
noncomputable def hacStep {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ)
    (P_cur : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  let pairs := (P_cur ×ˢ P_cur).filter (fun p ↦ p.1 ≠ p.2)
  if h : pairs.Nonempty then
    let p := Classical.choose (Finset.exists_min_image pairs (fun q ↦ L q.1 q.2) h)
    insert (p.1 ∪ p.2) ((P_cur.erase p.1).erase p.2)
  else P_cur

/-- Recursive helper defining the `k`-th partition of `hacSequence L`. -/
noncomputable def hacSeqAux {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ) :
    ℕ → Finset (Finset (Fin N))
  | 0 => Finset.univ.image (fun i : Fin N ↦ ({i} : Finset (Fin N)))
  | ℓ + 1 => hacStep L (hacSeqAux L ℓ)

private lemma hacSeqAux_step_of_card {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ)
    (P_cur : Finset (Finset (Fin N))) (hcard : 1 < P_cur.card) :
    ∃ A ∈ P_cur, ∃ B ∈ P_cur, A ≠ B ∧
      (∀ C ∈ P_cur, ∀ D ∈ P_cur, C ≠ D → L A B ≤ L C D) ∧
      hacStep L P_cur = insert (A ∪ B) ((P_cur.erase A).erase B) := by
  obtain ⟨C₀, hC₀, D₀, hD₀, hCD⟩ := Finset.one_lt_card.mp hcard
  let pairs := (P_cur ×ˢ P_cur).filter (fun p ↦ p.1 ≠ p.2)
  have hpairs : pairs.Nonempty :=
    ⟨(C₀, D₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC₀, hD₀⟩, hCD⟩⟩
  let ex := Finset.exists_min_image pairs (fun q ↦ L q.1 q.2) hpairs
  let p := Classical.choose ex
  have hp_mem := (Classical.choose_spec ex).1
  rw [Finset.mem_filter, Finset.mem_product] at hp_mem
  refine ⟨p.1, hp_mem.1.1, p.2, hp_mem.1.2, hp_mem.2, fun C hC D hD hne ↦
    (Classical.choose_spec ex).2 (C, D)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC, hD⟩, hne⟩), ?_⟩
  rw [hacStep]; split_ifs with h
  · rfl
  · exact absurd hpairs h

private lemma hacSeqAux_spec {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ) :
    ∀ ℓ : ℕ, ℓ < N →
      ProbabilityTheory.IsClusterPartition Finset.univ (hacSeqAux L ℓ) id ∧
        (∀ C ∈ hacSeqAux L ℓ, C.Nonempty) ∧ (hacSeqAux L ℓ).card = N - ℓ := by
  intro ℓ; induction ℓ with
  | zero => intro _; exact hac_zero_invariants
  | succ k ih =>
    intro hℓ; obtain ⟨hpart_k, hne_k, hcard_k⟩ := ih (Nat.lt_of_succ_lt hℓ)
    obtain ⟨A, hA, B, hB, hAB, _, hstep_eq⟩ :=
      hacSeqAux_step_of_card L (hacSeqAux L k) (by rw [hcard_k]; omega)
    change hacStep L (hacSeqAux L k) = _ at hstep_eq
    rw [hacSeqAux, hstep_eq]; exact hac_step_invariants hpart_k hne_k hcard_k hA hB hAB

/-- Canonical deterministic hierarchical agglomerative clustering sequence associated with linkage
`L`. -/
noncomputable def hacSequence {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ) :
    Fin N → Finset (Finset (Fin N)) := fun ℓ ↦ hacSeqAux L ℓ.1

/-- The canonical sequence `hacSequence L` satisfies `IsHACSequence L`. -/
theorem isHACSequence_hacSequence {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ) :
    IsHACSequence L (hacSequence L) := by
  intro hN; refine ⟨rfl, fun ℓ hℓ ↦ ?_, ?_⟩
  · obtain ⟨_, _, hcard_k⟩ := hacSeqAux_spec L ℓ (Nat.lt_of_succ_lt hℓ)
    exact hacSeqAux_step_of_card L (hacSeqAux L ℓ) (by rw [hcard_k]; omega)
  · have hlast := hacSeqAux_spec L (N - 1) (Nat.sub_lt hN zero_lt_one)
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp
      (by rw [hlast.2.2]; omega : (hacSeqAux L (N - 1)).card = 1)
    have huniv : Finset.univ = C := by
      rw [← hlast.1.biUnion_eq]; change (hacSeqAux L (N - 1)).biUnion id = C
      rw [hC, Finset.singleton_biUnion, id_eq]
    dsimp only [hacSequence]; rw [hC, huniv]

/-- Canonical `K`-cluster partition obtained by cutting the HAC sequence of linkage `L` at
`N - K` merges (returning `\emptyset` outside `1 \le K \le N`). -/
noncomputable def hacPartitionOfLinkage {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ)
    (K : ℕ) : Finset (Finset (Fin N)) :=
  if h : 1 ≤ K ∧ K ≤ N then hacSequence L ⟨N - K, by omega⟩ else ∅

lemma hacPartitionOfLinkage_def {N : ℕ} (L : Finset (Fin N) → Finset (Fin N) → ℝ) (K : ℕ) :
    hacPartitionOfLinkage L K =
      if h : 1 ≤ K ∧ K ≤ N then hacSequence L ⟨N - K, by omega⟩ else ∅ := rfl

/-- Canonical `K`-cluster partition obtained by cutting the HAC dendrogram of dissimilarity `d`
and linkage family `L` at `K` clusters. -/
noncomputable def hacPartition {N : ℕ} (d : Fin N → Fin N → ℝ)
    (L : (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ) (K : ℕ) :
    Finset (Finset (Fin N)) := hacPartitionOfLinkage (L d) K

lemma hacPartition_def {N : ℕ} (d : Fin N → Fin N → ℝ)
    (L : (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ) (K : ℕ) :
    hacPartition d L K = hacPartitionOfLinkage (L d) K := rfl

/-- Bracketed linkage predicate: for all nonempty disjoint `A, B`, `L(A, B)` lies between
`\min_{a \in A, b \in B} d(a, b)` and `\max_{a \in A, b \in B} d(a, b)`. -/
def IsBracketedLinkage {N : ℕ} (d : Fin N → Fin N → ℝ)
    (L : Finset (Fin N) → Finset (Fin N) → ℝ) : Prop :=
  ∀ A B : Finset (Fin N), A.Nonempty → B.Nonempty → Disjoint A B →
    (∃ a ∈ A, ∃ b ∈ B, d a b ≤ L A B) ∧ (∃ a ∈ A, ∃ b ∈ B, L A B ≤ d a b)

/-- Equivalence between `IsBracketedLinkage` and `Finset.inf'` / `Finset.sup'` bounds over
`A \times B`. -/
theorem isBracketedLinkage_iff_inf'_le_sup' {N : ℕ} (d : Fin N → Fin N → ℝ)
    (L : Finset (Fin N) → Finset (Fin N) → ℝ) :
    IsBracketedLinkage d L ↔
      ∀ (A B : Finset (Fin N)) (hA : A.Nonempty) (hB : B.Nonempty), Disjoint A B →
        (A ×ˢ B).inf' (hA.product hB) (fun p ↦ d p.1 p.2) ≤ L A B ∧
        L A B ≤ (A ×ˢ B).sup' (hA.product hB) (fun p ↦ d p.1 p.2) := by
  constructor
  · intro hL A B hA hB hdisj
    obtain ⟨⟨a₁, ha₁, b₁, hb₁, hle⟩, ⟨a₂, ha₂, b₂, hb₂, hge⟩⟩ := hL A B hA hB hdisj
    have hp₁ : (a₁, b₁) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha₁, hb₁⟩
    have hp₂ : (a₂, b₂) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha₂, hb₂⟩
    exact ⟨(Finset.inf'_le (fun p : Fin N × Fin N ↦ d p.1 p.2) hp₁).trans hle,
      hge.trans (Finset.le_sup' (fun p : Fin N × Fin N ↦ d p.1 p.2) hp₂)⟩
  · intro h A B hA hB hdisj; obtain ⟨hinf, hsup⟩ := h A B hA hB hdisj
    obtain ⟨⟨a₁, b₁⟩, hp₁, heq₁⟩ :=
      Finset.exists_mem_eq_inf' (hA.product hB) (fun p : Fin N × Fin N ↦ d p.1 p.2)
    obtain ⟨⟨a₂, b₂⟩, hp₂, heq₂⟩ :=
      Finset.exists_mem_eq_sup' (hA.product hB) (fun p : Fin N × Fin N ↦ d p.1 p.2)
    rw [Finset.mem_product] at hp₁ hp₂
    exact ⟨⟨a₁, hp₁.1, b₁, hp₁.2, heq₁ ▸ hinf⟩, ⟨a₂, hp₂.1, b₂, hp₂.2, heq₂ ▸ hsup⟩⟩

/-- Single linkage `L_{\mathrm{SL}}(A, B) = \min_{a \in A, b \in B} d(a, b)` (returning `0` when
either block is empty). -/
def singleLinkage {N : ℕ} (d : Fin N → Fin N → ℝ) (A B : Finset (Fin N)) : ℝ :=
  if h : (A ×ˢ B).Nonempty then (A ×ˢ B).inf' h (fun p ↦ d p.1 p.2) else 0

/-- Average linkage `L_{\mathrm{AL}}(A, B) = \frac{1}{|A||B|} \sum_{a \in A} \sum_{b \in B}
d(a, b)` (returning `0` when either block is empty). -/
noncomputable def averageLinkage {N : ℕ} (d : Fin N → Fin N → ℝ) (A B : Finset (Fin N)) : ℝ :=
  if A.Nonempty ∧ B.Nonempty then
    (∑ a ∈ A, ∑ b ∈ B, d a b) / ((A.card : ℝ) * (B.card : ℝ))
  else 0

/-- Single linkage is a bracketed linkage. -/
theorem isBracketedLinkage_singleLinkage {N : ℕ} (d : Fin N → Fin N → ℝ) :
    IsBracketedLinkage d (singleLinkage d) := by
  rw [isBracketedLinkage_iff_inf'_le_sup']
  intro A B hA hB _; rw [singleLinkage]; split_ifs with h
  · obtain ⟨⟨a, b⟩, hab, heq⟩ :=
      Finset.exists_mem_eq_inf' (hA.product hB) (fun p : Fin N × Fin N ↦ d p.1 p.2)
    exact ⟨le_rfl, heq ▸ Finset.le_sup' (fun p : Fin N × Fin N ↦ d p.1 p.2) hab⟩
  · exact absurd (hA.product hB) h

/-- Complete linkage (`ProbabilityTheory.completeLinkageDist`) is a bracketed linkage. -/
theorem isBracketedLinkage_completeLinkageDist {N : ℕ} (d : Fin N → Fin N → ℝ) :
    IsBracketedLinkage d (ProbabilityTheory.completeLinkageDist d) := by
  intro A B hA hB _
  obtain ⟨a, ha, b, hb, heq⟩ := ProbabilityTheory.exists_mem_eq_completeLinkageDist d hA hB
  exact ⟨⟨a, ha, b, hb, heq.ge⟩, ⟨a, ha, b, hb, heq.le⟩⟩

/-- Average linkage is a bracketed linkage. -/
theorem isBracketedLinkage_averageLinkage {N : ℕ} (d : Fin N → Fin N → ℝ) :
    IsBracketedLinkage d (averageLinkage d) := by
  rw [isBracketedLinkage_iff_inf'_le_sup']
  intro A B hA hB _; rw [averageLinkage]; split_ifs with h
  · have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
    have hlow : ((A ×ˢ B).inf' (hA.product hB) (fun p ↦ d p.1 p.2)) *
        ((A.card : ℝ) * (B.card : ℝ)) ≤ ∑ a ∈ A, ∑ b ∈ B, d a b := by
      have hs : ∑ _a ∈ A, ∑ _b ∈ B, (A ×ˢ B).inf' (hA.product hB) (fun p ↦ d p.1 p.2) ≤
          ∑ a ∈ A, ∑ b ∈ B, d a b := Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ by
        have hp : (a, b) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha, hb⟩
        exact Finset.inf'_le (fun p : Fin N × Fin N ↦ d p.1 p.2) hp
      simp only [Finset.sum_const, nsmul_eq_mul] at hs; linarith
    have hhigh : ∑ a ∈ A, ∑ b ∈ B, d a b ≤
        ((A ×ˢ B).sup' (hA.product hB) (fun p ↦ d p.1 p.2)) *
          ((A.card : ℝ) * (B.card : ℝ)) := by
      have hs : ∑ a ∈ A, ∑ b ∈ B, d a b ≤
          ∑ _a ∈ A, ∑ _b ∈ B, (A ×ˢ B).sup' (hA.product hB) (fun p ↦ d p.1 p.2) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ by
          have hp : (a, b) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨ha, hb⟩
          exact Finset.le_sup' (fun p : Fin N × Fin N ↦ d p.1 p.2) hp
      simp only [Finset.sum_const, nsmul_eq_mul] at hs; linarith
    exact ⟨(le_div_iff₀ hpos).mpr hlow, (div_le_iff₀ hpos).mpr hhigh⟩
  · exact absurd ⟨hA, hB⟩ h

/-- Union decomposition on the left for `singleLinkage`. -/
lemma singleLinkage_union_left {N : ℕ} (d : Fin N → Fin N → ℝ)
    {A B C : Finset (Fin N)} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    singleLinkage d (A ∪ B) C = min (singleLinkage d A C) (singleLinkage d B C) := by
  have hAC : (A ×ˢ C).Nonempty := hA.product hC
  have hBC : (B ×ˢ C).Nonempty := hB.product hC
  have hABC : ((A ∪ B) ×ˢ C).Nonempty := hA.inl.product hC
  simp only [singleLinkage, hABC, ↓reduceDIte, hAC, hBC]
  simp_rw [Finset.union_product]; exact Finset.inf'_union hAC hBC (fun p ↦ d p.1 p.2)

/-- Union decomposition on the right for `singleLinkage`. -/
lemma singleLinkage_union_right {N : ℕ} (d : Fin N → Fin N → ℝ)
    {A B C : Finset (Fin N)} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    singleLinkage d A (B ∪ C) = min (singleLinkage d A B) (singleLinkage d A C) := by
  have hAB : (A ×ˢ B).Nonempty := hA.product hB
  have hAC : (A ×ˢ C).Nonempty := hA.product hC
  have hABC : (A ×ˢ (B ∪ C)).Nonempty := hA.product hB.inl
  simp only [singleLinkage, hABC, ↓reduceDIte, hAB, hAC]
  simp_rw [Finset.product_union]; exact Finset.inf'_union hAB hAC (fun p ↦ d p.1 p.2)

/-- **Deterministic bracketed-linkage recovery**: whenever within-class dissimilarities are at
most `u` and between-class dissimilarities are at least `v` with `u < v`, cutting any HAC sequence
of any bracketed linkage `L` at `K` blocks recovers `truePartition Z`. -/
theorem hac_eq_truePartition_of_bounds {N K : ℕ} (Z : Fin N → Fin K)
    (d : Fin N → Fin N → ℝ) (L : Finset (Fin N) → Finset (Fin N) → ℝ)
    (P : Fin N → Finset (Finset (Fin N))) {u v : ℝ}
    (hK : 1 ≤ K) (hKN : K ≤ N)
    (hne : ∀ k : Fin K, (clusterClass Z k).Nonempty)
    (hin : ∀ i j : Fin N, Z i = Z j → d i j ≤ u)
    (hout : ∀ i j : Fin N, Z i ≠ Z j → v ≤ d i j)
    (huv : u < v) (hL : IsBracketedLinkage d L) (hP : IsHACSequence L P) :
    P ⟨N - K, by omega⟩ = truePartition Z := by
  have hKpos : 0 < K := by omega
  have hNpos : 1 ≤ N := by omega
  have hsub_step : ∀ ℓ : ℕ, ∀ hℓ : ℓ ≤ N - K,
      ∀ C ∈ P ⟨ℓ, by omega⟩, ∃ k : Fin K, C ⊆ clusterClass Z k := by
    intro ℓ; induction ℓ with
    | zero =>
      intro _ C hC; rw [(hP hNpos).1] at hC; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨Z i, fun j hj ↦ (mem_clusterClass Z (Z i) j).mpr
        ((Finset.mem_singleton.mp hj).symm ▸ rfl)⟩
    | succ m ih =>
      intro hℓ C hC; have ih_m := ih (by omega : m ≤ N - K)
      obtain ⟨hpart_m, hne_m, hcard_m⟩ := hacSequence_invariants hP (by omega : m < N)
      let f : Finset (Fin N) → Fin K := fun X ↦
        if h : ∃ k : Fin K, X ⊆ clusterClass Z k then h.choose else ⟨0, hKpos⟩
      have hf_spec : ∀ X ∈ P ⟨m, by omega⟩, X ⊆ clusterClass Z (f X) := fun X hX ↦ by
        dsimp only [f]; split_ifs with h
        · exact h.choose_spec
        · exact absurd (ih_m X hX) h
      have hcard_lt : (Finset.univ : Finset (Fin K)).card < (P ⟨m, by omega⟩).card := by
        rw [Finset.card_univ, Fintype.card_fin, hcard_m]; omega
      obtain ⟨C₁, hC₁, C₂, hC₂, hC12, hf12⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hcard_lt
          (fun _ _ ↦ Finset.mem_univ _)
      have hC₁_sub := hf_spec C₁ hC₁; have hC₂_sub := hf12 ▸ hf_spec C₂ hC₂
      obtain ⟨_, ⟨a', ha', b', hb', hL12⟩⟩ :=
        hL C₁ C₂ (hne_m C₁ hC₁) (hne_m C₂ hC₂) (hpart_m.disjoint hC₁ hC₂ hC12)
      have hL12_le : L C₁ C₂ ≤ u := hL12.trans (hin a' b'
        (((mem_clusterClass Z (f C₁) a').mp (hC₁_sub ha')).trans
          ((mem_clusterClass Z (f C₁) b').mp (hC₂_sub hb')).symm))
      obtain ⟨A, hA, B, hB, hAB, hminAB, hPsucc⟩ := (hP hNpos).2.1 m (by omega : m + 1 < N)
      have hLAB_le := (hminAB C₁ hC₁ C₂ hC₂ hC12).trans hL12_le
      have hkAB : f A = f B := by
        by_contra hne_k
        obtain ⟨⟨x, hx, y, hy, hxy⟩, _⟩ :=
          hL A B (hne_m A hA) (hne_m B hB) (hpart_m.disjoint hA hB hAB)
        linarith [hout x y (fun h ↦ hne_k
          (((mem_clusterClass Z (f A) x).mp (hf_spec A hA hx)).symm.trans
            (h.trans ((mem_clusterClass Z (f B) y).mp (hf_spec B hB hy)))))]
      rw [hPsucc] at hC; rcases Finset.mem_insert.mp hC with rfl | hCer
      · exact ⟨f A, Finset.union_subset (hf_spec A hA) (hkAB ▸ hf_spec B hB)⟩
      · exact ih_m C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCer))
  set P_cut := P ⟨N - K, by omega⟩
  obtain ⟨hpart, _, hcard⟩ := hacSequence_invariants hP (by omega : N - K < N)
  have hsub_all := hsub_step (N - K) le_rfl
  let g : Finset (Fin N) → Fin K := fun C ↦
    if h : ∃ k : Fin K, C ⊆ clusterClass Z k then h.choose else ⟨0, hKpos⟩
  have hg_spec : ∀ C ∈ P_cut, C ⊆ clusterClass Z (g C) := fun C hC ↦ by
    dsimp only [g]; split_ifs with h
    · exact h.choose_spec
    · exact absurd (hsub_all C hC) h
  have hsurj : ∀ k : Fin K, ∃ C ∈ P_cut, g C = k := by
    intro k; obtain ⟨i, hi⟩ := hne k
    obtain ⟨C, hC, hiC⟩ := hpart.exists_mem_of_mem (Finset.mem_univ i)
    refine ⟨C, hC, ?_⟩; have hi_k' := hg_spec C hC hiC
    rw [mem_clusterClass] at hi hi_k'; exact hi_k'.symm.trans hi
  have hinj : ∀ C₁ ∈ P_cut, ∀ C₂ ∈ P_cut, g C₁ = g C₂ → C₁ = C₂ := by
    let gSub : ↥P_cut → Fin K := fun C ↦ g C.1
    have hgSub_bij : Function.Bijective gSub :=
      (Fintype.bijective_iff_surjective_and_card gSub).mpr
        ⟨fun k ↦ let ⟨C, hC, hk⟩ := hsurj k; ⟨⟨C, hC⟩, hk⟩,
         by rw [Fintype.card_coe, Fintype.card_fin, hcard]; omega⟩
    intro C₁ hC₁ C₂ hC₂ heq
    have heq' : gSub ⟨C₁, hC₁⟩ = gSub ⟨C₂, hC₂⟩ := heq
    exact congrArg Subtype.val (hgSub_bij.injective heq')
  have hblk_eq : ∀ C ∈ P_cut, C = clusterClass Z (g C) := by
    intro C hC; refine Finset.Subset.antisymm (hg_spec C hC) (fun j hj ↦ ?_)
    obtain ⟨C', hC', hjC'⟩ := hpart.exists_mem_of_mem (Finset.mem_univ j)
    have hj_k' := hg_spec C' hC' hjC'; rw [mem_clusterClass] at hj hj_k'
    exact (hinj C' hC' C hC (hj_k'.symm.trans hj)) ▸ hjC'
  rw [truePartition_eq_image_of_nonempty Z hne]; ext C; rw [Finset.mem_image]
  refine ⟨fun hC ↦ ⟨g C, Finset.mem_univ _, (hblk_eq C hC).symm⟩, ?_⟩
  rintro ⟨k, _, rfl⟩; obtain ⟨C, hC, rfl⟩ := hsurj k; rwa [← hblk_eq C hC]

/-- **Deterministic single-linkage threshold recovery**: for any threshold `t \in [u, v)`,
`ProbabilityTheory.singleLinkPartition Finset.univ d t` equals `truePartition Z`. -/
theorem singleLinkPartition_eq_truePartition_of_bounds {N K : ℕ} (Z : Fin N → Fin K)
    (d : Fin N → Fin N → ℝ) {u v t : ℝ}
    (hne : ∀ k : Fin K, (clusterClass Z k).Nonempty)
    (hin : ∀ i j : Fin N, Z i = Z j → d i j ≤ u)
    (hout : ∀ i j : Fin N, Z i ≠ Z j → v ≤ d i j) (ht : t ∈ Set.Ico u v) :
    ProbabilityTheory.singleLinkPartition Finset.univ d t = truePartition Z := by
  have hclus : ∀ x : Fin N,
      ProbabilityTheory.singleLinkCluster Finset.univ d t x = clusterClass Z (Z x) := by
    intro x; ext y
    rw [ProbabilityTheory.mem_singleLinkCluster, ProbabilityTheory.singleLinkRel_iff,
      mem_clusterClass]
    constructor
    · rintro ⟨-, -, hrel⟩; induction hrel with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rw [ProbabilityTheory.singleLinkStep_iff] at hbc; by_contra hne_z
        linarith [hout b c (fun h ↦ hne_z (h.symm.trans ih)), hbc.2.2, ht.2]
    · intro hyx; refine ⟨Finset.mem_univ x, Finset.mem_univ y, Relation.ReflTransGen.single ?_⟩
      exact ⟨Finset.mem_univ x, Finset.mem_univ y, (hin x y hyx.symm).trans ht.1⟩
  rw [truePartition_eq_image_of_nonempty Z hne]; ext C
  rw [ProbabilityTheory.mem_singleLinkPartition, Finset.mem_image]
  refine ⟨fun ⟨x, _, hC⟩ ↦ ⟨Z x, Finset.mem_univ _, hC ▸ (hclus x).symm⟩, ?_⟩
  rintro ⟨k, _, rfl⟩; obtain ⟨x, hx⟩ := hne k; rw [mem_clusterClass] at hx
  exact ⟨x, Finset.mem_univ x, hx ▸ hclus x⟩

end HierarchicalClustering

end Papers.arxiv_2609_21985
