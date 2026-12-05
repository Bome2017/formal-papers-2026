module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Papers.arxiv_2608_10922.LocalKL
public import Papers.arxiv_2608_10922.SLWeightEnumerators

/-!
# Blockwise Unitary Weight Enumerators, MacWilliams Identity, and Erasure Correctability

This module formalizes Section IV-A (Theorem 2(2)–(3) and bundled Theorem 2), Section IV-B
(Equations (3)–(4), Corollary 1, and Theorem 3), and Equation (6) of Section V of
`arXiv:2608.10922v1` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_10922.blockSlice`, `Papers.arxiv_2608_10922.ofBlockSlices`,
  `Papers.arxiv_2608_10922.hasBlockCardProfile`,
  `Papers.arxiv_2608_10922.complementProfile`: blockwise coordinate slices $S_\ell$,
  cardinality profiles $|S_\ell| = i_\ell$, and complement profiles $N - \boldsymbol{i}$.
* `Papers.arxiv_2608_10922.partialTraceCompl`, `Papers.arxiv_2608_10922.partialTraceOn`:
  partial traces $\mathrm{Tr}_{S^c}(M)$ and $\mathrm{Tr}_S(M)$.
* `Papers.arxiv_2608_10922.unitaryWeightEnumeratorSubsetA`,
  `Papers.arxiv_2608_10922.unitaryWeightEnumeratorSubsetB`,
  `Papers.arxiv_2608_10922.unitaryWeightEnumeratorA`,
  `Papers.arxiv_2608_10922.unitaryWeightEnumeratorB`: subset and blockwise unitary weight
  enumerators $A_S^{\mathrm{U}}, B_S^{\mathrm{U}}, A_{\boldsymbol{i}}^{\mathrm{U}},
  B_{\boldsymbol{i}}^{\mathrm{U}}$ (Equations (3)–(4)).
* `Papers.arxiv_2608_10922.enumBinomCoeff`: blockwise binomial conversion coefficient
  $c(\boldsymbol{k}, \boldsymbol{i}) = \prod_{\ell=1}^s \binom{N - k_\ell}{N - i_\ell}$.

## Main theorems

* `slWeightEnumeratorA_eq_mul_slWeightEnumeratorB_of_mem_correctablePatterns`:
  Theorem 2(2) ($A_{\boldsymbol{i}}^{\mathrm{SL}} = K B_{\boldsymbol{i}}^{\mathrm{SL}}$ on
  $\mathcal{T}_{d,\delta}$).
* `unitaryWeightEnumeratorA_eq_sum_sl`, `unitaryWeightEnumeratorB_eq_sum_sl`:
  Corollary 1, relating blockwise unitary and SL enumerators.
* `slWeightEnumeratorB_eq_macwilliams`:
  Theorem 2(3), blockwise MacWilliams identity.
* `blockwise_sl_weight_enumerator_properties`,
  `blockwise_sl_weight_enumerator_properties_of_isDisjointQuantumLRC`:
  bundled Theorem 2, both via local distance and directly from
  `IsDisjointQuantumLRC`.
* `unitaryWeightEnumeratorA_le_mul_B`, `mul_unitaryWeightEnumeratorB_eq_A_iff`:
  Theorem 3 with operational `IsErasureCorrectable`.
* `unitaryWeightEnumeratorA_eq_mul_A_complementProfile_of_mem_correctablePatterns`,
  `unitaryWeightEnumeratorA_eq_mul_A_complementProfile_of_isDisjointQuantumLRC`:
  Equation (6).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_10922

open Finset Matrix

/-! ### 1. Theorem 2(2): Equality on correctable erasure patterns -/

/-- **Theorem 2(2) (`\label{thm:LRCweight}`, $A_{\boldsymbol{i}}^{\mathrm{SL}} =
K B_{\boldsymbol{i}}^{\mathrm{SL}}$ on $\mathcal{T}_{d,\delta}$)**. -/
theorem slWeightEnumeratorA_eq_mul_slWeightEnumeratorB_of_mem_correctablePatterns
    {s N q K d δ : ℕ} [NeZero q] {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    {i : Fin s → Fin (N + 1)} (hi : i ∈ correctablePatterns s N d δ) :
    slWeightEnumeratorA P i = (K : ℝ) * slWeightEnumeratorB P i := by
  have hP' := (isCodeProjector_def P K).mp hP
  rw [slWeightEnumeratorA_eq_mul_slWeightEnumeratorB_iff hP]
  intro u hu
  exact detectable_errorBasisOp_of_mem_correctablePatterns hP'.2.1 hP.posSemidef hglob hloc
    (hu ▸ hi)

/-! ### 2. Block slices, cardinality profiles, and complement profiles -/

/-- Block slice $S_\ell = \{r \in [N] \mid (\ell, r) \in S\} \subseteq [N]$ of a subset
$S \subseteq [s] \times [N]$. -/
def blockSlice {s N : ℕ} (S : Finset (Fin s × Fin N)) (ℓ : Fin s) : Finset (Fin N) :=
  univ.filter (fun r ↦ (ℓ, r) ∈ S)

/-- Definitional expansion of `blockSlice`. -/
theorem blockSlice_def {s N : ℕ} (S : Finset (Fin s × Fin N)) (ℓ : Fin s) :
    blockSlice S ℓ = univ.filter (fun r ↦ (ℓ, r) ∈ S) := by rfl

/-- Membership characterization for `blockSlice`. -/
@[simp]
theorem mem_blockSlice_iff {s N : ℕ} (S : Finset (Fin s × Fin N)) (ℓ : Fin s) (r : Fin N) :
    r ∈ blockSlice S ℓ ↔ (ℓ, r) ∈ S := by
  simp [blockSlice_def]

/-- Inverse assembly of a family of block slices
$F : \mathrm{Fin}\; s \to \mathrm{Finset}\; (\mathrm{Fin}\; N)$ into a subset of
$\mathrm{Fin}\; s \times \mathrm{Fin}\; N$. -/
def ofBlockSlices {s N : ℕ} (F : Fin s → Finset (Fin N)) : Finset (Fin s × Fin N) :=
  univ.filter (fun p : Fin s × Fin N ↦ p.2 ∈ F p.1)

/-- Definitional expansion of `ofBlockSlices`. -/
theorem ofBlockSlices_def {s N : ℕ} (F : Fin s → Finset (Fin N)) :
    ofBlockSlices F = univ.filter (fun p : Fin s × Fin N ↦ p.2 ∈ F p.1) := by rfl

/-- Membership characterization for `ofBlockSlices`. -/
@[simp]
theorem mem_ofBlockSlices_iff {s N : ℕ} (F : Fin s → Finset (Fin N)) (p : Fin s × Fin N) :
    p ∈ ofBlockSlices F ↔ p.2 ∈ F p.1 := by
  simp [ofBlockSlices_def]

/-- `blockSlice (ofBlockSlices F) ℓ = F ℓ`. -/
@[simp]
theorem blockSlice_ofBlockSlices {s N : ℕ} (F : Fin s → Finset (Fin N)) (ℓ : Fin s) :
    blockSlice (ofBlockSlices F) ℓ = F ℓ := by ext r; simp

/-- `ofBlockSlices (blockSlice S) = S`. -/
@[simp]
theorem ofBlockSlices_blockSlice {s N : ℕ} (S : Finset (Fin s × Fin N)) :
    ofBlockSlices (blockSlice S) = S := by ext ⟨ℓ, r⟩; simp

/-- `T ⊆ S` iff `blockSlice T ℓ ⊆ blockSlice S ℓ` for every block `ℓ`. -/
theorem subset_iff_forall_blockSlice_subset {s N : ℕ} (T S : Finset (Fin s × Fin N)) :
    T ⊆ S ↔ ∀ ℓ : Fin s, blockSlice T ℓ ⊆ blockSlice S ℓ := by simp [subset_iff, Prod.forall]

/-- Block slice of the complement: `blockSlice (Sᶜ) ℓ = (blockSlice S ℓ)ᶜ`. -/
@[simp]
theorem blockSlice_compl {s N : ℕ} (S : Finset (Fin s × Fin N)) (ℓ : Fin s) :
    blockSlice Sᶜ ℓ = (blockSlice S ℓ)ᶜ := by ext r; simp

/-- Cardinality of $S \subseteq [s] \times [N]$ is $\sum_{\ell=1}^s |S_\ell|$. -/
theorem card_eq_sum_card_blockSlice {s N : ℕ} (S : Finset (Fin s × Fin N)) :
    S.card = ∑ ℓ : Fin s, (blockSlice S ℓ).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (fun p _ ↦ mem_univ p.1)]
  refine sum_congr rfl fun ℓ _ ↦ card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter] at hp; simp [← hp.2, hp.1]
  · intro p₁ hp₁ p₂ hp₂ h; simp only [mem_filter] at hp₁ hp₂
    exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
  · intro r hr; simp only [mem_blockSlice_iff] at hr
    exact ⟨(ℓ, r), mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

/-- Predicate that a subset $S \subseteq [s] \times [N]$ has blockwise cardinality profile
$\boldsymbol{i} \in \mathcal{I}_N^s$: $|S_\ell| = i_\ell$ for all $\ell \in [s]$. -/
def hasBlockCardProfile {s N : ℕ} (S : Finset (Fin s × Fin N))
    (i : Fin s → Fin (N + 1)) : Prop :=
  ∀ ℓ : Fin s, (blockSlice S ℓ).card = (i ℓ).1

/-- Definitional expansion of `hasBlockCardProfile`. -/
theorem hasBlockCardProfile_def {s N : ℕ} (S : Finset (Fin s × Fin N))
    (i : Fin s → Fin (N + 1)) :
    hasBlockCardProfile S i ↔ ∀ ℓ : Fin s, (blockSlice S ℓ).card = (i ℓ).1 := by rfl

/-- Decidability of `hasBlockCardProfile`. -/
instance instDecidableHasBlockCardProfile {s N : ℕ} (S : Finset (Fin s × Fin N))
    (i : Fin s → Fin (N + 1)) : Decidable (hasBlockCardProfile S i) :=
  inferInstanceAs (Decidable (∀ ℓ : Fin s, (blockSlice S ℓ).card = (i ℓ).1))

/-- If `hasBlockCardProfile S i`, then `S.card = ∑ ℓ, (i ℓ).1`. -/
theorem card_eq_sum_of_hasBlockCardProfile {s N : ℕ}
    {S : Finset (Fin s × Fin N)} {i : Fin s → Fin (N + 1)} (hS : hasBlockCardProfile S i) :
    S.card = ∑ ℓ : Fin s, (i ℓ).1 := by
  rw [card_eq_sum_card_blockSlice]; exact sum_congr rfl fun ℓ _ ↦ hS ℓ

/-- Complement profile $N - \boldsymbol{i} = (N - i_1, \dots, N - i_s) \in \mathcal{I}_N^s$. -/
def complementProfile {s N : ℕ} (i : Fin s → Fin (N + 1)) : Fin s → Fin (N + 1) :=
  fun ℓ ↦ ⟨N - (i ℓ).1, Nat.lt_succ_of_le (Nat.sub_le N _)⟩

/-- Definitional expansion of `complementProfile`. -/
theorem complementProfile_def {s N : ℕ} (i : Fin s → Fin (N + 1)) :
    complementProfile i = fun ℓ ↦ ⟨N - (i ℓ).1, Nat.lt_succ_of_le (Nat.sub_le N _)⟩ := by rfl

/-- Coordinate value of `complementProfile`: `(complementProfile i ℓ).1 = N - (i ℓ).1`. -/
@[simp]
theorem complementProfile_coe {s N : ℕ} (i : Fin s → Fin (N + 1)) (ℓ : Fin s) :
    (complementProfile i ℓ).1 = N - (i ℓ).1 := by rfl

/-- `complementProfile` is an involution: $N - (N - \boldsymbol{i}) = \boldsymbol{i}$. -/
@[simp]
theorem complementProfile_complementProfile {s N : ℕ} (i : Fin s → Fin (N + 1)) :
    complementProfile (complementProfile i) = i := by
  ext ℓ; simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (i ℓ).2)]

/-- `hasBlockCardProfile (Sᶜ) (complementProfile i) ↔ hasBlockCardProfile S i`. -/
theorem hasBlockCardProfile_compl_iff {s N : ℕ}
    (S : Finset (Fin s × Fin N)) (i : Fin s → Fin (N + 1)) :
    hasBlockCardProfile Sᶜ (complementProfile i) ↔ hasBlockCardProfile S i := by
  rw [hasBlockCardProfile_def, hasBlockCardProfile_def]
  refine forall_congr' fun ℓ ↦ ?_
  have hle : (blockSlice S ℓ).card ≤ N := by simpa using card_le_univ (blockSlice S ℓ)
  have hle_i : (i ℓ).1 ≤ N := Nat.lt_succ_iff.mp (i ℓ).2
  rw [complementProfile_coe, blockSlice_compl, card_compl, Fintype.card_fin]; omega

/-- For any basis index $u$, `blockSlice (errorOpSupport u) ℓ = blockOpSupport (u ℓ)`. -/
@[simp]
theorem blockSlice_errorOpSupport {s N q : ℕ}
    (u : Fin s → Fin N → ZMod q × ZMod q) (ℓ : Fin s) :
    blockSlice (errorOpSupport u) ℓ = blockOpSupport (u ℓ) := by ext r; simp

/-- `errorBlockWeight u = i` iff `hasBlockCardProfile (errorOpSupport u) i`. -/
theorem errorBlockWeight_eq_iff_hasBlockCardProfile {s N q : ℕ}
    (u : Fin s → Fin N → ZMod q × ZMod q) (i : Fin s → Fin (N + 1)) :
    errorBlockWeight u = i ↔ hasBlockCardProfile (errorOpSupport u) i := by
  simp [hasBlockCardProfile_def, funext_iff, Fin.ext_iff, blockOpWeight_def]

private theorem pairwiseDisjoint_filter_errorOpSupport {s N q : ℕ} [NeZero q]
    (F : Finset (Finset (Fin s × Fin N))) :
    (F : Set (Finset (Fin s × Fin N))).PairwiseDisjoint
      (fun T ↦ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u = T)) := by
  intro T₁ _ T₂ _ hne; rw [Function.onFun, disjoint_left]; intro u hu₁ hu₂
  simp only [mem_filter, mem_univ, true_and] at hu₁ hu₂; exact hne (hu₁.symm.trans hu₂)

private theorem inv_pow_natCast_complex_eq_ofReal (q e : ℕ) :
    (((q : ℂ) ^ e)⁻¹ : ℂ) = ((((q : ℝ) ^ e)⁻¹ : ℝ) : ℂ) := by push_cast; rfl

/-- Decomposition of $A_{\boldsymbol{i}}^{\mathrm{SL}}(M_1, M_2)$ over supports $T$ with
$|T_\ell| = i_\ell$. -/
theorem slWeightEnumeratorComplexA_eq_sum_support {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorComplexA M₁ M₂ i =
      ∑ T ∈ univ.filter (fun T : Finset (Fin s × Fin N) ↦ hasBlockCardProfile T i),
        slWeightEnumeratorSupportA M₁ M₂ T := by
  rw [slWeightEnumeratorComplexA_def]; simp_rw [slWeightEnumeratorSupportA_def]
  rw [← sum_biUnion (pairwiseDisjoint_filter_errorOpSupport _)]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext u; simp [errorBlockWeight_eq_iff_hasBlockCardProfile]

/-- Decomposition of $B_{\boldsymbol{i}}^{\mathrm{SL}}(M_1, M_2)$ over supports $T$ with
$|T_\ell| = i_\ell$. -/
theorem slWeightEnumeratorComplexB_eq_sum_support {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorComplexB M₁ M₂ i =
      ∑ T ∈ univ.filter (fun T : Finset (Fin s × Fin N) ↦ hasBlockCardProfile T i),
        slWeightEnumeratorSupportB M₁ M₂ T := by
  rw [slWeightEnumeratorComplexB_def]; simp_rw [slWeightEnumeratorSupportB_def]
  rw [← sum_biUnion (pairwiseDisjoint_filter_errorOpSupport _)]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext u; simp [errorBlockWeight_eq_iff_hasBlockCardProfile]

/-! ### 3. Partial traces and unitary weight enumerators (Section IV-B, Eqs. (3)–(4)) -/

/-- Merging a configuration $x : S \to \mathbb{Z}_q$ on $S$ and $y : S^c \to \mathbb{Z}_q$ on $S^c$
into a full configuration in `BlockCfg s N q`. -/
def mergeSubsetCfg {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (x : S → ZMod q) (y : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q) : BlockCfg s N q :=
  fun ℓ r ↦ if h : (ℓ, r) ∈ S then x ⟨(ℓ, r), h⟩ else y ⟨(ℓ, r), mem_compl.mpr h⟩

/-- Definitional expansion of `mergeSubsetCfg`. -/
theorem mergeSubsetCfg_def {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (x : S → ZMod q) (y : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q) (ℓ : Fin s) (r : Fin N) :
    mergeSubsetCfg S x y ℓ r =
      if h : (ℓ, r) ∈ S then x ⟨(ℓ, r), h⟩ else y ⟨(ℓ, r), mem_compl.mpr h⟩ := by rfl

/-- Agreement of two merged configurations on $S$ reduces to equality of their $S$-components. -/
theorem forall_mem_mergeSubsetCfg_eq_iff {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (x₁ x₂ : S → ZMod q) (y₁ y₂ : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q) :
    (∀ p ∈ S, mergeSubsetCfg S x₁ y₁ p.1 p.2 = mergeSubsetCfg S x₂ y₂ p.1 p.2) ↔ x₁ = x₂ := by
  refine ⟨fun h ↦ funext fun ⟨p, hp⟩ ↦ ?_, fun h p hp ↦ by simp [mergeSubsetCfg_def, hp, h]⟩
  simpa [mergeSubsetCfg_def, hp] using h p hp

/-- Agreement of two merged configurations on $S^c$ reduces to equality of their
$S^c$-components. -/
theorem forall_not_mem_mergeSubsetCfg_eq_iff {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (x₁ x₂ : S → ZMod q) (y₁ y₂ : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q) :
    (∀ p ∉ S, mergeSubsetCfg S x₁ y₁ p.1 p.2 = mergeSubsetCfg S x₂ y₂ p.1 p.2) ↔ y₁ = y₂ := by
  refine ⟨fun h ↦ funext fun ⟨p, hp⟩ ↦ ?_, fun h p hp ↦ by simp [mergeSubsetCfg_def, hp, h]⟩
  have hpS : p ∉ S := mem_compl.mp hp
  simpa [mergeSubsetCfg_def, hpS] using h p hpS

/-- Equivalence between `BlockCfg s N q` and `(S → ZMod q) × (Sᶜ → ZMod q)`. -/
def blockSplitSubsetEquiv {s N q : ℕ} (S : Finset (Fin s × Fin N)) :
    BlockCfg s N q ≃ (S → ZMod q) × ((Sᶜ : Finset (Fin s × Fin N)) → ZMod q) where
  toFun σ := (fun p : S ↦ σ p.1.1 p.1.2,
    fun p : (Sᶜ : Finset (Fin s × Fin N)) ↦ σ p.1.1 p.1.2)
  invFun xy := mergeSubsetCfg S xy.1 xy.2
  left_inv σ := by
    ext ℓ r
    dsimp only
    rw [mergeSubsetCfg_def]
    split_ifs <;> rfl
  right_inv := by
    rintro ⟨x, y⟩
    ext ⟨⟨ℓ, r⟩, h⟩
    · simp [mergeSubsetCfg_def, h]
    · simp [mergeSubsetCfg_def, mem_compl.mp h]

/-- Partial trace $\mathrm{Tr}_{S^c}(M)$ over the complement of $S \subseteq [s] \times [N]$. -/
def partialTraceCompl {s N q : ℕ} [NeZero q] (S : Finset (Fin s × Fin N))
    (M : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) : Matrix (S → ZMod q) (S → ZMod q) ℂ :=
  Matrix.of fun x x' ↦
    ∑ y : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q,
      M (mergeSubsetCfg S x y) (mergeSubsetCfg S x' y)

/-- Definitional expansion of `partialTraceCompl`. -/
theorem partialTraceCompl_def {s N q : ℕ} [NeZero q] (S : Finset (Fin s × Fin N))
    (M : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    partialTraceCompl S M =
      Matrix.of fun x x' ↦
        ∑ y : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q,
          M (mergeSubsetCfg S x y) (mergeSubsetCfg S x' y) := by rfl

/-- Partial trace $\mathrm{Tr}_S(M) = \mathrm{Tr}_{(S^c)^c}(M)$ over
$S \subseteq [s] \times [N]$. -/
def partialTraceOn {s N q : ℕ} [NeZero q] (S : Finset (Fin s × Fin N))
    (M : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    Matrix ((Sᶜ : Finset (Fin s × Fin N)) → ZMod q)
      ((Sᶜ : Finset (Fin s × Fin N)) → ZMod q) ℂ :=
  partialTraceCompl Sᶜ M

/-- Definitional expansion of `partialTraceOn`. -/
theorem partialTraceOn_def {s N q : ℕ} [NeZero q] (S : Finset (Fin s × Fin N))
    (M : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    partialTraceOn S M = partialTraceCompl Sᶜ M := by rfl

/-- Subset unitary weight enumerator $A_S^{\mathrm{U}}(M_1, M_2) :=
\mathrm{Tr}(\mathrm{Tr}_{S^c}(M_1) \mathrm{Tr}_{S^c}(M_2))$. -/
def unitaryWeightEnumeratorSubsetComplexA {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) : ℂ :=
  (partialTraceCompl S M₁ * partialTraceCompl S M₂).trace

/-- Definitional expansion of `unitaryWeightEnumeratorSubsetComplexA`. -/
theorem unitaryWeightEnumeratorSubsetComplexA_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S =
      (partialTraceCompl S M₁ * partialTraceCompl S M₂).trace := by rfl

/-- Subset unitary weight enumerator $B_S^{\mathrm{U}}(M_1, M_2) :=
\mathrm{Tr}(\mathrm{Tr}_S(M_1) \mathrm{Tr}_S(M_2))$. -/
def unitaryWeightEnumeratorSubsetComplexB {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) : ℂ :=
  (partialTraceOn S M₁ * partialTraceOn S M₂).trace

/-- Definitional expansion of `unitaryWeightEnumeratorSubsetComplexB`. -/
theorem unitaryWeightEnumeratorSubsetComplexB_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetComplexB M₁ M₂ S =
      (partialTraceOn S M₁ * partialTraceOn S M₂).trace := by rfl

/-- Real-valued subset unitary weight enumerator $A_S^{\mathrm{U}} = A_S^{\mathrm{U}}(P, P)$. -/
def unitaryWeightEnumeratorSubsetA {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) : ℝ :=
  (unitaryWeightEnumeratorSubsetComplexA P P S).re

/-- Definitional expansion of `unitaryWeightEnumeratorSubsetA`. -/
theorem unitaryWeightEnumeratorSubsetA_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetA P S = (unitaryWeightEnumeratorSubsetComplexA P P S).re := by
  rfl

/-- Real-valued subset unitary weight enumerator $B_S^{\mathrm{U}} = B_S^{\mathrm{U}}(P, P)$. -/
def unitaryWeightEnumeratorSubsetB {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) : ℝ :=
  (unitaryWeightEnumeratorSubsetComplexB P P S).re

/-- Definitional expansion of `unitaryWeightEnumeratorSubsetB`. -/
theorem unitaryWeightEnumeratorSubsetB_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetB P S = (unitaryWeightEnumeratorSubsetComplexB P P S).re := by
  rfl

/-- Complex two-operator blockwise unitary weight enumerator
$A_{\boldsymbol{i}}^{\mathrm{U}}(M_1, M_2)$ (Section IV-B, Equation (3) `\label{eq:u1}`). -/
def unitaryWeightEnumeratorComplexA {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℂ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
    unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S

/-- Definitional expansion of `unitaryWeightEnumeratorComplexA`. -/
theorem unitaryWeightEnumeratorComplexA_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexA M₁ M₂ i =
      ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
        unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S := by rfl

/-- Complex two-operator blockwise unitary weight enumerator
$B_{\boldsymbol{i}}^{\mathrm{U}}(M_1, M_2)$ (Section IV-B, Equation (4) `\label{eq:u2}`). -/
def unitaryWeightEnumeratorComplexB {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℂ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
    unitaryWeightEnumeratorSubsetComplexB M₁ M₂ S

/-- Definitional expansion of `unitaryWeightEnumeratorComplexB`. -/
theorem unitaryWeightEnumeratorComplexB_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexB M₁ M₂ i =
      ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
        unitaryWeightEnumeratorSubsetComplexB M₁ M₂ S := by rfl

/-- Real-valued blockwise unitary weight enumerator $A_{\boldsymbol{i}}^{\mathrm{U}} =
A_{\boldsymbol{i}}^{\mathrm{U}}(P, P)$. -/
def unitaryWeightEnumeratorA {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℝ :=
  (unitaryWeightEnumeratorComplexA P P i).re

/-- Definitional expansion of `unitaryWeightEnumeratorA`. -/
theorem unitaryWeightEnumeratorA_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorA P i = (unitaryWeightEnumeratorComplexA P P i).re := by rfl

/-- Real-valued blockwise unitary weight enumerator $B_{\boldsymbol{i}}^{\mathrm{U}} =
B_{\boldsymbol{i}}^{\mathrm{U}}(P, P)$. -/
def unitaryWeightEnumeratorB {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℝ :=
  (unitaryWeightEnumeratorComplexB P P i).re

/-- Definitional expansion of `unitaryWeightEnumeratorB`. -/
theorem unitaryWeightEnumeratorB_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorB P i = (unitaryWeightEnumeratorComplexB P P i).re := by rfl

/-- Subset duality $B_S^{\mathrm{U}}(M_1, M_2) = A_{S^c}^{\mathrm{U}}(M_1, M_2)$. -/
@[simp]
theorem unitaryWeightEnumeratorSubsetComplexB_eq_A_compl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetComplexB M₁ M₂ S =
      unitaryWeightEnumeratorSubsetComplexA M₁ M₂ Sᶜ := by rfl

/-- Subset duality $A_S^{\mathrm{U}}(M_1, M_2) = B_{S^c}^{\mathrm{U}}(M_1, M_2)$. -/
theorem unitaryWeightEnumeratorSubsetComplexA_eq_B_compl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S =
      unitaryWeightEnumeratorSubsetComplexB M₁ M₂ Sᶜ := by
  rw [unitaryWeightEnumeratorSubsetComplexB_eq_A_compl, compl_compl]

/-- Blockwise unitary duality $B_{\boldsymbol{i}}^{\mathrm{U}}(M_1, M_2) =
A_{N - \boldsymbol{i}}^{\mathrm{U}}(M_1, M_2)$. -/
theorem unitaryWeightEnumeratorComplexB_eq_A_complementProfile {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexB M₁ M₂ i =
      unitaryWeightEnumeratorComplexA M₁ M₂ (complementProfile i) := by
  rw [unitaryWeightEnumeratorComplexB_def, unitaryWeightEnumeratorComplexA_def]
  refine sum_bij (fun S _ ↦ Sᶜ) ?_ (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
    (fun T hT ↦ ⟨Tᶜ, ?_, compl_compl T⟩) (fun _ _ ↦ rfl)
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact (hasBlockCardProfile_compl_iff S i).mpr hS
  · simp only [mem_filter, mem_univ, true_and] at hT ⊢
    have h1 := (hasBlockCardProfile_compl_iff T (complementProfile i)).mpr hT
    rwa [complementProfile_complementProfile] at h1

/-- Blockwise unitary duality $A_{\boldsymbol{i}}^{\mathrm{U}}(M_1, M_2) =
B_{N - \boldsymbol{i}}^{\mathrm{U}}(M_1, M_2)$. -/
theorem unitaryWeightEnumeratorComplexA_eq_B_complementProfile {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexA M₁ M₂ i =
      unitaryWeightEnumeratorComplexB M₁ M₂ (complementProfile i) := by
  rw [unitaryWeightEnumeratorComplexB_eq_A_complementProfile, complementProfile_complementProfile]

/-- Real blockwise unitary duality $B_{\boldsymbol{i}}^{\mathrm{U}} =
A_{N - \boldsymbol{i}}^{\mathrm{U}}$. -/
theorem unitaryWeightEnumeratorB_eq_A_complementProfile {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorB P i = unitaryWeightEnumeratorA P (complementProfile i) :=
  congrArg Complex.re (unitaryWeightEnumeratorComplexB_eq_A_complementProfile P P i)

/-- Real blockwise unitary duality $A_{\boldsymbol{i}}^{\mathrm{U}} =
B_{N - \boldsymbol{i}}^{\mathrm{U}}$. -/
theorem unitaryWeightEnumeratorA_eq_B_complementProfile {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorA P i = unitaryWeightEnumeratorB P (complementProfile i) :=
  congrArg Complex.re (unitaryWeightEnumeratorComplexA_eq_B_complementProfile P P i)

/-! ### 4. Subset SL-to-Unitary conversion identities -/

/-- Entrywise expansion of `unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S` over 4-tuples of
configurations $(\sigma_1, \tau_1, \sigma_2, \tau_2)$. -/
theorem unitaryWeightEnumeratorSubsetComplexA_eq_sum_quad {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S =
      ∑ σ₁ : BlockCfg s N q, ∑ τ₁ : BlockCfg s N q,
        ∑ σ₂ : BlockCfg s N q, ∑ τ₂ : BlockCfg s N q,
          if (∀ p ∈ S, τ₁ p.1 p.2 = σ₂ p.1 p.2 ∧ σ₁ p.1 p.2 = τ₂ p.1 p.2) ∧
              (∀ p ∉ S, τ₁ p.1 p.2 = σ₁ p.1 p.2 ∧ τ₂ p.1 p.2 = σ₂ p.1 p.2) then
            M₁ σ₁ τ₁ * M₂ σ₂ τ₂
          else 0 := by
  have hcond_iff (σ₁ τ₁ σ₂ τ₂ : BlockCfg s N q) :
      ((∀ p ∈ S, τ₁ p.1 p.2 = σ₂ p.1 p.2 ∧ σ₁ p.1 p.2 = τ₂ p.1 p.2) ∧
        (∀ p ∉ S, τ₁ p.1 p.2 = σ₁ p.1 p.2 ∧ τ₂ p.1 p.2 = σ₂ p.1 p.2)) ↔
      (τ₂ = fun ℓ r ↦ if (ℓ, r) ∈ S then σ₁ ℓ r else σ₂ ℓ r) ∧
        (τ₁ = fun ℓ r ↦ if (ℓ, r) ∈ S then σ₂ ℓ r else σ₁ ℓ r) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun ℓ ↦ funext fun r ↦ ?_,
        funext fun ℓ ↦ funext fun r ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
    · by_cases h : (ℓ, r) ∈ S <;> [simp [h, ← (h1 (ℓ, r) h).2]; simp [h, (h2 (ℓ, r) h).2]]
    · by_cases h : (ℓ, r) ∈ S <;> [simp [h, (h1 (ℓ, r) h).1]; simp [h, (h2 (ℓ, r) h).1]]
    · simp [h1, h2, hp]
    · simp [h1, h2, hp]
  have hinner (σ₁ : BlockCfg s N q) :
      (∑ τ₁ : BlockCfg s N q, ∑ σ₂ : BlockCfg s N q, ∑ τ₂ : BlockCfg s N q,
          if (∀ p ∈ S, τ₁ p.1 p.2 = σ₂ p.1 p.2 ∧ σ₁ p.1 p.2 = τ₂ p.1 p.2) ∧
              (∀ p ∉ S, τ₁ p.1 p.2 = σ₁ p.1 p.2 ∧ τ₂ p.1 p.2 = σ₂ p.1 p.2) then
            M₁ σ₁ τ₁ * M₂ σ₂ τ₂
          else 0) =
        ∑ σ₂ : BlockCfg s N q,
          M₁ σ₁ (fun ℓ r ↦ if (ℓ, r) ∈ S then σ₂ ℓ r else σ₁ ℓ r) *
            M₂ σ₂ (fun ℓ r ↦ if (ℓ, r) ∈ S then σ₁ ℓ r else σ₂ ℓ r) := by
    simp_rw [hcond_iff]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₂ _ ↦ ?_
    rw [Finset.sum_comm, sum_eq_single (fun ℓ r ↦ if (ℓ, r) ∈ S then σ₁ ℓ r else σ₂ ℓ r)]
    · rw [sum_eq_single (fun ℓ r ↦ if (ℓ, r) ∈ S then σ₂ ℓ r else σ₁ ℓ r)]
      · simp
      · intro τ₁ _ hne
        simp [hne]
      · simp
    · intro τ₂ _ hne
      simp [hne]
    · simp
  simp_rw [hinner]
  have hreidx (f : BlockCfg s N q → ℂ) :
      (∑ σ : BlockCfg s N q, f σ) =
        ∑ x : S → ZMod q, ∑ y : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q,
          f (mergeSubsetCfg S x y) := by
    rw [← (blockSplitSubsetEquiv (q := q) S).symm.sum_comp f, Fintype.sum_prod_type]
    rfl
  have hpatch (x₁ x₂ : S → ZMod q) (y₁ y₂ : (Sᶜ : Finset (Fin s × Fin N)) → ZMod q) :
      (fun ℓ r ↦ if (ℓ, r) ∈ S then mergeSubsetCfg S x₁ y₁ ℓ r
        else mergeSubsetCfg S x₂ y₂ ℓ r) = mergeSubsetCfg S x₁ y₂ := by
    ext ℓ r
    simp only [mergeSubsetCfg_def]
    split_ifs <;> rfl
  symm
  simp_rw [hreidx, hpatch]
  rw [unitaryWeightEnumeratorSubsetComplexA_def]
  simp_rw [partialTraceCompl_def]
  simp only [trace, diag_apply, Matrix.mul_apply, of_apply, Finset.sum_mul]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun x₂ _ ↦ sum_congr rfl fun y₁ _ ↦ by rw [Finset.mul_sum]

/-- **Subset SL-to-Unitary relation for $A_S^{\mathrm{U}}$** (Section IV-B):
$q^{|S|} A_S^{\mathrm{U}}(M_1, M_2) = \sum_{T \subseteq S} A_T^{\mathrm{SL}}(M_1, M_2)$. -/
theorem mul_unitaryWeightEnumeratorSubsetComplexA_eq_sum_sl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    (q : ℂ) ^ S.card * unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S =
      ∑ T ∈ S.powerset, slWeightEnumeratorSupportA M₁ M₂ T := by
  have hRHS :
      (∑ T ∈ S.powerset, slWeightEnumeratorSupportA M₁ M₂ T) =
        ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
          (errorBasisOp u * M₁).trace * ((errorBasisOp u)ᴴ * M₂).trace := by
    simp_rw [slWeightEnumeratorSupportA_def]
    rw [← sum_biUnion (pairwiseDisjoint_filter_errorOpSupport _)]
    refine sum_congr ?_ fun _ _ ↦ rfl; ext u; simp
  rw [hRHS, unitaryWeightEnumeratorSubsetComplexA_eq_sum_quad]
  have htr (u : Fin s → Fin N → ZMod q × ZMod q) :
      (errorBasisOp u * M₁).trace * ((errorBasisOp u)ᴴ * M₂).trace =
        ∑ σ₁ : BlockCfg s N q, ∑ τ₁ : BlockCfg s N q,
          ∑ σ₂ : BlockCfg s N q, ∑ τ₂ : BlockCfg s N q,
            (errorBasisOp u τ₁ σ₁ * (errorBasisOp u)ᴴ τ₂ σ₂) * (M₁ σ₁ τ₁ * M₂ σ₂ τ₂) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine sum_congr rfl fun σ₁ _ ↦ ?_; simp only [Finset.mul_sum]
    refine sum_congr rfl fun τ₁ _ ↦ ?_; rw [Finset.sum_comm]
    exact sum_congr rfl fun σ₂ _ ↦ sum_congr rfl fun τ₂ _ ↦ by ring
  have hswap :
      (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
          (errorBasisOp u * M₁).trace * ((errorBasisOp u)ᴴ * M₂).trace) =
        ∑ σ₁ : BlockCfg s N q, ∑ τ₁ : BlockCfg s N q,
          ∑ σ₂ : BlockCfg s N q, ∑ τ₂ : BlockCfg s N q,
            (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
              errorBasisOp u τ₁ σ₁ * (errorBasisOp u)ᴴ τ₂ σ₂) * (M₁ σ₁ τ₁ * M₂ σ₂ τ₂) := by
    simp_rw [htr]
    rw [Finset.sum_comm]; refine sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun σ₂ _ ↦ ?_
    rw [Finset.sum_comm]; exact sum_congr rfl fun τ₂ _ ↦ by rw [Finset.sum_mul]
  rw [hswap]; simp_rw [sum_errorBasisOp_subset_mul_conjTranspose_apply, Finset.mul_sum]
  refine sum_congr rfl fun σ₁ _ ↦ sum_congr rfl fun τ₁ _ ↦
    sum_congr rfl fun σ₂ _ ↦ sum_congr rfl fun τ₂ _ ↦ by split_ifs <;> ring

/-- **Subset SL-to-Unitary relation for $A_S^{\mathrm{U}}$ (divided form)** (Section IV-B):
$A_S^{\mathrm{U}}(M_1, M_2) = q^{-|S|} \sum_{T \subseteq S} A_T^{\mathrm{SL}}(M_1, M_2)$. -/
theorem unitaryWeightEnumeratorSubsetComplexA_eq_sum_sl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S =
      ((q : ℂ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset, slWeightEnumeratorSupportA M₁ M₂ T := by
  have hq : (q : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [← mul_unitaryWeightEnumeratorSubsetComplexA_eq_sum_sl, inv_mul_cancel_left₀ hq]

/-- **Subset SL-to-Unitary relation for $B_S^{\mathrm{U}}$** (Section IV-B):
$q^{|S|} B_S^{\mathrm{U}}(M_1, M_2) = \sum_{T \subseteq S} B_T^{\mathrm{SL}}(M_1, M_2)$. -/
theorem mul_unitaryWeightEnumeratorSubsetComplexB_eq_sum_sl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    (q : ℂ) ^ S.card * unitaryWeightEnumeratorSubsetComplexB M₁ M₂ S =
      ∑ T ∈ S.powerset, slWeightEnumeratorSupportB M₁ M₂ T := by
  have hRHS :
      (∑ T ∈ S.powerset, slWeightEnumeratorSupportB M₁ M₂ T) =
        ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
          (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace := by
    simp_rw [slWeightEnumeratorSupportB_def]
    rw [← sum_biUnion (pairwiseDisjoint_filter_errorOpSupport _)]
    refine sum_congr ?_ fun _ _ ↦ rfl; ext u; simp
  rw [hRHS, unitaryWeightEnumeratorSubsetComplexB_eq_A_compl,
    unitaryWeightEnumeratorSubsetComplexA_eq_sum_quad]
  have htr (u : Fin s → Fin N → ZMod q × ZMod q) :
      (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace =
        ∑ σ₁ : BlockCfg s N q, ∑ τ₁ : BlockCfg s N q,
          ∑ σ₂ : BlockCfg s N q, ∑ τ₂ : BlockCfg s N q,
            (errorBasisOp u τ₂ σ₁ * (errorBasisOp u)ᴴ τ₁ σ₂) * (M₁ σ₁ τ₁ * M₂ σ₂ τ₂) := by
    have hcyc :
        (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace =
          ((M₁ * (errorBasisOp u)ᴴ) * (M₂ * errorBasisOp u)).trace := by
      rw [Matrix.mul_assoc (errorBasisOp u) M₁, Matrix.mul_assoc (errorBasisOp u),
        trace_mul_comm, Matrix.mul_assoc]
    rw [hcyc]
    simp only [trace, diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun τ₁ _ ↦ sum_congr rfl fun σ₂ _ ↦
      sum_congr rfl fun τ₂ _ ↦ by ring
  have hswap :
      (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
          (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace) =
        ∑ σ₁ : BlockCfg s N q, ∑ τ₁ : BlockCfg s N q,
          ∑ σ₂ : BlockCfg s N q, ∑ τ₂ : BlockCfg s N q,
            (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
              errorBasisOp u τ₂ σ₁ * (errorBasisOp u)ᴴ τ₁ σ₂) * (M₁ σ₁ τ₁ * M₂ σ₂ τ₂) := by
    simp_rw [htr]
    rw [Finset.sum_comm]; refine sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun σ₂ _ ↦ ?_
    rw [Finset.sum_comm]; exact sum_congr rfl fun τ₂ _ ↦ by rw [Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_errorBasisOp_subset_mul_conjTranspose_apply, Finset.mul_sum]
  refine sum_congr rfl fun σ₁ _ ↦ sum_congr rfl fun τ₁ _ ↦
    sum_congr rfl fun σ₂ _ ↦ sum_congr rfl fun τ₂ _ ↦ ?_
  have hiff :
      ((∀ p ∈ S, τ₂ p.1 p.2 = σ₂ p.1 p.2 ∧ σ₁ p.1 p.2 = τ₁ p.1 p.2) ∧
        (∀ p ∉ S, τ₂ p.1 p.2 = σ₁ p.1 p.2 ∧ τ₁ p.1 p.2 = σ₂ p.1 p.2)) ↔
      ((∀ p ∈ Sᶜ, τ₁ p.1 p.2 = σ₂ p.1 p.2 ∧ σ₁ p.1 p.2 = τ₂ p.1 p.2) ∧
        (∀ p ∉ Sᶜ, τ₁ p.1 p.2 = σ₁ p.1 p.2 ∧ τ₂ p.1 p.2 = σ₂ p.1 p.2)) := by
    simp only [mem_compl, not_not]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ ⟨(h2 p hp).2, (h2 p hp).1.symm⟩,
        fun p hp ↦ ⟨(h1 p hp).2.symm, (h1 p hp).1⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ ⟨(h2 p hp).2, (h2 p hp).1.symm⟩,
        fun p hp ↦ ⟨(h1 p hp).2.symm, (h1 p hp).1⟩⟩⟩
  by_cases h :
      (∀ p ∈ S, τ₂ p.1 p.2 = σ₂ p.1 p.2 ∧ σ₁ p.1 p.2 = τ₁ p.1 p.2) ∧
        (∀ p ∉ S, τ₂ p.1 p.2 = σ₁ p.1 p.2 ∧ τ₁ p.1 p.2 = σ₂ p.1 p.2)
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
  · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte, zero_mul, mul_zero]

/-- **Subset SL-to-Unitary relation for $B_S^{\mathrm{U}}$ (divided form)** (Section IV-B):
$B_S^{\mathrm{U}}(M_1, M_2) = q^{-|S|} \sum_{T \subseteq S} B_T^{\mathrm{SL}}(M_1, M_2)$. -/
theorem unitaryWeightEnumeratorSubsetComplexB_eq_sum_sl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetComplexB M₁ M₂ S =
      ((q : ℂ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset, slWeightEnumeratorSupportB M₁ M₂ T := by
  have hq : (q : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [← mul_unitaryWeightEnumeratorSubsetComplexB_eq_sum_sl, inv_mul_cancel_left₀ hq]

/-! ### 5. Corollary 1, Theorem 2(3) (MacWilliams), and Bundled Theorem 2 -/

/-- Number of supersets $S_\ell \subseteq \mathrm{Fin}\; N$ of a fixed $T_\ell \subseteq
\mathrm{Fin}\; N$ with $|S_\ell| = i_\ell \le N$ is $\binom{N - |T_\ell|}{N - i_\ell}$. -/
theorem card_filter_superset_card_eq {N : ℕ} (Tℓ : Finset (Fin N)) (iℓ : Fin (N + 1)) :
    (univ.filter (fun Sℓ : Finset (Fin N) ↦ Tℓ ⊆ Sℓ ∧ Sℓ.card = iℓ.1)).card =
      (N - Tℓ.card).choose (N - iℓ.1) := by
  have hbij :
      (univ.filter (fun Sℓ : Finset (Fin N) ↦ Tℓ ⊆ Sℓ ∧ Sℓ.card = iℓ.1)).card =
        (powersetCard (N - iℓ.1) Tℓᶜ).card := by
    refine card_bij (fun Sℓ _ ↦ Sℓᶜ) ?_ (fun _ _ _ _ h ↦ compl_inj_iff.mp h) ?_
    · intro Sℓ hSℓ
      simp only [mem_filter, mem_univ, true_and] at hSℓ
      rw [mem_powersetCard, compl_subset_compl, card_compl, Fintype.card_fin, hSℓ.2]
      exact ⟨hSℓ.1, rfl⟩
    · intro D hD
      rw [mem_powersetCard, subset_compl_comm] at hD
      refine ⟨Dᶜ, ?_, compl_compl D⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [card_compl, Fintype.card_fin, hD.2, Nat.sub_sub_self (Nat.lt_succ_iff.mp iℓ.2)]
      exact ⟨hD.1, rfl⟩
  rw [hbij, card_powersetCard, card_compl, Fintype.card_fin]

/-- Blockwise binomial coefficient $c(\boldsymbol{k}, \boldsymbol{i}) :=
\prod_{\ell=1}^s \binom{N - k_\ell}{N - i_\ell}$ in Corollary 1. -/
def enumBinomCoeff {s N : ℕ} (k i : Fin s → Fin (N + 1)) : ℕ :=
  ∏ ℓ : Fin s, (N - (k ℓ).1).choose (N - (i ℓ).1)

/-- Definitional expansion of `enumBinomCoeff`. -/
theorem enumBinomCoeff_def {s N : ℕ} (k i : Fin s → Fin (N + 1)) :
    enumBinomCoeff k i = ∏ ℓ : Fin s, (N - (k ℓ).1).choose (N - (i ℓ).1) := by rfl

/-- Number of subsets $S \subseteq [s] \times [N]$ containing $T$ with blockwise cardinality profile
$\boldsymbol{i}$ equals $\prod_{\ell=1}^s \binom{N - |T_\ell|}{N - i_\ell}$. -/
theorem card_filter_superset_hasBlockCardProfile {s N : ℕ}
    (T : Finset (Fin s × Fin N)) (i : Fin s → Fin (N + 1)) :
    (univ.filter (fun S : Finset (Fin s × Fin N) ↦ T ⊆ S ∧ hasBlockCardProfile S i)).card =
      ∏ ℓ : Fin s, (N - (blockSlice T ℓ).card).choose (N - (i ℓ).1) := by
  let F (ℓ : Fin s) : Finset (Finset (Fin N)) :=
    univ.filter (fun Sℓ : Finset (Fin N) ↦ blockSlice T ℓ ⊆ Sℓ ∧ Sℓ.card = (i ℓ).1)
  have hbij :
      (univ.filter (fun S : Finset (Fin s × Fin N) ↦ T ⊆ S ∧ hasBlockCardProfile S i)).card =
        (Fintype.piFinset F).card := by
    refine card_bij (fun S _ ↦ blockSlice S) ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_univ, true_and, subset_iff_forall_blockSlice_subset,
        hasBlockCardProfile_def] at hS
      rw [Fintype.mem_piFinset]
      intro ℓ
      simp [F, hS.1 ℓ, hS.2 ℓ]
    · intro S₁ _ S₂ _ h
      rw [← ofBlockSlices_blockSlice S₁, ← ofBlockSlices_blockSlice S₂, h]
    · intro G hG
      rw [Fintype.mem_piFinset] at hG
      refine ⟨ofBlockSlices G, ?_, funext (blockSlice_ofBlockSlices G)⟩
      simp only [mem_filter, mem_univ, true_and, subset_iff_forall_blockSlice_subset,
        hasBlockCardProfile_def, blockSlice_ofBlockSlices]
      exact ⟨fun ℓ ↦ (mem_filter.mp (hG ℓ)).2.1, fun ℓ ↦ (mem_filter.mp (hG ℓ)).2.2⟩
  rw [hbij, Fintype.card_piFinset]
  exact prod_congr rfl fun ℓ _ ↦ card_filter_superset_card_eq (blockSlice T ℓ) (i ℓ)

/-- If `¬(k ≤ i)` (i.e. $k_\ell > i_\ell$ for some $\ell$), then `enumBinomCoeff k i = 0`. -/
theorem enumBinomCoeff_eq_zero_of_not_le {s N : ℕ}
    {k i : Fin s → Fin (N + 1)} (h : ¬ k ≤ i) : enumBinomCoeff k i = 0 := by
  rw [Pi.le_def] at h
  push Not at h
  rcases h with ⟨ℓ, hℓ⟩
  have hle : (k ℓ).1 ≤ N := Nat.lt_succ_iff.mp (k ℓ).2
  have hlt : N - (k ℓ).1 < N - (i ℓ).1 := by
    change (i ℓ).1 < (k ℓ).1 at hℓ
    omega
  rw [enumBinomCoeff_def]
  exact prod_eq_zero (mem_univ ℓ) (Nat.choose_eq_zero_of_lt hlt)

/-- On the diagonal $\boldsymbol{k} = \boldsymbol{i}$, `enumBinomCoeff i i = 1`. -/
@[simp]
theorem enumBinomCoeff_self {s N : ℕ} (i : Fin s → Fin (N + 1)) :
    enumBinomCoeff i i = 1 := by
  simp [enumBinomCoeff_def]

/-- Positivity of `enumBinomCoeff 0 i` for every profile $\boldsymbol{i} \in \mathcal{I}_N^s$. -/
theorem enumBinomCoeff_zero_pos {s N : ℕ} (i : Fin s → Fin (N + 1)) : 0 < enumBinomCoeff 0 i := by
  rw [enumBinomCoeff_def]
  exact prod_pos fun ℓ _ ↦ by simpa using Nat.choose_pos (Nat.sub_le N (i ℓ).1)

/-- Symmetry of `enumBinomCoeff 0` under complementation:
$c(\mathbf{0}, N - \boldsymbol{i}) = c(\mathbf{0}, \boldsymbol{i})$. -/
@[simp]
theorem enumBinomCoeff_zero_complementProfile {s N : ℕ} (i : Fin s → Fin (N + 1)) :
    enumBinomCoeff 0 (complementProfile i) = enumBinomCoeff 0 i := by
  rw [enumBinomCoeff_def, enumBinomCoeff_def]
  refine prod_congr rfl fun ℓ _ ↦ ?_
  have hle : (i ℓ).1 ≤ N := Nat.lt_succ_iff.mp (i ℓ).2
  simp [Nat.sub_sub_self hle, Nat.choose_symm hle]

/-- Double-sum fiber identity connecting subset sums over $|S_\ell| = i_\ell$ and $T \subseteq S$
to blockwise sums over $\boldsymbol{k} \in \mathcal{I}_N^s$. -/
theorem sum_hasBlockCardProfile_sum_powerset {s N : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin s → Fin (N + 1)) (g : Finset (Fin s × Fin N) → R) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
        ∑ T ∈ S.powerset, g T) =
      ∑ k : Fin s → Fin (N + 1),
        (enumBinomCoeff k i : R) *
          ∑ T ∈ univ.filter (fun T : Finset (Fin s × Fin N) ↦ hasBlockCardProfile T k), g T := by
  have hswap :
      (∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
          ∑ T ∈ S.powerset, g T) =
        ∑ T : Finset (Fin s × Fin N),
          ((univ.filter (fun S : Finset (Fin s × Fin N) ↦
            T ⊆ S ∧ hasBlockCardProfile S i)).card : R) * g T := by
    calc (∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
            ∑ T ∈ S.powerset, g T)
        = ∑ S : Finset (Fin s × Fin N), ∑ T : Finset (Fin s × Fin N),
            if T ⊆ S ∧ hasBlockCardProfile S i then g T else 0 := by
          rw [sum_filter]
          refine sum_congr rfl fun S _ ↦ ?_
          by_cases hS : hasBlockCardProfile S i
          · simp only [hS, ↓reduceIte, and_true, ← sum_filter]
            refine sum_congr ?_ fun _ _ ↦ rfl
            ext T
            simp
          · simp [hS]
      _ = ∑ T : Finset (Fin s × Fin N),
            ((univ.filter (fun S : Finset (Fin s × Fin N) ↦
              T ⊆ S ∧ hasBlockCardProfile S i)).card : R) * g T := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun T _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hswap]
  let prof (T : Finset (Fin s × Fin N)) : Fin s → Fin (N + 1) :=
    fun ℓ ↦ ⟨(blockSlice T ℓ).card,
      Nat.lt_succ_of_le (by simpa using card_le_univ (blockSlice T ℓ))⟩
  have hpart :
      (∑ T : Finset (Fin s × Fin N),
          ((univ.filter (fun S : Finset (Fin s × Fin N) ↦
            T ⊆ S ∧ hasBlockCardProfile S i)).card : R) * g T) =
        ∑ k : Fin s → Fin (N + 1),
          ∑ T ∈ univ.filter (fun T : Finset (Fin s × Fin N) ↦ hasBlockCardProfile T k),
            ((univ.filter (fun S : Finset (Fin s × Fin N) ↦
              T ⊆ S ∧ hasBlockCardProfile S i)).card : R) * g T := by
    rw [← sum_biUnion]
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext T
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      exact ⟨prof T, fun ℓ ↦ rfl⟩
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro T hT₁ hT₂
      rw [mem_filter] at hT₁ hT₂
      exact hne (funext fun ℓ ↦ Fin.ext ((hT₁.2 ℓ).symm.trans (hT₂.2 ℓ)))
  rw [hpart]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hT
  rw [card_filter_superset_hasBlockCardProfile]
  congr 2
  rw [enumBinomCoeff_def]
  exact prod_congr rfl fun ℓ _ ↦ by rw [hT ℓ]

/-- **Corollary 1 (`\label{cor:enum}`, blockwise Unitary-to-SL relation for
$A_{\boldsymbol{i}}^{\mathrm{U}}$)**:
$A_{\boldsymbol{i}}^{\mathrm{U}}(M_1, M_2) = q^{-\sum_{\ell=1}^s i_\ell}
\sum_{\boldsymbol{k} \le \boldsymbol{i}} c(\boldsymbol{k}, \boldsymbol{i})
A_{\boldsymbol{k}}^{\mathrm{SL}}(M_1, M_2)$. -/
theorem unitaryWeightEnumeratorComplexA_eq_sum_sl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexA M₁ M₂ i =
      ((q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
        ∑ k ∈ univ.filter (fun k : Fin s → Fin (N + 1) ↦ k ≤ i),
          (enumBinomCoeff k i : ℂ) * slWeightEnumeratorComplexA M₁ M₂ k := by
  rw [unitaryWeightEnumeratorComplexA_def]
  have hpull :
      (∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
          unitaryWeightEnumeratorSubsetComplexA M₁ M₂ S) =
        ((q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
          ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
            ∑ T ∈ S.powerset, slWeightEnumeratorSupportA M₁ M₂ T := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun S hS ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [unitaryWeightEnumeratorSubsetComplexA_eq_sum_sl, card_eq_sum_of_hasBlockCardProfile hS]
  rw [hpull, sum_hasBlockCardProfile_sum_powerset]; congr 1
  simp_rw [← slWeightEnumeratorComplexA_eq_sum_support]; rw [← sum_subset (subset_univ _)]
  intro k _ hk; simp only [mem_filter, mem_univ, true_and] at hk
  simp [enumBinomCoeff_eq_zero_of_not_le hk]

/-- Unrestricted sum form of Corollary 1 for
$A_{\boldsymbol{i}}^{\mathrm{U}}$. -/
theorem unitaryWeightEnumeratorComplexA_eq_sum_sl_univ {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexA M₁ M₂ i =
      ((q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
        ∑ k : Fin s → Fin (N + 1),
          (enumBinomCoeff k i : ℂ) * slWeightEnumeratorComplexA M₁ M₂ k := by
  rw [unitaryWeightEnumeratorComplexA_eq_sum_sl]; congr 1
  rw [← sum_subset (subset_univ _)]
  intro k _ hk; simp only [mem_filter, mem_univ, true_and] at hk
  simp [enumBinomCoeff_eq_zero_of_not_le hk]

/-- **Corollary 1 (`\label{cor:enum}`, blockwise Unitary-to-SL relation for
$B_{\boldsymbol{i}}^{\mathrm{U}}$)**:
$B_{\boldsymbol{i}}^{\mathrm{U}}(M_1, M_2) = q^{-\sum_{\ell=1}^s i_\ell}
\sum_{\boldsymbol{k} \le \boldsymbol{i}} c(\boldsymbol{k}, \boldsymbol{i})
B_{\boldsymbol{k}}^{\mathrm{SL}}(M_1, M_2)$. -/
theorem unitaryWeightEnumeratorComplexB_eq_sum_sl {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexB M₁ M₂ i =
      ((q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
        ∑ k ∈ univ.filter (fun k : Fin s → Fin (N + 1) ↦ k ≤ i),
          (enumBinomCoeff k i : ℂ) * slWeightEnumeratorComplexB M₁ M₂ k := by
  rw [unitaryWeightEnumeratorComplexB_def]
  have hpull :
      (∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
          unitaryWeightEnumeratorSubsetComplexB M₁ M₂ S) =
        ((q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
          ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
            ∑ T ∈ S.powerset, slWeightEnumeratorSupportB M₁ M₂ T := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun S hS ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [unitaryWeightEnumeratorSubsetComplexB_eq_sum_sl, card_eq_sum_of_hasBlockCardProfile hS]
  rw [hpull, sum_hasBlockCardProfile_sum_powerset]; congr 1
  simp_rw [← slWeightEnumeratorComplexB_eq_sum_support]; rw [← sum_subset (subset_univ _)]
  intro k _ hk; simp only [mem_filter, mem_univ, true_and] at hk
  simp [enumBinomCoeff_eq_zero_of_not_le hk]

/-- Unrestricted sum form of Corollary 1 for
$B_{\boldsymbol{i}}^{\mathrm{U}}$. -/
theorem unitaryWeightEnumeratorComplexB_eq_sum_sl_univ {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorComplexB M₁ M₂ i =
      ((q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
        ∑ k : Fin s → Fin (N + 1),
          (enumBinomCoeff k i : ℂ) * slWeightEnumeratorComplexB M₁ M₂ k := by
  rw [unitaryWeightEnumeratorComplexB_eq_sum_sl]; congr 1
  rw [← sum_subset (subset_univ _)]
  intro k _ hk; simp only [mem_filter, mem_univ, true_and] at hk
  simp [enumBinomCoeff_eq_zero_of_not_le hk]

/-- Real code version of Corollary 1 for $A_{\boldsymbol{i}}^{\mathrm{U}}$. -/
theorem unitaryWeightEnumeratorA_eq_sum_sl {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorA P i =
      ((q : ℝ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
        ∑ k ∈ univ.filter (fun k : Fin s → Fin (N + 1) ↦ k ≤ i),
          (enumBinomCoeff k i : ℝ) * slWeightEnumeratorA P k := by
  rw [unitaryWeightEnumeratorA_def, unitaryWeightEnumeratorComplexA_eq_sum_sl,
    inv_pow_natCast_complex_eq_ofReal, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; refine sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, slWeightEnumeratorA_def]

/-- Real code version of Corollary 1 for $B_{\boldsymbol{i}}^{\mathrm{U}}$. -/
theorem unitaryWeightEnumeratorB_eq_sum_sl {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorB P i =
      ((q : ℝ) ^ (∑ ℓ : Fin s, (i ℓ).1))⁻¹ *
        ∑ k ∈ univ.filter (fun k : Fin s → Fin (N + 1) ↦ k ≤ i),
          (enumBinomCoeff k i : ℝ) * slWeightEnumeratorB P k := by
  rw [unitaryWeightEnumeratorB_def, unitaryWeightEnumeratorComplexB_eq_sum_sl,
    inv_pow_natCast_complex_eq_ofReal, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; refine sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, slWeightEnumeratorB_def]

/-- Upper-triangular invertibility of `enumBinomCoeff`: if
$\sum_{\boldsymbol{k}} c(\boldsymbol{k}, \boldsymbol{i}) D(\boldsymbol{k}) = 0$ for all
$\boldsymbol{i} \in \mathcal{I}_N^s$, then $D(\boldsymbol{i}) = 0$ for all
$\boldsymbol{i} \in \mathcal{I}_N^s$. -/
theorem eq_zero_of_sum_enumBinomCoeff_mul_eq_zero {s N : ℕ} {R : Type*} [AddCommGroup R]
    (D : (Fin s → Fin (N + 1)) → R)
    (hD : ∀ i : Fin s → Fin (N + 1),
      ∑ k : Fin s → Fin (N + 1), enumBinomCoeff k i • D k = 0) :
    ∀ i : Fin s → Fin (N + 1), D i = 0 := by
  have hmain : ∀ (m : ℕ) (i : Fin s → Fin (N + 1)),
      (∑ ℓ : Fin s, (i ℓ).1) = m → D i = 0 := by
    intro m
    refine Nat.strong_induction_on m fun m ih i him ↦ ?_
    have hi := hD i
    rw [sum_eq_single i] at hi
    · simpa [enumBinomCoeff_self] using hi
    · intro k _ hki
      by_cases hle : k ≤ i
      · have hlt : (∑ ℓ : Fin s, (k ℓ).1) < m := by
          rw [← him]
          refine sum_lt_sum (fun ℓ _ ↦ hle ℓ) ?_
          obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp hki
          exact ⟨ℓ, mem_univ ℓ, lt_of_le_of_ne (hle ℓ) (Fin.val_ne_of_ne hℓ)⟩
        rw [ih _ hlt k rfl, smul_zero]
      · rw [enumBinomCoeff_eq_zero_of_not_le hle, zero_smul]
    · simp
  exact fun i ↦ hmain (∑ ℓ : Fin s, (i ℓ).1) i rfl

/-- Multivariate binomial transform of `mvKrawtchouk`:
$\sum_{\boldsymbol{k} \in \mathcal{I}_N^s} c(\boldsymbol{k}, \boldsymbol{i})
K_{\boldsymbol{k}}(\boldsymbol{m}) = q^{2 \sum_{\ell=1}^s i_\ell}
c(\boldsymbol{m}, N - \boldsymbol{i})$. -/
theorem sum_enumBinomCoeff_mul_mvKrawtchouk {s N q : ℕ} (i m : Fin s → Fin (N + 1)) :
    (∑ k : Fin s → Fin (N + 1), (enumBinomCoeff k i : ℝ) * mvKrawtchouk q k m) =
      ((q : ℝ) ^ (2 * ∑ ℓ : Fin s, (i ℓ).1)) *
        (enumBinomCoeff m (complementProfile i) : ℝ) := by
  simp_rw [enumBinomCoeff_def, mvKrawtchouk_def, Nat.cast_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (ℓ : Fin s) (kℓ : Fin (N + 1)) ↦
    ((N - kℓ.1).choose (N - (i ℓ).1) : ℝ) * krawtchouk1D q N kℓ.1 (m ℓ).1)]
  have hfactor (ℓ : Fin s) :
      (∑ kℓ : Fin (N + 1),
          ((N - kℓ.1).choose (N - (i ℓ).1) : ℝ) * krawtchouk1D q N kℓ.1 (m ℓ).1) =
        ((q : ℝ) ^ (2 * (i ℓ).1)) *
          ((N - (m ℓ).1).choose (N - (complementProfile i ℓ).1) : ℝ) := by
    have hi_le : (i ℓ).1 ≤ N := Nat.lt_succ_iff.mp (i ℓ).2
    have hm_le : (m ℓ).1 ≤ N := Nat.lt_succ_iff.mp (m ℓ).2
    have hb_le : N - (i ℓ).1 ≤ N := Nat.sub_le N _
    have hsub : N - (N - (i ℓ).1) = (i ℓ).1 := Nat.sub_sub_self hi_le
    have h1D := congrArg (Int.cast : ℤ → ℝ)
      (sum_choose_sub_mul_krawtchouk (q ^ 2) N (m ℓ).1 (N - (i ℓ).1) hm_le hb_le)
    let f1D (k : ℕ) : ℝ := ((N - k).choose (N - (i ℓ).1) : ℝ) * krawtchouk1D q N k (m ℓ).1
    rw [Fin.sum_univ_eq_sum_range f1D, complementProfile_coe]
    dsimp [f1D]
    simp_rw [krawtchouk1D_def]
    simp_rw [TauCeti.krawtchouk_def] at h1D
    push_cast at h1D ⊢
    rw [h1D, hsub, ← pow_mul]
  simp_rw [hfactor, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finset.mul_sum]

/-- **Theorem 2(3) (`\label{thm:LRCweight}`, Blockwise MacWilliams Identity,
complex two-operator form)**:
$B_{\boldsymbol{j}}^{\mathrm{SL}}(M_1, M_2) = q^{-sN} \sum_{\boldsymbol{i} \in \mathcal{I}_N^s}
A_{\boldsymbol{i}}^{\mathrm{SL}}(M_1, M_2) K_{\boldsymbol{j}}(\boldsymbol{i})$. -/
theorem slWeightEnumeratorComplexB_eq_macwilliams {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (j : Fin s → Fin (N + 1)) :
    slWeightEnumeratorComplexB M₁ M₂ j =
      ((q : ℂ) ^ (s * N))⁻¹ *
        ∑ m : Fin s → Fin (N + 1),
          slWeightEnumeratorComplexA M₁ M₂ m * (mvKrawtchouk q j m : ℂ) := by
  let Btilde (k : Fin s → Fin (N + 1)) : ℂ :=
    ((q : ℂ) ^ (s * N))⁻¹ *
      ∑ m : Fin s → Fin (N + 1), slWeightEnumeratorComplexA M₁ M₂ m * (mvKrawtchouk q k m : ℂ)
  suffices hD : ∀ k : Fin s → Fin (N + 1),
      slWeightEnumeratorComplexB M₁ M₂ k - Btilde k = 0 from sub_eq_zero.mp (hD j)
  refine eq_zero_of_sum_enumBinomCoeff_mul_eq_zero _ fun i ↦ ?_
  simp_rw [nsmul_eq_mul, mul_sub, sum_sub_distrib, sub_eq_zero]
  have hq_ne (e : ℕ) : (q : ℂ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hLHS :
      (∑ k : Fin s → Fin (N + 1),
          (enumBinomCoeff k i : ℂ) * slWeightEnumeratorComplexB M₁ M₂ k) =
        (q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1) *
          unitaryWeightEnumeratorComplexA M₁ M₂ (complementProfile i) := by
    rw [← unitaryWeightEnumeratorComplexB_eq_A_complementProfile,
      unitaryWeightEnumeratorComplexB_eq_sum_sl_univ, mul_inv_cancel_left₀ (hq_ne _)]
  have hRHS :
      (∑ k : Fin s → Fin (N + 1), (enumBinomCoeff k i : ℂ) * Btilde k) =
        (q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1) *
          unitaryWeightEnumeratorComplexA M₁ M₂ (complementProfile i) := by
    dsimp [Btilde]
    simp_rw [← mul_assoc, mul_comm (enumBinomCoeff _ i : ℂ) (((q : ℂ) ^ (s * N))⁻¹),
      mul_assoc, ← Finset.mul_sum]
    have hswap :
        (∑ k : Fin s → Fin (N + 1),
            (enumBinomCoeff k i : ℂ) *
              ∑ m : Fin s → Fin (N + 1),
                slWeightEnumeratorComplexA M₁ M₂ m * (mvKrawtchouk q k m : ℂ)) =
          ∑ m : Fin s → Fin (N + 1),
            slWeightEnumeratorComplexA M₁ M₂ m *
              (∑ k : Fin s → Fin (N + 1),
                (enumBinomCoeff k i : ℝ) * mvKrawtchouk q k m : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun m _ ↦ ?_
      push_cast
      rw [Finset.mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    have hq_pow_comm (m : Fin s → Fin (N + 1)) :=
      mul_comm (slWeightEnumeratorComplexA M₁ M₂ m) ((q : ℂ) ^ (2 * ∑ ℓ : Fin s, (i ℓ).1))
    simp_rw [sum_enumBinomCoeff_mul_mvKrawtchouk, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, ← mul_assoc,
      hq_pow_comm, mul_assoc, ← Finset.mul_sum, ← mul_assoc]
    have hsum_compl :
        (∑ ℓ : Fin s, (complementProfile i ℓ).1) + ∑ ℓ : Fin s, (i ℓ).1 = s * N := by
      rw [← sum_add_distrib]
      have hterm (ℓ : Fin s) : (complementProfile i ℓ).1 + (i ℓ).1 = N :=
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp (i ℓ).2)
      simp_rw [hterm]
      simp
    have hpow_eq :
        ((q : ℂ) ^ (s * N))⁻¹ * (q : ℂ) ^ (2 * ∑ ℓ : Fin s, (i ℓ).1) =
          (q : ℂ) ^ (∑ ℓ : Fin s, (i ℓ).1) *
            ((q : ℂ) ^ (∑ ℓ : Fin s, (complementProfile i ℓ).1))⁻¹ := by
      rw [two_mul, pow_add, ← hsum_compl, pow_add, mul_inv]
      have h1 := hq_ne (∑ ℓ : Fin s, (i ℓ).1)
      have h2 := hq_ne (∑ ℓ : Fin s, (complementProfile i ℓ).1)
      field_simp
    rw [hpow_eq, mul_assoc, unitaryWeightEnumeratorComplexA_eq_sum_sl_univ]
    congr 2
    exact sum_congr rfl fun m _ ↦ by ring
  rw [hLHS, hRHS]

/-- **Theorem 2(3) (`\label{thm:LRCweight}`, Blockwise MacWilliams Identity for a code
projector $P$)**:
$B_{\boldsymbol{j}}^{\mathrm{SL}} = q^{-sN} \sum_{\boldsymbol{i} \in \mathcal{I}_N^s}
A_{\boldsymbol{i}}^{\mathrm{SL}} K_{\boldsymbol{j}}(\boldsymbol{i})$. -/
theorem slWeightEnumeratorB_eq_macwilliams {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (j : Fin s → Fin (N + 1)) :
    slWeightEnumeratorB P j =
      ((q : ℝ) ^ (s * N))⁻¹ *
        ∑ i : Fin s → Fin (N + 1), slWeightEnumeratorA P i * mvKrawtchouk q j i := by
  rw [slWeightEnumeratorB_def, slWeightEnumeratorComplexB_eq_macwilliams,
    inv_pow_natCast_complex_eq_ofReal, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ by
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm, slWeightEnumeratorA_def]

/-- **Theorem 2 (`\label{thm:LRCweight}`, Properties of the blockwise SL weight enumerators)**
for a disjoint $(r,\delta)$-qLRC with parameters $((n, K, d))_q$ ($n = s N$) and projector $P$. -/
theorem blockwise_sl_weight_enumerator_properties {s N q K d δ : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ) :
    (∀ i : Fin s → Fin (N + 1),
        0 ≤ slWeightEnumeratorA P i ∧
          slWeightEnumeratorA P i ≤ (K : ℝ) * slWeightEnumeratorB P i) ∧
      (slWeightEnumeratorA P 0 = (K : ℝ) ^ 2 ∧ slWeightEnumeratorB P 0 = (K : ℝ)) ∧
      (∀ i ∈ correctablePatterns s N d δ,
        slWeightEnumeratorA P i = (K : ℝ) * slWeightEnumeratorB P i) ∧
      (∀ j : Fin s → Fin (N + 1),
        slWeightEnumeratorB P j =
          ((q : ℝ) ^ (s * N))⁻¹ *
            ∑ i : Fin s → Fin (N + 1), slWeightEnumeratorA P i * mvKrawtchouk q j i) :=
  ⟨fun i ↦ ⟨slWeightEnumeratorA_nonneg ((isCodeProjector_def P K).mp hP).1 i,
      slWeightEnumeratorA_le_mul_slWeightEnumeratorB hP i⟩,
    ⟨slWeightEnumeratorA_zero hP, slWeightEnumeratorB_zero hP⟩,
    fun _ hi ↦ slWeightEnumeratorA_eq_mul_slWeightEnumeratorB_of_mem_correctablePatterns
      hP hglob hloc hi,
    slWeightEnumeratorB_eq_macwilliams P⟩

/-- **Theorem 2 (`\label{thm:LRCweight}`, direct `IsDisjointQuantumLRC` form)**:
states all three parts of Theorem 2 directly from the operational disjoint $(r, \delta)$-qLRC
hypothesis (`IsDisjointQuantumLRC`) on the uniform recovery partition
`uniformBlockRecoverySet s N`. -/
theorem blockwise_sl_weight_enumerator_properties_of_isDisjointQuantumLRC
    {s N r q K d δ : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hLRC : IsDisjointQuantumLRC r δ (flattenProjector P) (uniformBlockRecoverySet s N))
    (hN : N ≤ r + δ - 1) (hδ : 1 ≤ δ) :
    (∀ i : Fin s → Fin (N + 1),
        0 ≤ slWeightEnumeratorA P i ∧
          slWeightEnumeratorA P i ≤ (K : ℝ) * slWeightEnumeratorB P i) ∧
      (slWeightEnumeratorA P 0 = (K : ℝ) ^ 2 ∧ slWeightEnumeratorB P 0 = (K : ℝ)) ∧
      (∀ i ∈ correctablePatterns s N d δ,
        slWeightEnumeratorA P i = (K : ℝ) * slWeightEnumeratorB P i) ∧
      (∀ j : Fin s → Fin (N + 1),
        slWeightEnumeratorB P j =
          ((q : ℝ) ^ (s * N))⁻¹ *
            ∑ i : Fin s → Fin (N + 1), slWeightEnumeratorA P i * mvKrawtchouk q j i) := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hloc : HasLocalDistanceAtLeast hP.posSemidef δ :=
    (isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
      hP'.1 hP'.2.1 hP.posSemidef hN hδ).mp hLRC
  exact blockwise_sl_weight_enumerator_properties hP hglob hloc

/-! ### 6. Theorem 3 and Equation (6) -/

/-- Subset Rains inequality $A_S^{\mathrm{U}} \le K\, B_S^{\mathrm{U}}$ (Section IV-B). -/
theorem unitaryWeightEnumeratorSubsetA_le_mul_B {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ}
    (hP : IsCodeProjector P K) (S : Finset (Fin s × Fin N)) :
    unitaryWeightEnumeratorSubsetA P S ≤ (K : ℝ) * unitaryWeightEnumeratorSubsetB P S := by
  rw [unitaryWeightEnumeratorSubsetA_def, unitaryWeightEnumeratorSubsetB_def,
    unitaryWeightEnumeratorSubsetComplexA_eq_sum_sl,
    unitaryWeightEnumeratorSubsetComplexB_eq_sum_sl,
    inv_pow_natCast_complex_eq_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← mul_assoc, mul_comm (K : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [slWeightEnumeratorSupportA_def, slWeightEnumeratorSupportB_def]
  rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine sum_le_sum fun T _ ↦ ?_
  rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact sum_le_sum fun u _ ↦ term_sl_le_mul_term_sl hP (errorBasisOp u)

/-- Rains' equality characterization for a single subset $S \subseteq [s] \times [N]$
with operational erasure correctability:
$K\, B_S^{\mathrm{U}} = A_S^{\mathrm{U}}$ iff `IsErasureCorrectable P S`. -/
theorem mul_unitaryWeightEnumeratorSubsetB_eq_A_iff {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ}
    (hP : IsCodeProjector P K) (S : Finset (Fin s × Fin N)) :
    (K : ℝ) * unitaryWeightEnumeratorSubsetB P S = unitaryWeightEnumeratorSubsetA P S ↔
      IsErasureCorrectable P S := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hq_ne : (((q : ℝ) ^ S.card)⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  rw [isErasureCorrectable_iff_forall_detectable hP'.1 hP'.2.1 S,
    unitaryWeightEnumeratorSubsetA_def, unitaryWeightEnumeratorSubsetB_def,
    unitaryWeightEnumeratorSubsetComplexA_eq_sum_sl,
    unitaryWeightEnumeratorSubsetComplexB_eq_sum_sl,
    inv_pow_natCast_complex_eq_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← mul_assoc, mul_comm (K : ℝ), mul_assoc, mul_right_inj' hq_ne]
  simp_rw [slWeightEnumeratorSupportA_def, slWeightEnumeratorSupportB_def]
  rw [← sum_biUnion (pairwiseDisjoint_filter_errorOpSupport _),
    ← sum_biUnion (pairwiseDisjoint_filter_errorOpSupport _)]
  have hset :
      S.powerset.biUnion (fun T ↦
        univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u = T)) =
      univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S) := by
    ext u; simp
  rw [hset, Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← sub_eq_zero, ← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg (fun u _ ↦
      sub_nonneg.mpr (term_sl_le_mul_term_sl hP (errorBasisOp u)))]
  simp only [mem_filter, mem_univ, true_and, sub_eq_zero,
    term_sl_eq_mul_term_sl_iff_isDetectable hP]

/-- Every subset $S' \subseteq [s] \times [N]$ with $|S'_\ell| \le i_\ell$ for all $\ell \in [s]$
is contained in some $S \subseteq [s] \times [N]$ with $|S_\ell| = i_\ell$ for all
$\ell \in [s]$. -/
theorem exists_superset_hasBlockCardProfile {s N : ℕ}
    (S' : Finset (Fin s × Fin N)) (i : Fin s → Fin (N + 1))
    (hS' : ∀ ℓ : Fin s, (blockSlice S' ℓ).card ≤ (i ℓ).1) :
    ∃ S : Finset (Fin s × Fin N), S' ⊆ S ∧ hasBlockCardProfile S i := by
  have hex_block (ℓ : Fin s) :
      ∃ Sℓ : Finset (Fin N), blockSlice S' ℓ ⊆ Sℓ ∧ Sℓ.card = (i ℓ).1 := by
    have hi_le : (i ℓ).1 ≤ (univ : Finset (Fin N)).card := by
      simpa using Nat.lt_succ_iff.mp (i ℓ).2
    obtain ⟨Sℓ, hsub₁, _, hcard⟩ :=
      exists_subsuperset_card_eq (subset_univ (blockSlice S' ℓ)) (hS' ℓ) hi_le
    exact ⟨Sℓ, hsub₁, hcard⟩
  choose F hF using hex_block
  refine ⟨ofBlockSlices F, ?_, fun ℓ ↦ ?_⟩
  · rw [subset_iff_forall_blockSlice_subset]
    intro ℓ
    rw [blockSlice_ofBlockSlices]
    exact (hF ℓ).1
  · rw [blockSlice_ofBlockSlices]
    exact (hF ℓ).2

/-- **Theorem 3 (`\label{thm:unitary-ineq}`, blockwise unitary enumerator inequality)**:
$K\, B_{\boldsymbol{i}}^{\mathrm{U}} \ge A_{\boldsymbol{i}}^{\mathrm{U}}$. -/
theorem unitaryWeightEnumeratorA_le_mul_B {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ}
    (hP : IsCodeProjector P K) (i : Fin s → Fin (N + 1)) :
    unitaryWeightEnumeratorA P i ≤ (K : ℝ) * unitaryWeightEnumeratorB P i := by
  rw [unitaryWeightEnumeratorA_def, unitaryWeightEnumeratorB_def,
    unitaryWeightEnumeratorComplexA_def, unitaryWeightEnumeratorComplexB_def,
    Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact sum_le_sum fun S _ ↦ unitaryWeightEnumeratorSubsetA_le_mul_B hP S

/-- Exact-profile equality characterization in Theorem 3:
$K\, B_{\boldsymbol{i}}^{\mathrm{U}} = A_{\boldsymbol{i}}^{\mathrm{U}}$ iff every subset
$S \subseteq [s] \times [N]$ with `hasBlockCardProfile S i` is operationally erasure
correctable (`IsErasureCorrectable P S`). -/
theorem mul_unitaryWeightEnumeratorB_eq_A_iff_hasBlockCardProfile {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ}
    (hP : IsCodeProjector P K) (i : Fin s → Fin (N + 1)) :
    (K : ℝ) * unitaryWeightEnumeratorB P i = unitaryWeightEnumeratorA P i ↔
      (∀ S : Finset (Fin s × Fin N), hasBlockCardProfile S i → IsErasureCorrectable P S) := by
  have hA_def : unitaryWeightEnumeratorA P i =
      ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
        unitaryWeightEnumeratorSubsetA P S := by
    rw [unitaryWeightEnumeratorA_def, unitaryWeightEnumeratorComplexA_def, Complex.re_sum]
    rfl
  have hB_def : unitaryWeightEnumeratorB P i =
      ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i),
        unitaryWeightEnumeratorSubsetB P S := by
    rw [unitaryWeightEnumeratorB_def, unitaryWeightEnumeratorComplexB_def, Complex.re_sum]
    rfl
  rw [hA_def, hB_def, Finset.mul_sum, ← sub_eq_zero, ← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg (fun S _ ↦
      sub_nonneg.mpr (unitaryWeightEnumeratorSubsetA_le_mul_B hP S))]
  simp only [mem_filter, mem_univ, true_and, sub_eq_zero]
  exact forall_congr' fun S ↦ imp_congr_right fun _ ↦
    mul_unitaryWeightEnumeratorSubsetB_eq_A_iff hP S

/-- **Theorem 3 (`\label{thm:unitary-ineq}`, equality characterization for
$K B_{\boldsymbol{i}}^{\mathrm{U}} = A_{\boldsymbol{i}}^{\mathrm{U}}$)**:
$K\, B_{\boldsymbol{i}}^{\mathrm{U}} = A_{\boldsymbol{i}}^{\mathrm{U}}$ iff $\mathcal{Q}$ can
perfectly correct the erasure of every subset $S \subseteq [s] \times [N]$ with
$|S_\ell| \le i_\ell$ for all $\ell \in [s]$. -/
theorem mul_unitaryWeightEnumeratorB_eq_A_iff {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ}
    (hP : IsCodeProjector P K) (i : Fin s → Fin (N + 1)) :
    (K : ℝ) * unitaryWeightEnumeratorB P i = unitaryWeightEnumeratorA P i ↔
      (∀ S : Finset (Fin s × Fin N),
        (∀ ℓ : Fin s, (blockSlice S ℓ).card ≤ (i ℓ).1) → IsErasureCorrectable P S) := by
  rw [mul_unitaryWeightEnumeratorB_eq_A_iff_hasBlockCardProfile hP]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ h S fun ℓ ↦ le_of_eq (hS ℓ)⟩
  obtain ⟨S₀, hsub, hprof⟩ := exists_superset_hasBlockCardProfile S i hS
  exact (h S₀ hprof).mono hsub

/-- **Equation (6) (`\label{eq:equality}` in Section V)**: if $P$ has global distance at least $d$
and local distance at least $\delta$, then
$A_{\boldsymbol{j}}^{\mathrm{U}} = K\, A_{N - \boldsymbol{j}}^{\mathrm{U}}$ for all
$\boldsymbol{j} \in \mathcal{T}_{d,\delta}$. -/
theorem unitaryWeightEnumeratorA_eq_mul_A_complementProfile_of_mem_correctablePatterns
    {s N q K d δ : ℕ} [NeZero q] {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    {j : Fin s → Fin (N + 1)} (hj : j ∈ correctablePatterns s N d δ) :
    unitaryWeightEnumeratorA P j =
      (K : ℝ) * unitaryWeightEnumeratorA P (complementProfile j) := by
  have hP' := (isCodeProjector_def P K).mp hP
  rw [← unitaryWeightEnumeratorB_eq_A_complementProfile]
  symm
  rw [mul_unitaryWeightEnumeratorB_eq_A_iff hP]
  intro S hS
  rw [isErasureCorrectable_iff_forall_detectable hP'.1 hP'.2.1 S]
  intro u hu
  have hle : errorBlockWeight u ≤ j := by
    intro ℓ
    rw [Fin.le_def, errorBlockWeight_coe, blockOpWeight_def]
    have hsub : blockOpSupport (u ℓ) ⊆ blockSlice S ℓ := by
      rw [← blockSlice_errorOpSupport]
      exact (subset_iff_forall_blockSlice_subset _ _).mp hu ℓ
    exact le_trans (card_le_card hsub) (hS ℓ)
  exact detectable_errorBasisOp_of_mem_correctablePatterns hP'.2.1 hP.posSemidef hglob hloc
    (mem_correctablePatterns_of_le hle hj)

/-- **Equation (6) (`\label{eq:equality}`, direct `IsDisjointQuantumLRC` form)**:
for a disjoint $(r, \delta)$-qLRC with projector $P$ on `uniformBlockRecoverySet s N`,
$A_{\boldsymbol{j}}^{\mathrm{U}} = K\, A_{N - \boldsymbol{j}}^{\mathrm{U}}$ for all
$\boldsymbol{j} \in \mathcal{T}_{d,\delta}$. -/
theorem unitaryWeightEnumeratorA_eq_mul_A_complementProfile_of_isDisjointQuantumLRC
    {s N r q K d δ : ℕ} [NeZero q] {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hLRC : IsDisjointQuantumLRC r δ (flattenProjector P) (uniformBlockRecoverySet s N))
    (hN : N ≤ r + δ - 1) (hδ : 1 ≤ δ)
    {j : Fin s → Fin (N + 1)} (hj : j ∈ correctablePatterns s N d δ) :
    unitaryWeightEnumeratorA P j =
      (K : ℝ) * unitaryWeightEnumeratorA P (complementProfile j) := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hloc : HasLocalDistanceAtLeast hP.posSemidef δ :=
    (isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
      hP'.1 hP'.2.1 hP.posSemidef hN hδ).mp hLRC
  exact unitaryWeightEnumeratorA_eq_mul_A_complementProfile_of_mem_correctablePatterns
    hP hglob hloc hj

/-! ### 7. Global weight-$w$ unitary weight enumerators (Section IV-B remark) -/

/-- Global (standard) weight-$w$ unitary weight enumerator
$A_w^{\mathrm{U}} = \sum_{S \subseteq [n],\, |S| = w} A_S^{\mathrm{U}}$
(Section IV-B, remark following Equation (4)). -/
def globalUnitaryWeightEnumeratorA {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ S.card = w),
    unitaryWeightEnumeratorSubsetA P S

/-- Definitional expansion of `globalUnitaryWeightEnumeratorA`. -/
theorem globalUnitaryWeightEnumeratorA_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    globalUnitaryWeightEnumeratorA P w =
      ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ S.card = w),
        unitaryWeightEnumeratorSubsetA P S := by rfl

/-- Global (standard) weight-$w$ unitary weight enumerator
$B_w^{\mathrm{U}} = \sum_{S \subseteq [n],\, |S| = w} B_S^{\mathrm{U}}$
(Section IV-B, remark following Equation (4)). -/
def globalUnitaryWeightEnumeratorB {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ S.card = w),
    unitaryWeightEnumeratorSubsetB P S

/-- Definitional expansion of `globalUnitaryWeightEnumeratorB`. -/
theorem globalUnitaryWeightEnumeratorB_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    globalUnitaryWeightEnumeratorB P w =
      ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ S.card = w),
        unitaryWeightEnumeratorSubsetB P S := by rfl

private theorem sum_filter_sum_hasBlockCardProfile {s N : ℕ} {R : Type*} [AddCommMonoid R]
    (w : ℕ) (f : Finset (Fin s × Fin N) → R) :
    (∑ i ∈ univ.filter (fun i : Fin s → Fin (N + 1) ↦ (∑ ℓ : Fin s, (i ℓ).1) = w),
        ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ hasBlockCardProfile S i), f S) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin s × Fin N) ↦ S.card = w), f S := by
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hS⟩ ↦ ?_, fun hS ↦ ?_⟩
    · rw [card_eq_sum_of_hasBlockCardProfile hS, hi]
    · refine ⟨fun ℓ ↦ ⟨(blockSlice S ℓ).card,
        Nat.lt_succ_of_le (by simpa using card_le_univ (blockSlice S ℓ))⟩, ?_, fun _ ↦ rfl⟩
      rw [← card_eq_sum_card_blockSlice, hS]
  · intro i₁ _ i₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro S hS₁ hS₂
    simp only [mem_filter, mem_univ, true_and] at hS₁ hS₂
    exact hne (funext fun ℓ ↦ Fin.ext ((hS₁ ℓ).symm.trans (hS₂ ℓ)))

/-- Summing the blockwise unitary weight enumerator $A_{\boldsymbol{i}}^{\mathrm{U}}$ over all
block cardinality profiles $\boldsymbol{i} \in \mathcal{I}_N^s$ with
$\sum_{\ell=1}^s i_\ell = w$ recovers the global weight-$w$ unitary enumerator
$A_w^{\mathrm{U}}$ (Section IV-B, remark following Equation (4)). -/
theorem sum_unitaryWeightEnumeratorA_eq_global {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin s → Fin (N + 1) ↦ (∑ ℓ : Fin s, (i ℓ).1) = w),
        unitaryWeightEnumeratorA P i) =
      globalUnitaryWeightEnumeratorA P w := by
  simp_rw [unitaryWeightEnumeratorA_def, unitaryWeightEnumeratorComplexA_def, Complex.re_sum,
    ← unitaryWeightEnumeratorSubsetA_def]
  rw [globalUnitaryWeightEnumeratorA_def]
  exact sum_filter_sum_hasBlockCardProfile w (unitaryWeightEnumeratorSubsetA P)

/-- Summing the blockwise unitary weight enumerator $B_{\boldsymbol{i}}^{\mathrm{U}}$ over all
block cardinality profiles $\boldsymbol{i} \in \mathcal{I}_N^s$ with
$\sum_{\ell=1}^s i_\ell = w$ recovers the global weight-$w$ unitary enumerator
$B_w^{\mathrm{U}}$ (Section IV-B, remark following Equation (4)). -/
theorem sum_unitaryWeightEnumeratorB_eq_global {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin s → Fin (N + 1) ↦ (∑ ℓ : Fin s, (i ℓ).1) = w),
        unitaryWeightEnumeratorB P i) =
      globalUnitaryWeightEnumeratorB P w := by
  simp_rw [unitaryWeightEnumeratorB_def, unitaryWeightEnumeratorComplexB_def, Complex.re_sum,
    ← unitaryWeightEnumeratorSubsetB_def]
  rw [globalUnitaryWeightEnumeratorB_def]
  exact sum_filter_sum_hasBlockCardProfile w (unitaryWeightEnumeratorSubsetB P)

end Papers.arxiv_2608_10922
