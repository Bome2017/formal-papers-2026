module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Khan, Arthur Paul Pedersen, Maxwell
   B. Stinchcombe, "Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by
   Countable Additivity on Conditional Hitting Times", arXiv:2609.20683,
   https://arxiv.org/abs/2609.20683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RapidUltrafilter
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2609_20683.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# A Sequence Resisting Diagonalization and Its Ultrafilter

Formalizes the ultrafilter construction separating threshold-by-threshold smallness on
ultrafilter-large sets from ordinary convergence along any single ultrafilter-large set, under
standard Lean axioms.

## Main declarations

- `ulimit`, `existsUnique_ulimit`, `ulimit_mem_of_zero_or_one`, `ulimit_eq_limUnder`: ultrafilter
  limits of `{0, 1}`-valued sequences on `ℕ`.
- `block`, `blockIndex`, `mem_block_iff_blockIndex_eq`, `pairwise_disjoint_block`,
  `iUnion_block_eq_univ`, `infinite_block`: dyadic block partition of `ℕ`.
- `blockFilter`, `mem_blockFilter_iff`, `neBot_blockFilter`, `blockFilter_le_cofinite`,
  `isFree_of_le_blockFilter`, `exists_ultrafilter_le_blockFilter`: the block filter and its free
  ultrafilter extensions (`Ultrafilter.IsFree`).
- `ConvergesToZeroAlong`, `etaSeq`, `etaSeq_eq_of_mem_block`, `etaSeq_mem_Ioo`,
  `diagUltrafilter`, `diagUltrafilter_le_blockFilter`, `isFree_diagUltrafilter`,
  `mem_ultrafilter_etaSeq_le`, `not_exists_mem_ultrafilter_convergesToZeroAlong`,
  `exists_freeUltrafilter_seq_resisting_diagonalization`: the block-constant sequence resisting
  diagonalization.
- `mem_forall_isFree_iff_cofinite`, `not_exists_universal_resisting_seq`,
  `not_exists_resisting_seq_of_isPPoint`, `not_isPPoint_of_le_blockFilter`,
  `not_isPPoint_diagUltrafilter`: limitations of the Fréchet filter, unspecified free ultrafilters,
  and P-points (`Ultrafilter.IsPPoint`).

## Source correspondence

Corresponds to Subsection 5.3 of `arXiv:2609.20683` (`main.tex`),
using 0-indexed `ℕ` (`k_paper = k + 1`, `i_paper = i + 1`):
- `\eqref{eq:ulimit}`: `ulimit`, `existsUnique_ulimit`, `ulimit_mem_of_zero_or_one`,
  `ulimit_eq_limUnder`.
- `\eqref{eq:blocks}`, : `block`, `blockIndex`,
  `mem_block_iff_blockIndex_eq`, `pairwise_disjoint_block`, `iUnion_block_eq_univ`,
  `infinite_block`.
- , : `blockFilter`, `mem_blockFilter_iff`,
  `neBot_blockFilter`, `blockFilter_le_cofinite`, `isFree_of_le_blockFilter`,
  `exists_ultrafilter_le_blockFilter`.
- , `\eqref{eq:fixed-threshold}`, `\eqref{eq:etadef}`:
  `ConvergesToZeroAlong`, `etaSeq`, `diagUltrafilter`, `mem_ultrafilter_etaSeq_le`,
  `not_exists_mem_ultrafilter_convergesToZeroAlong`,
  `exists_freeUltrafilter_seq_resisting_diagonalization`.
- , , :
  `iInter_le_inv_eq_empty_of_pos`, `mem_forall_isFree_iff_cofinite`,
  `not_exists_universal_resisting_seq`, `Ultrafilter.IsPPoint` (upstream),
  `not_exists_resisting_seq_of_isPPoint`, `not_isPPoint_of_le_blockFilter`,
  `not_isPPoint_diagUltrafilter`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Function

namespace Papers.arxiv_2609_20683

/-! ### 1. Ultrafilter limits of `{0, 1}`-valued sequences -/

section ULimit

/-- The ultrafilter limit of a real sequence `a : ℕ → ℝ` along `U : Ultrafilter ℕ`, taking value
`1` if `{k | a k = 1} ∈ U` and `0` otherwise. -/
noncomputable def ulimit (U : Ultrafilter ℕ) (a : ℕ → ℝ) : ℝ := by
  classical
  exact if {k : ℕ | a k = 1} ∈ U then 1 else 0

/-- `ulimit U a = 1` if and only if `{k | a k = 1} ∈ U`. -/
theorem ulimit_eq_one_iff {U : Ultrafilter ℕ} {a : ℕ → ℝ} :
    ulimit U a = 1 ↔ {k : ℕ | a k = 1} ∈ U := by
  classical
  simp only [ulimit]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- `ulimit U a = 0` if and only if `{k | a k = 1} ∉ U`. -/
theorem ulimit_eq_zero_iff {U : Ultrafilter ℕ} {a : ℕ → ℝ} :
    ulimit U a = 0 ↔ {k : ℕ | a k = 1} ∉ U := by
  classical
  simp only [ulimit]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.2 h)
  · exact iff_of_true rfl h

/-- Every ultrafilter limit takes value `0` or `1`. -/
theorem ulimit_eq_zero_or_one (U : Ultrafilter ℕ) (a : ℕ → ℝ) :
    ulimit U a = 0 ∨ ulimit U a = 1 := by
  classical
  simp only [ulimit]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For a `{0, 1}`-valued sequence `a`, `ulimit U a = 0` if and only if `{k | a k = 0} ∈ U`. -/
theorem ulimit_eq_zero_iff_of_zero_or_one {U : Ultrafilter ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, a k = 0 ∨ a k = 1) :
    ulimit U a = 0 ↔ {k : ℕ | a k = 0} ∈ U := by
  have hcompl : {k : ℕ | a k = 0} = {k : ℕ | a k = 1}ᶜ := by
    ext k
    simp only [mem_ofPred_eq, mem_compl_iff]
    rcases ha k with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [ulimit_eq_zero_iff, hcompl, Ultrafilter.compl_mem_iff_notMem]

/-- For a `{0, 1}`-valued sequence `a`, the set of indices where `a k = ulimit U a` belongs to
`U`. -/
theorem ulimit_mem_of_zero_or_one {U : Ultrafilter ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, a k = 0 ∨ a k = 1) :
    {k : ℕ | a k = ulimit U a} ∈ U := by
  rcases ulimit_eq_zero_or_one U a with h0 | h1
  · rw [h0]; exact (ulimit_eq_zero_iff_of_zero_or_one ha).1 h0
  · rw [h1]; exact ulimit_eq_one_iff.1 h1

/-- Every `{0, 1}`-valued sequence admits a unique `L ∈ {0, 1}` such that `{k | a k = L} ∈ U`. -/
theorem existsUnique_ulimit {U : Ultrafilter ℕ} {a : ℕ → ℝ} (ha : ∀ k, a k = 0 ∨ a k = 1) :
    ∃! L : ℝ, (L = 0 ∨ L = 1) ∧ {k : ℕ | a k = L} ∈ U := by
  refine ⟨ulimit U a, ⟨ulimit_eq_zero_or_one U a, ulimit_mem_of_zero_or_one ha⟩, ?_⟩
  rintro L ⟨-, hmem⟩
  rcases Ultrafilter.nonempty_of_mem
      (Filter.inter_mem hmem (ulimit_mem_of_zero_or_one ha)) with ⟨k, hkL, hkU⟩
  exact hkL.symm.trans hkU

/-- If `a` is `{0, 1}`-valued and equals `L ∈ {0, 1}` on a `U`-large set, then
`ulimit U a = L`. -/
theorem ulimit_eq_of_mem {U : Ultrafilter ℕ} {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ k, a k = 0 ∨ a k = 1) (hL : L = 0 ∨ L = 1) (hmem : {k : ℕ | a k = L} ∈ U) :
    ulimit U a = L :=
  (existsUnique_ulimit ha).unique
    ⟨ulimit_eq_zero_or_one U a, ulimit_mem_of_zero_or_one ha⟩ ⟨hL, hmem⟩

/-- Two sequences agreeing on a `U`-large set have the same ultrafilter limit along `U`. -/
theorem ulimit_congr_eventually {U : Ultrafilter ℕ} {a b : ℕ → ℝ}
    (hab : {k : ℕ | a k = b k} ∈ U) : ulimit U a = ulimit U b := by
  have hiff : {k : ℕ | a k = 1} ∈ U ↔ {k : ℕ | b k = 1} ∈ U :=
    ⟨fun ha1 ↦ Filter.mem_of_superset (Filter.inter_mem ha1 hab) fun _ h ↦ h.2.symm.trans h.1,
     fun hb1 ↦ Filter.mem_of_superset (Filter.inter_mem hb1 hab) fun _ h ↦ h.2.trans h.1⟩
  rcases ulimit_eq_zero_or_one U a with ha0 | ha1
  · rw [ha0, ulimit_eq_zero_iff.2 fun hb1 ↦ (ulimit_eq_zero_iff.1 ha0) (hiff.2 hb1)]
  · rw [ha1, ulimit_eq_one_iff.2 (hiff.1 (ulimit_eq_one_iff.1 ha1))]

/-- For any `{0, 1}`-valued sequence `a`, `ulimit U a` coincides with the topological ultrafilter
limit `(U : Filter ℕ).limUnder a`. -/
theorem ulimit_eq_limUnder {U : Ultrafilter ℕ} {a : ℕ → ℝ} (ha : ∀ k, a k = 0 ∨ a k = 1) :
    ulimit U a = (U : Filter ℕ).limUnder a := by
  have htend : Tendsto a (U : Filter ℕ) (nhds (ulimit U a)) :=
    tendsto_const_nhds.congr'
      (Filter.mem_of_superset (ulimit_mem_of_zero_or_one ha) fun _ h ↦ h.symm)
  exact htend.limUnder_eq.symm

end ULimit

/-! ### 2. The dyadic block partition of `ℕ` -/

section Blocks

/-- The `i`-th dyadic block of `ℕ` (0-indexed), corresponding to positive integers `k + 1`
whose largest power-of-two divisor is `2 ^ i`. -/
def block (i : ℕ) : Set ℕ :=
  {k : ℕ | ∃ j : ℕ, k + 1 = 2 ^ i * (2 * j + 1)}

/-- Membership characterization for `block i`. -/
theorem mem_block_iff {i k : ℕ} :
    k ∈ block i ↔ ∃ j : ℕ, k + 1 = 2 ^ i * (2 * j + 1) := Iff.rfl

/-- The block index of `k : ℕ`, defined as the `2`-adic valuation of `k + 1`. -/
def blockIndex (k : ℕ) : ℕ :=
  (k + 1).factorization 2

/-- Definitional expansion of `blockIndex`. -/
theorem blockIndex_def (k : ℕ) : blockIndex k = (k + 1).factorization 2 := rfl

/-- An index `k` belongs to `block i` if and only if `blockIndex k = i`. -/
theorem mem_block_iff_blockIndex_eq {i k : ℕ} : k ∈ block i ↔ blockIndex k = i := by
  constructor
  · rintro ⟨j, hj⟩
    rw [blockIndex_def, hj,
      Nat.factorization_mul (pow_ne_zero i (by norm_num)) (by omega)]
    have hodd : (2 * j + 1).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    simp [Nat.Prime.factorization_self Nat.prime_two, hodd]
  · intro hi
    set b : ℕ := (k + 1) / 2 ^ ((k + 1).factorization 2)
    have hmul : 2 ^ ((k + 1).factorization 2) * b = k + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (k + 1) 2
    have hnotdvd : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero k)
    refine ⟨b / 2, ?_⟩
    have hb : b = 2 * (b / 2) + 1 := by omega
    rw [blockIndex_def] at hi
    rw [← hi, ← hb]
    exact hmul.symm

/-- Every `k : ℕ` lies in `block (blockIndex k)`. -/
theorem mem_block_blockIndex (k : ℕ) : k ∈ block (blockIndex k) :=
  mem_block_iff_blockIndex_eq.2 rfl

/-- The dyadic blocks `block i` are pairwise disjoint. -/
theorem pairwise_disjoint_block : Pairwise (Disjoint on block) := fun _ _ hij ↦
  Set.disjoint_left.2 fun _ hki hkj ↦
    hij ((mem_block_iff_blockIndex_eq.1 hki).symm.trans (mem_block_iff_blockIndex_eq.1 hkj))

/-- The dyadic blocks `block i` cover `ℕ`. -/
theorem iUnion_block_eq_univ : (⋃ i : ℕ, block i) = Set.univ :=
  Set.eq_univ_iff_forall.2 fun k ↦ Set.mem_iUnion.2 ⟨blockIndex k, mem_block_blockIndex k⟩

/-- Each dyadic block `block i` is infinite. -/
theorem infinite_block (i : ℕ) : (block i).Infinite := by
  let f : ℕ → ℕ := fun j ↦ 2 ^ i * (2 * j + 1) - 1
  have hadd : ∀ j : ℕ, f j + 1 = 2 ^ i * (2 * j + 1) := fun j ↦
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by norm_num) i) (by omega))
  have hinj : Function.Injective f := fun j₁ j₂ hEq ↦ by
    have hmul : 2 ^ i * (2 * j₁ + 1) = 2 ^ i * (2 * j₂ + 1) := by
      rw [← hadd j₁, ← hadd j₂, hEq]
    have hodd := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) i) hmul
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨j, hadd j⟩

end Blocks

/-! ### 3. The block filter and its free ultrafilter extensions -/

section BlockFilter

/-- The block filter on `ℕ`: `X` belongs to `blockFilter` if for all but finitely many blocks
`block i`, the difference `block i \ X` is finite. -/
def blockFilter : Filter ℕ where
  sets := {X : Set ℕ | {i : ℕ | (block i \ X).Finite}ᶜ.Finite}
  univ_sets := by
    have hEq : {i : ℕ | (block i \ Set.univ).Finite}ᶜ = ∅ := by ext i; simp
    simp only [mem_ofPred_eq, hEq, Set.finite_empty]
  sets_of_superset := fun hX hXY ↦ hX.subset fun i hi ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq] at hi ⊢
    exact fun hfin ↦ hi (hfin.subset (Set.sdiff_subset_sdiff_right hXY))
  inter_sets := fun hX hY ↦ (hX.union hY).subset fun i hi ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, Set.mem_union] at hi ⊢
    by_contra h
    push Not at h
    rw [Set.sdiff_inter] at hi
    exact hi (h.1.union h.2)

/-- Membership characterization for `blockFilter`. -/
theorem mem_blockFilter_iff {X : Set ℕ} :
    X ∈ blockFilter ↔ {i : ℕ | (block i \ X).Finite}ᶜ.Finite := Iff.rfl

/-- `blockFilter` is a proper filter (it does not contain `∅`). -/
theorem neBot_blockFilter : blockFilter.NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set ℕ) ∈ blockFilter := by rw [hbot]; exact Filter.mem_bot
  rw [mem_blockFilter_iff] at hempty
  have hEq : {i : ℕ | (block i \ (∅ : Set ℕ)).Finite}ᶜ = Set.univ := by
    ext i
    simp only [mem_compl_iff, mem_ofPred_eq, Set.sdiff_empty, mem_univ, iff_true]
    exact infinite_block i
  rw [hEq] at hempty
  exact Set.infinite_univ hempty

/-- Every cofinite subset of `ℕ` belongs to `blockFilter`. -/
theorem blockFilter_le_cofinite : blockFilter ≤ Filter.cofinite := by
  intro X hX
  rw [Filter.mem_cofinite] at hX
  rw [mem_blockFilter_iff]
  have hEq : {i : ℕ | (block i \ X).Finite}ᶜ = ∅ := by
    ext i
    simp only [mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact hX.subset fun _ hk ↦ hk.2
  rw [hEq]
  exact Set.finite_empty

/-- Every ultrafilter extending `blockFilter` is free (`Ultrafilter.IsFree`). -/
theorem isFree_of_le_blockFilter {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ blockFilter) : U.IsFree :=
  (Ultrafilter.isFree_iff U).2 (hU.trans blockFilter_le_cofinite)

/-- There exists an ultrafilter extending `blockFilter`. -/
theorem exists_ultrafilter_le_blockFilter :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ blockFilter :=
  @Ultrafilter.exists_le _ blockFilter neBot_blockFilter

end BlockFilter

/-! ### 4. A sequence resisting diagonalization -/

section DiagonalUltrafilter

/-- A real sequence `η` converges to zero along `K : Set ℕ` if for every `r > 0` there is `N`
such that `η k < r` for all `k ∈ K` with `N ≤ k`. -/
def ConvergesToZeroAlong (η : ℕ → ℝ) (K : Set ℕ) : Prop :=
  ∀ r > 0, ∃ N : ℕ, ∀ k ∈ K, N ≤ k → η k < r

/-- Unfolding lemma for `ConvergesToZeroAlong`. -/
theorem convergesToZeroAlong_iff {η : ℕ → ℝ} {K : Set ℕ} :
    ConvergesToZeroAlong η K ↔ ∀ r > 0, ∃ N : ℕ, ∀ k ∈ K, N ≤ k → η k < r := Iff.rfl

/-- The block-constant sequence `η_k = 1 / (blockIndex k + 2)` taking values
`1/2, 1/3, 1/4, ...` in `(0, 1)`. -/
noncomputable def etaSeq (k : ℕ) : ℝ :=
  1 / ((blockIndex k : ℝ) + 2)

/-- Definitional expansion of `etaSeq`. -/
theorem etaSeq_def (k : ℕ) : etaSeq k = 1 / ((blockIndex k : ℝ) + 2) := rfl

/-- On `block i`, the sequence `etaSeq` takes the constant value `1 / (i + 2)`. -/
theorem etaSeq_eq_of_mem_block {i k : ℕ} (hk : k ∈ block i) :
    etaSeq k = 1 / ((i : ℝ) + 2) := by
  rw [etaSeq_def, mem_block_iff_blockIndex_eq.1 hk]

/-- Every term of `etaSeq` lies strictly between `0` and `1`. -/
theorem etaSeq_mem_Ioo (k : ℕ) : etaSeq k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [etaSeq_def]
  have hden : (1 : ℝ) < (blockIndex k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (blockIndex k : ℝ) := Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) < (blockIndex k : ℝ) + 2 := by linarith
  exact ⟨div_pos one_pos hpos, (div_lt_one hpos).2 hden⟩

/-- A chosen ultrafilter extending `blockFilter`. -/
noncomputable def diagUltrafilter : Ultrafilter ℕ :=
  exists_ultrafilter_le_blockFilter.choose

/-- `diagUltrafilter` extends `blockFilter`. -/
theorem diagUltrafilter_le_blockFilter : (diagUltrafilter : Filter ℕ) ≤ blockFilter :=
  exists_ultrafilter_le_blockFilter.choose_spec

/-- `diagUltrafilter` is a free ultrafilter on `ℕ`. -/
theorem isFree_diagUltrafilter : diagUltrafilter.IsFree :=
  isFree_of_le_blockFilter diagUltrafilter_le_blockFilter

/-- For every ultrafilter `U` extending `blockFilter` and every `r > 0`, the sublevel set
`{k | etaSeq k ≤ r}` belongs to `U`. -/
theorem mem_ultrafilter_etaSeq_le {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ blockFilter)
    {r : ℝ} (hr : 0 < r) : {k : ℕ | etaSeq k ≤ r} ∈ U := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  have hMr : 1 / ((M : ℝ) + 2) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < (M : ℝ) * r := (div_lt_iff₀ hr).1 hM
    nlinarith
  let T : Set ℕ := ⋃ i ∈ Set.Ici M, block i
  have hT_bf : T ∈ blockFilter := by
    rw [mem_blockFilter_iff]
    refine (Set.finite_lt_nat M).subset fun i hi ↦ ?_
    simp only [mem_compl_iff, mem_ofPred_eq] at hi ⊢
    by_contra hle
    push Not at hle
    exact hi (by
      rw [Set.sdiff_eq_empty.2 (Set.subset_biUnion_of_mem hle)]
      exact Set.finite_empty)
  have hT_sub : T ⊆ {k : ℕ | etaSeq k ≤ r} := by
    intro k hk
    simp only [T, Set.mem_iUnion, Set.mem_Ici] at hk
    rcases hk with ⟨i, hiM, hki⟩
    simp only [mem_ofPred_eq, etaSeq_eq_of_mem_block hki]
    have hi_le : (M : ℝ) + 2 ≤ (i : ℝ) + 2 := by
      have : (M : ℝ) ≤ (i : ℝ) := Nat.cast_le.2 hiM
      linarith
    exact (one_div_le_one_div_of_le (by positivity) hi_le).trans hMr
  exact Filter.mem_of_superset (hU hT_bf) hT_sub

/-- For any ultrafilter `U` extending `blockFilter`, there is no `U`-large set `K` along which
`etaSeq` converges to zero. -/
theorem not_exists_mem_ultrafilter_convergesToZeroAlong {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ blockFilter) :
    ¬ ∃ K ∈ U, ConvergesToZeroAlong etaSeq K := by
  rintro ⟨K, hKU, hconv⟩
  have hKc_bf : Kᶜ ∈ blockFilter := by
    rw [mem_blockFilter_iff]
    have hEq : {i : ℕ | (block i \ Kᶜ).Finite}ᶜ = ∅ := by
      ext i
      simp only [mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      obtain ⟨N, hN⟩ := hconv (1 / ((i : ℝ) + 2)) (by positivity)
      refine (Set.finite_lt_nat N).subset fun k ⟨hki, hkK⟩ ↦ ?_
      rw [Set.mem_compl_iff, not_not] at hkK
      simp only [mem_ofPred_eq]
      by_contra hge
      push Not at hge
      have hlt := hN k hkK hge
      rw [etaSeq_eq_of_mem_block hki] at hlt
      exact lt_irrefl _ hlt
    rw [hEq]
    exact Set.finite_empty
  have hempty : (∅ : Set ℕ) ∈ U := by
    simpa [Set.inter_compl_self] using Filter.inter_mem hKU (hU hKc_bf)
  exact U.empty_notMem hempty

/-- There exist a free ultrafilter `U` on `ℕ` (`U.IsFree`) and a sequence `η : ℕ → ℝ` in `(0, 1)`
such that `{k | η k ≤ r} ∈ U` for every `r > 0`, yet `η` does not converge to zero along any
`K ∈ U`. -/
theorem exists_freeUltrafilter_seq_resisting_diagonalization :
    ∃ (U : Ultrafilter ℕ) (η : ℕ → ℝ),
      U.IsFree ∧
      (∀ k, η k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ r > 0, {k : ℕ | η k ≤ r} ∈ U) ∧
      ¬ ∃ K ∈ U, ConvergesToZeroAlong η K :=
  ⟨diagUltrafilter, etaSeq, isFree_diagUltrafilter, etaSeq_mem_Ioo,
    fun _ hr ↦ mem_ultrafilter_etaSeq_le diagUltrafilter_le_blockFilter hr,
    not_exists_mem_ultrafilter_convergesToZeroAlong diagUltrafilter_le_blockFilter⟩

end DiagonalUltrafilter

/-! ### 5. Why the Fréchet filter, an arbitrary free ultrafilter, and P-points fail -/

section Remarks

/-- For any positive real sequence `η`, the countable intersection of the sublevel sets
`{k | η k ≤ 1 / (m + 1)}` is empty. -/
theorem iInter_le_inv_eq_empty_of_pos {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) :
    (⋂ m : ℕ, {k : ℕ | η k ≤ 1 / ((m : ℝ) + 1)}) = ∅ := by
  ext k
  simp only [Set.mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η k)
  have hm_lt : 1 / ((m : ℝ) + 1) < η k := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * η k := (div_lt_iff₀ (hη k)).1 hm
    nlinarith [hη k]
  exact not_le_of_gt hm_lt (h m)

/-- If `{k | η k ≤ r}` is cofinite for every `r > 0`, then `η` converges to zero along `Set.univ`.
-/
theorem convergesToZeroAlong_univ_of_cofinite_le {η : ℕ → ℝ}
    (h : ∀ r > 0, {k : ℕ | η k ≤ r}ᶜ.Finite) : ConvergesToZeroAlong η Set.univ := by
  intro r hr
  obtain ⟨M, hM⟩ := (h (r / 2) (half_pos hr)).bddAbove
  refine ⟨M + 1, fun k _ hk ↦ ?_⟩
  have hnotmem : k ∉ {j : ℕ | η j ≤ r / 2}ᶜ := fun hmem ↦ by
    have := hM hmem
    omega
  rw [Set.mem_compl_iff, not_not, mem_ofPred_eq] at hnotmem
  linarith

/-- A subset of `ℕ` belongs to every free ultrafilter if and only if it is cofinite. -/
theorem mem_forall_isFree_iff_cofinite {Y : Set ℕ} :
    (∀ U : Ultrafilter ℕ, U.IsFree → Y ∈ U) ↔ Yᶜ.Finite := by
  refine ⟨fun hall ↦ ?_, fun hfin _ hU ↦ mem_of_cofinite_of_isFree hU hfin⟩
  by_contra hinf
  let F : Filter ℕ := Filter.cofinite ⊓ Filter.principal Yᶜ
  have hne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set ℕ) ∈ F := by rw [hbot]; exact Filter.mem_bot
    rw [Filter.mem_inf_principal, Filter.mem_cofinite] at hempty
    exact hinf (hempty.subset fun x hx ↦ by simp [hx])
  obtain ⟨U, hUF⟩ := @Ultrafilter.exists_le _ F hne
  have hUfree : U.IsFree := (Ultrafilter.isFree_iff U).2 (hUF.trans inf_le_left)
  have hYcU : Yᶜ ∈ U := hUF (Filter.mem_inf_of_right (Filter.mem_principal_self Yᶜ))
  have hempty : (∅ : Set ℕ) ∈ U := by
    simpa [Set.inter_compl_self] using Filter.inter_mem (hall U hUfree) hYcU
  exact U.empty_notMem hempty

/-- No single sequence `η : ℕ → ℝ` in `(0, 1)` resists diagonalization against every free
ultrafilter on `ℕ`. -/
theorem not_exists_universal_resisting_seq :
    ¬ ∃ η : ℕ → ℝ,
      (∀ k, η k ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ U : Ultrafilter ℕ, U.IsFree →
        (∀ r > 0, {k : ℕ | η k ≤ r} ∈ U) ∧ ¬ ∃ K ∈ U, ConvergesToZeroAlong η K := by
  rintro ⟨η, -, hall⟩
  have hcofin : ∀ r > 0, {k : ℕ | η k ≤ r}ᶜ.Finite := fun r hr ↦
    mem_forall_isFree_iff_cofinite.1 fun U hU ↦ (hall U hU).1 r hr
  exact (hall diagUltrafilter isFree_diagUltrafilter).2
    ⟨Set.univ, Filter.univ_mem, convergesToZeroAlong_univ_of_cofinite_le hcofin⟩

/-- No P-point (`Ultrafilter.IsPPoint`) admits a sequence resisting diagonalization: if every
sublevel set `{k | η k ≤ r}` (`r > 0`) belongs to a P-point `U`, then `η` converges to zero along
some `K ∈ U`. -/
theorem not_exists_resisting_seq_of_isPPoint {U : Ultrafilter ℕ} (hU : U.IsPPoint)
    {η : ℕ → ℝ} (hfixed : ∀ r > 0, {k : ℕ | η k ≤ r} ∈ U) :
    ∃ K ∈ U, ConvergesToZeroAlong η K := by
  let B : ℕ → Set ℕ := fun m ↦ {k : ℕ | η k ≤ 1 / ((m : ℝ) + 1)}
  obtain ⟨K, hKU, hKpseudo⟩ := (Ultrafilter.isPPoint_iff_pseudointersection.1 hU).2 B
    fun m ↦ hfixed (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨K, hKU, fun r hr ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
  have hmr : 1 / ((m : ℝ) + 1) < r := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * r := (div_lt_iff₀ hr).1 hm
    nlinarith
  obtain ⟨M, hM⟩ := (hKpseudo m).bddAbove
  refine ⟨M + 1, fun k hkK hkN ↦ ?_⟩
  have hkB : k ∈ B m := by
    by_contra hnotB
    have := hM ⟨hkK, hnotB⟩
    omega
  exact lt_of_le_of_lt hkB hmr

/-- No ultrafilter extending `blockFilter` is a P-point (`Ultrafilter.IsPPoint`). -/
theorem not_isPPoint_of_le_blockFilter {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ blockFilter) : ¬ U.IsPPoint := fun hP ↦
  not_exists_mem_ultrafilter_convergesToZeroAlong hU
    (not_exists_resisting_seq_of_isPPoint hP fun _ hr ↦ mem_ultrafilter_etaSeq_le hU hr)

/-- The chosen ultrafilter `diagUltrafilter` is not a P-point (`Ultrafilter.IsPPoint`). -/
theorem not_isPPoint_diagUltrafilter : ¬ diagUltrafilter.IsPPoint :=
  not_isPPoint_of_le_blockFilter diagUltrafilter_le_blockFilter

end Remarks

end Papers.arxiv_2609_20683
