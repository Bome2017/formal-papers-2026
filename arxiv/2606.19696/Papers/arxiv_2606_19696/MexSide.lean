module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Kang-Yu Wang, Yi-ning Wang,
   "Two-colored generalized Frobenius partitions and minimal-excludant sums over bipartitions",
   arXiv:2606.19696, https://arxiv.org/abs/2606.19696. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.PartMultiplicity
public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2606_19696.Defs

import Mathlib.Data.Int.Interval

/-!
# The Minimal-Excludant Side: Staircase Bijections and Bipartition Sums

This module formalizes Section 3.2 of *Two-colored generalized Frobenius partitions and
minimal-excludant sums over bipartitions* (`arXiv:2606.19696`):

- The staircase partition `staircasePartition k` ($\delta(k) = (k, k-1, \dots, 1)$ of weight
  $\binom{k+1}{2}$) and the single- and two-component staircase-insertion bijections onto
  partitions/bipartitions with prescribed minimal-excludant lower bounds.
- The bijections `phiEquiv` ($\varphi_{n,d} : \mathcal{B}(n - d(d+1)) \simeq A_{n,d}$),
  `psiPlusEquiv` ($\psi^+_{n,k} : \mathcal{B}(n - k^2) \simeq B^+_{n,k}$), and
  `psiMinusEquiv` ($\psi^-_{n,k} : \mathcal{B}(n - k^2) \simeq B^-_{n,k}$).
- Double-counting proofs of both identities in Section 3.2 (`two_mul_sigmaMex2_eq_finsum_p2Int`
  and `two_mul_sigmaMex2_sub_E2_eq_finsum_p2Int`):
  `2 * σmex_2(n) = ∑_{d ∈ ℤ} p_2(n - d(d+1))` and
  `2 * σmex_2(n) - E_2(n) = ∑_{d ∈ ℤ} p_2(n - d^2)`.

## Main declarations
- `staircasePartition`, `ell`, `phiEquiv`, `psiPlusEquiv`, `psiMinusEquiv`
- `two_mul_sigmaMex2_eq_finsum_p2Int`, `two_mul_sigmaMex2_sub_E2_eq_finsum_p2Int`

## Source correspondence
Compiled source: `cpsi2_mex2_paper_revised_v14.tex`
(`arXiv:2606.19696`).
- `\label{thm.sigma.p2}`: `two_mul_sigmaMex2_eq_finsum_p2Int`,
  `two_mul_sigmaMex2_sub_E2_eq_finsum_p2Int`.

## Formalization Notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_19696

/-! ### Staircase partition and single/bipartition staircase-addition bijections -/

/-- The staircase partition `δ(k) = (k, k - 1, ..., 2, 1)` of weight `(k + 1).choose 2`
(with `δ(0) = ∅`), defined via `YoungDiagram.staircase`. -/
def staircasePartition (k : ℕ) : ((k + 1).choose 2).Partition :=
  (YoungDiagram.staircase k).toPartition (YoungDiagram.card_staircase k)

/-- Definitional expansion of `staircasePartition`. -/
theorem staircasePartition_def (k : ℕ) :
    staircasePartition k =
      (YoungDiagram.staircase k).toPartition (YoungDiagram.card_staircase k) := by rfl

/-- Converting `staircasePartition k` back to a Young diagram yields `YoungDiagram.staircase k`. -/
@[simp]
theorem ofPartition_staircasePartition (k : ℕ) :
    YoungDiagram.ofPartition (staircasePartition k) = YoungDiagram.staircase k := by
  rw [staircasePartition_def, YoungDiagram.ofPartition_toPartition]

/-- Part multiplicity of `m` in `staircasePartition k`: `1` if `1 ≤ m ≤ k`, and `0` otherwise. -/
theorem count_staircasePartition_parts (k m : ℕ) :
    (staircasePartition k).parts.count m = if 0 < m ∧ m ≤ k then 1 else 0 := by
  have h1 : (staircasePartition k).parts.count m = (YoungDiagram.staircase k).rowMult m := by
    rw [← ofPartition_staircasePartition k, YoungDiagram.rowMult_ofPartition]
  rw [h1, YoungDiagram.rowMult_staircase]

/-- Every partition `p : m.Partition` has `p.mex ≤ m + 1`. -/
theorem mex_le_succ {m : ℕ} (p : m.Partition) : p.mex ≤ m + 1 := by
  have hcnt : p.parts.count (m + 1) = 0 := by
    rw [Multiset.count_eq_zero]
    intro hmem
    have hle := Multiset.le_sum_of_mem hmem
    rw [p.parts_sum] at hle
    omega
  by_contra hgt
  have hlt : m + 1 < p.mex := Nat.lt_of_not_ge hgt
  have hpos := (Nat.Partition.mex_eq_iff.mp rfl).2.2 (m + 1) (Nat.succ_pos m) hlt
  omega

/-- For any `p : m.Partition`, `k < p.mex` iff `(staircasePartition k).parts ≤ p.parts`. -/
theorem lt_mex_iff_staircase_le {m k : ℕ} {p : m.Partition} :
    k < p.mex ↔ (staircasePartition k).parts ≤ p.parts := by
  rw [Multiset.le_iff_count]
  constructor
  · intro hk j
    rw [count_staircasePartition_parts]
    split_ifs with hj
    · exact (Nat.Partition.mex_eq_iff.mp rfl).2.2 j hj.1 (lt_of_le_of_lt hj.2 hk)
    · exact Nat.zero_le _
  · intro hle
    by_contra hnot
    have hmle : p.mex ≤ k := Nat.le_of_not_lt hnot
    have hspec := Nat.Partition.mex_eq_iff.mp (rfl : p.mex = p.mex)
    have h1 := hle p.mex
    rw [count_staircasePartition_parts, hspec.2.1] at h1
    simp only [hspec.1, hmle, and_self, ↓reduceIte] at h1
    omega

/-- Adding the staircase `δ(k)` to `μ` raises `mex` strictly above `k`. -/
theorem lt_mex_add_staircase {m k : ℕ} (μ : m.Partition) :
    k < (μ.add (staircasePartition k)).mex := by
  rw [lt_mex_iff_staircase_le, Nat.Partition.add_parts]
  exact Multiset.le_add_left _ _

/-- If `k < p.mex`, then `(k + 1).choose 2 ≤ m`. -/
theorem choose_two_le_of_lt_mex {m k : ℕ} {p : m.Partition} (hk : k < p.mex) :
    (k + 1).choose 2 ≤ m := by
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp (lt_mex_iff_staircase_le.mp hk)
  have hsum := congrArg Multiset.sum hr
  rw [Multiset.sum_add, (staircasePartition k).parts_sum, p.parts_sum] at hsum
  omega

private def removeStaircase {m k : ℕ} (p : m.Partition) (hk : k < p.mex) :
    (m - (k + 1).choose 2).Partition where
  parts := p.parts - (staircasePartition k).parts
  parts_pos hx := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  parts_sum := by
    have hle := lt_mex_iff_staircase_le.mp hk
    have hadd : (p.parts - (staircasePartition k).parts).sum + (staircasePartition k).parts.sum =
        p.parts.sum := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel hle]
    rw [(staircasePartition k).parts_sum, p.parts_sum] at hadd
    omega

@[simp]
private theorem removeStaircase_parts {m k : ℕ} (p : m.Partition) (hk : k < p.mex) :
    (removeStaircase p hk).parts = p.parts - (staircasePartition k).parts := rfl

private def castPartition {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : m₁.Partition) : m₂.Partition :=
  ⟨p.parts, p.parts_pos, h ▸ p.parts_sum⟩

@[simp]
private theorem castPartition_parts {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : m₁.Partition) :
    (castPartition h p).parts = p.parts := rfl

private theorem mex_castPartition {m₁ m₂ : ℕ} (h : m₁ = m₂) (p : m₁.Partition) :
    (castPartition h p).mex = p.mex := by
  subst h; rfl

private theorem bipartition_ext {n : ℕ} {π₁ π₂ : Bipartition n}
    (h1 : π₁.2.1.parts = π₂.2.1.parts) (h2 : π₁.2.2.parts = π₂.2.2.parts) : π₁ = π₂ := by
  rcases π₁ with ⟨⟨k₁, hk₁⟩, p₁, q₁⟩
  rcases π₂ with ⟨⟨k₂, hk₂⟩, p₂, q₂⟩
  have hkeq : k₁ = k₂ := by
    have hs := congrArg Multiset.sum h1
    simpa only [p₁.parts_sum, p₂.parts_sum] using hs
  subst hkeq
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2)))

/-- Two-component staircase insertion bijection: adding `δ(k₁)` to the first component and `δ(k₂)`
to the second maps `Bipartition (n - (C(k₁+1,2) + C(k₂+1,2)))` bijectively onto bipartitions
`π = (π₁, π₂)` of `n` with `k₁ < mex(π₁)` and `k₂ < mex(π₂)`. -/
def addStaircasePairEquiv (n k₁ k₂ : ℕ)
    (hle : (k₁ + 1).choose 2 + (k₂ + 1).choose 2 ≤ n) :
    Bipartition (n - ((k₁ + 1).choose 2 + (k₂ + 1).choose 2)) ≃
      {π : Bipartition n // k₁ < π.2.1.mex ∧ k₂ < π.2.2.mex} where
  toFun μ := by
    let c₁ := (k₁ + 1).choose 2
    let c₂ := (k₂ + 1).choose 2
    have hμ : μ.1.1 ≤ n - (c₁ + c₂) := Nat.lt_succ_iff.mp μ.1.2
    have hk : μ.1.1 + c₁ < n + 1 := by omega
    have hrem : n - (c₁ + c₂) - μ.1.1 + c₂ = n - (μ.1.1 + c₁) := by omega
    let π₁ : (μ.1.1 + c₁).Partition := μ.2.1.add (staircasePartition k₁)
    let π₂ : (n - (μ.1.1 + c₁)).Partition :=
      castPartition hrem (μ.2.2.add (staircasePartition k₂))
    refine ⟨⟨⟨μ.1.1 + c₁, hk⟩, (π₁, π₂)⟩, lt_mex_add_staircase μ.2.1, ?_⟩
    rw [mex_castPartition]
    exact lt_mex_add_staircase μ.2.2
  invFun π := by
    let c₁ := (k₁ + 1).choose 2
    let c₂ := (k₂ + 1).choose 2
    have h1 : c₁ ≤ π.1.1.1 := choose_two_le_of_lt_mex π.2.1
    have h2 : c₂ ≤ n - π.1.1.1 := choose_two_le_of_lt_mex π.2.2
    have hπ : π.1.1.1 ≤ n := Nat.lt_succ_iff.mp π.1.1.2
    have hk : π.1.1.1 - c₁ < n - (c₁ + c₂) + 1 := by omega
    have hrem : n - π.1.1.1 - c₂ = n - (c₁ + c₂) - (π.1.1.1 - c₁) := by omega
    exact ⟨⟨π.1.1.1 - c₁, hk⟩,
      (removeStaircase π.1.2.1 π.2.1, castPartition hrem (removeStaircase π.1.2.2 π.2.2))⟩
  left_inv μ := by
    refine bipartition_ext ?_ ?_
    · dsimp only
      rw [removeStaircase_parts, Nat.Partition.add_parts, Multiset.add_sub_cancel_right]
    · dsimp only
      rw [castPartition_parts, removeStaircase_parts, castPartition_parts,
        Nat.Partition.add_parts, Multiset.add_sub_cancel_right]
  right_inv π := by
    refine Subtype.ext (bipartition_ext ?_ ?_)
    · dsimp only
      rw [Nat.Partition.add_parts, removeStaircase_parts]
      exact Multiset.sub_add_cancel (lt_mex_iff_staircase_le.mp π.2.1)
    · dsimp only
      rw [castPartition_parts, Nat.Partition.add_parts, castPartition_parts, removeStaircase_parts]
      exact Multiset.sub_add_cancel (lt_mex_iff_staircase_le.mp π.2.2)

/-- Exact cardinality of bipartitions `π = (π₁, π₂)` of `n` with `k₁ < mex(π₁)` and
`k₂ < mex(π₂)`. -/
theorem card_bipartition_lt_mex_and_lt_mex (n k₁ k₂ : ℕ) :
    (Finset.univ.filter fun π : Bipartition n ↦ k₁ < π.2.1.mex ∧ k₂ < π.2.2.mex).card =
      p2Int ((n : ℤ) - ((k₁ + 1).choose 2 : ℤ) - ((k₂ + 1).choose 2 : ℤ)) := by
  by_cases hle : (k₁ + 1).choose 2 + (k₂ + 1).choose 2 ≤ n
  · have hsub : (n : ℤ) - ((k₁ + 1).choose 2 : ℤ) - ((k₂ + 1).choose 2 : ℤ) =
        ((n - ((k₁ + 1).choose 2 + (k₂ + 1).choose 2) : ℕ) : ℤ) := by omega
    rw [hsub, p2Int_ofNat, p2_def, ← Fintype.card_subtype]
    exact (Fintype.card_congr (addStaircasePairEquiv n k₁ k₂ hle)).symm
  · rw [p2Int_of_neg (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ ⟨h1, h2⟩
    have hc1 := choose_two_le_of_lt_mex h1
    have hc2 := choose_two_le_of_lt_mex h2
    have hπ := Nat.lt_succ_iff.mp π.1.2
    omega

/-! ### Part 1 of Section 3.2: The `σmex_2(n)` identity -/

/-- The non-negative staircase index `ℓ(d)` equal to `d` for `d ≥ 0` and `-d - 1` for `d < 0`. -/
def ell (d : ℤ) : ℕ :=
  if 0 ≤ d then d.toNat else (-d - 1).toNat

/-- Definitional expansion of `ell`. -/
theorem ell_def (d : ℤ) : ell d = if 0 ≤ d then d.toNat else (-d - 1).toNat := by rfl

/-- Weight identity `d(d + 1) = 2 * C(ℓ(d) + 1, 2)` for all `d : ℤ`. -/
theorem mul_add_one_eq_two_mul_choose_ell (d : ℤ) :
    d * (d + 1) = 2 * (((ell d + 1).choose 2 : ℕ) : ℤ) := by
  have hch : 2 * (ell d + 1).choose 2 = ell d * (ell d + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (ell d + 1)]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (ell d)).two_dvd
  have hchZ : 2 * (((ell d + 1).choose 2 : ℕ) : ℤ) = (ell d : ℤ) * ((ell d : ℤ) + 1) := by
    exact_mod_cast hch
  rw [hchZ, ell_def]
  split_ifs with hd
  · have : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    rw [this]
  · have : ((-d - 1).toNat : ℤ) = -d - 1 := Int.toNat_of_nonneg (by omega)
    rw [this]; ring

/-- The bijection `φ_{n,d}` from bipartitions of `n - d(d + 1)` onto bipartitions `π` of `n`
satisfying `mex_2(π) > ℓ(d)`. -/
def phiEquiv (n : ℕ) (d : ℤ) (hd : d * (d + 1) ≤ (n : ℤ)) :
    Bipartition ((n : ℤ) - d * (d + 1)).toNat ≃ {π : Bipartition n // ell d < mex2 π} := by
  have hch := mul_add_one_eq_two_mul_choose_ell d
  have hle : (ell d + 1).choose 2 + (ell d + 1).choose 2 ≤ n := by omega
  have heq : ((n : ℤ) - d * (d + 1)).toNat =
      n - ((ell d + 1).choose 2 + (ell d + 1).choose 2) := by omega
  refine (Equiv.cast (congrArg Bipartition heq)).trans
    ((addStaircasePairEquiv n (ell d) (ell d) hle).trans ?_)
  exact
    { toFun := fun ⟨π, h1, h2⟩ ↦ ⟨π, by rw [mex2_def, lt_min_iff]; exact ⟨h1, h2⟩⟩
      invFun := fun ⟨π, h⟩ ↦ ⟨π, by rw [mex2_def, lt_min_iff] at h; exact h⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Cardinality of `A_{n,d} = {π ⊢₂ n : mex_2(π) > ℓ(d)}` equals `p_2(n - d(d + 1))`. -/
theorem card_filter_ell_lt_mex2 (n : ℕ) (d : ℤ) :
    (Finset.univ.filter fun π : Bipartition n ↦ ell d < mex2 π).card =
      p2Int ((n : ℤ) - d * (d + 1)) := by
  have hfilt : (Finset.univ.filter fun π : Bipartition n ↦ ell d < mex2 π) =
      (Finset.univ.filter fun π : Bipartition n ↦ ell d < π.2.1.mex ∧ ell d < π.2.2.mex) := by
    ext π
    simp [mex2_def, lt_min_iff]
  rw [hfilt, card_bipartition_lt_mex_and_lt_mex, mul_add_one_eq_two_mul_choose_ell d]
  congr 1; ring

private theorem card_filter_ell_lt (M m : ℕ) (hm : m ≤ M) :
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun d ↦ ell d < m).card = 2 * m := by
  have hset : (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun d ↦ ell d < m) =
      Finset.Ico (-(m : ℤ)) (m : ℤ) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, ell_def]
    split_ifs with hd <;> omega
  rw [hset, Int.card_Ico]
  omega

/-- **First minimal-excludant bipartition sum identity**:
for all `n ≥ 0`, `2 * σmex_2(n) = ∑_{d ∈ ℤ} p_2(n - d(d + 1))`. -/
theorem two_mul_sigmaMex2_eq_finsum_p2Int (n : ℕ) :
    2 * sigmaMex2 n = ∑ᶠ d : ℤ, p2Int ((n : ℤ) - d * (d + 1)) := by
  set S : Finset ℤ := Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
  have hsupp : Function.support (fun d : ℤ ↦ p2Int ((n : ℤ) - d * (d + 1))) ⊆ (S : Set ℤ) := by
    intro d hd
    rw [Function.mem_support] at hd
    have hle : d * (d + 1) ≤ (n : ℤ) := by
      by_contra hgt
      exact hd (p2Int_of_neg (by omega))
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hcard : ∑ d ∈ S, p2Int ((n : ℤ) - d * (d + 1)) =
      ∑ d ∈ S, (Finset.univ.filter fun π : Bipartition n ↦ ell d < mex2 π).card :=
    Finset.sum_congr rfl fun d _ ↦ (card_filter_ell_lt_mex2 n d).symm
  rw [hcard]
  have hswap : ∑ d ∈ S, (Finset.univ.filter fun π : Bipartition n ↦ ell d < mex2 π).card =
      ∑ π : Bipartition n, (S.filter fun d ↦ ell d < mex2 π).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, sigmaMex2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ (card_filter_ell_lt (n + 1) (mex2 π) ?_).symm
  have h1 : π.2.1.mex ≤ n + 1 := (mex_le_succ π.2.1).trans (by omega)
  rw [mex2_def]
  exact (min_le_left _ _).trans h1

/-! ### Part 2 of Section 3.2: The `2 * σmex_2(n) - E_2(n)` identity -/

private theorem choose_succ_add_choose (k : ℕ) (hk : 1 ≤ k) :
    (k + 1).choose 2 + k.choose 2 = k ^ 2 := by
  have h1 : 2 * (k + 1).choose 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
  have h2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have h3 : (k + 1) * k + k * (k - 1) = 2 * k ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel]
    ring
  omega

/-- The bijection `ψ^+_{n,k}` (for `k ≥ 1`) from bipartitions of `n - k^2` onto
`B^+_{n,k} = {π = (π₁, π₂) ⊢₂ n : mex(π₁) > k ∧ mex(π₂) ≥ k}`. -/
def psiPlusEquiv (n k : ℕ) (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    Bipartition (n - k ^ 2) ≃ {π : Bipartition n // k < π.2.1.mex ∧ k ≤ π.2.2.mex} := by
  have hsum : (k + 1).choose 2 + (k - 1 + 1).choose 2 = k ^ 2 := by
    rw [Nat.sub_add_cancel hk]; exact choose_succ_add_choose k hk
  refine (Equiv.cast (congrArg Bipartition (by rw [hsum]))).trans
    ((addStaircasePairEquiv n k (k - 1) (by omega)).trans ?_)
  exact
    { toFun := fun ⟨π, h1, h2⟩ ↦ ⟨π, h1, by omega⟩
      invFun := fun ⟨π, h1, h2⟩ ↦ ⟨π, h1, by omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The bijection `ψ^-_{n,k}` (for `k ≥ 1`) from bipartitions of `n - k^2` onto
`B^-_{n,k} = {π = (π₁, π₂) ⊢₂ n : mex(π₁) ≥ k ∧ mex(π₂) > k}`. -/
def psiMinusEquiv (n k : ℕ) (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n) :
    Bipartition (n - k ^ 2) ≃ {π : Bipartition n // k ≤ π.2.1.mex ∧ k < π.2.2.mex} := by
  have hsum : (k - 1 + 1).choose 2 + (k + 1).choose 2 = k ^ 2 := by
    rw [Nat.sub_add_cancel hk, add_comm]; exact choose_succ_add_choose k hk
  refine (Equiv.cast (congrArg Bipartition (by rw [hsum]))).trans
    ((addStaircasePairEquiv n (k - 1) k (by omega)).trans ?_)
  exact
    { toFun := fun ⟨π, h1, h2⟩ ↦ ⟨π, by omega, h2⟩
      invFun := fun ⟨π, h1, h2⟩ ↦ ⟨π, by omega, h2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Cardinality of `B^+_{n,k}` equals `p_2(n - k^2)` for all `k ≥ 1`. -/
theorem card_BPlus (n k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun π : Bipartition n ↦ k < π.2.1.mex ∧ k ≤ π.2.2.mex).card =
      p2Int ((n : ℤ) - (k : ℤ) ^ 2) := by
  have hfilt : (Finset.univ.filter fun π : Bipartition n ↦ k < π.2.1.mex ∧ k ≤ π.2.2.mex) =
      (Finset.univ.filter fun π : Bipartition n ↦ k < π.2.1.mex ∧ k - 1 < π.2.2.mex) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, card_bipartition_lt_mex_and_lt_mex, Nat.sub_add_cancel hk]
  have hch := choose_succ_add_choose k hk
  have hchZ : (((k + 1).choose 2 : ℕ) : ℤ) + ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) ^ 2 := by
    exact_mod_cast hch
  congr 1; linarith

/-- Cardinality of `B^-_{n,k}` equals `p_2(n - k^2)` for all `k ≥ 1`. -/
theorem card_BMinus (n k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun π : Bipartition n ↦ k ≤ π.2.1.mex ∧ k < π.2.2.mex).card =
      p2Int ((n : ℤ) - (k : ℤ) ^ 2) := by
  have hfilt : (Finset.univ.filter fun π : Bipartition n ↦ k ≤ π.2.1.mex ∧ k < π.2.2.mex) =
      (Finset.univ.filter fun π : Bipartition n ↦ k - 1 < π.2.1.mex ∧ k < π.2.2.mex) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, card_bipartition_lt_mex_and_lt_mex, Nat.sub_add_cancel hk]
  have hch := choose_succ_add_choose k hk
  have hchZ : (((k + 1).choose 2 : ℕ) : ℤ) + ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) ^ 2 := by
    exact_mod_cast hch
  congr 1; linarith

private theorem card_Icc_lt_and_le (M m₁ m₂ : ℕ) (hm₁ : m₁ ≤ M) (hm₂ : m₂ ≤ M) :
    ((Finset.Icc 1 M).filter fun k ↦ k < m₁ ∧ k ≤ m₂).card = min (m₁ - 1) m₂ := by
  have hset : (Finset.Icc 1 M).filter (fun k ↦ k < m₁ ∧ k ≤ m₂) =
      Finset.Icc 1 (min (m₁ - 1) m₂) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hset, Nat.card_Icc]
  omega

private theorem card_Icc_le_and_lt (M m₁ m₂ : ℕ) (hm₁ : m₁ ≤ M) (hm₂ : m₂ ≤ M) :
    ((Finset.Icc 1 M).filter fun k ↦ k ≤ m₁ ∧ k < m₂).card = min m₁ (m₂ - 1) := by
  have hset : (Finset.Icc 1 M).filter (fun k ↦ k ≤ m₁ ∧ k < m₂) =
      Finset.Icc 1 (min m₁ (m₂ - 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hset, Nat.card_Icc]
  omega

/-- **Second minimal-excludant bipartition sum identity**:
for all `n ≥ 0`, `2 * σmex_2(n) - E_2(n) = ∑_{d ∈ ℤ} p_2(n - d^2)`. -/
theorem two_mul_sigmaMex2_sub_E2_eq_finsum_p2Int (n : ℕ) :
    2 * sigmaMex2 n - E2 n = ∑ᶠ d : ℤ, p2Int ((n : ℤ) - d ^ 2) := by
  set M : ℕ := n + 1
  set S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsupp : Function.support (fun d : ℤ ↦ p2Int ((n : ℤ) - d ^ 2)) ⊆ (S : Set ℤ) := by
    intro d hd
    rw [Function.mem_support] at hd
    have hle : d ^ 2 ≤ (n : ℤ) := by
      by_contra hgt
      exact hd (p2Int_of_neg (by omega))
    have hM : (M : ℤ) = (n : ℤ) + 1 := by omega
    exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsplit : ∑ d ∈ S, p2Int ((n : ℤ) - d ^ 2) =
      p2 n + (∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2)) +
        ∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2) := by
    have hS : S = insert (0 : ℤ)
        (((Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ))) ∪
          ((Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ)))) := by
      ext d
      simp only [S, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy d 0 with hlt | rfl | hgt
        · exact Or.inr (Or.inr ⟨(-d).toNat, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨d.toNat, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
    have h0_notMem : (0 : ℤ) ∉
        ((Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ))) ∪
          ((Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      exact ⟨fun k hk h0 ↦ by omega, fun k hk h0 ↦ by omega⟩
    have hdisj : Disjoint ((Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hd1
      obtain ⟨k₂, hk₂, h2⟩ := Finset.mem_image.mp hd2
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    have hsumPos : ∑ d ∈ (Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ)), p2Int ((n : ℤ) - d ^ 2) =
        ∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2) :=
      Finset.sum_image fun a _ b _ h ↦ by exact_mod_cast h
    have hsumNeg : ∑ d ∈ (Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ)), p2Int ((n : ℤ) - d ^ 2) =
        ∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2) := by
      rw [Finset.sum_image fun a _ b _ h ↦ by exact_mod_cast neg_inj.mp h]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [neg_sq]
    rw [hS, Finset.sum_insert h0_notMem, Finset.sum_union hdisj, hsumPos, hsumNeg]
    simp only [zero_pow two_ne_zero, sub_zero, p2Int_ofNat]
    ring
  rw [hsplit]
  have hplus : ∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 M,
        (Finset.univ.filter fun π : Bipartition n ↦ k < π.2.1.mex ∧ k ≤ π.2.2.mex).card :=
    Finset.sum_congr rfl fun k hk ↦ (card_BPlus n k (Finset.mem_Icc.mp hk).1).symm
  have hminus : ∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 M,
        (Finset.univ.filter fun π : Bipartition n ↦ k ≤ π.2.1.mex ∧ k < π.2.2.mex).card :=
    Finset.sum_congr rfl fun k hk ↦ (card_BMinus n k (Finset.mem_Icc.mp hk).1).symm
  have hswap1 : ∑ k ∈ Finset.Icc 1 M,
        (Finset.univ.filter fun π : Bipartition n ↦ k < π.2.1.mex ∧ k ≤ π.2.2.mex).card =
      ∑ π : Bipartition n,
        ((Finset.Icc 1 M).filter fun k ↦ k < π.2.1.mex ∧ k ≤ π.2.2.mex).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hswap2 : ∑ k ∈ Finset.Icc 1 M,
        (Finset.univ.filter fun π : Bipartition n ↦ k ≤ π.2.1.mex ∧ k < π.2.2.mex).card =
      ∑ π : Bipartition n,
        ((Finset.Icc 1 M).filter fun k ↦ k ≤ π.2.1.mex ∧ k < π.2.2.mex).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hp2_sum : p2 n = ∑ _π : Bipartition n, (1 : ℕ) := by
    rw [p2_def, ← Finset.card_univ, Finset.card_eq_sum_ones]
  have hpm : (∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2)) +
      ∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2) =
      (∑ π : Bipartition n,
        ((Finset.Icc 1 M).filter fun k ↦ k < π.2.1.mex ∧ k ≤ π.2.2.mex).card) +
      ∑ π : Bipartition n,
        ((Finset.Icc 1 M).filter fun k ↦ k ≤ π.2.1.mex ∧ k < π.2.2.mex).card :=
    congrArg₂ (· + ·) (hplus.trans hswap1) (hminus.trans hswap2)
  have hrhs : p2 n + (∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2)) +
      ∑ k ∈ Finset.Icc 1 M, p2Int ((n : ℤ) - (k : ℤ) ^ 2) =
      ∑ π : Bipartition n,
        (2 * mex2 π - if π.2.1.mex = π.2.2.mex then 1 else 0) := by
    rw [add_assoc, hpm, ← add_assoc]
    conv_lhs => rw [hp2_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hm1_le : π.2.1.mex ≤ M := (mex_le_succ π.2.1).trans (by omega)
    have hm2_le : π.2.2.mex ≤ M := (mex_le_succ π.2.2).trans (by omega)
    have hm1_pos : 0 < π.2.1.mex := YoungDiagram.mex_pos _
    have hm2_pos : 0 < π.2.2.mex := YoungDiagram.mex_pos _
    rw [card_Icc_lt_and_le M _ _ hm1_le hm2_le, card_Icc_le_and_lt M _ _ hm1_le hm2_le, mex2_def]
    split_ifs <;> omega
  rw [hrhs]
  have hadd : (∑ π : Bipartition n, (2 * mex2 π - if π.2.1.mex = π.2.2.mex then 1 else 0)) +
      E2 n = 2 * sigmaMex2 n := by
    rw [E2_def, Finset.card_filter, sigmaMex2_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hpos := mex2_pos π
    split_ifs <;> omega
  omega

end Papers.arxiv_2606_19696
