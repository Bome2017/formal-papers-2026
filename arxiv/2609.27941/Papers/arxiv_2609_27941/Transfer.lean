module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Costa and Stefano Della Fiore, "A bandwidth refinement of the Erdős distinct subset
sums bound", arXiv:2609.27941, https://arxiv.org/abs/2609.27941. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27941.Defs
public import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Harper

import Mathlib.Data.Finset.Sort

/-!
# From Subset Sums to Hypercube Bandwidth

This module formalizes Section 2 of *"A bandwidth refinement of the Erdős distinct subset sums
bound"* by Simone Costa and Stefano Della Fiore (`arXiv:2609.27941`):

* `DistinctSubsetSums.harper_bandwidth_subsetHypercubeGraph` (Theorem `thm:Harper`):
  the exact hypercube bandwidth $\mathrm{bw}(Q_n) = H_n$ on `subsetHypercubeGraph (Finset.Icc 1 n)`.
* `DistinctSubsetSums.subsetWeight`, `DistinctSubsetSums.subsetWeightRank`,
  `DistinctSubsetSums.subsetSumNumbering`, `DistinctSubsetSums.subsetSumNumberingIcc`,
  `DistinctSubsetSums.numberingBandwidth_subsetSumNumbering_le`,
  `DistinctSubsetSums.numberingBandwidthIcc_subsetSumNumberingIcc_le`,
  `DistinctSubsetSums.bandwidth_le_of_strictMono_hasDistinctSubsetSums`,
  `DistinctSubsetSums.bandwidth_le_of_hasDistinctSubsetSums` (Proposition `prop:transfer`):
  ordering $2^{[n]}$ by increasing subset sum gives a numbering of $Q_n$ with bandwidth at most
  $a_n$, yielding $\mathrm{bw}(Q_n) \le a_n$.
* `DistinctSubsetSums.erdosF_ge_bandwidth`, `DistinctSubsetSums.erdosF_ge_harperSum`:
  finite lower bound $f(n) \ge \mathrm{bw}(Q_n) = H_n$ for every $n \ge 1$.
* `DistinctSubsetSums.erdosF_three`: exact witness check $f(3) = 4$.

## Source correspondence (`arXiv:2609.27941`)

* `\label{thm:Harper}`: `DistinctSubsetSums.harper_bandwidth_subsetHypercubeGraph`.
* `\label{prop:transfer}`: `DistinctSubsetSums.subsetWeight`,
  `DistinctSubsetSums.subsetWeightRank`,
  `DistinctSubsetSums.subsetSumNumbering`,
  `DistinctSubsetSums.subsetSumNumberingIcc`,
  `DistinctSubsetSums.numberingBandwidth_subsetSumNumbering_le`,
  `DistinctSubsetSums.numberingBandwidthIcc_subsetSumNumberingIcc_le`,
  `DistinctSubsetSums.bandwidth_le_of_strictMono_hasDistinctSubsetSums`,
  `DistinctSubsetSums.bandwidth_le_of_hasDistinctSubsetSums`,
  `DistinctSubsetSums.erdosF_ge_bandwidth`, `DistinctSubsetSums.erdosF_ge_harperSum`.
* Equation `\eqref{eq:main-finite}`: `DistinctSubsetSums.erdosF_ge_harperSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DistinctSubsetSums

open Finset SimpleGraph PaperLib.SimpleGraph

section Transfer

/-- Exact hypercube bandwidth theorem on `1`-based subset hypercubes:
$\mathrm{bw}(Q_n) = H_n$. -/
theorem harper_bandwidth_subsetHypercubeGraph (n : ℕ) :
    (subsetHypercubeGraph (Finset.Icc 1 n)).bandwidth = harperSum n := by
  rw [bandwidth_subsetHypercubeGraph_Icc, harperSum_def]

/-- Weighted subset sum $w(S) = \sum_{i \in S} a_i$ for `S ⊆ Finset.Icc 1 n`. -/
noncomputable def subsetWeight {n : ℕ} (a : Fin n → ℤ)
    (S : Finset (Finset.Icc 1 n)) : ℤ :=
  ∑ i ∈ S, a ⟨i.1 - 1, by have hi := Finset.mem_Icc.mp i.2; omega⟩

/-- Definitional unfolding of `DistinctSubsetSums.subsetWeight`. -/
theorem subsetWeight_def {n : ℕ} (a : Fin n → ℤ) (S : Finset (Finset.Icc 1 n)) :
    subsetWeight a S = ∑ i ∈ S, a ⟨i.1 - 1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ := rfl

/-- Distinct subset sums make `subsetWeight a` injective on `Finset (Finset.Icc 1 n)`. -/
theorem subsetWeight_injective {n : ℕ} {a : Fin n → ℤ} (hmono : StrictMono a)
    (hdist : HasDistinctSubsetSums (Finset.univ.image a)) :
    Function.Injective (subsetWeight a) := by
  intro S T heq
  let f : Finset.Icc 1 n → ℤ := fun i ↦ a ⟨i.1 - 1, by have hi := Finset.mem_Icc.mp i.2; omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hidx := hmono.injective hij
    have hi := Finset.mem_Icc.mp i.2
    have hj := Finset.mem_Icc.mp j.2
    exact Subtype.ext (by have hval := congrArg Fin.val hidx; dsimp at hval; omega)
  have hS_sub : S.image f ∈ (Finset.univ.image a).powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    rcases hx with ⟨i, _, rfl⟩
    exact ⟨_, Finset.mem_univ _, rfl⟩
  have hT_sub : T.image f ∈ (Finset.univ.image a).powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    rcases hx with ⟨i, _, rfl⟩
    exact ⟨_, Finset.mem_univ _, rfl⟩
  have hsum_eq : subsetSum (S.image f) = subsetSum (T.image f) := by
    rw [subsetSum_def, subsetSum_def, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    exact heq
  have himg_eq : S.image f = T.image f :=
    congrArg Subtype.val ((hasDistinctSubsetSums_def _).mp hdist |>.2
      (a₁ := ⟨S.image f, hS_sub⟩) (a₂ := ⟨T.image f, hT_sub⟩) hsum_eq)
  ext i
  constructor
  · intro hiS
    have hmem : f i ∈ T.image f := himg_eq ▸ Finset.mem_image_of_mem f hiS
    rcases Finset.mem_image.mp hmem with ⟨j, hjT, hij⟩
    exact (hf_inj hij) ▸ hjT
  · intro hiT
    have hmem : f i ∈ S.image f := himg_eq.symm ▸ Finset.mem_image_of_mem f hiT
    rcases Finset.mem_image.mp hmem with ⟨j, hjS, hij⟩
    exact (hf_inj hij) ▸ hjS

/-- Number of subsets `T ⊆ Finset.Icc 1 n` with strictly smaller subset sum than `S`. -/
noncomputable def subsetWeightRank {n : ℕ} (a : Fin n → ℤ)
    (S : Finset (Finset.Icc 1 n)) : ℕ :=
  #(Finset.univ.filter fun T : Finset (Finset.Icc 1 n) ↦
    subsetWeight a T < subsetWeight a S)

/-- Definitional unfolding of `DistinctSubsetSums.subsetWeightRank`. -/
theorem subsetWeightRank_def {n : ℕ} (a : Fin n → ℤ) (S : Finset (Finset.Icc 1 n)) :
    subsetWeightRank a S = #(Finset.univ.filter fun T : Finset (Finset.Icc 1 n) ↦
      subsetWeight a T < subsetWeight a S) :=
  rfl

/-- Strict order monotonicity of `subsetWeightRank`. -/
theorem subsetWeightRank_lt_iff {n : ℕ} {a : Fin n → ℤ}
    {S T : Finset (Finset.Icc 1 n)} :
    subsetWeightRank a S < subsetWeightRank a T ↔ subsetWeight a S < subsetWeight a T := by
  classical
  constructor
  · intro hlt
    by_contra hnot
    rcases le_or_gt (subsetWeight a T) (subsetWeight a S) with hle | hgt
    · have hsub : (Finset.univ.filter fun U ↦ subsetWeight a U < subsetWeight a T) ⊆
          (Finset.univ.filter fun U ↦ subsetWeight a U < subsetWeight a S) := fun U hU ↦ by
        rw [Finset.mem_filter] at hU ⊢
        exact ⟨Finset.mem_univ _, lt_of_lt_of_le hU.2 hle⟩
      have hcard := Finset.card_le_card hsub
      dsimp only [subsetWeightRank] at hlt
      omega
    · exact hnot hgt
  · intro hlt
    dsimp only [subsetWeightRank]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro U hU
      rw [Finset.mem_filter] at hU ⊢
      exact ⟨Finset.mem_univ _, lt_trans hU.2 hlt⟩
    · refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      simp

/-- Every `subsetWeightRank` is strictly less than the total number of subsets `2 ^ n`. -/
theorem subsetWeightRank_lt_card {n : ℕ} (a : Fin n → ℤ)
    (S : Finset (Finset.Icc 1 n)) :
    subsetWeightRank a S < Fintype.card (Finset (Finset.Icc 1 n)) := by
  classical
  dsimp only [subsetWeightRank]
  have hssub : (Finset.univ.filter fun T : Finset (Finset.Icc 1 n) ↦
      subsetWeight a T < subsetWeight a S) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨S, Finset.mem_univ S, by simp⟩
  exact Finset.card_lt_card hssub

/-- Canonical `0`-based numbering $\eta_A$ of `subsetHypercubeGraph (Finset.Icc 1 n)` induced by
increasing subset sums of a distinct-sum sequence `a : Fin n → ℤ`. -/
noncomputable def subsetSumNumbering {n : ℕ} {a : Fin n → ℤ}
    (hmono : StrictMono a) (hdist : HasDistinctSubsetSums (Finset.univ.image a)) :
    Finset (Finset.Icc 1 n) ≃ Fin (Fintype.card (Finset (Finset.Icc 1 n))) :=
  Equiv.ofBijective
    (fun S ↦ ⟨subsetWeightRank a S, subsetWeightRank_lt_card a S⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun S T hST ↦ by
        have hinj := subsetWeight_injective hmono hdist
        have hval : subsetWeightRank a S = subsetWeightRank a T := congrArg Fin.val hST
        rcases lt_trichotomy (subsetWeight a S) (subsetWeight a T) with h | h | h
        · have := subsetWeightRank_lt_iff.mpr h
          omega
        · exact hinj h
        · have := subsetWeightRank_lt_iff.mpr h
          omega,
      (Fintype.card_fin _).symm⟩)

@[simp, grind =]
theorem subsetSumNumbering_apply_val {n : ℕ} {a : Fin n → ℤ}
    (hmono : StrictMono a) (hdist : HasDistinctSubsetSums (Finset.univ.image a))
    (S : Finset (Finset.Icc 1 n)) :
    (subsetSumNumbering hmono hdist S).1 = subsetWeightRank a S := rfl

/-- Canonical `1`-based numbering $\eta_A(S) = 1 + \#\{T \subseteq [n] : w(T) < w(S)\}$ matching
the paper's `1`-based convention. -/
noncomputable def subsetSumNumberingIcc {n : ℕ} {a : Fin n → ℤ}
    (hmono : StrictMono a) (hdist : HasDistinctSubsetSums (Finset.univ.image a)) :
    Finset (Finset.Icc 1 n) ≃ Set.Icc 1 (Fintype.card (Finset (Finset.Icc 1 n))) :=
  (subsetSumNumbering hmono hdist).trans
    { toFun := fun k ↦ ⟨k.1 + 1, ⟨by omega, by omega⟩⟩
      invFun := fun k ↦ ⟨k.1 - 1, by have hk1 := k.2.1; have hk2 := k.2.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by simp)
      right_inv := fun k ↦ Subtype.ext (by have hk1 := k.2.1; dsimp; omega) }

@[simp, grind =]
theorem subsetSumNumberingIcc_apply_val {n : ℕ} {a : Fin n → ℤ}
    (hmono : StrictMono a) (hdist : HasDistinctSubsetSums (Finset.univ.image a))
    (S : Finset (Finset.Icc 1 n)) :
    (subsetSumNumberingIcc hmono hdist S).1 = 1 + subsetWeightRank a S := by
  simp only [subsetSumNumberingIcc, Equiv.trans_apply, Equiv.coe_fn_mk,
    subsetSumNumbering_apply_val]
  omega

/-- Bandwidth of the subset-sum numbering $\eta_A$ is at most the largest element $a_n$. -/
theorem numberingBandwidth_subsetSumNumbering_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ}
    (hpos : ∀ i : Fin n, 0 < a i) (hmono : StrictMono a)
    (hdist : HasDistinctSubsetSums (Finset.univ.image a)) :
    numberingBandwidth (subsetHypercubeGraph (Finset.Icc 1 n))
        (subsetSumNumbering hmono hdist) ≤
      (a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).toNat := by
  classical
  rw [numberingBandwidth_le_iff]
  have hinj := subsetWeight_injective hmono hdist
  have hadj_step : ∀ {S T : Finset (Finset.Icc 1 n)} {i : Finset.Icc 1 n},
      i ∉ S → T = insert i S →
        (subsetSumNumbering hmono hdist T).1 - (subsetSumNumbering hmono hdist S).1 ≤
          (a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).toNat := by
    intro S T i hiS hT
    let idx : Fin n := ⟨i.1 - 1, by have hi := Finset.mem_Icc.mp i.2; omega⟩
    have hw_diff : subsetWeight a T = subsetWeight a S + a idx := by
      rw [hT]
      dsimp only [subsetWeight, idx]
      rw [Finset.sum_insert hiS]
      ring
    have hai_pos : 0 < a idx := hpos idx
    have hw_lt : subsetWeight a S < subsetWeight a T := by linarith
    let K : Finset (Finset (Finset.Icc 1 n)) :=
      Finset.univ.filter fun U ↦
        subsetWeight a S < subsetWeight a U ∧ subsetWeight a U < subsetWeight a T
    have hsplit : (Finset.univ.filter fun U ↦ subsetWeight a U < subsetWeight a T) =
        (Finset.univ.filter fun U ↦ subsetWeight a U < subsetWeight a S) ∪ insert S K := by
      ext U
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and, K]
      constructor
      · intro hUT
        rcases lt_trichotomy (subsetWeight a U) (subsetWeight a S) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (hinj h))
        · exact Or.inr (Or.inr ⟨h, hUT⟩)
      · rintro (h | rfl | ⟨_, h⟩)
        · exact lt_trans h hw_lt
        · exact hw_lt
        · exact h
    have hdisj1 : Disjoint (Finset.univ.filter fun U ↦ subsetWeight a U < subsetWeight a S)
        (insert S K) := by
      rw [Finset.disjoint_left]
      intro U hU hSK
      rw [Finset.mem_filter] at hU
      rw [Finset.mem_insert] at hSK
      rcases hSK with rfl | hUK
      · exact lt_irrefl _ hU.2
      · rw [Finset.mem_filter] at hUK
        exact absurd (lt_trans hU.2 hUK.2.1) (lt_irrefl _)
    have hnot_SK : S ∉ K := by
      simp [K]
    have hrank_T : subsetWeightRank a T = subsetWeightRank a S + 1 + K.card := by
      dsimp only [subsetWeightRank]
      rw [hsplit, Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hnot_SK]
      ring
    have ha_nat : ((a idx).toNat : ℤ) = a idx := Int.toNat_of_nonneg hai_pos.le
    have hK_le : K.card ≤ (a idx).toNat - 1 := by
      rw [← Nat.card_Ico 1 (a idx).toNat]
      refine Finset.card_le_card_of_injOn (fun U ↦ (subsetWeight a U - subsetWeight a S).toNat)
        ?_ ?_
      · intro U hU
        rw [Finset.mem_coe, Finset.mem_filter] at hU
        have hk : ((subsetWeight a U - subsetWeight a S).toNat : ℤ) =
            subsetWeight a U - subsetWeight a S := Int.toNat_of_nonneg (by omega)
        rw [Finset.mem_coe, Finset.mem_Ico]
        zify
        rw [hk, ha_nat]
        omega
      · intro U₁ hU₁ U₂ hU₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hU₁ hU₂
        have hk1 : ((subsetWeight a U₁ - subsetWeight a S).toNat : ℤ) =
            subsetWeight a U₁ - subsetWeight a S := Int.toNat_of_nonneg (by omega)
        have hk2 : ((subsetWeight a U₂ - subsetWeight a S).toNat : ℤ) =
            subsetWeight a U₂ - subsetWeight a S := Int.toNat_of_nonneg (by omega)
        have heqz : ((subsetWeight a U₁ - subsetWeight a S).toNat : ℤ) =
            ((subsetWeight a U₂ - subsetWeight a S).toNat : ℤ) := congrArg Nat.cast heq
        exact hinj (by omega)
    have hidx_le : idx ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      have hile := (Finset.mem_Icc.mp i.2).2
      change i.1 - 1 ≤ n - 1
      omega
    have ha_le : a idx ≤ a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := hmono.monotone hidx_le
    have han_nat : ((a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).toNat : ℤ) =
        a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Int.toNat_of_nonneg (hpos _).le
    have ha_toNat_le : (a idx).toNat ≤ (a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).toNat := by
      zify
      rw [ha_nat, han_nat]
      exact ha_le
    simp only [subsetSumNumbering_apply_val]
    omega
  intro S T hadj
  rw [subsetHypercubeGraph_adj_iff_exists_insert] at hadj
  rcases hadj with ⟨i, hiS, hT⟩ | ⟨i, hiT, hS⟩
  · have hstep := hadj_step hiS hT
    have hlt : subsetWeight a S < subsetWeight a T := by
      let idx : Fin n := ⟨i.1 - 1, by have hi := Finset.mem_Icc.mp i.2; omega⟩
      have hw_diff : subsetWeight a T = subsetWeight a S + a idx := by
        rw [hT]
        dsimp only [subsetWeight, idx]
        rw [Finset.sum_insert hiS]
        ring
      have hai_pos : 0 < a idx := hpos idx
      linarith
    have hrank_lt : (subsetSumNumbering hmono hdist S).1 <
        (subsetSumNumbering hmono hdist T).1 := by
      simp only [subsetSumNumbering_apply_val]
      exact subsetWeightRank_lt_iff.mpr hlt
    rw [Nat.dist_eq_max_sub_min]
    omega
  · have hstep := hadj_step hiT hS
    have hlt : subsetWeight a T < subsetWeight a S := by
      let idx : Fin n := ⟨i.1 - 1, by have hi := Finset.mem_Icc.mp i.2; omega⟩
      have hw_diff : subsetWeight a S = subsetWeight a T + a idx := by
        rw [hS]
        dsimp only [subsetWeight, idx]
        rw [Finset.sum_insert hiT]
        ring
      have hai_pos : 0 < a idx := hpos idx
      linarith
    have hrank_lt : (subsetSumNumbering hmono hdist T).1 <
        (subsetSumNumbering hmono hdist S).1 := by
      simp only [subsetSumNumbering_apply_val]
      exact subsetWeightRank_lt_iff.mpr hlt
    rw [Nat.dist_eq_max_sub_min]
    omega

/-- Bandwidth of the `1`-based subset-sum numbering `subsetSumNumberingIcc` is at most the
largest element `a_n`. -/
theorem numberingBandwidthIcc_subsetSumNumberingIcc_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ}
    (hpos : ∀ i : Fin n, 0 < a i) (hmono : StrictMono a)
    (hdist : HasDistinctSubsetSums (Finset.univ.image a)) :
    numberingBandwidthIcc (subsetHypercubeGraph (Finset.Icc 1 n))
        (subsetSumNumberingIcc hmono hdist) ≤
      (a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).toNat := by
  have heq : numberingBandwidthIcc (subsetHypercubeGraph (Finset.Icc 1 n))
        (subsetSumNumberingIcc hmono hdist) =
      numberingBandwidth (subsetHypercubeGraph (Finset.Icc 1 n))
        (subsetSumNumbering hmono hdist) := by
    rw [numberingBandwidthIcc_eq]
    congr 1
  exact heq ▸ numberingBandwidth_subsetSumNumbering_le hn hpos hmono hdist

/-- **Transfer inequality** (`\label{prop:transfer}`, ordered sequence form): if
`0 < a 0 < ... < a (n - 1)` has pairwise distinct subset sums, then `bw(Q_n) ≤ a (n - 1)`. -/
theorem bandwidth_le_of_strictMono_hasDistinctSubsetSums {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ}
    (hpos : ∀ i : Fin n, 0 < a i) (hmono : StrictMono a)
    (hdist : HasDistinctSubsetSums (Finset.univ.image a)) :
    (subsetHypercubeGraph (Finset.Icc 1 n)).bandwidth ≤
      (a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).toNat :=
  (bandwidth_le_numberingBandwidth (subsetHypercubeGraph (Finset.Icc 1 n))
    (subsetSumNumbering hmono hdist)).trans
      (numberingBandwidth_subsetSumNumbering_le hn hpos hmono hdist)

/-- **Transfer inequality** (`\label{prop:transfer}`, finite-set form): for any nonempty finite set
`A : Finset ℤ` of positive integers with pairwise distinct subset sums,
`bw(Q_{|A|}) ≤ max(A)`. -/
theorem bandwidth_le_of_hasDistinctSubsetSums {A : Finset ℤ}
    (hA : HasDistinctSubsetSums A) (hne : A.Nonempty) :
    (subsetHypercubeGraph (Finset.Icc 1 A.card)).bandwidth ≤ (A.max' hne).toNat := by
  let a : Fin A.card → ℤ := fun i ↦ A.orderEmbOfFin rfl i
  have hmono : StrictMono a := (A.orderEmbOfFin rfl).strictMono
  have hmem : ∀ i : Fin A.card, a i ∈ A := fun i ↦ A.orderEmbOfFin_mem rfl i
  have hpos : ∀ i : Fin A.card, 0 < a i := fun i ↦ hA.pos (hmem i)
  have himg : Finset.univ.image a = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hmem i
    · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  have hdist : HasDistinctSubsetSums (Finset.univ.image a) := by
    rwa [himg]
  have hn : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hmax_eq : a ⟨A.card - 1, Nat.sub_lt hn Nat.one_pos⟩ = A.max' hne := by
    apply le_antisymm
    · exact Finset.le_max' A _ (hmem _)
    · have hmax_mem : A.max' hne ∈ Finset.univ.image a := by
        rw [himg]
        exact Finset.max'_mem A hne
      rw [Finset.mem_image] at hmax_mem
      rcases hmax_mem with ⟨i, _, hi⟩
      rw [← hi]
      exact hmono.monotone (by change i.1 ≤ A.card - 1; omega)
  have hle := bandwidth_le_of_strictMono_hasDistinctSubsetSums hn hpos hmono hdist
  rwa [hmax_eq] at hle

/-- **Finite bandwidth bound**: $f(n) \ge \mathrm{bw}(Q_n)$ for $n \ge 1$.
-/
theorem erdosF_ge_bandwidth {n : ℕ} (hn : 1 ≤ n) :
    (subsetHypercubeGraph (Finset.Icc 1 n)).bandwidth ≤ erdosF n := by
  obtain ⟨A, hA, hcard, hmem, hmax⟩ := exists_witness_erdosF hn
  have hne : A.Nonempty := ⟨(erdosF n : ℤ), hmem⟩
  have hmax_eq : A.max' hne = (erdosF n : ℤ) :=
    le_antisymm (Finset.max'_le A _ _ hmax) (Finset.le_max' A _ hmem)
  have hle := bandwidth_le_of_hasDistinctSubsetSums hA hne
  rw [hcard, hmax_eq, Int.toNat_natCast] at hle
  exact hle

/-- **Main finite lower bound** (`\eqref{eq:main-finite}`): $f(n) \ge H_n$ for every $n \ge 1$. -/
theorem erdosF_ge_harperSum {n : ℕ} (hn : 1 ≤ n) : harperSum n ≤ erdosF n := by
  rw [← harper_bandwidth_subsetHypercubeGraph n]
  exact erdosF_ge_bandwidth hn

/-- Concrete non-vacuity witness check: `erdosF 3 = 4`. -/
@[simp]
theorem erdosF_three : erdosF 3 = 4 := by
  apply le_antisymm
  · simpa using erdosF_le_two_pow_pred (n := 3) (by decide)
  · simpa using erdosF_ge_harperSum (n := 3) (by decide)

end Transfer

end DistinctSubsetSums
