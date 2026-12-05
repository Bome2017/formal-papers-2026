module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_09943.TwoSubsetFamilies

import Mathlib.FieldTheory.Finite.Basic

/-!
# Three-Subset Complement Families of Hermitian Self-Orthogonal GRS Codes

This module formalizes Sections 3.6 and 3.7 of Naihong Hu and Hong Ji, *"Quantum MDS codes from
complements of unions of finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard
Lean axioms.

Over a quadratic finite field `K` of odd base parameter `q` with `Fintype.card K = q ^ 2` and an
anti-Frobenius element `ω` (`ω ^ q = -ω`, `ω ≠ 0`), we construct the fourth and fifth explicit
families of Hermitian self-orthogonal MDS GRS codes from complements of unions of three subset
families:
* **Fourth family (Section 3.6)**: `fourthLocatorSet K q ω C₁ E D` removing unions of trace fibers
  over `insert 0 C₁`, twisted trace fibers over `E`, and multiplicative cosets over
  `D ⊆ unitNormSet K q \ {1, -1}` from `K`, of length `fourthLengthN4 q ω C₁ E D` with triple
  intersection count `fourthTripleIntersectionTauD q ω C₁ E D`;
* **Fifth family (Section 3.7)**: `fifthLocatorSet K q ω C E N` removing unions of trace fibers
  over `C`, twisted trace fibers over `E`, and norm fibers over `N ⊆ fqUnitSet K q` from `K`, of
  length `fifthLengthN5 K q ω C E N` with pairwise trace–norm intersection sums
  `fifthIntersectionSigmaPlus K q C N` and `fifthIntersectionSigmaMinus K q ω E N` and triple
  intersection count `fifthTripleIntersectionTauN ω C E N`.

## Main declarations

* `Papers.arxiv_2609_09943.fourthLocatorSet`,
  `Papers.arxiv_2609_09943.fourthTripleIntersectionTauD`,
  `Papers.arxiv_2609_09943.fourthLengthN4`,
  `Papers.arxiv_2609_09943.card_fourthLocatorSet`,
  `Papers.arxiv_2609_09943.q_add_card_le_fourthLengthN4`,
  `Papers.arxiv_2609_09943.cast_fourthLengthN4`,
  `Papers.arxiv_2609_09943.exists_fourth_family_hermitianSelfOrthogonal_grsCode`: fourth family
  (Theorem 3.12).
* `Papers.arxiv_2609_09943.fifthLocatorSet`,
  `Papers.arxiv_2609_09943.fifthIntersectionSigmaPlus`,
  `Papers.arxiv_2609_09943.fifthIntersectionSigmaMinus`,
  `Papers.arxiv_2609_09943.fifthTripleIntersectionTauN`,
  `Papers.arxiv_2609_09943.fifthLengthN5`,
  `Papers.arxiv_2609_09943.fifthIntersectionSigmaPlus_eq_sum`,
  `Papers.arxiv_2609_09943.fifthIntersectionSigmaMinus_eq_sum`,
  `Papers.arxiv_2609_09943.card_fifthLocatorSet`,
  `Papers.arxiv_2609_09943.q_sub_card_le_fifthLengthN5`,
  `Papers.arxiv_2609_09943.cast_fifthLengthN5`,
  `Papers.arxiv_2609_09943.exists_fifth_family_hermitianSelfOrthogonal_grsCode`: fifth family
  (Theorem 3.13).

## Source correspondence

* `hu-ji-2026.tex`:
  Section 3.6 (lines 610–673), Theorem 3.12 ↔
  `card_biUnion_traceFiberL_inter_biUnion_twistedTraceFiberK`,
  `card_biUnion_twistedTraceFiberK_inter_biUnion_cosetM`,
  `card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter_cosetM`,
  `card_fourthLocatorSet`, `q_add_card_le_fourthLengthN4`, `cast_fourthLengthN4`,
  `exists_fourth_family_hermitianSelfOrthogonal_grsCode`;
  Section 3.7 (lines 675–742), Theorem 3.13 ↔
  `fifthIntersectionSigmaPlus_eq_sum`, `fifthIntersectionSigmaMinus_eq_sum`,
  `card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter_normFiberU`,
  `card_fifthLocatorSet`, `q_sub_card_le_fifthLengthN5`, `cast_fifthLengthN5`,
  `exists_fifth_family_hermitianSelfOrthogonal_grsCode`.

## Formalization notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2609_09943

/-! ### Section 3.6: The Fourth Family of Hermitian Self-Orthogonal GRS Codes -/

/-- The locator set `A = K \ (L_C ∪ K_E ∪ M_D)` for the fourth family of Hermitian self-orthogonal
GRS codes, where `C = insert 0 C₁`, `L_C = ⋃_{c ∈ C} L_c`, `K_E = ⋃_{e ∈ E} K_e`, and
`M_D = ⋃_{δ ∈ D} M_δ`. -/
def fourthLocatorSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ω : K)
    (C₁ E D : Finset K) : Finset K :=
  Finset.univ \
    (((insert 0 C₁).biUnion (traceFiberL K q)) ∪
      (E.biUnion (twistedTraceFiberK K q ω)) ∪
      (D.biUnion (cosetM K q)))

/-- Defining equation for `fourthLocatorSet`. -/
theorem fourthLocatorSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ω : K)
    (C₁ E D : Finset K) :
    fourthLocatorSet K q ω C₁ E D =
      Finset.univ \
        (((insert 0 C₁).biUnion (traceFiberL K q)) ∪
          (E.biUnion (twistedTraceFiberK K q ω)) ∪
          (D.biUnion (cosetM K q))) := (rfl)

/-- The triple intersection count
`τ_D = #{(c, e) ∈ C₁ × E : ((c - e / ω) / 2)^{q - 1} ∈ D}` for the fourth family of Hermitian
self-orthogonal GRS codes. -/
def fourthTripleIntersectionTauD {K : Type*} [Field K] [DecidableEq K] (q : ℕ) (ω : K)
    (C₁ E D : Finset K) : ℕ :=
  ((C₁ ×ˢ E).filter (fun p : K × K ↦ (traceIntersectionPoint ω p.1 p.2) ^ (q - 1) ∈ D)).card

/-- Defining equation for `fourthTripleIntersectionTauD`. -/
theorem fourthTripleIntersectionTauD_def {K : Type*} [Field K] [DecidableEq K] (q : ℕ) (ω : K)
    (C₁ E D : Finset K) :
    fourthTripleIntersectionTauD q ω C₁ E D =
      ((C₁ ×ˢ E).filter
        (fun p : K × K ↦ (traceIntersectionPoint ω p.1 p.2) ^ (q - 1) ∈ D)).card := (rfl)

/-- The code length
`N_4 = q^2 + (|C₁| + 1)|E| + |D|(|C₁| + |E|) - ((|C₁| + 1)q + |E|q + |D|(q - 1) + τ_D)`
of the fourth family of Hermitian self-orthogonal GRS codes. -/
def fourthLengthN4 {K : Type*} [Field K] [DecidableEq K] (q : ℕ) (ω : K)
    (C₁ E D : Finset K) : ℕ :=
  q ^ 2 + (C₁.card + 1) * E.card + D.card * (C₁.card + E.card) -
    ((C₁.card + 1) * q + E.card * q + D.card * (q - 1) +
      fourthTripleIntersectionTauD q ω C₁ E D)

/-- Defining equation for `fourthLengthN4`. -/
theorem fourthLengthN4_def {K : Type*} [Field K] [DecidableEq K] (q : ℕ) (ω : K)
    (C₁ E D : Finset K) :
    fourthLengthN4 q ω C₁ E D =
      q ^ 2 + (C₁.card + 1) * E.card + D.card * (C₁.card + E.card) -
        ((C₁.card + 1) * q + E.card * q + D.card * (q - 1) +
          fourthTripleIntersectionTauD q ω C₁ E D) := (rfl)

section FourthFamily

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Membership in `fourthLocatorSet K q ω C₁ E D` is equivalent to lying outside
`(insert 0 C₁).biUnion (traceFiberL K q)`, `E.biUnion (twistedTraceFiberK K q ω)`, and
`D.biUnion (cosetM K q)`. -/
@[simp, grind =]
theorem mem_fourthLocatorSet {ω : K} {C₁ E D : Finset K} {x : K} :
    x ∈ fourthLocatorSet K q ω C₁ E D ↔
      x ∉ (insert 0 C₁).biUnion (traceFiberL K q) ∧
        x ∉ E.biUnion (twistedTraceFiberK K q ω) ∧
        x ∉ D.biUnion (cosetM K q) := by
  simp [fourthLocatorSet, and_assoc]

omit [Fintype K] in
/-- Lower bound `q + D.card ≤ fourthLengthN4 q ω C₁ E D` when `2 ≤ q` and
`C₁.card + E.card + D.card ≤ q - 2`. -/
theorem q_add_card_le_fourthLengthN4 (hq2 : 2 ≤ q) {ω : K} {C₁ E D : Finset K}
    (huvb : C₁.card + E.card + D.card ≤ q - 2) :
    q + D.card ≤ fourthLengthN4 q ω C₁ E D := by
  have hq1 : 1 ≤ q := by omega
  rw [fourthLengthN4_def]
  have htau : fourthTripleIntersectionTauD q ω C₁ E D ≤ C₁.card * E.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_product C₁ E).le
  have h0 : C₁.card * E.card ≤ (C₁.card + 1) * E.card :=
    Nat.mul_le_mul_right E.card (Nat.le_succ _)
  have h1 : (C₁.card + 1) * q + E.card * q + D.card * (q - 1) + D.card =
      (C₁.card + E.card + D.card + 1) * q := by zify [hq1]; ring
  have h2 := Nat.mul_le_mul_right q (by omega : C₁.card + E.card + D.card + 1 ≤ q - 1)
  have h3 : (q - 1) * q + q = q ^ 2 := by zify [hq1]; ring
  omega

omit [Fintype K] in
/-- Integer cast expansion of `fourthLengthN4 q ω C₁ E D` when `2 ≤ q` and
`C₁.card + E.card + D.card ≤ q - 2`. -/
theorem cast_fourthLengthN4 (hq2 : 2 ≤ q) {ω : K} {C₁ E D : Finset K}
    (huvb : C₁.card + E.card + D.card ≤ q - 2) :
    (fourthLengthN4 q ω C₁ E D : ℤ) =
      (q : ℤ) ^ 2 - (C₁.card + 1 : ℤ) * q - (E.card : ℤ) * q - (D.card : ℤ) * (q - 1) +
        (C₁.card + 1 : ℤ) * E.card + (D.card : ℤ) * (C₁.card + E.card) -
        (fourthTripleIntersectionTauD q ω C₁ E D : ℤ) := by
  have hq1 : 1 ≤ q := by omega
  rw [fourthLengthN4_def]
  have htau : fourthTripleIntersectionTauD q ω C₁ E D ≤ C₁.card * E.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_product C₁ E).le
  have h0 : C₁.card * E.card ≤ (C₁.card + 1) * E.card :=
    Nat.mul_le_mul_right E.card (Nat.le_succ _)
  have h1 : (C₁.card + 1) * q + E.card * q + D.card * (q - 1) + D.card =
      (C₁.card + E.card + D.card + 1) * q := by zify [hq1]; ring
  have h2 := Nat.mul_le_mul_right q (by omega : C₁.card + E.card + D.card + 1 ≤ q - 1)
  have h3 : (q - 1) * q + q = q ^ 2 := by zify [hq1]; ring
  have hle : (C₁.card + 1) * q + E.card * q + D.card * (q - 1) +
      fourthTripleIntersectionTauD q ω C₁ E D ≤
      q ^ 2 + (C₁.card + 1) * E.card + D.card * (C₁.card + E.card) := by omega
  rw [Nat.cast_sub hle]
  push_cast [hq1]
  ring

/-- For odd `q`, an anti-Frobenius element `ω`, `C ⊆ fqSet K q`, and `E ⊆ fqSet K q`, the
intersection of `C.biUnion (traceFiberL K q)` and `E.biUnion (twistedTraceFiberK K q ω)` has
cardinality `C.card * E.card`. -/
theorem card_biUnion_traceFiberL_inter_biUnion_twistedTraceFiberK (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω) {C E : Finset K}
    (hC : C ⊆ fqSet K q) (hE : E ⊆ fqSet K q) :
    ((C.biUnion (traceFiberL K q)) ∩ (E.biUnion (twistedTraceFiberK K q ω))).card =
      C.card * E.card := by
  rw [card_biUnion_inter_biUnion C E (traceFiberL K q) (twistedTraceFiberK K q ω)
    (fun _ _ _ _ hne ↦ disjoint_traceFiberL hne)
    (fun _ _ _ _ hne ↦ disjoint_twistedTraceFiberK hne)]
  have hterm : ∀ c ∈ C, ∑ e ∈ E,
      (traceFiberL K q c ∩ twistedTraceFiberK K q ω e).card = E.card := fun c hc ↦ by
    have h1 : ∀ e ∈ E, (traceFiberL K q c ∩ twistedTraceFiberK K q ω e).card = 1 := fun e he ↦ by
      rw [traceFiberL_inter_twistedTraceFiberK hq hK hω (hC hc) (hE he), Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- For odd `q`, an anti-Frobenius element `ω`, `E ⊆ fqUnitSet K q`, and
`D ⊆ unitNormSet K q \ {1, -1}`, the intersection of `E.biUnion (twistedTraceFiberK K q ω)` and
`D.biUnion (cosetM K q)` has cardinality `E.card * D.card`. -/
theorem card_biUnion_twistedTraceFiberK_inter_biUnion_cosetM (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω) {E D : Finset K}
    (hE : E ⊆ fqUnitSet K q) (hD : D ⊆ unitNormSet K q \ {1, -1}) :
    ((E.biUnion (twistedTraceFiberK K q ω)) ∩ (D.biUnion (cosetM K q))).card =
      E.card * D.card := by
  rw [card_biUnion_inter_biUnion E D (twistedTraceFiberK K q ω) (cosetM K q)
    (fun _ _ _ _ hne ↦ disjoint_twistedTraceFiberK hne)
    (fun _ _ _ _ hne ↦ disjoint_cosetM hne)]
  have hterm : ∀ e ∈ E, ∑ δ ∈ D,
      (twistedTraceFiberK K q ω e ∩ cosetM K q δ).card = D.card := fun e he ↦ by
    have h1 : ∀ δ ∈ D, (twistedTraceFiberK K q ω e ∩ cosetM K q δ).card = 1 := fun δ hδ ↦ by
      obtain ⟨hδU, hδ1⟩ := Finset.mem_sdiff.mp (hD hδ)
      rw [twistedTraceFiberK_inter_cosetM hq hK hω (hE he) hδU (fun h ↦ hδ1 (by simp [h])),
        Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω) {C E : Finset K}
    (hC : C ⊆ fqSet K q) (hE : E ⊆ fqSet K q) (S : Finset K) :
    ((C.biUnion (traceFiberL K q)) ∩ (E.biUnion (twistedTraceFiberK K q ω)) ∩ S).card =
      ((C ×ˢ E).filter (fun p : K × K ↦ traceIntersectionPoint ω p.1 p.2 ∈ S)).card := by
  have hassoc : C.biUnion (traceFiberL K q) ∩ E.biUnion (twistedTraceFiberK K q ω) ∩ S =
      C.biUnion (traceFiberL K q) ∩ E.biUnion (fun e ↦ twistedTraceFiberK K q ω e ∩ S) := by
    rw [Finset.inter_assoc]; congr 1; exact Finset.biUnion_inter E (twistedTraceFiberK K q ω) S
  have hpwE : Set.PairwiseDisjoint (E : Set K) (fun e ↦ twistedTraceFiberK K q ω e ∩ S) :=
    fun _ _ _ _ hne ↦ (disjoint_twistedTraceFiberK hne).mono inf_le_left inf_le_left
  rw [hassoc,
    card_biUnion_inter_biUnion C E (traceFiberL K q) (fun e ↦ twistedTraceFiberK K q ω e ∩ S)
      (fun _ _ _ _ hne ↦ disjoint_traceFiberL hne) hpwE,
    Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.inter_assoc, traceFiberL_inter_twistedTraceFiberK hq hK hω (hC hc) (hE he)]
  by_cases hmem : traceIntersectionPoint ω c e ∈ S <;> simp [hmem]

/-- The triple intersection of `(insert 0 C₁).biUnion (traceFiberL K q)`,
`E.biUnion (twistedTraceFiberK K q ω)`, and `D.biUnion (cosetM K q)` has cardinality
`fourthTripleIntersectionTauD q ω C₁ E D`. -/
theorem card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter_cosetM (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω) {C₁ E D : Finset K}
    (hC₁ : C₁ ⊆ fqUnitSet K q) (hE : E ⊆ fqUnitSet K q)
    (hD : D ⊆ unitNormSet K q \ {1, -1}) :
    (((insert 0 C₁).biUnion (traceFiberL K q)) ∩
      (E.biUnion (twistedTraceFiberK K q ω)) ∩
      (D.biUnion (cosetM K q))).card =
      fourthTripleIntersectionTauD q ω C₁ E D := by
  have hC_sub : insert (0 : K) C₁ ⊆ fqSet K q :=
    Finset.insert_subset_iff.mpr
      ⟨zero_mem_fqSet hK, fun c hc ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hC₁ hc)).2⟩
  have hE_sub : E ⊆ fqSet K q := fun e he ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hE he)).2
  rw [card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter hq hK hω hC_sub hE_sub,
    fourthTripleIntersectionTauD_def]
  congr 1; ext ⟨c, e⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_biUnion,
    mem_cosetM]
  constructor
  · rintro ⟨⟨rfl | hc, he⟩, δ, hδ, hx0, hxδ⟩
    · exfalso
      have hx_mem : traceIntersectionPoint ω 0 e ∈
          traceFiberL K q 0 ∩ twistedTraceFiberK K q ω e := by
        rw [traceFiberL_inter_twistedTraceFiberK hq hK hω (zero_mem_fqSet hK) (hE_sub he)]
        exact Finset.mem_singleton_self _
      obtain ⟨_, hδ1⟩ := Finset.mem_sdiff.mp (hD hδ)
      have hempty := traceFiberL_zero_inter_cosetM hK (δ := δ) (fun h ↦ hδ1 (by simp [h]))
      have hmem0 : traceIntersectionPoint ω 0 e ∈ traceFiberL K q 0 ∩ cosetM K q δ :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx_mem).1, mem_cosetM.mpr ⟨hx0, hxδ⟩⟩
      rw [hempty] at hmem0; exact Finset.notMem_empty _ hmem0
    · exact ⟨⟨hc, he⟩, hxδ.symm ▸ hδ⟩
  · rintro ⟨⟨hc, he⟩, hpow⟩
    refine ⟨⟨Or.inr hc, he⟩, (traceIntersectionPoint ω c e) ^ (q - 1), hpow, ?_, rfl⟩
    have hx_mem : traceIntersectionPoint ω c e ∈
        traceFiberL K q c ∩ twistedTraceFiberK K q ω e := by
      rw [traceFiberL_inter_twistedTraceFiberK hq hK hω (hC_sub (Finset.mem_insert_of_mem hc))
        (hE_sub he)]
      exact Finset.mem_singleton_self _
    have htr := mem_traceFiberL.mp (Finset.mem_inter.mp hx_mem).1
    intro h0; rw [h0, traceQ_zero hK] at htr; exact (mem_fqUnitSet.mp (hC₁ hc)).1 htr.symm

/-- The cardinality of `fourthLocatorSet K q ω C₁ E D` equals `fourthLengthN4 q ω C₁ E D`. -/
theorem card_fourthLocatorSet (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {C₁ E D : Finset K}
    (hC₁ : C₁ ⊆ fqUnitSet K q) (hE : E ⊆ fqUnitSet K q)
    (hD : D ⊆ unitNormSet K q \ {1, -1}) :
    (fourthLocatorSet K q ω C₁ E D).card = fourthLengthN4 q ω C₁ E D := by
  have h0C₁ : (0 : K) ∉ C₁ := fun h0 ↦ (mem_fqUnitSet.mp (hC₁ h0)).1 rfl
  have hC_sub : insert (0 : K) C₁ ⊆ fqSet K q :=
    Finset.insert_subset_iff.mpr
      ⟨zero_mem_fqSet hK, fun c hc ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hC₁ hc)).2⟩
  have hE_sub : E ⊆ fqSet K q := fun e he ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hE he)).2
  have hD_sub : D ⊆ unitNormSet K q := hD.trans Finset.sdiff_subset
  have hD_neg1 : D ⊆ unitNormSet K q \ {-1} := fun δ hδ ↦ by
    obtain ⟨hδU, hδ1⟩ := Finset.mem_sdiff.mp (hD hδ)
    exact Finset.mem_sdiff.mpr ⟨hδU, fun h ↦ hδ1 (by simp [Finset.mem_singleton.mp h])⟩
  rw [fourthLocatorSet_def,
    card_sdiff_union_three (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _),
    Finset.card_univ, hK,
    card_biUnion_traceFiberL_inter_biUnion_twistedTraceFiberK hq hK hω hC_sub hE_sub,
    card_biUnion_traceFiberL_inter_biUnion_cosetM hK hC₁ hD_neg1,
    card_biUnion_twistedTraceFiberK_inter_biUnion_cosetM hq hK hω hE hD,
    card_biUnion_traceFiberL hq hK hC_sub,
    card_biUnion_twistedTraceFiberK hq hK hω hE_sub,
    card_biUnion_cosetM hK hD_sub,
    card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter_cosetM hq hK hω hC₁ hE hD,
    Finset.card_insert_of_notMem h0C₁, fourthLengthN4_def]
  have hmul : C₁.card * D.card + E.card * D.card = D.card * (C₁.card + E.card) := by ring
  rw [add_assoc (q ^ 2 + (C₁.card + 1) * E.card), hmul]

/-- Fourth family of Hermitian self-orthogonal MDS GRS codes: for an anti-Frobenius element `ω`,
subsets `C₁ ⊆ fqUnitSet K q`, `E ⊆ fqUnitSet K q`, and `D ⊆ unitNormSet K q \ {1, -1}` with
`1 ≤ D.card` (`1 ≤ D.card` suffices without requiring `1 ≤ C₁.card` or `1 ≤ E.card`) and
`C₁.card + E.card + D.card ≤ q - 2`, every dimension
`1 ≤ k ≤ q - C₁.card - E.card - D.card - 1` admits column multipliers `v` making the GRS code over
`fourthLocatorSet K q ω C₁ E D` a Hermitian self-orthogonal `[N_4, k, N_4 - k + 1]_{q^2}` MDS
code. -/
theorem exists_fourth_family_hermitianSelfOrthogonal_grsCode (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {C₁ E D : Finset K} (hC₁ : C₁ ⊆ fqUnitSet K q) (hE : E ⊆ fqUnitSet K q)
    (hD : D ⊆ unitNormSet K q \ {1, -1})
    (hb : 1 ≤ D.card) (huvb : C₁.card + E.card + D.card ≤ q - 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ q - C₁.card - E.card - D.card - 1) :
    ∃ v : (fourthLocatorSet K q ω C₁ E D) → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : (fourthLocatorSet K q ω C₁ E D) → K) v k) ∧
      TauCeti.IsMDS
        (TauCeti.grsCode (Subtype.val : (fourthLocatorSet K q ω C₁ E D) → K) v k) ∧
      (fourthLocatorSet K q ω C₁ E D).card = fourthLengthN4 q ω C₁ E D ∧
      Module.finrank K
        (TauCeti.grsCode (Subtype.val : (fourthLocatorSet K q ω C₁ E D) → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : (fourthLocatorSet K q ω C₁ E D) → K) v k :
        Set ((fourthLocatorSet K q ω C₁ E D) → K)).hammingMinDist =
        fourthLengthN4 q ω C₁ E D - k + 1 := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have h0C₁ : (0 : K) ∉ C₁ := fun h0 ↦ (mem_fqUnitSet.mp (hC₁ h0)).1 rfl
  have hC_sub : insert (0 : K) C₁ ⊆ fqSet K q :=
    Finset.insert_subset_iff.mpr
      ⟨zero_mem_fqSet hK, fun c hc ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hC₁ hc)).2⟩
  have hE_sub : E ⊆ fqSet K q := fun e he ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hE he)).2
  have hD_sub : D ⊆ unitNormSet K q := hD.trans Finset.sdiff_subset
  have hcard := card_fourthLocatorSet hq hK hω hC₁ hE hD
  have hpos : 0 < fourthLengthN4 q ω C₁ E D :=
    lt_of_lt_of_le (by omega : 0 < q + D.card) (q_add_card_le_fourthLengthN4 hq1 huvb)
  have h0A : (0 : K) ∉ fourthLocatorSet K q ω C₁ E D := by
    rw [fourthLocatorSet_def, Finset.mem_sdiff, not_and_or]
    refine Or.inr (not_not.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)))
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_insert_self 0 C₁, zero_mem_traceFiberL_zero hK⟩
  have hdeg : (q + 1) * k + D.card * q +
      (((insert (0 : K) C₁).biUnion (traceFiberL K q)).card +
        (E.biUnion (twistedTraceFiberK K q ω)).card) ≤ q ^ 2 + q - 1 := by
    rw [card_biUnion_traceFiberL hq hK hC_sub, card_biUnion_twistedTraceFiberK hq hK hω hE_sub,
      Finset.card_insert_of_notMem h0C₁]
    have h1 : (q + 1) * k + D.card * q + ((C₁.card + 1) * q + E.card * q) +
        (C₁.card + E.card + D.card + 1) =
        (q + 1) * (k + C₁.card + E.card + D.card + 1) := by ring
    have h2 := Nat.mul_le_mul_left (q + 1) (by omega : k + C₁.card + E.card + D.card + 1 ≤ q)
    have h3 : (q + 1) * q = q ^ 2 + q := by ring
    omega
  exact exists_grsCode_three_coset hq hK (Or.inl rfl)
    (fourthLocatorSet_def K q ω C₁ E D) hcard (Finset.subset_univ _) (Finset.subset_univ _)
    hD_sub hb one_ne_zero (pow_ne_zero E.card hω.ne_zero) hpos h0A
    (fun _ hα ↦ eval_vanishingPoly_biUnion_traceFiberL_mem_fqUnitSet hq hK hC_sub hα)
    (fun _ hα ↦ eval_vanishingPoly_biUnion_twistedTraceFiberK_mem_fqUnitSet hq hK hω hE_sub hα)
    hk1 hdeg

end FourthFamily

/-! ### Section 3.7: The Fifth Family of Hermitian Self-Orthogonal GRS Codes -/

/-- The locator set `A = K \ (L_C ∪ K_E ∪ 𝒰_N)` for the fifth family of Hermitian self-orthogonal
GRS codes, where `L_C = ⋃_{c ∈ C} L_c`, `K_E = ⋃_{e ∈ E} K_e`, and `𝒰_N = ⋃_{ν ∈ N} 𝒰_ν`. -/
def fifthLocatorSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ω : K)
    (C E N : Finset K) : Finset K :=
  Finset.univ \
    ((C.biUnion (traceFiberL K q)) ∪
      (E.biUnion (twistedTraceFiberK K q ω)) ∪
      (N.biUnion (normFiberU K q)))

/-- Defining equation for `fifthLocatorSet`. -/
theorem fifthLocatorSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ω : K)
    (C E N : Finset K) :
    fifthLocatorSet K q ω C E N =
      Finset.univ \
        ((C.biUnion (traceFiberL K q)) ∪
          (E.biUnion (twistedTraceFiberK K q ω)) ∪
          (N.biUnion (normFiberU K q))) := (rfl)

/-- The trace–norm intersection cardinality `σ_+ = |L_C ∩ 𝒰_N|` for the fifth family of Hermitian
self-orthogonal GRS codes. -/
def fifthIntersectionSigmaPlus (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) : ℕ :=
  ((C.biUnion (traceFiberL K q)) ∩ (N.biUnion (normFiberU K q))).card

/-- Defining equation for `fifthIntersectionSigmaPlus`. -/
theorem fifthIntersectionSigmaPlus_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) :
    fifthIntersectionSigmaPlus K q C N =
      ((C.biUnion (traceFiberL K q)) ∩ (N.biUnion (normFiberU K q))).card := (rfl)

/-- The twisted-trace–norm intersection cardinality `σ_- = |K_E ∩ 𝒰_N|` for the fifth family of
Hermitian self-orthogonal GRS codes. -/
def fifthIntersectionSigmaMinus (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (ω : K) (E N : Finset K) : ℕ :=
  ((E.biUnion (twistedTraceFiberK K q ω)) ∩ (N.biUnion (normFiberU K q))).card

/-- Defining equation for `fifthIntersectionSigmaMinus`. -/
theorem fifthIntersectionSigmaMinus_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (ω : K) (E N : Finset K) :
    fifthIntersectionSigmaMinus K q ω E N =
      ((E.biUnion (twistedTraceFiberK K q ω)) ∩ (N.biUnion (normFiberU K q))).card := (rfl)

/-- The triple intersection count
`τ_N = #{(c, e) ∈ C × E : (c^2 - e^2 / ω^2) / 4 ∈ N}` for the fifth family of Hermitian
self-orthogonal GRS codes. -/
def fifthTripleIntersectionTauN {K : Type*} [Field K] [DecidableEq K] (ω : K)
    (C E N : Finset K) : ℕ :=
  ((C ×ˢ E).filter (fun p : K × K ↦ (p.1 ^ 2 - p.2 ^ 2 / ω ^ 2) / 4 ∈ N)).card

/-- Defining equation for `fifthTripleIntersectionTauN`. -/
theorem fifthTripleIntersectionTauN_def {K : Type*} [Field K] [DecidableEq K] (ω : K)
    (C E N : Finset K) :
    fifthTripleIntersectionTauN ω C E N =
      ((C ×ˢ E).filter (fun p : K × K ↦ (p.1 ^ 2 - p.2 ^ 2 / ω ^ 2) / 4 ∈ N)).card := (rfl)

/-- The code length `N_5 = q^2 + |C||E| + σ_+ + σ_- - (|C|q + |E|q + |N|(q + 1) + τ_N)` of the
fifth family of Hermitian self-orthogonal GRS codes. -/
def fifthLengthN5 (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ω : K)
    (C E N : Finset K) : ℕ :=
  q ^ 2 + C.card * E.card + fifthIntersectionSigmaPlus K q C N +
      fifthIntersectionSigmaMinus K q ω E N -
    (C.card * q + E.card * q + N.card * (q + 1) + fifthTripleIntersectionTauN ω C E N)

/-- Defining equation for `fifthLengthN5`. -/
theorem fifthLengthN5_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) (ω : K)
    (C E N : Finset K) :
    fifthLengthN5 K q ω C E N =
      q ^ 2 + C.card * E.card + fifthIntersectionSigmaPlus K q C N +
          fifthIntersectionSigmaMinus K q ω E N -
        (C.card * q + E.card * q + N.card * (q + 1) +
          fifthTripleIntersectionTauN ω C E N) := (rfl)

section FifthFamily

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Membership in `fifthLocatorSet K q ω C E N` is equivalent to lying outside
`C.biUnion (traceFiberL K q)`, `E.biUnion (twistedTraceFiberK K q ω)`, and
`N.biUnion (normFiberU K q)`. -/
@[simp, grind =]
theorem mem_fifthLocatorSet {ω : K} {C E N : Finset K} {x : K} :
    x ∈ fifthLocatorSet K q ω C E N ↔
      x ∉ C.biUnion (traceFiberL K q) ∧
        x ∉ E.biUnion (twistedTraceFiberK K q ω) ∧
        x ∉ N.biUnion (normFiberU K q) := by
  simp [fifthLocatorSet]

/-- Lower bound `q - N.card ≤ fifthLengthN5 K q ω C E N` when `1 ≤ q` and
`C.card + E.card + N.card ≤ q - 1`. -/
theorem q_sub_card_le_fifthLengthN5 (hq1 : 1 ≤ q) {ω : K} {C E N : Finset K}
    (hRVa : C.card + E.card + N.card ≤ q - 1) :
    q - N.card ≤ fifthLengthN5 K q ω C E N := by
  rw [fifthLengthN5_def]
  have htau : fifthTripleIntersectionTauN ω C E N ≤ C.card * E.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_product C E).le
  have h1 : C.card * q + E.card * q + N.card * (q + 1) =
      (C.card + E.card + N.card) * q + N.card := by ring
  have h2 : (C.card + E.card + N.card) * q ≤ (q - 1) * q := Nat.mul_le_mul_right q hRVa
  have h3 : (q - 1) * q + q = q ^ 2 := by zify [hq1]; ring
  omega

/-- Integer cast expansion of `fifthLengthN5 K q ω C E N` when `1 ≤ q` and
`C.card + E.card + N.card ≤ q - 1`. -/
theorem cast_fifthLengthN5 (hq1 : 1 ≤ q) {ω : K} {C E N : Finset K}
    (hRVa : C.card + E.card + N.card ≤ q - 1) :
    (fifthLengthN5 K q ω C E N : ℤ) =
      (q : ℤ) ^ 2 - (C.card : ℤ) * q - (E.card : ℤ) * q - (N.card : ℤ) * (q + 1) +
        (C.card : ℤ) * E.card + (fifthIntersectionSigmaPlus K q C N : ℤ) +
        (fifthIntersectionSigmaMinus K q ω E N : ℤ) -
        (fifthTripleIntersectionTauN ω C E N : ℤ) := by
  rw [fifthLengthN5_def]
  have htau : fifthTripleIntersectionTauN ω C E N ≤ C.card * E.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_product C E).le
  have h1 : C.card * q + E.card * q + N.card * (q + 1) =
      (C.card + E.card + N.card) * q + N.card := by ring
  have h2 : (C.card + E.card + N.card) * q ≤ (q - 1) * q := Nat.mul_le_mul_right q hRVa
  have h3 : (q - 1) * q + q = q ^ 2 := by zify [hq1]; ring
  have hle : C.card * q + E.card * q + N.card * (q + 1) +
      fifthTripleIntersectionTauN ω C E N ≤
      q ^ 2 + C.card * E.card + fifthIntersectionSigmaPlus K q C N +
        fifthIntersectionSigmaMinus K q ω E N := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Character sum formula for `fifthIntersectionSigmaPlus K q C N`:
`(fifthIntersectionSigmaPlus K q C N : ℤ) = ∑ c ∈ C, ∑ ν ∈ N, (1 - quadCharQ K q (c ^ 2 - 4 * ν))`.
-/
theorem fifthIntersectionSigmaPlus_eq_sum (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C N : Finset K} (hC : C ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q) :
    (fifthIntersectionSigmaPlus K q C N : ℤ) =
      ∑ c ∈ C, ∑ ν ∈ N, (1 - quadCharQ K q (c ^ 2 - 4 * ν)) := by
  rw [fifthIntersectionSigmaPlus_def, ← thirdIntersectionSigma_def]
  exact thirdIntersectionSigma_eq_sum hq hK hC hN

/-- Character sum formula for `fifthIntersectionSigmaMinus K q ω E N`:
`(fifthIntersectionSigmaMinus K q ω E N : ℤ) =
  ∑ e ∈ E, ∑ ν ∈ N, (1 + quadCharQ K q (ν + e ^ 2 / (4 * ω ^ 2)))`. -/
theorem fifthIntersectionSigmaMinus_eq_sum (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {E N : Finset K}
    (hE : E ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q) :
    (fifthIntersectionSigmaMinus K q ω E N : ℤ) =
      ∑ e ∈ E, ∑ ν ∈ N, (1 + quadCharQ K q (ν + e ^ 2 / (4 * ω ^ 2))) := by
  rw [fifthIntersectionSigmaMinus_def,
    card_biUnion_inter_biUnion E N (twistedTraceFiberK K q ω) (normFiberU K q)
      (fun _ _ _ _ hne ↦ disjoint_twistedTraceFiberK hne)
      (fun _ _ _ _ hne ↦ disjoint_normFiberU hne)]
  push_cast
  exact Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun ν hν ↦
    card_twistedTraceFiberK_inter_normFiberU hq hK hω (hE he) (hN hν)

/-- The triple intersection of `C.biUnion (traceFiberL K q)`,
`E.biUnion (twistedTraceFiberK K q ω)`, and `N.biUnion (normFiberU K q)` has cardinality
`fifthTripleIntersectionTauN ω C E N`. -/
theorem card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter_normFiberU (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω) {C E N : Finset K}
    (hC : C ⊆ fqSet K q) (hE : E ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q) :
    ((C.biUnion (traceFiberL K q)) ∩
      (E.biUnion (twistedTraceFiberK K q ω)) ∩
      (N.biUnion (normFiberU K q))).card =
      fifthTripleIntersectionTauN ω C E N := by
  rw [card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter hq hK hω hC hE,
    fifthTripleIntersectionTauN_def]
  congr 1; ext ⟨c, e⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, mem_normFiberU]
  refine and_congr_right fun ⟨hc, he⟩ ↦ ?_
  have hnorm := normQ_traceIntersectionPoint hq hK hω (hC hc) (hE he)
  rw [normQ_def] at hnorm
  constructor
  · rintro ⟨ν, hν, _, hxν⟩; rwa [← hnorm, hxν]
  · intro hmem
    refine ⟨(c ^ 2 - e ^ 2 / ω ^ 2) / 4, hmem, ?_, hnorm⟩
    rintro h0; rw [h0, zero_pow (Nat.succ_ne_zero q)] at hnorm
    exact (mem_fqUnitSet.mp (hN hmem)).1 hnorm.symm

/-- The cardinality of `fifthLocatorSet K q ω C E N` equals `fifthLengthN5 K q ω C E N`. -/
theorem card_fifthLocatorSet (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {C E N : Finset K}
    (hC : C ⊆ fqSet K q) (hE : E ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q) :
    (fifthLocatorSet K q ω C E N).card = fifthLengthN5 K q ω C E N := by
  rw [fifthLocatorSet_def,
    card_sdiff_union_three (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _),
    Finset.card_univ, hK,
    card_biUnion_traceFiberL_inter_biUnion_twistedTraceFiberK hq hK hω hC hE,
    ← fifthIntersectionSigmaPlus_def, ← fifthIntersectionSigmaMinus_def,
    card_biUnion_traceFiberL hq hK hC,
    card_biUnion_twistedTraceFiberK hq hK hω hE,
    card_biUnion_normFiberU hK hN,
    card_biUnion_traceFiberL_inter_twistedTraceFiberK_inter_normFiberU hq hK hω hC hE hN,
    fifthLengthN5_def]

/-- Fifth family of Hermitian self-orthogonal MDS GRS codes: for an anti-Frobenius element `ω`,
subsets `C ⊆ fqSet K q` with `1 ≤ C.card`, `E ⊆ fqSet K q`, and `N ⊆ fqUnitSet K q` (`1 ≤ C.card`
suffices without requiring `1 ≤ E.card` or `1 ≤ N.card`) such that
`C.card + E.card + N.card ≤ q - 1`, every dimension `1 ≤ k ≤ q - C.card - E.card - N.card` admits
column multipliers `v` making the GRS code over `fifthLocatorSet K q ω C E N` a Hermitian
self-orthogonal `[N_5, k, N_5 - k + 1]_{q^2}` MDS code. -/
theorem exists_fifth_family_hermitianSelfOrthogonal_grsCode (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω)
    {C E N : Finset K} (hC : C ⊆ fqSet K q) (hE : E ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q)
    (hR : 1 ≤ C.card) (hRVa : C.card + E.card + N.card ≤ q - 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ q - C.card - E.card - N.card) :
    ∃ v : (fifthLocatorSet K q ω C E N) → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : (fifthLocatorSet K q ω C E N) → K) v k) ∧
      TauCeti.IsMDS
        (TauCeti.grsCode (Subtype.val : (fifthLocatorSet K q ω C E N) → K) v k) ∧
      (fifthLocatorSet K q ω C E N).card = fifthLengthN5 K q ω C E N ∧
      Module.finrank K
        (TauCeti.grsCode (Subtype.val : (fifthLocatorSet K q ω C E N) → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : (fifthLocatorSet K q ω C E N) → K) v k :
        Set ((fifthLocatorSet K q ω C E N) → K)).hammingMinDist =
        fifthLengthN5 K q ω C E N - k + 1 := by
  have hsum_le : C.card + E.card + N.card ≤ q := hRVa.trans (Nat.sub_le q 1)
  have hk_sum : k + (C.card + E.card + N.card) ≤ q :=
    (Nat.le_sub_iff_add_le hsum_le).mp
      (by rwa [Nat.sub_sub q C.card E.card, Nat.sub_sub q (C.card + E.card) N.card] at hk)
  have hcard := card_fifthLocatorSet hq hK hω hC hE hN
  have hdeg : (q + 1) * k +
      ((C.biUnion (traceFiberL K q)).card +
        (E.biUnion (twistedTraceFiberK K q ω)).card +
        (N.biUnion (normFiberU K q)).card) ≤ q ^ 2 + q - 1 := by
    rw [card_biUnion_traceFiberL hq hK hC, card_biUnion_twistedTraceFiberK hq hK hω hE,
      card_biUnion_normFiberU hK hN]
    have h1 : (q + 1) * k + (C.card * q + E.card * q + N.card * (q + 1)) + (C.card + E.card) =
        (q + 1) * (k + (C.card + E.card + N.card)) := by ring
    have h2 := Nat.mul_le_mul_left (q + 1) hk_sum
    have h3 : (q + 1) * q = q ^ 2 + q := by ring
    omega
  exact exists_grsCode_three_fq hK (fifthLocatorSet_def K q ω C E N) hcard
    one_ne_zero (pow_ne_zero E.card hω.ne_zero) one_ne_zero
    (fun _ hα ↦ eval_vanishingPoly_biUnion_traceFiberL_mem_fqUnitSet hq hK hC hα)
    (fun _ hα ↦ eval_vanishingPoly_biUnion_twistedTraceFiberK_mem_fqUnitSet hq hK hω hE hα)
    (fun _ hα ↦ eval_vanishingPoly_biUnion_normFiberU_mem_fqUnitSet hK hN hα) hk1 hdeg

end FifthFamily

end Papers.arxiv_2609_09943
