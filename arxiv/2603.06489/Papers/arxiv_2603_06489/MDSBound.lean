module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
public import PaperLib.InformationTheory.Coding.MDSConjecture
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2603_06489.Basic
public import Papers.arxiv_2603_06489.Defs
public import Papers.arxiv_2603_06489.InfoSets

/-!
# MDS Lower Bound and Optimal Coverage Depth

This module formalizes Section 2 (`Theorem thm_MDS_bound` and the accompanying Remark on
$\mathbb{E}_{\mathrm{opt}}[n, k]_q$) and the MDS example in Section 4 of
Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`):

* `sum_range_card_div_sub_eq_harmonic` — identity
  $\sum_{i=0}^{k-1} \frac{n}{n - i} = n(H_n - H_{n - k})$.
* `expectedCoverageDepth_eq_of_isMDS` — exact formula $\mathbb{E}[\mathcal{C}] = n(H_n - H_{n-k})$
  for any MDS code.
* `expectedCoverageDepth_mds_lower_bound`, `expectedCoverageDepth_mds_lower_bound_sum`, and
  `expectedCoverageDepth_eq_mds_lower_bound_iff_isMDS` (with matrix counterparts
  `matrixExpectedCoverageDepth_mds_lower_bound`, `matrixExpectedCoverageDepth_mds_lower_bound_sum`,
  `matrixExpectedCoverageDepth_eq_mds_lower_bound_iff_isMDS`) — **Theorem (`thm_MDS_bound`)**:
  every nonzero linear code satisfies
  $\mathbb{E}[G] \ge \sum_{i=0}^{k-1} \frac{n}{n - i} = n(H_n - H_{n-k})$, with equality iff
  the code is MDS.
* `optCoverageDepth_eq_mds_bound_of_le_card_add_one` — unconditional equality
  $\mathbb{E}_{\mathrm{opt}}[n, k]_q = n(H_n - H_{n-k})$ for $n \le q + 1$ ($q \ge n - 1$)
  via extended Reed–Solomon codes.
* `mds_bound_lt_optCoverageDepth_of_mdsConjecture` — conditional on
  `InformationTheory.MDSConjecture`, strict inequality
  $n(H_n - H_{n-k}) < \mathbb{E}_{\mathrm{opt}}[n, k]_q$ when $n > q + 2$
  (and when $n > q + 1$ in characteristic $\ne 2$).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Finset TauCeti InformationTheory

namespace Papers.arxiv_2603_06489

/-! ### MDS codes and `Theorem thm_MDS_bound` -/

section MDSBound

private lemma finrank_code_le_card {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    Module.finrank F C ≤ Fintype.card ι :=
  (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card F)

private lemma harmonic_eq_sum_range_inv (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]

/-- Partial sum identity from **Theorem (`thm_MDS_bound`)**: for `k ≤ n`,
$$\sum_{i=0}^{k-1} \frac{n}{n - i} = n(H_n - H_{n - k}).$$ -/
theorem sum_range_card_div_sub_eq_harmonic {n k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, (n : ℝ) / ((n - i : ℕ) : ℝ) =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  rw [harmonic_eq_sum_range_inv, harmonic_eq_sum_range_inv,
    ← Finset.sum_Ico_eq_sub _ (Nat.sub_le n k), Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ n - 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    omega
  · rw [Finset.mem_range] at hi₁ hi₂
    omega
  · rw [Finset.mem_Ico] at hj
    exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hi
    have hsub : n - 1 - i + 1 = n - i := by omega
    rw [hsub, div_eq_mul_inv]

/-- **Section 4 Example**: for any MDS code `C ≤ ι → F` of length `n` and dimension `k`,
$$\mathbb{E}[\mathcal{C}] = n(H_n - H_{n-k}).$$ -/
theorem expectedCoverageDepth_eq_of_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    [Nonempty ι] {C : LinearCode F ι} (hmds : IsMDS C) :
    expectedCoverageDepth C =
      (Fintype.card ι : ℝ) *
        ((harmonic (Fintype.card ι) : ℝ) -
          (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) := by
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hkn : Module.finrank F C ≤ Fintype.card ι := finrank_code_le_card C
  rw [expectedCoverageDepth_eq_harmonic_sub_sum_alpha]
  have hcongr : ∑ s ∈ Finset.Icc (Module.finrank F C) (Fintype.card ι - 1),
        (alpha C s : ℝ) / (((Fintype.card ι - 1).choose s : ℕ) : ℝ) =
      ∑ s ∈ Finset.Icc (Module.finrank F C) (Fintype.card ι - 1),
        (((Fintype.card ι).choose s : ℕ) : ℝ) / (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    rw [alpha_eq_choose_of_isMDS hmds hs.1 (by omega)]
  rw [hcongr, sum_Icc_choose_div_choose hn_pos hkn]
  ring

/-- **Theorem (`thm_MDS_bound`), inequality**: every linear code `C ≤ ι → F` of length `n` and
dimension `k` satisfies
$$\mathbb{E}[\mathcal{C}] \ge n(H_n - H_{n-k}).$$ -/
theorem expectedCoverageDepth_mds_lower_bound {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) :
    (Fintype.card ι : ℝ) *
        ((harmonic (Fintype.card ι) : ℝ) -
          (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) ≤
      expectedCoverageDepth C := by
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hkn : Module.finrank F C ≤ Fintype.card ι := finrank_code_le_card C
  rw [expectedCoverageDepth_eq_harmonic_sub_sum_alpha]
  have hsum_le : ∑ s ∈ Finset.Icc (Module.finrank F C) (Fintype.card ι - 1),
        (alpha C s : ℝ) / (((Fintype.card ι - 1).choose s : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.Icc (Module.finrank F C) (Fintype.card ι - 1),
        (((Fintype.card ι).choose s : ℕ) : ℝ) / (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (alpha_le_choose C s)) (Nat.cast_nonneg _)
  have hid := sum_Icc_choose_div_choose hn_pos hkn
  linarith

/-- **Theorem (`thm_MDS_bound`), equality characterization**: a nonzero linear code `C` attains
the MDS lower bound `n(H_n - H_{n-k})` iff `C` is MDS. -/
theorem expectedCoverageDepth_eq_mds_lower_bound_iff_isMDS {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Nonempty ι] {C : LinearCode F ι} (hC : C ≠ ⊥) :
    expectedCoverageDepth C =
        (Fintype.card ι : ℝ) *
          ((harmonic (Fintype.card ι) : ℝ) -
            (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) ↔
      IsMDS C := by
  let n : ℕ := Fintype.card ι
  let k : ℕ := Module.finrank F C
  have hn_pos : 0 < n := Fintype.card_pos
  have hkn : k ≤ n := finrank_code_le_card C
  constructor
  · intro heq
    by_cases hfull : k = n
    · have htop : C = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [Module.finrank_fintype_fun_eq_card F]
        exact hfull
      rw [htop]
      exact isMDS_top
    · have hklt : k < n := lt_of_le_of_ne hkn hfull
      rw [expectedCoverageDepth_eq_harmonic_sub_sum_alpha] at heq
      have hsum_eq : ∑ s ∈ Finset.Icc k (n - 1),
            ((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) =
          ∑ s ∈ Finset.Icc k (n - 1),
            (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ) := by
        rw [sum_Icc_choose_div_choose hn_pos hkn]
        linarith
      have hdiff_zero : ∑ s ∈ Finset.Icc k (n - 1),
            (((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) -
              (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact hsum_eq
      have hnonneg : ∀ s ∈ Finset.Icc k (n - 1),
          0 ≤ ((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) -
            (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ) := fun s _ ↦
        sub_nonneg.mpr
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (alpha_le_choose C s)) (Nat.cast_nonneg _))
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero
      have hkmem : k ∈ Finset.Icc k (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hkeq := sub_eq_zero.mp (hall k hkmem)
      have hpos : (((n - 1).choose k : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hcast : (alpha C k : ℝ) = (n.choose k : ℝ) := by
        rw [div_eq_div_iff hpos hpos] at hkeq
        exact (mul_right_cancel₀ hpos hkeq).symm
      exact (alpha_eq_choose_iff_isMDS hC).mp (Nat.cast_injective hcast)
  · intro hmds
    exact expectedCoverageDepth_eq_of_isMDS hmds

/-- Generator-matrix version of **Theorem (`thm_MDS_bound`)** lower bound for any nonempty
full-row-rank matrix `G`. -/
theorem matrixExpectedCoverageDepth_mds_lower_bound {F ι ρ : Type*} [Field F] [Fintype ι]
    [Nonempty ι] [Fintype ρ] {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    (Fintype.card ι : ℝ) *
        ((harmonic (Fintype.card ι) : ℝ) -
          (harmonic (Fintype.card ι - Fintype.card ρ) : ℝ)) ≤
      matrixExpectedCoverageDepth G := by
  have hG : G.generatedBy.IsGeneratorMatrix G :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  have hdim : Module.finrank F G.generatedBy = Fintype.card ρ :=
    (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  rw [← expectedCoverageDepth_eq_matrixExpectedCoverageDepth hG hli, ← hdim]
  exact expectedCoverageDepth_mds_lower_bound G.generatedBy

/-- Generator-matrix version of **Theorem (`thm_MDS_bound`)** equality characterization. -/
theorem matrixExpectedCoverageDepth_eq_mds_lower_bound_iff_isMDS {F ι ρ : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [Nonempty ι] [Fintype ρ] [Nonempty ρ] {G : Matrix ρ ι F}
    (hli : LinearIndependent F G.row) :
    matrixExpectedCoverageDepth G =
        (Fintype.card ι : ℝ) *
          ((harmonic (Fintype.card ι) : ℝ) -
            (harmonic (Fintype.card ι - Fintype.card ρ) : ℝ)) ↔
      IsMDS G.generatedBy := by
  have hG : G.generatedBy.IsGeneratorMatrix G :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  have hdim : Module.finrank F G.generatedBy = Fintype.card ρ :=
    (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  have hne : G.generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    exact Fintype.card_pos.ne' hdim.symm
  rw [← expectedCoverageDepth_eq_matrixExpectedCoverageDepth hG hli, ← hdim]
  exact expectedCoverageDepth_eq_mds_lower_bound_iff_isMDS hne

/-- Sum-form version of **Theorem (`thm_MDS_bound`)**:
$$\sum_{i=0}^{k-1} \frac{n}{n - i} \le \mathbb{E}[\mathcal{C}].$$ -/
theorem expectedCoverageDepth_mds_lower_bound_sum {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (C : LinearCode F ι) :
    ∑ i ∈ Finset.range (Module.finrank F C),
        (Fintype.card ι : ℝ) / ((Fintype.card ι - i : ℕ) : ℝ) ≤
      expectedCoverageDepth C := by
  rw [sum_range_card_div_sub_eq_harmonic (finrank_code_le_card C)]
  exact expectedCoverageDepth_mds_lower_bound C

/-- Generator-matrix sum-form version of **Theorem (`thm_MDS_bound`)**:
$$\sum_{i=0}^{k-1} \frac{n}{n - i} \le \mathbb{E}[G].$$ -/
theorem matrixExpectedCoverageDepth_mds_lower_bound_sum {F ι ρ : Type*} [Field F] [Fintype ι]
    [Nonempty ι] [Fintype ρ] {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    ∑ i ∈ Finset.range (Fintype.card ρ),
        (Fintype.card ι : ℝ) / ((Fintype.card ι - i : ℕ) : ℝ) ≤
      matrixExpectedCoverageDepth G := by
  have hG : G.generatedBy.IsGeneratorMatrix G :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  have hdim : Module.finrank F G.generatedBy = Fintype.card ρ :=
    (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  have hk_le : Fintype.card ρ ≤ Fintype.card ι := hdim ▸ finrank_code_le_card G.generatedBy
  rw [sum_range_card_div_sub_eq_harmonic hk_le]
  exact matrixExpectedCoverageDepth_mds_lower_bound hli

end MDSBound

/-! ### Optimal coverage depth and Section 2 Remark -/

section OptimalRemark

/-- Every optimal `[n, k]_q` code has expected coverage depth at least `n(H_n - H_{n-k})`
whenever `k ≤ n`. -/
theorem optCoverageDepth_mds_lower_bound {F : Type*} [Field F] {n k : ℕ} [NeZero n]
    (hk : k ≤ n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) ≤ optCoverageDepth F n k := by
  obtain ⟨C₀, hC₀⟩ := exists_linearCode_finrank_eq (F := F) hk
  rw [optCoverageDepth_def]
  refine le_csInf ⟨expectedCoverageDepth C₀, ⟨C₀, hC₀, rfl⟩⟩ ?_
  rintro _ ⟨C, hdim, rfl⟩
  simpa [Fintype.card_fin, hdim] using expectedCoverageDepth_mds_lower_bound C

/-- Whenever an `[n, k]_q` MDS code exists, `optCoverageDepth F n k = n(H_n - H_{n-k})`. -/
theorem optCoverageDepth_eq_mds_bound_of_exists_isMDS {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (hex : ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C) :
    optCoverageDepth F n k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  obtain ⟨C, hdim, hmds⟩ := hex
  refine le_antisymm ?_ (optCoverageDepth_mds_lower_bound hk)
  calc optCoverageDepth F n k
      ≤ expectedCoverageDepth C := optCoverageDepth_le hdim
    _ = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
        simpa [Fintype.card_fin, hdim] using expectedCoverageDepth_eq_of_isMDS hmds

/-- An explicit index equivalence `Fin n ≃ Option (Fin (n - 1))` when `1 ≤ n`. -/
private def finEquivOptionFinPred {n : ℕ} (hn : 1 ≤ n) : Fin n ≃ Option (Fin (n - 1)) where
  toFun i := if h : i.1 < n - 1 then some ⟨i.1, h⟩ else none
  invFun o := match o with
    | some j => ⟨j.1, by omega⟩
    | none => ⟨n - 1, by omega⟩
  left_inv i := by
    by_cases h : i.1 < n - 1
    · simp [h]
    · have hi : i.1 = n - 1 := by omega
      simp [Fin.ext_iff, hi]
  right_inv o := by
    cases o with
    | none => simp
    | some j => simp [j.2]

/-- Whenever `1 ≤ k ≤ n ≤ Fintype.card F + 1`, there exists a `k`-dimensional MDS code of length
`n` over the finite field `F` (using `⊤` for `n = 1` and extended Reed–Solomon codes for
`2 ≤ n`). -/
theorem exists_isMDS_of_le_card_add_one {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hnq : n ≤ Fintype.card F + 1) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C := by
  by_cases hn1 : n = 1
  · subst hn1
    have hk_eq : k = 1 := by omega
    subst hk_eq
    refine ⟨(⊤ : LinearCode F (Fin 1)), ?_, isMDS_top⟩
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · have hn2 : 2 ≤ n := by omega
    have hmq : n - 1 ≤ Fintype.card F := by omega
    let α : Fin (n - 1) → F := fun i ↦ (Fintype.equivFin F).symm (Fin.castLE hmq i)
    have hα : Function.Injective α :=
      (Fintype.equivFin F).symm.injective.comp (Fin.castLE_injective hmq)
    have hkn1 : k ≤ Fintype.card (Fin (n - 1)) + 1 := by
      rw [Fintype.card_fin]
      omega
    let C₀ := extendedReedSolomonCode α k
    let e := finEquivOptionFinPred (by omega : 1 ≤ n)
    refine ⟨reindex C₀ e, ?_, ?_⟩
    · rw [(isPermutationEquivalent_reindex C₀ e).finrank_eq,
        finrank_extendedReedSolomonCode hα hkn1]
    · exact (isMDS_reindex_iff C₀ e).mpr (isMDS_extendedReedSolomonCode hα hk1 hkn1)

/-- **Section 2 Remark (`q ≥ n - 1`)**: unconditionally, whenever `Fintype.card F + 1 ≥ n` and
`1 ≤ k ≤ n`,
$$\mathbb{E}_{\mathrm{opt}}[n, k]_q = n(H_n - H_{n-k}).$$ -/
theorem optCoverageDepth_eq_mds_bound_of_le_card_add_one {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hk : k ≤ n) (hnq : n ≤ Fintype.card F + 1) :
    optCoverageDepth F n k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  classical
  exact optCoverageDepth_eq_mds_bound_of_exists_isMDS hk
    (exists_isMDS_of_le_card_add_one hk1 hk hnq)

/-- **Section 2 Remark (converse under `InformationTheory.MDSConjecture`)**: assuming the MDS
conjecture, for `2 ≤ k`, `k + 2 ≤ n`, and `n > q + 2`, no `[n, k]_q` MDS code exists and
$$n(H_n - H_{n-k}) < \mathbb{E}_{\mathrm{opt}}[n, k]_q.$$ -/
theorem mds_bound_lt_optCoverageDepth_of_mdsConjecture {F : Type} [Field F] [Fintype F]
    {n k : ℕ} [NeZero n] (hconj : InformationTheory.MDSConjecture)
    (hk2 : 2 ≤ k) (hnk : k + 2 ≤ n) (hnq : Fintype.card F + 2 < n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) < optCoverageDepth F n k := by
  classical
  obtain ⟨C, hdim, hopt⟩ :=
    exists_linearCode_expectedCoverageDepth_eq_opt (F := F) (by omega : k ≤ n)
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hnot : ¬ IsMDS C := by
    intro hmds
    have hfor := hconj.mdsConjectureFor C
    have hnkC : Module.finrank F C + 2 ≤ Fintype.card (Fin n) := by
      rw [hdim, Fintype.card_fin]
      exact hnk
    have hk2C : 2 ≤ Module.finrank F C := hdim ▸ hk2
    have hle := hfor.card_le_add_two_of_add_two_le_card hmds hk2C hnkC
    rw [Fintype.card_fin] at hle
    omega
  have hle := expectedCoverageDepth_mds_lower_bound C
  have hne := (expectedCoverageDepth_eq_mds_lower_bound_iff_isMDS hC).not.mpr hnot
  have hlt := lt_of_le_of_ne hle (Ne.symm hne)
  simpa [Fintype.card_fin, hdim, hopt] using hlt

/-- **Section 2 Remark (odd-characteristic threshold `n > q + 1`)**: assuming
`InformationTheory.MDSConjecture`, if `ringChar F ≠ 2`, `2 ≤ k`, `k + 2 ≤ n`, and `n > q + 1`,
then $n(H_n - H_{n-k}) < \mathbb{E}_{\mathrm{opt}}[n, k]_q$. -/
theorem mds_bound_lt_optCoverageDepth_of_mdsConjecture_of_ringChar_ne_two {F : Type} [Field F]
    [Fintype F] (hchar : ringChar F ≠ 2) {n k : ℕ} [NeZero n]
    (hconj : InformationTheory.MDSConjecture) (hk2 : 2 ≤ k) (hnk : k + 2 ≤ n)
    (hnq : Fintype.card F + 1 < n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) < optCoverageDepth F n k := by
  classical
  obtain ⟨C, hdim, hopt⟩ :=
    exists_linearCode_expectedCoverageDepth_eq_opt (F := F) (by omega : k ≤ n)
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hnot : ¬ IsMDS C := by
    intro hmds
    have hfor := hconj.mdsConjectureFor C
    have hnkC : Module.finrank F C + 2 ≤ Fintype.card (Fin n) := by
      rw [hdim, Fintype.card_fin]
      exact hnk
    have hkqC : Module.finrank F C ≤ Fintype.card F :=
      hfor.finrank_le_card_of_add_two_le_card hmds hnkC
    have hk2C : 2 ≤ Module.finrank F C := hdim ▸ hk2
    have hle := hfor.card_le_add_one_of_ringChar_ne_two hmds hchar hk2C hkqC
    rw [Fintype.card_fin] at hle
    omega
  have hle := expectedCoverageDepth_mds_lower_bound C
  have hne := (expectedCoverageDepth_eq_mds_lower_bound_iff_isMDS hC).not.mpr hnot
  have hlt := lt_of_le_of_ne hle (Ne.symm hne)
  simpa [Fintype.card_fin, hdim, hopt] using hlt

end OptimalRemark

end Papers.arxiv_2603_06489
