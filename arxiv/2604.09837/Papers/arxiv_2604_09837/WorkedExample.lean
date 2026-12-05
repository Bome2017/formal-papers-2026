module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Hen, "Planted-solution SAT and Ising
   benchmarks from integer factorization", arXiv:2604.09837, https://arxiv.org/abs/2604.09837.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09837.CNFAndPreprocessing
public import Papers.arxiv_2604_09837.Ising

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Worked Example (`p = 11`, `q = 13`, `N = 143`) and Non-Vacuity Witnesses

This module formalizes Appendix A (`app:worked_example`) of Itay Hen, *"Planted-solution SAT and
Ising benchmarks from integer factorization"* (`arXiv:2604.09837`), together with concrete
intended-domain instantiations witnessing non-vacuity of the symmetric, asymmetric, and prime-square
CNF and Ising degeneracy and spectral-gap theorems.

## Main results

- `worked_bits_11`, `worked_bits_13`, `worked_bits_143`: LSB-first binary expansions (`eq:app_pq`).
- `worked_partialProductCount`, `worked_partialProduct_matrix`: partial-product table
  (`eq:app_pp_matrix`, Table `tab:app_pp`).
- `worked_columnPop_profile`, `worked_peak_and_contractions`: complete 16-column contraction table
  (Table `tab:app_contraction`), peak `m_6 = 10`, and `C(4) = 72`.
- `worked_preRed_sizes`: exact pre-reduction sizes on `mulSystem 4 4 143` (Table `tab:app_summary`).
- `worked_exact_factor_pair`, `worked_preprocessing_deductions`: Appendix A.5 logical deductions
  and equivalence relations (`eq:app_equivs`) for every satisfying assignment.
- `worked_cnf_and_ising_symm_143`, `worked_asymm_15`, `worked_sq_49`: concrete intended-domain
  witnesses for CNF satisfiability/model counting, Ising ground-state degeneracy, and spectral gap.
-/

public section

namespace Papers.arxiv_2604_09837

/-! ### Appendix A.1: Binary representations (`eq:app_pq`) -/

/-- Primality of the Appendix A factors `p = 11` and `q = 13` and their product `N = 143`. -/
theorem worked_primes_11_13 :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 * 13 = 143 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- LSB-first 4-bit expansion of `p = 11 = (1, 1, 0, 1)_2` (`eq:app_pq`). -/
theorem worked_bits_11 :
    (natToBits 4 11 0, natToBits 4 11 1, natToBits 4 11 2, natToBits 4 11 3) =
      (true, true, false, true) ∧
    bitsToNat (natToBits 4 11) = 11 := by
  exact ⟨by simp only [natToBits_apply]; decide, bitsToNat_natToBits (by norm_num)⟩

/-- LSB-first 4-bit expansion of `q = 13 = (1, 0, 1, 1)_2` (`eq:app_pq`). -/
theorem worked_bits_13 :
    (natToBits 4 13 0, natToBits 4 13 1, natToBits 4 13 2, natToBits 4 13 3) =
      (true, false, true, true) ∧
    bitsToNat (natToBits 4 13) = 13 := by
  exact ⟨by simp only [natToBits_apply]; decide, bitsToNat_natToBits (by norm_num)⟩

/-- LSB-first 8-bit expansion of `N = 143 = (1, 1, 1, 1, 0, 0, 0, 1)_2` (`eq:app_pq`). -/
theorem worked_bits_143 :
    [natToBits 8 143 0, natToBits 8 143 1, natToBits 8 143 2, natToBits 8 143 3,
     natToBits 8 143 4, natToBits 8 143 5, natToBits 8 143 6, natToBits 8 143 7] =
      [true, true, true, true, false, false, false, true] ∧
    bitsToNat (natToBits 8 143) = 143 := by
  exact ⟨by simp only [natToBits_apply]; decide, bitsToNat_natToBits (by norm_num)⟩

/-! ### Appendix A.2: Partial products (`eq:app_pp_matrix`, Table `tab:app_pp`) -/

/-- Exact partial-product column counts `[1, 2, 3, 4, 3, 2, 1]` for `d = 4` (Table `tab:app_pp`),
vanishing for `k ≥ 7`. -/
theorem worked_partialProductCount :
    [partialProductCount 4 4 0, partialProductCount 4 4 1, partialProductCount 4 4 2,
     partialProductCount 4 4 3, partialProductCount 4 4 4, partialProductCount 4 4 5,
     partialProductCount 4 4 6] = [1, 2, 3, 4, 3, 2, 1] ∧
    ∀ k ≥ 7, partialProductCount 4 4 k = 0 := by
  refine ⟨?_, fun k hk ↦ partialProductCount_eq_zero_of_ge (by omega)⟩
  rw [partialProductCount_symm_asc (by omega), partialProductCount_symm_asc (by omega),
    partialProductCount_symm_asc (by omega), partialProductCount_symm_asc (by omega),
    partialProductCount_symm_desc (by omega), partialProductCount_symm_desc (by omega),
    partialProductCount_symm_desc (by omega)]

/-- Exact `4 × 4` partial-product truth table `a_{ij} = p_i ∧ q_j` for `p = 11, q = 13`
(`eq:app_pp_matrix`). -/
theorem worked_partialProduct_matrix :
    (List.finRange 4).map (fun i ↦
      (List.finRange 4).map (fun j ↦ natToBits 4 11 i && natToBits 4 13 j)) =
      [[true, false, true, true],
       [true, false, true, true],
       [false, false, false, false],
       [true, false, true, true]] := by
  simp only [natToBits_apply]
  decide

/-! ### Appendix A.3: Column contraction profile (Table `tab:app_contraction`) -/

/-- Exact column populations `m_k` for all 16 active columns `k = 0, …, 15` at `d = 4`
(Table `tab:app_contraction`), plus `m_{16} = 0`. -/
theorem worked_columnPop_profile :
    [columnPop 4 4 0, columnPop 4 4 1, columnPop 4 4 2, columnPop 4 4 3,
     columnPop 4 4 4, columnPop 4 4 5, columnPop 4 4 6, columnPop 4 4 7,
     columnPop 4 4 8, columnPop 4 4 9, columnPop 4 4 10, columnPop 4 4 11,
     columnPop 4 4 12, columnPop 4 4 13, columnPop 4 4 14, columnPop 4 4 15] =
      [1, 2, 4, 7, 9, 10, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] ∧
    columnPop 4 4 16 = 0 := by
  have h0 : columnPop 4 4 0 = 1 := columnPop_asc (by omega)
  have h1 : columnPop 4 4 1 = 2 := columnPop_asc (by omega)
  have h2 : columnPop 4 4 2 = 4 := columnPop_asc (by omega)
  have h3 : columnPop 4 4 3 = 7 := columnPop_asc (by omega)
  have h4 : columnPop 4 4 4 = 9 := by
    have := columnPop_desc (d := 4) (j := 0) (by omega)
    simpa using this
  have h5 : columnPop 4 4 5 = 10 := by
    have := columnPop_desc (d := 4) (j := 1) (by omega)
    simpa using this
  have h6 : columnPop 4 4 6 = 10 := by
    have := columnPop_peak (d := 4) (by omega)
    simpa using this
  have htail : ∀ t : ℕ, t ≤ 9 → columnPop 4 4 (6 + t) = 10 - t := by
    intro t ht
    have := columnPop_tail (d := 4) (t := t) (by omega) (by omega)
    simpa using this
  have h7 : columnPop 4 4 7 = 9 := htail 1 (by omega)
  have h8 : columnPop 4 4 8 = 8 := htail 2 (by omega)
  have h9 : columnPop 4 4 9 = 7 := htail 3 (by omega)
  have h10 : columnPop 4 4 10 = 6 := htail 4 (by omega)
  have h11 : columnPop 4 4 11 = 5 := htail 5 (by omega)
  have h12 : columnPop 4 4 12 = 4 := htail 6 (by omega)
  have h13 : columnPop 4 4 13 = 3 := htail 7 (by omega)
  have h14 : columnPop 4 4 14 = 2 := htail 8 (by omega)
  have h15 : columnPop 4 4 15 = 1 := htail 9 (by omega)
  have h16 : columnPop 4 4 16 = 0 := by
    have h := (columnPop_pos_iff (d := 4) (k := 16) (by omega)).not.mpr (by omega)
    omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, and_self]

/-- Exact peak population `m_6 = 10`, total contractions `C(4) = 72`, and three-phase breakdown
`C_1 = 10`, `C_2 = 26`, `C_3 = 36` (`10 + 26 + 36 = 72`) at `d = 4`. -/
theorem worked_peak_and_contractions :
    columnPop 4 4 6 = 10 ∧
    totalContractions 4 4 = 72 ∧
    (∑ k ∈ Finset.range 4, columnContractions 4 4 k) = 10 ∧
    (∑ j ∈ Finset.range 3, columnContractions 4 4 (4 + j)) = 26 ∧
    (∑ k ∈ Finset.Ico 7 16, columnContractions 4 4 k) = 36 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using columnPop_peak (d := 4) (by omega)
  · rw [totalContractions_symm]; norm_num
  · rw [contractions_phase1]
  · simpa using contractions_phase2 (d := 4) (by omega)
  · simpa using contractions_phase3 (d := 4) (by omega)

/-! ### Appendix A.4 & Table V: Exact pre-reduction sizes on `mulSystem 4 4 143` -/

/-- Exact pre-reduction instance sizes on the constructed multiplication system `mulSystem 4 4 143`
(Appendix A.4 and Table `tab:app_summary`, pre-reduction column). -/
theorem worked_preRed_sizes :
    Fintype.card (MulVar 4 4) = 168 ∧
    (mulSystem 4 4 143).andClauses.length = 88 ∧
    (mulSystem 4 4 143).xorClauses.length = 72 ∧
    (mulSystem 4 4 143).pins.length = 16 ∧
    (mulSystem 4 4 143).totalConstraints = 176 ∧
    (mulSystem 4 4 143).toRawCNF.length = 552 ∧
    Fintype.card (IsingSpin (MulVar 4 4) (mulSystem 4 4 143).xorClauses.length) = 240 ∧
    (compileIsing (mulSystem 4 4 143)).interactionGraph.edgeFinset.card ≤ 696 ∧
    (compileIsing (mulSystem 4 4 143)).offset = 552 := by
  have hc := mulSystem_symm_counts 4 143
  have hv : preRedBoolVars 4 = 168 := by rw [preRedBoolVars_eq]; norm_num
  have ha : preRedAndClauses 4 = 88 := by rw [preRedAndClauses_eq]; norm_num
  have hx : preRedXorClauses 4 = 72 := by rw [preRedXorClauses_eq]; norm_num
  have hp : preRedPinConstraints 4 = 16 := by rw [preRedPinConstraints_eq]; norm_num
  have ht : preRedTotalConstraints 4 = 176 := by rw [preRedTotalConstraints_eq]; norm_num
  have hcnf : preRedRawCnfClauses 4 = 552 := by
    rw [preRedRawCnfClauses_eq_sum, ha, hx]
  have hisp : preRedIsingSpins 4 = 240 := by
    rw [preRedIsingSpins_eq_sum, hv, hx]
  have hicp : preRedRawIsingCouplings 4 = 696 := by
    rw [preRedRawIsingCouplings_eq_sum, ha, hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_mulVar_symm, hv]
  · rw [hc.1, ha]
  · rw [hc.2.1, hx]
  · rw [hc.2.2.1, hp]
  · rw [hc.2.2.2, ht]
  · rw [length_toRawCNF_mulSystem_symm, hcnf]
  · rw [card_isingSpin_mulSystem_symm, hisp]
  · exact (edgeCard_compileIsing_mulSystem_symm_le 4 143).trans_eq hicp
  · rw [offset_compileIsing_of_nonDegenerate (mulSystem_nonDegenerate 4 4 143), hc.1, hc.2.1, ha,
      hx]
    norm_num

/-! ### Appendix A.5: Preprocessing deductions and equivalence relations (`eq:app_equivs`) -/

/-- Every satisfying assignment of `mulSystem 4 4 143` decodes to the ordered factor pair `(11, 13)`
or `(13, 11)`. -/
theorem worked_exact_factor_pair {σ : MulVar 4 4 → Bool}
    (hsat : (mulSystem 4 4 143).Satisfies σ) :
    (bitsToNat (fun i ↦ σ (.pBit i)) = 11 ∧ bitsToNat (fun j ↦ σ (.qBit j)) = 13) ∨
    (bitsToNat (fun i ↦ σ (.pBit i)) = 13 ∧ bitsToNat (fun j ↦ σ (.qBit j)) = 11) := by
  have hmul := ((satisfies_mulSystem_iff (by norm_num : 143 < 2 ^ (4 * 4)) σ).mp hsat).1
  have hp_lt : bitsToNat (fun i ↦ σ (.pBit i)) < 2 ^ 4 := bitsToNat_lt _
  have hq_lt : bitsToNat (fun j ↦ σ (.qBit j)) < 2 ^ 4 := bitsToNat_lt _
  rcases prime_factorizations_in_box
    (p := 11) (q := 13) (n_p := 4) (n_q := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp_lt hq_lt (by simpa using hmul) with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- Every satisfying assignment of `mulSystem 4 4 143` satisfies all Appendix A.5 preprocessing
deductions (`subsec:app_preprocessing`, `eq:app_equivs`):
1. `p_0 = 1` and `q_0 = 1`,
2. `a_{0j} = q_j` and `a_{i0} = p_i` for all `i, j`,
3. `p_1 = ¬q_1` and `a_{11} = 0`,
4. `p_2 = ¬q_2`,
5. `p_3 = a_{30}` and `q_3 = a_{03}`. -/
theorem worked_preprocessing_deductions {σ : MulVar 4 4 → Bool}
    (hsat : (mulSystem 4 4 143).Satisfies σ) :
    (σ (.pBit 0) = true ∧ σ (.qBit 0) = true) ∧
    (∀ j : Fin 4, σ (.pp 0 j) = σ (.qBit j)) ∧
    (∀ i : Fin 4, σ (.pp i 0) = σ (.pBit i)) ∧
    (σ (.pBit 1) = !(σ (.qBit 1)) ∧ σ (.pp 1 1) = false) ∧
    (σ (.pBit 2) = !(σ (.qBit 2))) ∧
    (σ (.pBit 3) = σ (.pp 3 0) ∧ σ (.qBit 3) = σ (.pp 0 3)) := by
  have hpp : ∀ i j : Fin 4, σ (.pp i j) = (σ (.pBit i) && σ (.qBit j)) := by
    intro i j
    have hcl : (⟨.pBit i, .qBit j, .pp i j⟩ : AndClause (MulVar 4 4)) ∈
        (mulSystem 4 4 143).andClauses := by
      rw [mulSystem_andClauses]
      exact List.mem_append_left _ ((mem_ppAndClauses_iff 4 4 _).mpr ⟨i, j, rfl⟩)
    exact (AndClause.satisfies_iff _ _).mp
      (((ConstraintSystem.satisfies_iff _ _).mp hsat).1 _ hcl)
  have hbits : ∀ (k : Fin 4),
      (σ (.pBit k) = natToBits 4 11 k ∧ σ (.qBit k) = natToBits 4 13 k) ∨
      (σ (.pBit k) = natToBits 4 13 k ∧ σ (.qBit k) = natToBits 4 11 k) := by
    rcases worked_exact_factor_pair hsat with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · intro k
      left
      have hp' := congrFun (natToBits_bitsToNat (fun i ↦ σ (.pBit i))) k
      have hq' := congrFun (natToBits_bitsToNat (fun j ↦ σ (.qBit j))) k
      rw [hp] at hp'; rw [hq] at hq'
      exact ⟨hp'.symm, hq'.symm⟩
    · intro k
      right
      have hp' := congrFun (natToBits_bitsToNat (fun i ↦ σ (.pBit i))) k
      have hq' := congrFun (natToBits_bitsToNat (fun j ↦ σ (.qBit j))) k
      rw [hp] at hp'; rw [hq] at hq'
      exact ⟨hp'.symm, hq'.symm⟩
  have h0 : σ (.pBit 0) = true ∧ σ (.qBit 0) = true := by
    rcases hbits 0 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> (rw [hp, hq]; simp only [natToBits_apply]; decide)
  have h1 : σ (.pBit 1) = !(σ (.qBit 1)) := by
    rcases hbits 1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> (rw [hp, hq]; simp only [natToBits_apply]; decide)
  have h2 : σ (.pBit 2) = !(σ (.qBit 2)) := by
    rcases hbits 2 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> (rw [hp, hq]; simp only [natToBits_apply]; decide)
  have hrow0 : ∀ j : Fin 4, σ (.pp 0 j) = σ (.qBit j) := fun j ↦ by
    rw [hpp 0 j, h0.1, Bool.true_and]
  have hcol0 : ∀ i : Fin 4, σ (.pp i 0) = σ (.pBit i) := fun i ↦ by
    rw [hpp i 0, h0.2, Bool.and_true]
  refine ⟨h0, hrow0, hcol0, ⟨h1, ?_⟩, h2, ⟨(hcol0 3).symm, (hrow0 3).symm⟩⟩
  rw [hpp 1 1, h1]
  cases σ (.qBit 1) <;> rfl

/-! ### Intended-domain non-vacuity instantiations of main CNF and Ising theorems -/

/-- Non-vacuity witness for symmetric distinct primes (`p = 11, q = 13, d = 4, N = 143`):
CNF satisfiability, CNF model count `= 2`, Ising ground-state degeneracy `= 2`, and exact
Ising spectral gap `Δ = 2`. -/
theorem worked_cnf_and_ising_symm_143 :
    ((mulSystem 4 4 143).toCNF).Satisfiable ∧
    ((mulSystem 4 4 143).toCNF).modelCount = 2 ∧
    (Finset.univ.filter fun s :
        IsingSpin (MulVar 4 4) (mulSystem 4 4 143).xorClauses.length → ℤˣ ↦
        (compilePinnedIsing (mulSystem 4 4 143)).eval s = 0).card = 2 ∧
    (∀ s, (compileIsing (mulSystem 4 4 143)).eval s ≠ 0 →
      2 ≤ (compileIsing (mulSystem 4 4 143)).eval s) ∧
    ∃ s, (compileIsing (mulSystem 4 4 143)).eval s = 2 := by
  have h143 : 11 * 13 = 143 := by norm_num
  refine ⟨?_, ?_, ?_, (ising_spectral_gap_exact (N := 143) (by omega)).1,
    (ising_spectral_gap_exact (N := 143) (by omega)).2⟩
  · rw [← h143]
    exact mulCNF_satisfiable (by norm_num) (by norm_num)
  · rw [← h143]
    exact mulCNF_modelCount_symm_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [← h143]
    exact ising_groundStates_card_symm_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for asymmetric primes (`p = 3, q = 5, n_p = 2, n_q = 3, N = 15`):
unique CNF solution (`modelCount = 1`) and unique Ising ground state (`card = 1`). -/
theorem worked_asymm_15 :
    ((mulSystem 2 3 15).toCNF).modelCount = 1 ∧
    (Finset.univ.filter fun s :
        IsingSpin (MulVar 2 3) (mulSystem 2 3 15).xorClauses.length → ℤˣ ↦
        (compilePinnedIsing (mulSystem 2 3 15)).eval s = 0).card = 1 := by
  have h15 : 3 * 5 = 15 := by norm_num
  rw [← h15]
  exact ⟨mulCNF_modelCount_asymm_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ising_groundStates_card_asymm_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for a prime square (`p = q = 7, d = 3, N = 49`):
unique CNF solution (`modelCount = 1`) and unique Ising ground state (`card = 1`). -/
theorem worked_sq_49 :
    ((mulSystem 3 3 49).toCNF).modelCount = 1 ∧
    (Finset.univ.filter fun s :
        IsingSpin (MulVar 3 3) (mulSystem 3 3 49).xorClauses.length → ℤˣ ↦
        (compilePinnedIsing (mulSystem 3 3 49)).eval s = 0).card = 1 := by
  have h49 : 7 * 7 = 49 := by norm_num
  rw [← h49]
  exact ⟨mulCNF_modelCount_sq_prime (by norm_num) (by norm_num) (by norm_num),
    ising_groundStates_card_sq_prime (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2604_09837
