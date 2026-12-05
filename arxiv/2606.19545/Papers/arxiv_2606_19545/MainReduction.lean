/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.Defs
public import Papers.arxiv_2606_19545.BasicLemmas
public import Papers.arxiv_2606_19545.GapMWCHardness
public import Papers.arxiv_2606_19545.BQPClosure
public import Papers.arxiv_2606_19545.GaussElim
public import Papers.arxiv_2606_19545.ColumnSample
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Main reduction from `λ-GapMWC` to `LPC` (Theorem 4.4 and Corollary 4.5)

This module assembles the deterministic polynomial-time reduction `lpcReduction` from
`λ-GapMWC` to `LPC` (`main.tex:385-662`) on top of `GaussElim` (Lemma 4.2) and `ColumnSample`
(Lemma 4.3), proving:

* **Theorem 4.4 (`thm:reduction-v2`, `main.tex:607-650`)**: `lpcReduction_polyTimeReducible`
  (explicit rational reduction with diagonal states and constant threshold lower bound) and
  `gapMWC_polyTimeReducible_LPC` (for every real `λ > 1`).
* **Corollary 4.5 (`coro:main`, `main.tex:654-661`)**: `lpc_in_BQP_implies_NP_subset_BQP`
  (`LPC ∈ PromiseBQP → NP ⊆ BQP`).
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset Matrix
open scoped BigOperators

/-! ### Part 4: Polynomial-time computability of the reduction, Theorem 4.4, and Corollary 4.5 -/

/-- Fixed `1`-qubit YES-instance of `LPC` (`|0⟩⟨0|`, `ε = 1 / 2`), used for trivial instances
`t ≥ m`. -/
abbrev trivialYesLPC : LPCInstance where
  circuit := { outQubits := 1, auxQubits := 0, gates := [] }
  eps := 1 / 2

/-- Fixed `1`-qubit NO-instance of `LPC` (`I / 2` via a 2-qubit Bell state, `ε = 1 / 2`), used for
degenerate malformed/empty inputs outside the promise. -/
abbrev trivialNoLPC : LPCInstance where
  circuit := { outQubits := 1, auxQubits := 1, gates := [(true, 0, []), (false, 1, [0])] }
  eps := 1 / 2

/-- The deterministic polynomial-time reduction `lpcReduction p₁ q₁` from `(p₁ / q₁)-GapMWC` to
`LPC` (`main.tex:385-443`). -/
def lpcReduction (p₁ q₁ : ℕ) (I : GapMWCInstance) : LPCInstance :=
  let basis := gaussElimRows I.cols I.entries
  if basis.length = 0 ∨ I.threshold = 0 then trivialNoLPC
  else if I.cols ≤ I.threshold then trivialYesLPC
  else
    let d := pow2Log p₁ q₁ I.cols
    let N := 2 ^ d
    let k := chooseK p₁ q₁ N I.threshold
    { circuit := columnSampleCircuit basis I.cols d k
      eps := redEps N I.threshold k }

private theorem trivialYesLPC_preparedState_eq :
    trivialYesLPC.circuit.preparedState = diagonalDensityMatrix (PMF.pure 0) := by
  ext a a'
  rw [StatePrepCircuit.preparedState_apply, diagonalDensityMatrix_apply]
  have hpure : trivialYesLPC.circuit.pureVec = ket (fun _ : Fin (1 + 0) => false) := by
    rw [StatePrepCircuit.pureVec_eq]
    simp [Circuit.run]
    rfl
  rw [hpure]
  have hcard : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim b Fin.elim0
  simp only [hcard, Finset.sum_singleton, ket_apply, apply_ite star, star_one, star_zero]
  have hcast (i : Fin 1) : Fin.castAdd 0 i = i := Fin.ext rfl
  by_cases ha : a = fun _ => false <;> by_cases ha' : a' = fun _ => false
  · subst ha; subst ha'
    have h0 : (fun _ : Fin 1 => boolToZMod2 false) = 0 := funext fun _ => boolToZMod2_false
    have h1 : (splitRegisterEquiv 1 0).symm (fun _ => false, Fin.elim0) = fun _ => false := by
      funext i; rw [← hcast i, splitRegisterEquiv_symm_castAdd]
    rw [ite_eq_left h1, ite_eq_left rfl, h0, PMF.pure_apply, ite_eq_left rfl]
    simp
  · subst ha
    have h1 : (splitRegisterEquiv 1 0).symm (a', Fin.elim0) ≠ fun _ => false := by
      intro h; apply ha'; funext i
      have hi := congrFun h (Fin.castAdd 0 i)
      simpa only [splitRegisterEquiv_symm_castAdd] using hi
    simp [h1, Ne.symm ha']
  · subst ha'
    have h1 : (splitRegisterEquiv 1 0).symm (a, Fin.elim0) ≠ fun _ => false := by
      intro h; apply ha; funext i
      have hi := congrFun h (Fin.castAdd 0 i)
      simpa only [splitRegisterEquiv_symm_castAdd] using hi
    simp [h1, ha]
  · have h1 : (splitRegisterEquiv 1 0).symm (a, Fin.elim0) ≠ fun _ => false := by
      intro h; apply ha; funext i
      have hi := congrFun h (Fin.castAdd 0 i)
      simpa only [splitRegisterEquiv_symm_castAdd] using hi
    have hne0 : (fun i : Fin 1 => boolToZMod2 (a i)) ≠ 0 := by
      intro h0; apply ha; funext i
      exact (boolToZMod2_eq_zero_iff (a i)).mp (congrFun h0 i)
    simp [h1, hne0, PMF.pure_apply]

private theorem trivialYesLPC_mem_yes : trivialYesLPC ∈ LPC.yes := by
  rw [mem_yes_LPC]
  refine ⟨(LPCInstance.wellFormed_iff _).mpr
      ⟨by rw [StatePrepCircuit.wellFormed_iff]; simp, by norm_num, by norm_num⟩,
    pauliZString (fun _ : Fin 1 => (1 : ZMod 2)), ?_, ?_⟩
  · intro h
    have h0 := (pauliZString_eq_identity_iff _).mp h
    exact one_ne_zero (congrFun h0 0)
  · rw [trivialYesLPC_preparedState_eq, diagonal_pauli_Z_expect]
    rw [Finset.sum_eq_single 0]
    · simp [PMF.pure_apply]; norm_num
    · intro v _ hv; simp [PMF.pure_apply, hv]
    · intro h; exact absurd (Finset.mem_univ _) h


section MainReductionPolyTime

attribute [local irreducible] encUnary encNat encBits encBool encPair encList encRat

theorem computableInPolyTime_lpcReduction (p₁ q₁ : ℕ) :
    ComputableInPolyTime (lpcReduction p₁ q₁) encGapMWCInstance encLPCInstance := by
  have hm := computableInPolyTime_GapMWCInstance_cols
  have hes := computableInPolyTime_GapMWCInstance_entries
  have ht := computableInPolyTime_GapMWCInstance_threshold
  have hbasis := (hm.prod hes).trans computableInPolyTime_gaussElimRows
  have hr := hbasis.trans (ComputableInPolyTime.length_list encBits)
  have hd := hm.trans (computableInPolyTime_pow2Log p₁ q₁)
  have hN := hm.trans (computableInPolyTime_twoPow_pow2Log p₁ q₁)
  have hk := (hN.prod ht).trans (computableInPolyTime_chooseK p₁ q₁)
  have haux := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk hd) hd
  have hhad := computableInPolyTime_hadamardCodes hr (ComputableInPolyTime.unary_mul' hk hd)
  have hcl := ((hbasis.prod hm).prod (hd.prod hk)).trans
    computableInPolyTime_columnSampleClassicalCodes
  have hgates := ComputableInPolyTime.listAppend' hhad hcl
  have hcirc := computableInPolyTime_StatePrepCircuit_mk hr haux hgates
  have heps := ((hN.prod ht).prod hk).trans computableInPolyTime_redEps
  have hmain := computableInPolyTime_LPCInstance_mk hcirc heps
  have hcond1 : ComputableInPolyTime
      (fun I : GapMWCInstance =>
        decide ((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0))
      encGapMWCInstance encBool :=
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.binary_le' ht (ComputableInPolyTime.const 0))).of_enc_eq fun I =>
      congrArg encBool (by
        by_cases h1 : (gaussElimRows I.cols I.entries).length = 0 <;>
          by_cases h2 : I.threshold = 0 <;> simp [h1, h2])
  have hcond2 : ComputableInPolyTime
      (fun I : GapMWCInstance => decide (I.cols ≤ I.threshold))
      encGapMWCInstance encBool :=
    ComputableInPolyTime.binary_le' (hm.trans ComputableInPolyTime.unary_to_binary) ht
  exact (ComputableInPolyTime.ite' hcond1 (ComputableInPolyTime.const trivialNoLPC)
    (ComputableInPolyTime.ite' hcond2 (ComputableInPolyTime.const trivialYesLPC) hmain)).of_enc_eq
    fun I => congrArg encLPCInstance (by
      unfold lpcReduction
      by_cases h1 : (gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0
      · simp
      · by_cases h2 : I.cols ≤ I.threshold <;> simp [h2])

end MainReductionPolyTime

theorem lpcReduction_eq_columnSample {p₁ q₁ : ℕ} {I : GapMWCInstance}
    (h1 : ¬((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0))
    (h2 : ¬(I.cols ≤ I.threshold)) :
    lpcReduction p₁ q₁ I =
      { circuit := columnSampleCircuit (gaussElimRows I.cols I.entries) I.cols
          (pow2Log p₁ q₁ I.cols) (chooseK p₁ q₁ (2 ^ pow2Log p₁ q₁ I.cols) I.threshold)
        eps := redEps (2 ^ pow2Log p₁ q₁ I.cols) I.threshold
          (chooseK p₁ q₁ (2 ^ pow2Log p₁ q₁ I.cols) I.threshold) } := by
  unfold lpcReduction
  rw [ite_eq_right h1, ite_eq_right h2]

/-- **Theorem 4.4 (explicit rational reduction, `thm:reduction-v2`, `main.tex:607-650`)**: For any
rational `λ = p₁ / q₁ > 1`, `lpcReduction p₁ q₁` is a deterministic polynomial-time reduction from
`λ-GapMWC` to `LPC` whose produced instances have threshold bounded below by the constant
`min (1 / 2) (exp(-λ ln 2 / (λ - 1)² - 1 / (λ - 1))) > 0` and prepare diagonal states. -/
theorem lpcReduction_polyTimeReducible {p₁ q₁ : ℕ} (hq : 0 < q₁) (hgt : q₁ < p₁) :
    let lam : ℝ := (p₁ : ℝ) / (q₁ : ℝ)
    let ε₀ : ℝ := min (1 / 2) (Real.exp (-(lam * Real.log 2 / (lam - 1) ^ 2) - 1 / (lam - 1)))
    PromiseProblem.PolyTimeReducible encGapMWCInstance encLPCInstance (GapMWC lam) LPC ∧
      (∀ I ∈ (GapMWC lam).yes, lpcReduction p₁ q₁ I ∈ LPC.yes) ∧
      (∀ I ∈ (GapMWC lam).no, lpcReduction p₁ q₁ I ∈ LPC.no) ∧
      (∀ I, I ∈ (GapMWC lam).yes ∨ I ∈ (GapMWC lam).no →
        ε₀ ≤ ((lpcReduction p₁ q₁ I).eps : ℝ) ∧
        ∃ μ : PMF (Fin (lpcReduction p₁ q₁ I).circuit.outQubits → ZMod 2),
          (lpcReduction p₁ q₁ I).circuit.preparedState = diagonalDensityMatrix μ) := by
  intro lam ε₀
  have hlam : (1 : ℝ) < lam := by
    dsimp only [lam]
    rw [one_lt_div (by exact_mod_cast hq : (0 : ℝ) < q₁)]
    exact_mod_cast hgt
  have hbasis_pos : ∀ I : GapMWCInstance, I.WellFormed → I.code ≠ ⊥ →
      0 < (gaussElimRows I.cols I.entries).length := by
    intro I hwf hne
    by_contra h0
    have hlen : (gaussElimRows I.cols I.entries).length = 0 := by omega
    apply hne
    rw [← gaussElimRows_code_eq I (I.wellFormed_iff.mp hwf).1]
    ext v
    simp only [Matrix.generatedBy_def, LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, rfl⟩
      have hx0 : x = 0 := funext fun i => absurd i.isLt (by omega)
      simp [hx0]
    · rintro rfl; exact ⟨0, by simp⟩
  have h_yes : ∀ I ∈ (GapMWC lam).yes, lpcReduction p₁ q₁ I ∈ LPC.yes := by
    intro I hI
    rw [mem_yes_GapMWC] at hI
    obtain ⟨hwf, hne, hmin⟩ := hI
    have hwf' := I.wellFormed_iff.mp hwf
    have hpos_r := hbasis_pos I hwf hne
    have ht1 : 1 ≤ I.threshold := hwf'.2.2
    unfold lpcReduction
    have hnot1 : ¬((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0) := by omega
    rw [ite_eq_right hnot1]
    by_cases htm : I.cols ≤ I.threshold
    · rw [ite_eq_left htm]
      exact trivialYesLPC_mem_yes
    · rw [ite_eq_right htm]
      let basis := gaussElimRows I.cols I.entries
      let G := rowsToMatrix I.cols basis
      let d := pow2Log p₁ q₁ I.cols
      let N := 2 ^ d
      let k := chooseK p₁ q₁ N I.threshold
      have htm' : I.threshold < I.cols := by omega
      have hN_gt : 2 * lam * (I.cols : ℝ) < (N : ℝ) := two_pow_pow2Log_gt hq
      have hmN : I.cols ≤ N := by
        have : (I.cols : ℝ) < (N : ℝ) := by
          have : (0 : ℝ) < (I.cols : ℝ) := by exact_mod_cast (show 0 < I.cols by omega)
          nlinarith
        exact_mod_cast this.le
      have h2t_lt_N : 2 * I.threshold < N := by
        have : (2 : ℝ) * (I.threshold : ℝ) < (N : ℝ) := by
          have : (I.threshold : ℝ) < (I.cols : ℝ) := by exact_mod_cast htm'
          nlinarith
        exact_mod_cast this
      have hwf_out : (LPCInstance.mk (columnSampleCircuit basis I.cols d k)
          (redEps N I.threshold k)).WellFormed := by
        rw [LPCInstance.wellFormed_iff]
        refine ⟨wellFormed_columnSampleCircuit (pow2Log_pos p₁ q₁ I.cols), ?_, ?_⟩
        · dsimp only
          rw [redEps_eq]
          have hnum : (0 : ℚ) < ((N - 2 * I.threshold : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 0 < N - 2 * I.threshold)
          have hden : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by positivity : 0 < N)
          exact pow_pos (div_pos hnum hden) k
        · dsimp only
          rw [redEps_eq]
          have hle1 : ((N - 2 * I.threshold : ℕ) : ℚ) / (N : ℚ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by positivity : 0 < N) : (0 : ℚ) < N)]
            exact_mod_cast Nat.sub_le N (2 * I.threshold)
          exact pow_le_one₀ (by positivity) hle1
      -- Pick a minimum-weight nonzero codeword `x ᵥ* G` in `G.generatedBy = I.code`.
      obtain ⟨c, hc_mem, hc_ne, hc_wt⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist (E := I.code.toAddSubgroup) (by
          intro hbot; apply hne; ext v; simpa using congrArg (v ∈ ·) hbot)
      have hc_in_G : c ∈ G.generatedBy := by rwa [gaussElimRows_code_eq I hwf'.1]
      rw [Matrix.generatedBy_def, LinearMap.mem_range] at hc_in_G
      obtain ⟨x, rfl⟩ := hc_in_G
      have hx_ne : x ≠ 0 := fun h0 => hc_ne (by simp [h0])
      rw [mem_yes_LPC]
      refine ⟨hwf_out, pauliZString x,
        fun hId => hx_ne ((pauliZString_eq_identity_iff x).mp hId), ?_⟩
      · rw [columnSampleCircuit_preparedState_eq (pow2Log_pos p₁ q₁ I.cols) hmN,
          lem_key_identity_Z hmN G x]
        simp only [Complex.norm_real, Real.norm_eq_abs]
        have hwt_le : hammingNorm (x ᵥ* G) ≤ I.threshold := by
          rw [Matrix.vecMulLinear_apply] at hc_wt
          rw [GapMWCInstance.minDist_eq] at hmin
          exact hc_wt.le.trans hmin
        have hbase_nn : 0 ≤ 1 - 2 * (I.threshold : ℝ) / (N : ℝ) := by
          have : (2 : ℝ) * (I.threshold : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2t_lt_N.le
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          rw [sub_nonneg, div_le_one hNpos]
          exact this
        have hbase_le : 1 - 2 * (I.threshold : ℝ) / (N : ℝ) ≤
            1 - 2 * (hammingNorm (x ᵥ* G) : ℝ) / (N : ℝ) := by
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          have hwt_r : (hammingNorm (x ᵥ* G) : ℝ) ≤ (I.threshold : ℝ) := by exact_mod_cast hwt_le
          have hmul_le := mul_le_mul_of_nonneg_left hwt_r (by norm_num : (0 : ℝ) ≤ 2)
          have := div_le_div_of_nonneg_right hmul_le hNpos.le
          linarith
        have hpow_ge : (1 - 2 * (I.threshold : ℝ) / (N : ℝ)) ^ k ≤
            (1 - 2 * (hammingNorm (x ᵥ* G) : ℝ) / (N : ℝ)) ^ k :=
          pow_le_pow_left₀ hbase_nn hbase_le k
        have heps_eq : ((redEps N I.threshold k : ℚ) : ℝ) =
            (1 - 2 * (I.threshold : ℝ) / (N : ℝ)) ^ k := by
          rw [redEps_eq]
          push_cast [Nat.cast_sub h2t_lt_N.le]
          have hNne : (N : ℝ) ≠ 0 := by positivity
          congr 1; field_simp [hNne]
        rw [heps_eq, abs_of_nonneg (le_trans (pow_nonneg hbase_nn k) hpow_ge)]
        exact hpow_ge
  have h_no : ∀ I ∈ (GapMWC lam).no, lpcReduction p₁ q₁ I ∈ LPC.no := by
    intro I hI
    rw [mem_no_GapMWC] at hI
    obtain ⟨hwf, hne, _, hgt_min⟩ := hI
    have hwf' := I.wellFormed_iff.mp hwf
    have hpos_r := hbasis_pos I hwf hne
    have ht1 : 1 ≤ I.threshold := hwf'.2.2
    have hmin_le : I.minDist ≤ I.cols := I.minDist_le_cols hne
    have htm' : I.threshold < I.cols := by
      have h1 : (I.threshold : ℝ) < (I.minDist : ℝ) := by
        have ht_pos : (0 : ℝ) < (I.threshold : ℝ) := by exact_mod_cast ht1
        nlinarith
      have h2 : (I.minDist : ℝ) ≤ (I.cols : ℝ) := by exact_mod_cast hmin_le
      exact_mod_cast lt_of_lt_of_le h1 h2
    unfold lpcReduction
    have hnot1 : ¬((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0) := by omega
    have hnot2 : ¬(I.cols ≤ I.threshold) := by omega
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    let basis := gaussElimRows I.cols I.entries
    let G := rowsToMatrix I.cols basis
    let d := pow2Log p₁ q₁ I.cols
    let N := 2 ^ d
    let k := chooseK p₁ q₁ N I.threshold
    have hN_gt : 2 * lam * (I.cols : ℝ) < (N : ℝ) := two_pow_pow2Log_gt hq
    have hmN : I.cols ≤ N := by
      have : (I.cols : ℝ) < (N : ℝ) := by
        have : (0 : ℝ) < (I.cols : ℝ) := by exact_mod_cast (show 0 < I.cols by omega)
        nlinarith
      exact_mod_cast this.le
    have h2t_lt_N : 2 * I.threshold < N := by
      have : (2 : ℝ) * (I.threshold : ℝ) < (N : ℝ) := by
        have : (I.threshold : ℝ) < (I.cols : ℝ) := by exact_mod_cast htm'
        nlinarith
      exact_mod_cast this
    have hwf_out : (LPCInstance.mk (columnSampleCircuit basis I.cols d k)
        (redEps N I.threshold k)).WellFormed := by
      rw [LPCInstance.wellFormed_iff]
      refine ⟨wellFormed_columnSampleCircuit (pow2Log_pos p₁ q₁ I.cols), ?_, ?_⟩
      · dsimp only
        rw [redEps_eq]
        have hnum : (0 : ℚ) < ((N - 2 * I.threshold : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < N - 2 * I.threshold)
        have hden : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by positivity : 0 < N)
        exact pow_pos (div_pos hnum hden) k
      · dsimp only
        rw [redEps_eq]
        have hle1 : ((N - 2 * I.threshold : ℕ) : ℚ) / (N : ℚ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (by positivity : 0 < N) : (0 : ℚ) < N)]
          exact_mod_cast Nat.sub_le N (2 * I.threshold)
        exact pow_le_one₀ (by positivity) hle1
    have heps_eq : ((redEps N I.threshold k : ℚ) : ℝ) =
        (1 - 2 * (I.threshold : ℝ) / (N : ℝ)) ^ k := by
      rw [redEps_eq]
      push_cast [Nat.cast_sub h2t_lt_N.le]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      congr 1; field_simp [hNne]
    rw [mem_no_LPC]
    refine ⟨hwf_out, fun P hP => ?_⟩
    rw [columnSampleCircuit_preparedState_eq (pow2Log_pos p₁ q₁ I.cols) hmN]
    by_cases hXY : ∃ i : Fin basis.length, P i = .X ∨ P i = .Y
    · rw [lem_key_identity_XY G hXY, norm_zero]
      have hpos : (0 : ℝ) < ((redEps N I.threshold k : ℚ) : ℝ) := by
        exact_mod_cast ((LPCInstance.wellFormed_iff _).mp hwf_out).2.1
      linarith
    · push Not at hXY
      let x : Fin basis.length → ZMod 2 := fun i => if P i = .I then 0 else 1
      have hP_eq : P = pauliZString x := by
        funext i
        rcases hXY i with ⟨hX, hY⟩
        simp only [pauliZString_apply, x]
        cases hPi : P i <;> simp [hPi] at hX hY ⊢
      have hx_ne : x ≠ 0 := by
        intro hx0
        apply hP
        rw [hP_eq, hx0]
        funext i; simp [pauliZString_apply, pauliIdentity_apply]
      have hcw_ne : x ᵥ* G ≠ 0 := fun h0 => hx_ne (gaussElimRows_fullRowRank I.cols I.entries h0)
      have hcw_mem : x ᵥ* G ∈ (I.code : Set (Fin I.cols → ZMod 2)) := by
        rw [← gaussElimRows_code_eq I hwf'.1]
        change x ᵥ* G ∈ G.generatedBy
        rw [Matrix.generatedBy_def, LinearMap.mem_range]
        exact ⟨x, rfl⟩
      have hmin_le_wt : I.minDist ≤ hammingNorm (x ᵥ* G) := by
        have h0 : (0 : Fin I.cols → ZMod 2) ∈ (I.code : Set (Fin I.cols → ZMod 2)) :=
          I.code.zero_mem
        simpa [GapMWCInstance.minDist_eq, hammingDist_zero_right] using
          Set.hammingMinDist_le hcw_mem h0 hcw_ne
      have hwt_gt : lam * (I.threshold : ℝ) < (hammingNorm (x ᵥ* G) : ℝ) :=
        lt_of_lt_of_le hgt_min (by exact_mod_cast hmin_le_wt)
      have hwt_le_m : hammingNorm (x ᵥ* G) ≤ I.cols :=
        (hammingNorm_le_card_fintype (x := x ᵥ* G)).trans_eq (Fintype.card_fin I.cols)
      have hval_nn : 0 ≤ 1 - 2 * (hammingNorm (x ᵥ* G) : ℝ) / (N : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have h1 : (2 : ℝ) * (hammingNorm (x ᵥ* G) : ℝ) ≤ (N : ℝ) := by
          have : (hammingNorm (x ᵥ* G) : ℝ) ≤ (I.cols : ℝ) := by exact_mod_cast hwt_le_m
          have : (0 : ℝ) < (I.cols : ℝ) := by exact_mod_cast (show 0 < I.cols by omega)
          nlinarith
        rw [sub_nonneg, div_le_one hNpos]
        exact h1
      have hval_lt : 1 - 2 * (hammingNorm (x ᵥ* G) : ℝ) / (N : ℝ) <
          1 - 2 * lam * (I.threshold : ℝ) / (N : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have := div_lt_div_of_pos_right (by linarith : 2 * lam * (I.threshold : ℝ) <
          2 * (hammingNorm (x ᵥ* G) : ℝ)) hNpos
        linarith
      rw [hP_eq, lem_key_identity_Z hmN G x]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (pow_nonneg hval_nn k), heps_eq]
      have hpow1 : (1 - 2 * (hammingNorm (x ᵥ* G) : ℝ) / (N : ℝ)) ^ k ≤
          (1 - 2 * lam * (I.threshold : ℝ) / (N : ℝ)) ^ k :=
        pow_le_pow_left₀ hval_nn hval_lt.le k
      have hk_eq := chooseK_eq_ceil hq hgt ht1 htm' hN_gt
      have hpow2 : (1 - 2 * lam * (I.threshold : ℝ) / (N : ℝ)) ^ k ≤
          (1 - 2 * (I.threshold : ℝ) / (N : ℝ)) ^ k / 2 := by
        obtain ⟨_, hab, hb1, _, _, _⟩ := lem_poly_v2_bounds hlam ht1 htm' hN_gt
        have h1a : 0 < 1 - 2 * (I.threshold : ℝ) / (N : ℝ) := by linarith
        have h1b : 0 < 1 - 2 * lam * (I.threshold : ℝ) / (N : ℝ) := by linarith
        have hlog_pos : 0 < Real.log ((1 - 2 * (I.threshold : ℝ) / (N : ℝ)) /
            (1 - 2 * lam * (I.threshold : ℝ) / (N : ℝ))) :=
          Real.log_pos (by rw [one_lt_div h1b]; linarith)
        have hceil : Real.log 2 / Real.log ((1 - 2 * (I.threshold : ℝ) / (N : ℝ)) /
            (1 - 2 * lam * (I.threshold : ℝ) / (N : ℝ))) ≤ (k : ℝ) := by
          rw [show k = _ from hk_eq]
          exact Nat.le_ceil _
        have hlog : Real.log 2 ≤ Real.log (((1 - 2 * (I.threshold : ℝ) / (N : ℝ)) /
            (1 - 2 * lam * (I.threshold : ℝ) / (N : ℝ))) ^ k) := by
          rw [Real.log_pow]
          exact (div_le_iff₀ hlog_pos).mp hceil
        have hexp := Real.exp_le_exp.mpr hlog
        rw [Real.exp_log (by norm_num), Real.exp_log (pow_pos (div_pos h1a h1b) k), div_pow,
          le_div_iff₀ (pow_pos h1b k)] at hexp
        linarith
      exact le_trans hpow1 hpow2
  refine ⟨⟨lpcReduction p₁ q₁, computableInPolyTime_lpcReduction p₁ q₁, h_yes, h_no⟩,
    h_yes, h_no, fun I hI => ?_⟩
  have ⟨hwf, hne⟩ : I.WellFormed ∧ I.code ≠ ⊥ := by
    rcases hI with hI | hI
    · rw [mem_yes_GapMWC] at hI; exact ⟨hI.1, hI.2.1⟩
    · rw [mem_no_GapMWC] at hI; exact ⟨hI.1, hI.2.1⟩
  have hpos_r := hbasis_pos I hwf hne
  have ht1 : 1 ≤ I.threshold := (I.wellFormed_iff.mp hwf).2.2
  have hnot1 : ¬((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0) := by omega
  by_cases htm : I.cols ≤ I.threshold
  · have hred : lpcReduction p₁ q₁ I = trivialYesLPC := by
      unfold lpcReduction; rw [ite_eq_right hnot1, ite_eq_left htm]
    rw [hred]
    exact ⟨by simp [ε₀], PMF.pure 0, trivialYesLPC_preparedState_eq⟩
  · have htm' : I.threshold < I.cols := by omega
    have hN_gt : 2 * lam * (I.cols : ℝ) < ((2 ^ pow2Log p₁ q₁ I.cols : ℕ) : ℝ) :=
      two_pow_pow2Log_gt hq
    have hmN : I.cols ≤ 2 ^ pow2Log p₁ q₁ I.cols := by
      have : (I.cols : ℝ) < ((2 ^ pow2Log p₁ q₁ I.cols : ℕ) : ℝ) := by
        have : (0 : ℝ) < (I.cols : ℝ) := by exact_mod_cast (show 0 < I.cols by omega)
        nlinarith
      exact_mod_cast this.le
    have h2t_lt_N : 2 * I.threshold < 2 ^ pow2Log p₁ q₁ I.cols := by
      have : (2 : ℝ) * (I.threshold : ℝ) < ((2 ^ pow2Log p₁ q₁ I.cols : ℕ) : ℝ) := by
        have : (I.threshold : ℝ) < (I.cols : ℝ) := by exact_mod_cast htm'
        nlinarith
      exact_mod_cast this
    have hred : lpcReduction p₁ q₁ I =
        { circuit := columnSampleCircuit (gaussElimRows I.cols I.entries) I.cols
            (pow2Log p₁ q₁ I.cols) (chooseK p₁ q₁ (2 ^ pow2Log p₁ q₁ I.cols) I.threshold)
          eps := redEps (2 ^ pow2Log p₁ q₁ I.cols) I.threshold
            (chooseK p₁ q₁ (2 ^ pow2Log p₁ q₁ I.cols) I.threshold) } := by
      unfold lpcReduction; rw [ite_eq_right hnot1, ite_eq_right htm]
    rw [hred]
    refine ⟨?_, columnSamplePMF (rowsToMatrix I.cols (gaussElimRows I.cols I.entries))
        (pow2Log p₁ q₁ I.cols) (chooseK p₁ q₁ (2 ^ pow2Log p₁ q₁ I.cols) I.threshold),
      columnSampleCircuit_preparedState_eq (pow2Log_pos p₁ q₁ I.cols) hmN⟩
    have heps_eq : ((redEps (2 ^ pow2Log p₁ q₁ I.cols) I.threshold
        (chooseK p₁ q₁ (2 ^ pow2Log p₁ q₁ I.cols) I.threshold) : ℚ) : ℝ) =
        (1 - 2 * (I.threshold : ℝ) / ((2 ^ pow2Log p₁ q₁ I.cols : ℕ) : ℝ)) ^
          (chooseK p₁ q₁ (2 ^ pow2Log p₁ q₁ I.cols) I.threshold) := by
      rw [redEps_eq]
      push_cast [Nat.cast_sub h2t_lt_N.le]
      have hNne : ((2 ^ pow2Log p₁ q₁ I.cols : ℕ) : ℝ) ≠ 0 := by positivity
      congr 1; field_simp [hNne]
    rw [heps_eq, chooseK_eq_ceil hq hgt ht1 htm' hN_gt]
    exact le_trans (min_le_right _ _) (lem_poly_v2_bounds hlam ht1 htm' hN_gt).2.2.2.2.2

/-- **Theorem 4.4 (`thm:reduction-v2`, `main.tex:607-611`)**: For every real `λ > 1`, there is a
deterministic polynomial-time reduction from `λ-GapMWC` to `LPC`. -/
theorem gapMWC_polyTimeReducible_LPC {lam : ℝ} (hlam : 1 < lam) :
    PromiseProblem.PolyTimeReducible encGapMWCInstance encLPCInstance (GapMWC lam) LPC := by
  obtain ⟨r, hr1, hrlam⟩ := exists_rat_btwn hlam
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast this
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hden_pos : 0 < r.den := r.pos
  have hnum_cast : ((r.num.natAbs : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have hgt : r.den < r.num.natAbs := by
    have h1 : (r.den : ℝ) < (r.num : ℝ) := by
      have hr' : (1 : ℝ) < (r.num : ℝ) / (r.den : ℝ) := by rwa [← Rat.cast_def]
      rwa [one_lt_div (by exact_mod_cast hden_pos : (0 : ℝ) < r.den)] at hr'
    have h3 : (r.den : ℝ) < ((r.num.natAbs : ℕ) : ℝ) := by linarith
    exact_mod_cast h3
  have hr_eq : ((r.num.natAbs : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
    rw [Rat.cast_def, hnum_cast]
  have hred := (lpcReduction_polyTimeReducible (p₁ := r.num.natAbs) (q₁ := r.den)
    hden_pos hgt).1
  rw [hr_eq] at hred
  obtain ⟨f, hf_poly, hf_yes, hf_no⟩ := hred
  refine ⟨f, hf_poly, fun {I} hI => hf_yes (by rw [mem_yes_GapMWC] at hI ⊢; exact hI),
    fun {I} hI => hf_no ?_⟩
  rw [mem_no_GapMWC] at hI ⊢
  obtain ⟨hwf, hne, _, hgt_min⟩ := hI
  have ht_pos : (0 : ℝ) < (I.threshold : ℝ) := by
    exact_mod_cast (I.wellFormed_iff.mp hwf).2.2
  exact ⟨hwf, hne, hr1, by nlinarith⟩

/-- **Corollary 4.5 (`coro:main`, `main.tex:654-661`)**: If `LPC ∈ PromiseBQP`, then
`NP ⊆ BQP`. -/
theorem lpc_in_BQP_implies_NP_subset_BQP
    (hBQP : LPC ∈ PromiseBQP encLPCInstance)
    {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ BQP enc :=
  coro_hardness_of_code
    (promise_polyTimeReducible_mem_PromiseBQP
      (gapMWC_polyTimeReducible_LPC (by norm_num : (1 : ℝ) < 9 / 8)) hBQP) enc

end Papers.arxiv_2606_19545
