module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.TruncParallelRepTest
public import Papers.arxiv_2601_03243.TruncParallelRepDist
import Papers.arxiv_2601_03243.CleanCombinators
import Papers.arxiv_2601_03243.ExactQAC
import Papers.arxiv_2601_03243.SymmetricAC0
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Parallel Repetition (`thm:parallel_rep_trunc`)

Formalizes Theorem `thm:parallel_rep_trunc` of `arXiv:2601.03243` (§C.1) by constructing the
state-preparation circuit for $|\rho_x\rangle$ and composing it with the parallel $W$-test from
`TruncParallelRepTest` and the $\ell_2$ distance bound from `TruncParallelRepDist`.

## Main results

* `Papers.arxiv_2601_03243.parallel_rep_trunc_exp`: quantitative exponential-tail version.
* `Papers.arxiv_2601_03243.thm_parallel_rep_trunc`: Theorem `thm:parallel_rep_trunc`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Theorem `thm:parallel_rep_trunc`: Preparing $|\rho_x\rangle$ and Composing with the Test -/

/-- Clean exact `QAC^0` circuits for `truncParity t m` when `t ≤ C * (log₂ m + 1)^c`. -/
private theorem clean_truncParity_polylog (c C : ℕ) (hc : 1 ≤ c) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (m t : ℕ), 2 ≤ m → t ≤ C * (Nat.log 2 m + 1) ^ c →
        ∃ (a : ℕ) (Uf : LayeredCircuit (m + a + 1)),
          Uf.IsOver QACGateSet ∧ Uf.depth ≤ D ∧ Uf.size ≤ s m ∧
          CleanComputes Uf (truncParity t m) := by
  obtain ⟨dEX, sEX, hsEX_poly, hEX⟩ := clean_exactWeight_polylog c C
  let dFan : ℕ := c + C + 2
  obtain ⟨dF, sF, hsF_poly, hF⟩ := cor_poly_log_fan dFan (by omega)
  have hlog_poly : PolynomiallyBounded (fun m => Nat.log 2 m + 1) :=
    polynomiallyBounded_iff_le.mpr ⟨1, 1, fun m => by
      simp only [one_mul, pow_one]; exact Nat.succ_le_succ (Nat.log_le_self 2 m)⟩
  let B (m : ℕ) : ℕ := C * (Nat.log 2 m + 1) ^ c + 1
  have hB_poly : PolynomiallyBounded B :=
    ((PolynomiallyBounded.const C).mul (hlog_poly.pow c)).add (PolynomiallyBounded.const 1)
  let sTop (m : ℕ) : ℕ :=
    m + m * B m + 3 * m * sF m + 3 * B m * sEX m + 3 * B m + 4
  have hsTop_poly : PolynomiallyBounded sTop :=
    ((((PolynomiallyBounded.id.add (PolynomiallyBounded.id.mul hB_poly)).add
      (((PolynomiallyBounded.const 3).mul PolynomiallyBounded.id).mul hsF_poly)).add
      (((PolynomiallyBounded.const 3).mul hB_poly).mul hsEX_poly)).add
      ((PolynomiallyBounded.const 3).mul hB_poly)).add (PolynomiallyBounded.const 4)
  refine ⟨2 * (dF + dEX) + 3, sTop, hsTop_poly, fun m t hm ht => ?_⟩
  let oddList : List ℕ := (List.range (t + 1)).filter fun k => k % 2 == 1
  let L := oddList.length
  have hL_le : L ≤ t + 1 := (List.length_filter_le _ _).trans (by simp)
  have hL_B : L ≤ B m := by dsimp only [B]; omega
  -- Fanout of degree `L - 1 ≤ (log₂ m + 1)^dFan`:
  have hL_pow : L - 1 ≤ (Nat.log 2 m + 1) ^ dFan := by
    have hlog2 : 2 ≤ Nat.log 2 m + 1 := by
      have : 1 ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
      omega
    have hC_pow : C + 1 ≤ 2 ^ (C + 1) := (Nat.lt_two_pow_self (n := C + 1)).le
    have hC_log : C + 1 ≤ (Nat.log 2 m + 1) ^ (C + 1) :=
      hC_pow.trans (Nat.pow_le_pow_left hlog2 (C + 1))
    have h1 : (C + 1) * (Nat.log 2 m + 1) ^ c ≤
        (Nat.log 2 m + 1) ^ (C + 1) * (Nat.log 2 m + 1) ^ c :=
      Nat.mul_le_mul_right _ hC_log
    rw [← pow_add] at h1
    have h2 : (Nat.log 2 m + 1) ^ (C + 1 + c) ≤ (Nat.log 2 m + 1) ^ dFan :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [dFan]; omega)
    have h3 : L - 1 ≤ (C + 1) * (Nat.log 2 m + 1) ^ c := by
      have hpos : 1 ≤ (Nat.log 2 m + 1) ^ c := Nat.pow_pos (Nat.succ_pos _)
      rw [add_mul, one_mul]; omega
    exact h3.trans (h1.trans h2)
  obtain ⟨aF, F, hFB, hFd, hFsz, hFclean⟩ := hF m (L - 1) hL_pow
  -- Clean exact-weight circuits for every `k ∈ oddList`:
  have hChild_ex : ∀ j : Fin L,
      ∃ (a : ℕ) (Circ : LayeredCircuit (m + a + 1)),
        Circ.IsOver QACGateSet ∧ Circ.depth ≤ dEX ∧ Circ.size ≤ sEX m ∧
        CleanComputes Circ (exactWeightFn m (oddList[j.1]'j.2)) := by
    intro j
    have hmem := List.getElem_mem j.2
    rw [List.mem_filter, List.mem_range] at hmem
    exact hEX m (oddList[j.1]'j.2) (Or.inl (by omega))
  choose aCh CCh hChB hChd hChsz hChClean using hChild_ex
  obtain ⟨aTot, Uf, hUfB, hUfd, hUfg, haTot_eq, hUfClean⟩ :=
    clean_or_of_clean_family CCh hChB hChClean F hFB hFclean
  refine ⟨aTot, Uf, hUfB, ?_, ?_, ?_⟩
  · have hsup : Finset.univ.sup (fun j : Fin L => (CCh j).depth) ≤ dEX :=
      Finset.sup_le fun j _ => hChd j
    omega
  · have hsum_a : ∑ j : Fin L, aCh j ≤ L * sEX m := by
      calc ∑ j : Fin L, aCh j ≤ ∑ _j : Fin L, sEX m :=
            Finset.sum_le_sum fun j _ => by
              have := hChsz j; rw [LayeredCircuit.size_eq_gateCount_add] at this; omega
        _ = L * sEX m := by simp
    have hsum_g : ∑ j : Fin L, (CCh j).gateCount ≤ L * sEX m := by
      calc ∑ j : Fin L, (CCh j).gateCount ≤ ∑ _j : Fin L, sEX m :=
            Finset.sum_le_sum fun j _ => by
              have := hChsz j; rw [LayeredCircuit.size_eq_gateCount_add] at this; omega
        _ = L * sEX m := by simp
    have hFa : aF + F.gateCount ≤ sF m := by
      have := hFsz; rw [LayeredCircuit.size_eq_gateCount_add] at this; omega
    have hmL : m * (L - 1) ≤ m * B m := Nat.mul_le_mul_left m (by omega)
    have hmaF : m * aF + 2 * (m * F.gateCount) ≤ 3 * m * sF m := by
      have h1 : m * aF ≤ m * sF m := Nat.mul_le_mul_left m (by omega)
      have h2 : m * F.gateCount ≤ m * sF m := Nat.mul_le_mul_left m (by omega)
      have : 3 * m * sF m = m * sF m + 2 * (m * sF m) := by ring
      omega
    have hLEX : L * sEX m ≤ B m * sEX m := Nat.mul_le_mul_right (sEX m) hL_B
    have h2mF : 2 * m * F.gateCount = 2 * (m * F.gateCount) := by ring
    have h3B : 3 * B m * sEX m = 3 * (B m * sEX m) := by ring
    rw [LayeredCircuit.size_eq_gateCount_add]
    dsimp only [sTop]
    omega
  · have heq_fn : (fun y : BitString m =>
        decide (∃ j : Fin L, exactWeightFn m (oddList[j.1]'j.2) y = true)) = truncParity t m := by
      funext y
      simp only [truncParity_eq_and, parity_eq_odd_weight, exactWeightFn_eq_true_iff]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro ⟨j, hj⟩
        have hmem := List.getElem_mem j.2
        rw [List.mem_filter, List.mem_range] at hmem
        refine ⟨by omega, ?_⟩
        rw [hj]
        have hmod : oddList[j.1]'j.2 % 2 = 1 := by simpa using hmem.2
        exact Nat.odd_iff.mpr hmod
      · rintro ⟨hw_le, hodd⟩
        have hmem : weight y ∈ oddList := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨by omega, by simpa using Nat.odd_iff.mp hodd⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        exact ⟨⟨idx, hidx⟩, hget.symm⟩
    rwa [heq_fn] at hUfClean

/-- Wire layout helpers for `C_prep` (`n` input wires, `m * n` matrix wires, `m * aU` `U`-ancillas,
`n * aUf` `Uf`-ancillas, `n` parity-flag wires). -/
private def prepUEmb (n m aU aUf : ℕ) (j : Fin m) :
    Fin (n + aU) ↪ Fin (n + m * n + (m * aU + n * aUf + n)) :=
  ⟨fun s =>
    if hs : s.1 < n then ⟨n + j.1 * n + s.1, by have := tpr_mul_add_lt j.2 hs; omega⟩
    else ⟨n + m * n + j.1 * aU + (s.1 - n), by
      have := tpr_mul_add_lt j.2 (by omega : s.1 - n < aU); omega⟩,
   fun a b h => by
    have hv := congrArg Fin.val h; dsimp only at hv
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;> simp only [ha, hb, ↓reduceDIte] at hv
    · exact Fin.ext (by omega)
    · have := tpr_mul_add_lt j.2 ha; omega
    · have := tpr_mul_add_lt j.2 hb; omega
    · exact Fin.ext (by omega)⟩

private theorem prepUEmb_apply (n m aU aUf : ℕ) (j : Fin m) (s : Fin (n + aU)) :
    prepUEmb n m aU aUf j s =
      if hs : s.1 < n then ⟨n + j.1 * n + s.1, by have := tpr_mul_add_lt j.2 hs; omega⟩
      else ⟨n + m * n + j.1 * aU + (s.1 - n), by
        have := tpr_mul_add_lt j.2 (by omega : s.1 - n < aU); omega⟩ := rfl

private theorem prepUEmb_disj (n m aU aUf : ℕ) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂)
    (a b : Fin (n + aU)) : prepUEmb n m aU aUf j₁ a ≠ prepUEmb n m aU aUf j₂ b := by
  intro heq
  have hv := congrArg Fin.val heq; rw [prepUEmb_apply, prepUEmb_apply] at hv
  by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;> simp only [ha, hb, ↓reduceDIte] at hv
  · have h0 : j₁.1 * n + a.1 = j₂.1 * n + b.1 := by omega
    rw [mul_comm j₁.1 n, mul_comm j₂.1 n] at h0
    have hq := congrArg (· / n) h0
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at hq
    exact hj (Fin.ext hq)
  · have := tpr_mul_add_lt j₁.2 ha; omega
  · have := tpr_mul_add_lt j₂.2 hb; omega
  · have ha' : a.1 - n < aU := by omega
    have hb' : b.1 - n < aU := by omega
    have h0 : j₁.1 * aU + (a.1 - n) = j₂.1 * aU + (b.1 - n) := by omega
    rw [mul_comm j₁.1 aU, mul_comm j₂.1 aU] at h0
    have hq := congrArg (· / aU) h0
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] at hq
    exact hj (Fin.ext hq)

private def prepRowEmb (n m aU aUf : ℕ) (i : Fin n) :
    Fin (m + aUf + 1) ↪ Fin (n + m * n + (m * aU + n * aUf + n)) :=
  ⟨fun s =>
    if h1 : s.1 < m then ⟨n + s.1 * n + i.1, by have := tpr_mul_add_lt h1 i.2; omega⟩
    else if h2 : s.1 < m + aUf then ⟨n + m * n + m * aU + i.1 * aUf + (s.1 - m), by
      have := tpr_mul_add_lt i.2 (by omega : s.1 - m < aUf); omega⟩
    else ⟨n + m * n + m * aU + n * aUf + i.1, by omega⟩,
   fun a b h => by
    have hv := congrArg Fin.val h; dsimp only at hv
    have hn : 0 < n := Nat.zero_lt_of_lt i.2
    by_cases ha1 : a.1 < m <;> by_cases hb1 : b.1 < m
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn (by omega))
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      have := tpr_mul_add_lt ha1 i.2
      by_cases hb2 : b.1 < m + aUf <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      have := tpr_mul_add_lt hb1 i.2
      by_cases ha2 : a.1 < m + aUf <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      by_cases ha2 : a.1 < m + aUf <;> by_cases hb2 : b.1 < m + aUf <;>
        simp only [ha2, hb2, ↓reduceDIte] at hv
      · exact Fin.ext (by omega)
      · have := tpr_mul_add_lt i.2 (by omega : a.1 - m < aUf); omega
      · have := tpr_mul_add_lt i.2 (by omega : b.1 - m < aUf); omega
      · exact Fin.ext (by omega)⟩

private theorem prepRowEmb_apply (n m aU aUf : ℕ) (i : Fin n) (s : Fin (m + aUf + 1)) :
    prepRowEmb n m aU aUf i s =
      if h1 : s.1 < m then ⟨n + s.1 * n + i.1, by have := tpr_mul_add_lt h1 i.2; omega⟩
      else if h2 : s.1 < m + aUf then ⟨n + m * n + m * aU + i.1 * aUf + (s.1 - m), by
        have := tpr_mul_add_lt i.2 (by omega : s.1 - m < aUf); omega⟩
      else ⟨n + m * n + m * aU + n * aUf + i.1, by omega⟩ := rfl

private theorem prepRowEmb_disj (n m aU aUf : ℕ) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (a b : Fin (m + aUf + 1)) : prepRowEmb n m aU aUf i₁ a ≠ prepRowEmb n m aU aUf i₂ b := by
  intro heq
  have hv := congrArg Fin.val heq; rw [prepRowEmb_apply, prepRowEmb_apply] at hv
  by_cases ha1 : a.1 < m <;> by_cases hb1 : b.1 < m
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    have hmod := congrArg (· % n) (show a.1 * n + i₁.1 = b.1 * n + i₂.1 by omega)
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
    exact hi (Fin.ext hmod)
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    have := tpr_mul_add_lt ha1 i₁.2
    by_cases hb2 : b.1 < m + aUf <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    have := tpr_mul_add_lt hb1 i₂.2
    by_cases ha2 : a.1 < m + aUf <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    by_cases ha2 : a.1 < m + aUf <;> by_cases hb2 : b.1 < m + aUf <;>
      simp only [ha2, hb2, ↓reduceDIte] at hv
    · have ha' : a.1 - m < aUf := by omega
      have hb' : b.1 - m < aUf := by omega
      have h0 : i₁.1 * aUf + (a.1 - m) = i₂.1 * aUf + (b.1 - m) := by omega
      rw [mul_comm i₁.1 aUf, mul_comm i₂.1 aUf] at h0
      have hq := congrArg (· / aUf) h0
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] at hq
      exact hi (Fin.ext hq)
    · have := tpr_mul_add_lt i₁.2 (by omega : a.1 - m < aUf); omega
    · have := tpr_mul_add_lt i₂.2 (by omega : b.1 - m < aUf); omega
    · exact hi (Fin.ext (by omega))

/-- State-preparation circuit `C_prep` (`arXiv:2601.03243`, §C.1, eq. (18) derivation):
given `U` preparing `wState n` and `Uf` cleanly computing `truncParity t m`, builds a `QAC`
circuit `C_prep` mapping `|x⟩|0^{m*n + aPrep}⟩ ↦ |x⟩|ρ_x⟩|0^{aPrep}⟩`. -/
private theorem exists_prep_rhoState {n m t aU aUf : ℕ}
    (U : LayeredCircuit (n + aU)) (hUB : U.IsOver QACGateSet)
    (hUprep : PreparesState U (wState n))
    (Uf : LayeredCircuit (m + aUf + 1)) (hUfB : Uf.IsOver QACGateSet)
    (hUfClean : CleanComputes Uf (truncParity t m)) :
    let aPrep := m * aU + n * aUf + n
    ∃ Cprep : LayeredCircuit ((n + m * n) + aPrep),
      Cprep.IsOver QACGateSet ∧
      Cprep.depth ≤ U.depth + 2 * Uf.depth + 3 ∧
      Cprep.gateCount ≤ m * U.gateCount + 2 * n * Uf.gateCount + 3 * n ∧
      ∀ x : BitString n,
        Cprep.eval (ket (joinBits (joinBits x (zeroStr (m * n))) (zeroStr aPrep))) =
          tensorState (tensorState (ket x) (rhoState t m x)) (ket (zeroStr aPrep)) := by
  intro aPrep
  let N : ℕ := (n + m * n) + aPrep
  let eU := prepUEmb n m aU aUf
  let eRow := prepRowEmb n m aU aUf
  let eCZ (i : Fin n) : Fin 2 ↪ Fin N :=
    ⟨fun s => if s = 0 then ⟨i.1, by dsimp only [N, aPrep]; omega⟩
      else ⟨n + m * n + m * aU + n * aUf + i.1, by dsimp only [N, aPrep]; omega⟩,
     fun a b h => by
      have hv := congrArg Fin.val h; fin_cases a <;> fin_cases b
      · rfl
      · change i.1 = n + m * n + m * aU + n * aUf + i.1 at hv; omega
      · change n + m * n + m * aU + n * aUf + i.1 = i.1 at hv; omega
      · rfl⟩
  have heCZ_apply : ∀ (i : Fin n) (s : Fin 2),
      eCZ i s = if s = 0 then ⟨i.1, by dsimp only [N, aPrep]; omega⟩
        else ⟨n + m * n + m * aU + n * aUf + i.1, by dsimp only [N, aPrep]; omega⟩ :=
    fun _ _ => rfl
  have hU_disj : ((List.finRange m).map fun j => U.mapWires (eU j)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun {j₁ j₂} hj =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (prepUEmb_disj n m aU aUf hj) _ _
  have hRow_disj : ((List.finRange n).map fun i => Uf.mapWires (eRow i)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i₁ i₂} hi =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (prepRowEmb_disj n m aU aUf hi) _ _
  have hCZ_disj : ((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i₁ i₂} hi =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq; fin_cases a <;> fin_cases b
        · exact hi (Fin.ext hv)
        · change i₁.1 = n + m * n + m * aU + n * aUf + i₂.1 at hv; omega
        · change n + m * n + m * aU + n * aUf + i₁.1 = i₂.1 at hv; omega
        · change n + m * n + m * aU + n * aUf + i₁.1 =
            n + m * n + m * aU + n * aUf + i₂.1 at hv; exact hi (Fin.ext (by omega))) _ _
  let ParU : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange m).map fun j => U.mapWires (eU j)) hU_disj
  let ParUf : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange n).map fun i => Uf.mapWires (eRow i)) hRow_disj
  let ParCZ : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i)) hCZ_disj
  let Cprep : LayeredCircuit N := ((ParU.comp ParUf).comp ParCZ).comp ParUf.dagger
  have hParUfB : ParUf.IsOver QACGateSet :=
    LayeredCircuit.isOver_parallel _ hRow_disj fun D hD => by
      rcases List.mem_map.mp hD with ⟨i, _, rfl⟩; exact LayeredCircuit.isOver_mapWires _ hUfB
  have hCprepB : Cprep.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_parallel _ hU_disj fun D hD => by
            rcases List.mem_map.mp hD with ⟨j, _, rfl⟩; exact LayeredCircuit.isOver_mapWires _ hUB)
          hParUfB)
        (LayeredCircuit.isOver_parallel _ hCZ_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
          exact LayeredCircuit.isOver_mapWires _ (czCircuit_isOver subset_rfl 2)))
      (LayeredCircuit.isOver_dagger gateSetInvClosed_QAC hParUfB)
  have hCprepd : Cprep.depth ≤ U.depth + 2 * Uf.depth + 3 := by
    have hUd : ParU.depth ≤ U.depth :=
      LayeredCircuit.depth_parallel_le _ hU_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩; rw [LayeredCircuit.depth_mapWires]
    have hUfd : ParUf.depth ≤ Uf.depth :=
      LayeredCircuit.depth_parallel_le _ hRow_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩; rw [LayeredCircuit.depth_mapWires]
    have hCZd : ParCZ.depth ≤ 3 :=
      LayeredCircuit.depth_parallel_le _ hCZ_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact czCircuit_depth_le 2
    simp only [Cprep, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger]
    omega
  have hCprepg : Cprep.gateCount ≤ m * U.gateCount + 2 * n * Uf.gateCount + 3 * n := by
    have hUg : ParU.gateCount = m * U.gateCount := by
      dsimp only [ParU]; rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have : ((List.finRange m).map (LayeredCircuit.gateCount ∘ fun j => U.mapWires (eU j))) =
          (List.finRange m).map fun _ => U.gateCount :=
        List.map_congr_left fun j _ => by simp [LayeredCircuit.gateCount_mapWires]
      rw [this]; simp
    have hUfg : ParUf.gateCount = n * Uf.gateCount := by
      dsimp only [ParUf]; rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have : ((List.finRange n).map (LayeredCircuit.gateCount ∘ fun i => Uf.mapWires (eRow i))) =
          (List.finRange n).map fun _ => Uf.gateCount :=
        List.map_congr_left fun i _ => by simp [LayeredCircuit.gateCount_mapWires]
      rw [this]; simp
    have hCZg : ParCZ.gateCount ≤ 3 * n := by
      dsimp only [ParCZ]; rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange n).map (LayeredCircuit.gateCount ∘ fun i =>
              (czCircuit 2).mapWires (eCZ i))).sum
          ≤ ((List.finRange n).map fun _ => 3).sum :=
            List.sum_le_sum fun i _ => by
              simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
              exact czCircuit_gateCount_le 2
        _ = 3 * n := by simp [mul_comm]
    simp only [Cprep, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger, hUg, hUfg]
    have : 2 * n * Uf.gateCount = 2 * (n * Uf.gateCount) := by ring
    omega
  refine ⟨Cprep, hCprepB, hCprepd, hCprepg, fun x => ?_⟩
  let xInit : BitString N := joinBits (joinBits x (zeroStr (m * n))) (zeroStr aPrep)
  let baseStr (a : Fin m → Fin n) : BitString N :=
    joinBits (joinBits x (matOfSeq a)) (zeroStr aPrep)
  -- Step 1: `ParU` prepares `|x⟩|W⟩^{⊗ m}|0^{aPrep}⟩ = (1/√(n^m)) ∑_a |baseStr a⟩`:
  have hParU_eval : ParU.eval (ket xInit) =
      ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) • ∑ a : Fin m → Fin n, ket (baseStr a) := by
    have hUzero : ∀ j : Fin m, xInit ∘ eU j = zeroStr (n + aU) :=
      fun j => funext fun s => by
        rw [Function.comp_apply, zeroStr_apply]
        dsimp only [eU]; rw [prepUEmb_apply]
        by_cases hs : s.1 < n
        · rw [dite_eq_left hs]
          have hlt := tpr_mul_add_lt j.2 hs
          have hnat : (⟨n + j.1 * n + s.1, by omega⟩ : Fin N) =
              Fin.castAdd aPrep (Fin.natAdd n ⟨j.1 * n + s.1, hlt⟩) :=
            Fin.ext (by simp; omega)
          dsimp only [xInit]; rw [hnat, joinBits_castAdd, joinBits_natAdd, zeroStr_apply]
        · rw [dite_eq_right hs]
          have hlt := tpr_mul_add_lt j.2 (by omega : s.1 - n < aU)
          have hnat : (⟨n + m * n + j.1 * aU + (s.1 - n), by omega⟩ : Fin N) =
              Fin.natAdd (n + m * n) ⟨j.1 * aU + (s.1 - n), by dsimp only [aPrep]; omega⟩ :=
            Fin.ext (by simp; omega)
          dsimp only [xInit]; rw [hnat, joinBits_natAdd, zeroStr_apply]
    dsimp only [ParU]
    rw [parallel_disjoint_eval_ket (fun _ => U) eU (fun _ _ h => prepUEmb_disj n m aU aUf h)
      hU_disj]
    simp_rw [hUzero, ← LayeredCircuit.run_eq_eval_ket, preparesState_iff.mp hUprep]
    ext z
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ket_apply]
    -- Compare both sides on `z`:
    have hW_eq : ∀ j : Fin m, (tensorState (wState n) (ket (zeroStr aU))).ofLp (z ∘ eU j) =
        (wStatePhase (zeroStr n)).ofLp (matCol (splitBits (n := n) (m := m * n)
          (splitBits (n := n + m * n) (m := aPrep) z).1).2 j) *
        (if ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false then 1 else 0) := fun j => by
      simp only [tensorState_apply, ket_apply]
      have hW0 : wState n = wStatePhase (zeroStr n) := by
        rw [wState_eq_smul_sum, wStatePhase_eq_smul_sum]; congr 1
        exact Finset.sum_congr rfl fun i _ => by simp [zeroStr_apply]
      have hcol : (splitBits (n := n) (m := aU) (z ∘ eU j)).1 =
          matCol (splitBits (n := n) (m := m * n)
            (splitBits (n := n + m * n) (m := aPrep) z).1).2 j := funext fun i => by
        simp only [splitBits_fst, splitBits_snd, matCol_apply, Function.comp_apply]
        congr 1; apply Fin.ext; dsimp only [eU]; rw [prepUEmb_apply, dite_eq_left (by simp [i.2])]
        simp [finProdFinEquiv]; ring
      have h2_iff : ((splitBits (n := n) (m := aU) (z ∘ eU j)).2 = zeroStr aU) ↔
          (∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false) := by
        have hnat : ∀ t : Fin aU, (⟨n + t.1, by omega⟩ : Fin (n + aU)) = Fin.natAdd n t :=
          fun _ => Fin.ext rfl
        constructor
        · intro h t; have := congrFun h t
          rw [hnat t]; simpa [splitBits_snd, zeroStr_apply] using this
        · intro h; funext t; have := h t; rw [hnat t] at this
          simpa [splitBits_snd, zeroStr_apply] using this
      rw [hW0, hcol, if_congr h2_iff rfl rfl]
    simp_rw [hW_eq, Finset.prod_mul_distrib, ← wPhaseTensor_apply]
    -- Also simplify `wPhaseTensor m (zeroStr n)` at the matrix part of `z`:
    have hwP0 : (wPhaseTensor m (zeroStr n)).ofLp
        (splitBits (n := n) (m := m * n) (splitBits (n := n + m * n) (m := aPrep) z).1).2 =
        ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) *
          ∑ a : Fin m → Fin n,
            if (splitBits (n := n) (m := m * n)
              (splitBits (n := n + m * n) (m := aPrep) z).1).2 = matOfSeq a then 1 else 0 := by
      rw [wPhaseTensor_eq_smul_sum]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ket_apply, zeroStr_apply, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
    rw [hwP0]
    -- Outside `eU`: wires `0..n-1` equal `x`, wires `n + m*n + m*aU ..` equal `false`.
    have hout_iff : (∀ q : Fin N, (∀ j : Fin m, ∀ s : Fin (n + aU), eU j s ≠ q) →
          z q = xInit q) ∧
        (∀ j : Fin m, ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false) ↔
        ((splitBits (n := n) (m := m * n) (splitBits (n := n + m * n) (m := aPrep) z).1).1 = x ∧
          (splitBits (n := n + m * n) (m := aPrep) z).2 = zeroStr aPrep) := by
      constructor
      · rintro ⟨hout, haU_z⟩
        refine ⟨funext fun i => ?_, funext fun t => ?_⟩
        · have hnot : ∀ j : Fin m, ∀ s : Fin (n + aU),
              eU j s ≠ ⟨i.1, by omega⟩ := fun j s hs => by
            have hv := congrArg Fin.val hs; dsimp only [eU] at hv; rw [prepUEmb_apply] at hv
            by_cases h1 : s.1 < n
            · rw [dite_eq_left h1] at hv; dsimp at hv; omega
            · rw [dite_eq_right h1] at hv; dsimp at hv; omega
          have hz := hout ⟨i.1, by omega⟩ hnot
          have hcast : (⟨i.1, by omega⟩ : Fin N) =
              Fin.castAdd aPrep (Fin.castAdd (m * n) i) := Fin.ext rfl
          dsimp only [xInit] at hz
          rw [hcast, joinBits_castAdd, joinBits_castAdd] at hz
          simpa [splitBits_fst] using hz
        · rw [splitBits_snd, zeroStr_apply]
          by_cases ht1 : t.1 < m * aU
          · have haU_pos : 0 < aU :=
              Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht1; exact Nat.not_lt_zero _ ht1
            let j : Fin m := ⟨t.1 / aU, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht1)⟩
            let r : Fin aU := ⟨t.1 % aU, Nat.mod_lt _ haU_pos⟩
            have hdm : j.1 * aU + r.1 = t.1 := by
              dsimp only [j, r]; rw [mul_comm]; exact Nat.div_add_mod t.1 aU
            have heq : Fin.natAdd (n + m * n) t = eU j ⟨n + r.1, by omega⟩ := by
              apply Fin.ext; dsimp only [eU]; rw [prepUEmb_apply, dite_eq_right (by dsimp; omega)]
              simp; omega
            rw [heq]; exact haU_z j r
          · have hnot : ∀ j : Fin m, ∀ s : Fin (n + aU), eU j s ≠ Fin.natAdd (n + m * n) t :=
              fun j s hs => by
                have hv := congrArg Fin.val hs; dsimp only [eU] at hv; rw [prepUEmb_apply] at hv
                simp only [Fin.val_natAdd] at hv
                by_cases h1 : s.1 < n
                · rw [dite_eq_left h1] at hv; dsimp at hv
                  have := tpr_mul_add_lt j.2 h1; omega
                · rw [dite_eq_right h1] at hv; dsimp at hv
                  have := tpr_mul_add_lt j.2 (by omega : s.1 - n < aU); omega
            have hz := hout _ hnot
            dsimp only [xInit] at hz
            rw [joinBits_natAdd, zeroStr_apply] at hz
            exact hz
      · rintro ⟨hx_z, ha_z⟩
        refine ⟨fun q hnot => ?_, fun j t => ?_⟩
        · by_cases h1 : q.1 < n
          · have hq : q = Fin.castAdd aPrep (Fin.castAdd (m * n) ⟨q.1, h1⟩) := Fin.ext rfl
            dsimp only [xInit]; rw [hq, joinBits_castAdd, joinBits_castAdd]
            have := congrFun hx_z ⟨q.1, h1⟩
            simpa [splitBits_fst] using this
          · have h2 : ¬(q.1 < n + m * n) := fun hlt => by
              have hn_pos : 0 < n :=
                Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hlt; omega
              let j : Fin m := ⟨(q.1 - n) / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
              let r : Fin n := ⟨(q.1 - n) % n, Nat.mod_lt _ hn_pos⟩
              apply hnot j ⟨r.1, by omega⟩
              apply Fin.ext; dsimp only [eU]; rw [prepUEmb_apply, dite_eq_left r.2]
              dsimp only [j, r]; have hdm :=
                Nat.div_add_mod (q.1 - n) n; rw [mul_comm] at hdm; omega
            have hnat : q = Fin.natAdd (n + m * n) ⟨q.1 - (n + m * n), by
                dsimp only [N] at q; omega⟩ := Fin.ext (by simp; omega)
            dsimp only [xInit]; rw [hnat, joinBits_natAdd, zeroStr_apply]
            have := congrFun ha_z ⟨q.1 - (n + m * n), by dsimp only [N] at q; omega⟩
            simpa [splitBits_snd, zeroStr_apply] using this
        · have heq : eU j ⟨n + t.1, by omega⟩ =
              Fin.natAdd (n + m * n) ⟨j.1 * aU + t.1, by
                have := tpr_mul_add_lt j.2 t.2; omega⟩ := by
            apply Fin.ext; dsimp only [eU]; rw [prepUEmb_apply, dite_eq_right (by dsimp; omega)]
            simp; omega
          rw [heq]
          have := congrFun ha_z ⟨j.1 * aU + t.1, by
            have := tpr_mul_add_lt j.2 t.2; omega⟩
          simpa [splitBits_snd, zeroStr_apply] using this
    have hprod_ite : (∏ j : Fin m, if ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false
        then (1 : ℂ) else 0) =
        if ∀ j : Fin m, ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false then 1 else 0 := by
      by_cases hall : ∀ j : Fin m, ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false
      · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun j _ => by simp [hall j]
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨j₀, t₀, ht₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hnot : ¬(∀ t : Fin aU, z (eU j₀ ⟨n + t.1, by omega⟩) = false) := fun h => ht₀ (h t₀)
        simp [hnot]
    rw [hprod_ite]
    have hbase_iff : ∀ a : Fin m → Fin n, z = baseStr a ↔
        ((splitBits (n := n) (m := m * n) (splitBits (n := n + m * n) (m := aPrep) z).1).1 = x ∧
          (splitBits (n := n) (m := m * n) (splitBits (n := n + m * n) (m := aPrep) z).1).2 =
            matOfSeq a ∧
          (splitBits (n := n + m * n) (m := aPrep) z).2 = zeroStr aPrep) := fun a => by
      dsimp only [baseStr]
      constructor
      · rintro rfl; simp [splitBits_joinBits]
      · rintro ⟨h1, h2, h3⟩
        rw [← joinBits_splitBits z, h3, ← joinBits_splitBits (splitBits z).1, h1, h2]
    by_cases hc : (splitBits (n := n) (m := m * n)
        (splitBits (n := n + m * n) (m := aPrep) z).1).1 = x ∧
        (splitBits (n := n + m * n) (m := aPrep) z).2 = zeroStr aPrep
    · have hleft := hout_iff.mpr hc
      rw [ite_eq_left hleft.1, ite_eq_left hleft.2, one_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      exact if_congr (by rw [hbase_iff a]; simp [hc.1, hc.2]) rfl rfl
    · have hnot : ¬((∀ q : Fin N, (∀ j : Fin m, ∀ s : Fin (n + aU), eU j s ≠ q) →
            z q = xInit q) ∧
          (∀ j : Fin m, ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false)) :=
        fun h => hc (hout_iff.mp h)
      have hl0 : (if ∀ q : Fin N, (∀ j : Fin m, ∀ s : Fin (n + aU), eU j s ≠ q) →
            z q = xInit q then (1 : ℂ) else 0) *
          (((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) *
            ∑ a : Fin m → Fin n, if (splitBits (splitBits z).1).2 = matOfSeq a then 1 else 0) *
          (if ∀ j : Fin m, ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false then 1 else 0) =
            0 := by
        by_cases h1 : ∀ q : Fin N, (∀ j : Fin m, ∀ s : Fin (n + aU), eU j s ≠ q) →
            z q = xInit q
        · have h2 : ¬(∀ j : Fin m, ∀ t : Fin aU, z (eU j ⟨n + t.1, by omega⟩) = false) :=
            fun h => hnot ⟨h1, h⟩
          simp [h2]
        · simp [h1]
      rw [← mul_assoc, hl0]
      symm
      have hr0 : ∑ a : Fin m → Fin n, (if z = baseStr a then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have hne : z ≠ baseStr a := fun h => by
            have := (hbase_iff a).mp h; exact hc ⟨this.1, this.2.2⟩
          simp [hne]
      rw [hr0, mul_zero]
  -- Step 2: on each `ket (baseStr a)`, `ParUf ; ParCZ ; ParUf†` applies the exact row phase!
  have hPhase_each : ∀ a : Fin m → Fin n,
      (ParUf.dagger.eval (ParCZ.eval (ParUf.eval (ket (baseStr a))))) =
        (∏ i : Fin n, if x i && truncParity t m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1) •
          ket (baseStr a) := by
    intro a
    let flgStr : BitString N := fun q =>
      if h : n + m * n + m * aU + n * aUf ≤ q.1 then
        truncParity t m (matRow (matOfSeq a) ⟨q.1 - (n + m * n + m * aU + n * aUf), by
          dsimp only [N, aPrep] at q; omega⟩)
      else baseStr a q
    have hParUf_a : ParUf.eval (ket (baseStr a)) = ket flgStr := by
      dsimp only [ParUf]
      rw [parallel_disjoint_eval_ket (fun _ => Uf) eRow (fun _ _ h => prepRowEmb_disj n m aU aUf h)
        hRow_disj]
      have hcomp : ∀ i : Fin n, baseStr a ∘ eRow i =
          Function.update (initBasis (a := aUf) (matRow (matOfSeq a) i))
            (Fin.last (m + aUf)) false := fun i => funext fun s => by
        rw [Function.comp_apply]; dsimp only [eRow]; rw [prepRowEmb_apply]
        by_cases h1 : s.1 < m
        · rw [dite_eq_left h1]
          have hneL : s ≠ Fin.last (m + aUf) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_left h1]
          have hq1 : (⟨n + s.1 * n + i.1, by have := tpr_mul_add_lt h1 i.2; omega⟩ : Fin N) =
              Fin.castAdd aPrep (Fin.natAdd n (finProdFinEquiv (⟨s.1, h1⟩, i))) :=
            Fin.ext (by simp [finProdFinEquiv]; ring)
          rw [hq1]; dsimp only [baseStr]; rw [joinBits_castAdd, joinBits_natAdd]; rfl
        · rw [dite_eq_right h1]
          by_cases h2 : s.1 < m + aUf
          · rw [dite_eq_left h2]
            have hneL : s ≠ Fin.last (m + aUf) := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_right h1]
            have hq2 : (⟨n + m * n + m * aU + i.1 * aUf + (s.1 - m), by
                have := tpr_mul_add_lt i.2 (by omega : s.1 - m < aUf); omega⟩ : Fin N) =
                Fin.natAdd (n + m * n) ⟨m * aU + i.1 * aUf + (s.1 - m), by
                  have := tpr_mul_add_lt i.2 (by omega : s.1 -
                    m < aUf); dsimp only [aPrep]; omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hq2]; dsimp only [baseStr]; rw [joinBits_natAdd, zeroStr_apply]
          · rw [dite_eq_right h2]
            have hsL : s = Fin.last (m + aUf) := Fin.ext (by simp; omega)
            rw [hsL, Function.update_self]
            have hq3 : (⟨n + m * n + m * aU + n * aUf + i.1, by omega⟩ : Fin N) =
                Fin.natAdd (n + m * n) ⟨m * aU + n * aUf + i.1, by dsimp only [aPrep]; omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hq3]; dsimp only [baseStr]; rw [joinBits_natAdd, zeroStr_apply]
      simp_rw [hcomp, ← LayeredCircuit.run_eq_eval_ket,
        (cleanComputes_iff _ _).mp hUfClean _ false, Bool.false_xor]
      ext z
      simp only [ket_apply]
      have hiff : ((∀ q : Fin N, (∀ i : Fin n, ∀ s : Fin (m + aUf + 1), eRow i s ≠ q) →
            z q = baseStr a q) ∧
          (∀ i : Fin n, z ∘ eRow i = Function.update (initBasis (a := aUf) (matRow (matOfSeq a) i))
            (Fin.last (m + aUf)) (truncParity t m (matRow (matOfSeq a) i)))) ↔
          z = flgStr := by
        constructor
        · rintro ⟨hout, hin⟩
          funext q
          by_cases hmem : ∃ i : Fin n, ∃ s : Fin (m + aUf + 1), eRow i s = q
          · rcases hmem with ⟨i, s, rfl⟩
            have hzs := congrFun (hin i) s
            simp only [Function.comp_apply] at hzs
            rw [hzs]
            by_cases hsL : s = Fin.last (m + aUf)
            · subst hsL
              rw [Function.update_self]
              have hv : (eRow i (Fin.last (m + aUf)) : ℕ) =
                  n + m * n + m * aU + n * aUf + i.1 := by
                dsimp only [eRow]; rw [prepRowEmb_apply, dite_eq_right (by simp),
                  dite_eq_right (by simp)]
              dsimp only [flgStr]
              rw [dite_eq_left (by omega)]
              congr 2; exact Fin.ext (by dsimp; omega)
            · rw [Function.update_of_ne hsL]
              have hprev := congrFun (hcomp i) s
              simp only [Function.comp_apply, Function.update_of_ne hsL] at hprev
              rw [← hprev]
              have hlt : (eRow i s : ℕ) < n + m * n + m * aU + n * aUf := by
                have hslt : s.1 < m + aUf := by
                  have := s.2; have : s.1 ≠ m + aUf := fun h => hsL (Fin.ext h); omega
                dsimp only [eRow]; rw [prepRowEmb_apply]
                by_cases h1 : s.1 < m
                · rw [dite_eq_left h1]; dsimp; have := tpr_mul_add_lt h1 i.2; omega
                · rw [dite_eq_right h1, dite_eq_left hslt]; dsimp
                  have := tpr_mul_add_lt i.2 (by omega : s.1 - m < aUf); omega
              dsimp only [flgStr]; rw [dite_eq_right (by omega)]
          · push Not at hmem
            rw [hout q hmem]
            have hlt : ¬(n + m * n + m * aU + n * aUf ≤ q.1) := fun hge => by
              let i : Fin n := ⟨q.1 - (n + m * n + m * aU + n * aUf), by omega⟩
              apply hmem i (Fin.last (m + aUf))
              apply Fin.ext; dsimp only [eRow]; rw [prepRowEmb_apply, dite_eq_right (by simp),
                dite_eq_right (by simp)]
              dsimp only [i]; omega
            dsimp only [flgStr]; rw [dite_eq_right hlt]
        · rintro rfl
          refine ⟨fun q hnot => ?_, fun i => funext fun s => ?_⟩
          · have hlt : ¬(n + m * n + m * aU + n * aUf ≤ q.1) := fun hge => by
              let i : Fin n := ⟨q.1 - (n + m * n + m * aU + n * aUf), by omega⟩
              apply hnot i (Fin.last (m + aUf))
              apply Fin.ext; dsimp only [eRow]; rw [prepRowEmb_apply, dite_eq_right (by simp),
                dite_eq_right (by simp)]
              dsimp only [i]; omega
            dsimp only [flgStr]; rw [dite_eq_right hlt]
          · rw [Function.comp_apply]
            by_cases hsL : s = Fin.last (m + aUf)
            · subst hsL; rw [Function.update_self]
              have hv : (eRow i (Fin.last (m + aUf)) : ℕ) =
                  n + m * n + m * aU + n * aUf + i.1 := by
                dsimp only [eRow]; rw [prepRowEmb_apply, dite_eq_right (by simp),
                  dite_eq_right (by simp)]
              dsimp only [flgStr]; rw [dite_eq_left (by omega)]
              congr 2; exact Fin.ext (by dsimp; omega)
            · rw [Function.update_of_ne hsL]
              have hprev := congrFun (hcomp i) s
              simp only [Function.comp_apply, Function.update_of_ne hsL] at hprev
              rw [← hprev]
              have hlt : (eRow i s : ℕ) < n + m * n + m * aU + n * aUf := by
                have hslt : s.1 < m + aUf := by
                  have := s.2; have : s.1 ≠ m + aUf := fun h => hsL (Fin.ext h); omega
                dsimp only [eRow]; rw [prepRowEmb_apply]
                by_cases h1 : s.1 < m
                · rw [dite_eq_left h1]; dsimp; have := tpr_mul_add_lt h1 i.2; omega
                · rw [dite_eq_right h1, dite_eq_left hslt]; dsimp
                  have := tpr_mul_add_lt i.2 (by omega : s.1 - m < aUf); omega
              dsimp only [flgStr]; rw [dite_eq_right (by omega)]
      have hprod_ite : (∏ i : Fin n, if z ∘ eRow i =
            Function.update (initBasis (a := aUf) (matRow (matOfSeq a) i)) (Fin.last (m + aUf))
              (truncParity t m (matRow (matOfSeq a) i)) then (1 : ℂ) else 0) =
          if ∀ i : Fin n, z ∘ eRow i =
            Function.update (initBasis (a := aUf) (matRow (matOfSeq a) i)) (Fin.last (m + aUf))
              (truncParity t m (matRow (matOfSeq a) i)) then 1 else 0 := by
        by_cases hall : ∀ i : Fin n, z ∘ eRow i =
            Function.update (initBasis (a := aUf) (matRow (matOfSeq a) i)) (Fin.last (m + aUf))
              (truncParity t m (matRow (matOfSeq a) i))
        · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun i _ => by simp [hall i]
        · rw [ite_eq_right hall]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod_ite]
      by_cases h1 : ∀ q : Fin N, (∀ i : Fin n, ∀ s : Fin (m + aUf + 1), eRow i s ≠ q) →
          z q = baseStr a q
      · by_cases h2 : ∀ i : Fin n, z ∘ eRow i =
            Function.update (initBasis (a := aUf) (matRow (matOfSeq a) i)) (Fin.last (m + aUf))
              (truncParity t m (matRow (matOfSeq a) i))
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩), mul_one]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h).2), mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h).1), zero_mul]
    have hParCZ_a : ParCZ.eval (ket flgStr) =
        (∏ i : Fin n, if x i && truncParity t m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1) •
          ket flgStr := by
      dsimp only [ParCZ]
      rw [parallel_disjoint_eval_ket (fun _ => czCircuit 2) eCZ (fun i₁ i₂ hi a b heq => by
        have hv := congrArg Fin.val heq; fin_cases a <;> fin_cases b
        · exact hi (Fin.ext hv)
        · change i₁.1 = n + m * n + m * aU + n * aUf + i₂.1 at hv; omega
        · change n + m * n + m * aU + n * aUf + i₁.1 = i₂.1 at hv; omega
        · change n + m * n + m * aU + n * aUf + i₁.1 =
            n + m * n + m * aU + n * aUf + i₂.1 at hv; exact hi (Fin.ext (by omega))) hCZ_disj]
      simp_rw [czCircuit_eval_ket (by omega : 1 ≤ 2)]
      ext z
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      have hcz_val : ∀ i : Fin n,
          (if ∀ s : Fin 2, (flgStr ∘ eCZ i) s = true then (-1 : ℂ) else 1) =
          (if x i && truncParity t m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1) := fun i => by
        have h0 : (flgStr ∘ eCZ i) 0 = x i := by
          rw [Function.comp_apply, heCZ_apply]
          rw [ite_eq_left rfl]; dsimp only [flgStr]
          rw [dite_eq_right (by omega)]
          have hq : (⟨i.1, by dsimp only [N, aPrep]; omega⟩ : Fin N) =
              Fin.castAdd aPrep (Fin.castAdd (m * n) i) := Fin.ext rfl
          rw [hq]; dsimp only [baseStr]; rw [joinBits_castAdd, joinBits_castAdd]
        have h1 : (flgStr ∘ eCZ i) 1 = truncParity t m (matRow (matOfSeq a) i) := by
          rw [Function.comp_apply, heCZ_apply]
          rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; dsimp only [flgStr]
          rw [dite_eq_left (by omega)]
          congr 2; exact Fin.ext (by dsimp; omega)
        have hiff : (∀ s : Fin 2, (flgStr ∘ eCZ i) s = true) ↔
            (x i && truncParity t m (matRow (matOfSeq a) i)) = true := by
          rw [Bool.and_eq_true, ← h0, ← h1]
          exact ⟨fun h => ⟨h 0, h 1⟩, fun ⟨ha, hb⟩ s => by fin_cases s <;> assumption⟩
        exact if_congr hiff rfl rfl
      simp_rw [hcz_val, Finset.prod_mul_distrib]
      have hiff_z : ((∀ q : Fin N, (∀ i : Fin n, ∀ s : Fin 2, eCZ i s ≠ q) → z q = flgStr q) ∧
          (∀ i : Fin n, z ∘ eCZ i = flgStr ∘ eCZ i)) ↔ z = flgStr := by
        constructor
        · rintro ⟨hout, hin⟩; funext q
          by_cases hmem : ∃ i : Fin n, ∃ s : Fin 2, eCZ i s = q
          · rcases hmem with ⟨i, s, rfl⟩; exact congrFun (hin i) s
          · push Not at hmem; exact hout q hmem
        · rintro rfl; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
      have hprod_ite : (∏ i : Fin n, if z ∘ eCZ i = flgStr ∘ eCZ i then (1 : ℂ) else 0) =
          if ∀ i : Fin n, z ∘ eCZ i = flgStr ∘ eCZ i then 1 else 0 := by
        by_cases hall : ∀ i : Fin n, z ∘ eCZ i = flgStr ∘ eCZ i
        · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun i _ => by simp [hall i]
        · rw [ite_eq_right hall]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod_ite]
      by_cases hz : z = flgStr
      · subst hz; rw [ite_eq_left (fun _ _ => rfl), ite_eq_left (fun _ => rfl),
          ite_eq_left rfl]; ring
      · have hnot : ¬((∀ q : Fin N, (∀ i : Fin n, ∀ s : Fin 2, eCZ i s ≠ q) → z q = flgStr q) ∧
            (∀ i : Fin n, z ∘ eCZ i = flgStr ∘ eCZ i)) := fun h => hz (hiff_z.mp h)
        rw [ite_eq_right hz, mul_zero]
        by_cases h1 : ∀ q : Fin N, (∀ i : Fin n, ∀ s : Fin 2, eCZ i s ≠ q) → z q = flgStr q
        · have h2 : ¬(∀ i : Fin n, z ∘ eCZ i = flgStr ∘ eCZ i) := fun h => hnot ⟨h1, h⟩
          rw [ite_eq_right h2, mul_zero, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    rw [hParUf_a, hParCZ_a, map_smul, ← hParUf_a, LayeredCircuit.eval_dagger_eval]
  -- Combine Steps 1 and 2 by linearity:
  dsimp only [Cprep]
  rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, hParU_eval,
    map_smul, map_smul, map_smul, map_sum, map_sum, map_sum]
  simp_rw [hPhase_each]
  ext z
  simp only [tensorState_apply, rhoState_eq_smul_sum, ket_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  let S : ℂ := ∑ a : Fin m → Fin n,
    (∏ i : Fin n, if x i && truncParity t m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1) *
    (if (splitBits (splitBits z).1).2 = matOfSeq a then 1 else 0)
  have hrhs : (if (splitBits (splitBits z).1).1 = x then (1 : ℂ) else 0) *
      (((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) * S) *
      (if (splitBits z).2 = zeroStr aPrep then 1 else 0) =
      ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) *
        ∑ a : Fin m → Fin n, (∏ i : Fin n, if x i && truncParity t m (matRow (matOfSeq a) i)
          then (-1 : ℂ) else 1) * (if z = baseStr a then 1 else 0) := by
    have hrearr : (if (splitBits (splitBits z).1).1 = x then (1 : ℂ) else 0) *
        (((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) * S) *
        (if (splitBits z).2 = zeroStr aPrep then 1 else 0) =
        ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) *
          (((if (splitBits (splitBits z).1).1 = x then (1 : ℂ) else 0) *
            (if (splitBits z).2 = zeroStr aPrep then 1 else 0)) * S) := by ring
    rw [hrearr]
    congr 1
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : z = baseStr a ↔
        ((splitBits (n := n) (m := m * n) (splitBits (n := n + m * n) (m := aPrep) z).1).1 = x ∧
          (splitBits (n := n) (m := m * n) (splitBits (n := n + m * n) (m := aPrep) z).1).2 =
            matOfSeq a ∧
          (splitBits (n := n + m * n) (m := aPrep) z).2 = zeroStr aPrep) := by
      dsimp only [baseStr]
      constructor
      · rintro rfl; simp [splitBits_joinBits]
      · rintro ⟨h1, h2, h3⟩
        rw [← joinBits_splitBits z, h3, ← joinBits_splitBits (splitBits z).1, h1, h2]
    rw [if_congr hiff rfl rfl]
    by_cases h1 : (splitBits (splitBits z).1).1 = x <;>
      by_cases h2 : (splitBits (splitBits z).1).2 = matOfSeq a <;>
      by_cases h3 : (splitBits z).2 = zeroStr aPrep <;> simp [h1, h2, h3]
  exact hrhs.symm

/-- Elementary real-analysis rejection bound for `parallel_rep_trunc_exp`. -/
private theorem parallel_rep_trunc_soundness_arith {n L w : ℕ} (hn : 2 ≤ n) (hL_pos : 1 ≤ L)
    (hw_le : w ≤ n) (hNe : 2 * w ≠ n) {pRho pPhi : ℝ}
    (hphi_eq : pPhi = (1 - (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ 2) ^ (n * L))
    (hdiff : |pRho - pPhi| ≤ Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4)) :
    min ((L : ℝ) / (4 * (n : ℝ))) (1 / 4) ≤ 1 - pRho := by
  let m : ℕ := n * L
  have hn1 : 1 ≤ n := by omega
  have hdiff_ne : ((n : ℤ) - 2 * (w : ℤ)) ≠ 0 := by omega
  have habs : (1 : ℝ) ≤ |(n : ℝ) - 2 * (w : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(n : ℤ) - 2 * (w : ℤ)| := Int.one_le_abs hdiff_ne
    have h2 : (1 : ℝ) ≤ ((|(n : ℤ) - 2 * (w : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hge_sq : 1 / (n : ℝ) ^ 2 ≤ (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ 2 := by
    have hsq : (1 : ℝ) ≤ ((n : ℝ) - 2 * (w : ℝ)) ^ 2 := by
      nlinarith [sq_abs ((n : ℝ) - 2 * (w : ℝ))]
    rw [div_pow]; exact div_le_div_of_nonneg_right hsq (by positivity)
  have hnn : 0 ≤ 1 - (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ 2 := by
    have hw : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : |((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos, abs_le]; constructor <;> linarith
    have h0 : 0 ≤ |((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)| := abs_nonneg _
    nlinarith [sq_abs (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ))]
  have hpow_le : (1 - (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) ^ 2) ^ m ≤
      (1 - 1 / (n : ℝ) ^ 2) ^ m := pow_le_pow_left₀ hnn (by linarith) m
  have hbern : (1 - 1 / (n : ℝ) ^ 2) ^ m ≤ 1 / (1 + (L : ℝ) / (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hpos1 : (0 : ℝ) < 1 - 1 / (n : ℝ) ^ 2 := by
      have : 1 / (n : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hinv_eq : (1 - 1 / (n : ℝ) ^ 2)⁻¹ = 1 + 1 / ((n : ℝ) ^ 2 - 1) := by
      apply inv_eq_of_mul_eq_one_right
      have hne1 : (n : ℝ) ^ 2 - 1 ≠ 0 := by linarith
      have hne2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    have hbern1 : 1 + (m : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) ≤
        (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ m := by
      have hbase : 0 ≤ 1 / ((n : ℝ) ^ 2 - 1) := by
        have : 0 < (n : ℝ) ^ 2 - 1 := by linarith
        positivity
      have hgen : ∀ k : ℕ, 1 + (k : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) ≤
          (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ (1 + 1 / ((n : ℝ) ^ 2 - 1)), Nat.cast_succ]
          have h1' : (1 + (k : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ≤
              (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ k * (1 + 1 / ((n : ℝ) ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
          have h2' : 0 ≤ (k : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) ^ 2 := by positivity
          nlinarith
      exact hgen m
    have hge_Ln : 1 + (L : ℝ) / (n : ℝ) ≤ (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ m := by
      have hstep : (L : ℝ) / (n : ℝ) ≤ (m : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) := by
        have hm_cast : (m : ℝ) = (n : ℝ) * (L : ℝ) := by dsimp only [m]; push_cast; rfl
        rw [hm_cast, mul_one_div, div_le_div_iff₀ hn_pos (by linarith)]
        nlinarith [Nat.cast_nonneg (α := ℝ) L]
      linarith
    have hpos_den : 0 < 1 + (L : ℝ) / (n : ℝ) := by positivity
    calc (1 - 1 / (n : ℝ) ^ 2) ^ m
        = ((1 - 1 / (n : ℝ) ^ 2)⁻¹ ^ m)⁻¹ := by rw [inv_pow, inv_inv]
      _ = ((1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ m)⁻¹ := by rw [hinv_eq]
      _ ≤ (1 + (L : ℝ) / (n : ℝ))⁻¹ := inv_anti₀ hpos_den hge_Ln
      _ = 1 / (1 + (L : ℝ) / (n : ℝ)) := (one_div _).symm
  have hrej_phi : min ((L : ℝ) / (2 * (n : ℝ))) (1 / 2) ≤ 1 - pPhi := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpos_den : 0 < 1 + (L : ℝ) / (n : ℝ) := by positivity
    have hsub : 1 - 1 / (1 + (L : ℝ) / (n : ℝ)) =
        ((L : ℝ) / (n : ℝ)) / (1 + (L : ℝ) / (n : ℝ)) := by
      have h1 : 1 + (L : ℝ) / (n : ℝ) ≠ 0 := hpos_den.ne'
      have h2 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; ring
    have hmin_le : min ((L : ℝ) / (2 * (n : ℝ))) (1 / 2) ≤
        ((L : ℝ) / (n : ℝ)) / (1 + (L : ℝ) / (n : ℝ)) := by
      by_cases hLn : (L : ℝ) / (n : ℝ) ≤ 1
      · calc min ((L : ℝ) / (2 * (n : ℝ))) (1 / 2)
            ≤ (L : ℝ) / (2 * (n : ℝ)) := min_le_left _ _
          _ = ((L : ℝ) / (n : ℝ)) / 2 := by ring
          _ ≤ ((L : ℝ) / (n : ℝ)) / (1 + (L : ℝ) / (n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hpos_den (by linarith)
      · push Not at hLn
        calc min ((L : ℝ) / (2 * (n : ℝ))) (1 / 2)
            ≤ 1 / 2 := min_le_right _ _
          _ ≤ ((L : ℝ) / (n : ℝ)) / (1 + (L : ℝ) / (n : ℝ)) := by
              rw [div_le_div_iff₀ (by norm_num) hpos_den]; linarith
    rw [hphi_eq]; change _ ≤ 1 - (1 - _) ^ m; linarith
  have herr_small : Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) ≤
      min ((L : ℝ) / (4 * (n : ℝ))) (1 / 4) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn_lt : (n : ℝ) < Real.exp ((Nat.log 2 n : ℝ) + 1) := by
      have hnat : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hcast : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hnat
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := hcast
        _ ≤ (Real.exp 1) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((Nat.log 2 n : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
    have he3 : (4 : ℝ) ≤ Real.exp 3 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) ≤ 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2e 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    refine le_min ?_ ?_
    · have hsplit : Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) =
          Real.exp (-(L : ℝ)) * (Real.exp ((Nat.log 2 n : ℝ) + 1))⁻¹ * (Real.exp 3)⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hsplit]
      have h1 : Real.exp (-(L : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : (Real.exp ((Nat.log 2 n : ℝ) + 1))⁻¹ ≤ (n : ℝ)⁻¹ :=
        inv_anti₀ hn_pos hn_lt.le
      have h3 : (Real.exp 3)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he3
      calc Real.exp (-(L : ℝ)) * (Real.exp ((Nat.log 2 n : ℝ) + 1))⁻¹ * (Real.exp 3)⁻¹
          ≤ 1 * (n : ℝ)⁻¹ * (4 : ℝ)⁻¹ := by
            have h12 : Real.exp (-(L : ℝ)) * (Real.exp ((Nat.log 2 n : ℝ) + 1))⁻¹ ≤
                1 * (n : ℝ)⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
            exact mul_le_mul h12 h3 (by positivity) (by positivity)
        _ = 1 / (4 * (n : ℝ)) := by ring
        _ ≤ (L : ℝ) / (4 * (n : ℝ)) := div_le_div_of_nonneg_right hL1 (by positivity)
    · have hle : Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) ≤ (Real.exp 3)⁻¹ := by
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)])
      have h3 : (Real.exp 3)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) he3
      exact hle.trans h3
  have hdiff_lo := (abs_sub_le_iff.mp hdiff).1
  have hmin_half : min ((L : ℝ) / (4 * (n : ℝ))) (1 / 4) =
      (1 / 2) * min ((L : ℝ) / (2 * (n : ℝ))) (1 / 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]; congr 1 <;> ring
  linarith

/-- Quantitative **Theorem `thm:parallel_rep_trunc`** (`arXiv:2601.03243`, §C.1):
for every `c ≥ 1`, there exist a constant depth `D` and a polynomially bounded size function `s(n)`
such that for every `n ≥ 2`, there is a `QAC` circuit `C` on `n + a + 1` qubits of depth `≤ D` and
size `≤ s n` with:
* completeness `≥ 1 - Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4)` when `2 * weight x = n`,
* rejection probability `≥ min ((L : ℝ) / (4 * n)) (1 / 4)` when `2 * weight x ≠ n`,
where `L = (Nat.log 2 n + 1)^c`. -/
theorem parallel_rep_trunc_exp (c : ℕ) (hc : 1 ≤ c) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, 2 ≤ n →
        let L := (Nat.log 2 n + 1) ^ c
        ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ D ∧ C.size ≤ s n ∧
          ∀ x : BitString n,
            (2 * weight x = n →
              1 - Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) ≤ acceptProb C x) ∧
            (2 * weight x ≠ n →
              min ((L : ℝ) / (4 * (n : ℝ))) (1 / 4) ≤ 1 - acceptProb C x) := by
  obtain ⟨dW, sW, hsW_poly, hW⟩ := thm_exact_w_1
  obtain ⟨dTp, sTp, hsTp_poly, hTp⟩ := clean_truncParity_polylog c 24 hc
  have hlog_poly : PolynomiallyBounded (fun n => Nat.log 2 n + 1) :=
    polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by
      simp only [one_mul, pow_one]; exact Nat.succ_le_succ (Nat.log_le_self 2 n)⟩
  let mFn (n : ℕ) : ℕ := n * (Nat.log 2 n + 1) ^ c
  have hm_poly : PolynomiallyBounded mFn := PolynomiallyBounded.id.mul (hlog_poly.pow c)
  have hsTp_comp : PolynomiallyBounded (fun n => sTp (mFn n)) := hsTp_poly.comp hm_poly
  let sTop (n : ℕ) : ℕ :=
    n + mFn n * n + mFn n * (4 * sW n + 2 * n + 5) + 3 * n * sTp (mFn n) + 4 * n + 2
  have hsTop_poly : PolynomiallyBounded sTop :=
    (((((PolynomiallyBounded.id.add (hm_poly.mul PolynomiallyBounded.id)).add
      (hm_poly.mul (((PolynomiallyBounded.const 4).mul hsW_poly).add
        ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id) |>.add
        (PolynomiallyBounded.const 5)))).add
      (((PolynomiallyBounded.const 3).mul PolynomiallyBounded.id).mul hsTp_comp)).add
      ((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id)).add
      (PolynomiallyBounded.const 2))
  refine ⟨2 * dW + 2 * dTp + 7, sTop, hsTop_poly, fun n hn => ?_⟩
  dsimp only
  have hn1 : 1 ≤ n := by omega
  let L : ℕ := (Nat.log 2 n + 1) ^ c
  have hL_pos : 1 ≤ L := Nat.pow_pos (Nat.succ_pos _)
  let m : ℕ := n * L
  have hm2 : 2 ≤ m := by have := Nat.mul_le_mul hn hL_pos; omega
  have hm1 : 1 ≤ m := by omega
  let t : ℕ := 4 * (L + Nat.log 2 n + 4)
  have ht_le : t ≤ 24 * (Nat.log 2 m + 1) ^ c := by
    have hlog_mono : Nat.log 2 n ≤ Nat.log 2 m :=
      Nat.log_mono_right (Nat.le_mul_of_pos_right n hL_pos)
    have hlog_le_L : Nat.log 2 n + 1 ≤ L := by
      have h1 : (Nat.log 2 n + 1) ^ 1 ≤ (Nat.log 2 n + 1) ^ c :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hc
      simpa using h1
    have hL_le : L ≤ (Nat.log 2 m + 1) ^ c := Nat.pow_le_pow_left (by omega) c
    dsimp only [t]
    omega
  obtain ⟨aU, U, hUB, hUd, hUs, hUprep⟩ := hW n hn1
  obtain ⟨aUf, Uf, hUfB, hUfd, hUfs, hUfClean⟩ := hTp m t hm2 ht_le
  obtain ⟨Cprep, hCprepB, hCprepd, hCprepg, hCprep_eval⟩ :=
    exists_prep_rhoState (t := t) U hUB hUprep Uf hUfB hUfClean
  obtain ⟨Ctest, hCtestB, hCtestd, hCtestg, hCtest_prob⟩ :=
    parallel_w_test_of_prep hn1 hm1 U hUB hUprep
  let aPrep : ℕ := m * aU + n * aUf + n
  let aTest : ℕ := m * (aU + 1)
  let aTot : ℕ := m * n + aPrep + aTest
  let N : ℕ := n + aTot + 1
  -- Embed `Cprep` on `0 .. n + m*n + aPrep - 1` and `Ctest` on `(0..n+m*n-1)` + `aTest` +
  -- `Fin.last`:
  let ePrep : Fin ((n + m * n) + aPrep) ↪ Fin N :=
    ⟨fun s => ⟨s.1, by dsimp only [N, aTot]; omega⟩,
     fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eTest : Fin ((n + m * n) + aTest + 1) ↪ Fin N :=
    ⟨fun s =>
      if h1 : s.1 < n + m * n then ⟨s.1, by dsimp only [N, aTot]; omega⟩
      else ⟨s.1 + aPrep, by dsimp only [N, aTot]; omega⟩,
     fun a b h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases ha : a.1 < n + m * n <;> by_cases hb : b.1 < n + m * n <;>
        simp only [ha, hb, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
  have hePrep_apply : ∀ s : Fin ((n + m * n) + aPrep),
      ePrep s = ⟨s.1, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
  have heTest_apply : ∀ s : Fin ((n + m * n) + aTest + 1),
      eTest s = if h1 : s.1 < n + m * n then ⟨s.1, by dsimp only [N, aTot]; omega⟩
        else ⟨s.1 + aPrep, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
  let C : LayeredCircuit N := (Cprep.mapWires ePrep).comp (Ctest.mapWires eTest)
  have hCB : C.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp (LayeredCircuit.isOver_mapWires ePrep hCprepB)
      (LayeredCircuit.isOver_mapWires eTest hCtestB)
  have hCd : C.depth ≤ 2 * dW + 2 * dTp + 7 := by
    simp only [C, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires]; omega
  have hCsz : C.size ≤ sTop n := by
    have hUs' : U.gateCount + (n + aU) ≤ sW n := by
      rwa [LayeredCircuit.size_eq_gateCount_add] at hUs
    have hUfs' : Uf.gateCount + (m + aUf + 1) ≤ sTp m := by
      rwa [LayeredCircuit.size_eq_gateCount_add] at hUfs
    have hmaU : m * aU + m * (aU + 1) + m * U.gateCount + m * (U.gateCount + 2 * (n + aU) + 3) ≤
        m * (4 * sW n + 2 * n + 5) := by
      have h1 : aU + (aU + 1) + U.gateCount + (U.gateCount + 2 * (n + aU) + 3) ≤
          4 * sW n + 2 * n + 5 := by omega
      have h2 := Nat.mul_le_mul_left m h1
      have h3 : m * (aU + (aU + 1) + U.gateCount + (U.gateCount + 2 * (n + aU) + 3)) =
          m * aU + m * (aU + 1) + m * U.gateCount + m * (U.gateCount + 2 * (n + aU) + 3) := by ring
      omega
    have hnUf : n * aUf + 2 * n * Uf.gateCount ≤ 3 * n * sTp m := by
      have h1 : aUf + 2 * Uf.gateCount ≤ 3 * sTp m := by omega
      have h2 := Nat.mul_le_mul_left n h1
      have h3 : n * (aUf + 2 * Uf.gateCount) = n * aUf + 2 * n * Uf.gateCount := by ring
      have h4 : n * (3 * sTp m) = 3 * n * sTp m := by ring
      omega
    have hmFn : mFn n = m := rfl
    rw [LayeredCircuit.size_eq_gateCount_add]
    simp only [C, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_mapWires]
    dsimp only [sTop, N, aTot, aPrep, aTest] at hCprepg hCtestg hmaU hnUf ⊢
    rw [hmFn]
    omega
  refine ⟨aTot, C, hCB, hCd, hCsz, fun x => ?_⟩
  -- Show `acceptProb C x = measureProb (Ctest.eval (|x⟩|ρ_x⟩|0⟩)) (last = true)`:
  have hacc_eq : acceptProb C x =
      measureProb (Ctest.eval (tensorState (n := n + m * n) (m := aTest + 1)
        (tensorState (ket x) (rhoState t m x)) (ket (zeroStr (aTest + 1)))))
        (lastQubitEvent (n + m * n) aTest true) := by
    rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket]
    let initX : BitString N := joinBits (n := n) (m := aTot + 1) x (zeroStr (aTot + 1))
    have hinit : initBasis (a := aTot) x = initX := by
      funext q; rw [initBasis_apply]
      by_cases hq : q.1 < n
      · have hq' : q = Fin.castAdd (aTot + 1) ⟨q.1, hq⟩ := Fin.ext rfl
        rw [dite_eq_left hq]; dsimp only [initX]; conv_rhs => rw [hq', joinBits_castAdd]
      · have hq' : q = Fin.natAdd n (⟨q.1 - n, by omega⟩ : Fin (aTot + 1)) :=
          Fin.ext (by simp only [Fin.val_natAdd]; omega)
        rw [dite_eq_right hq]; dsimp only [initX]; rw [hq', joinBits_natAdd, zeroStr_apply]
    have hcomp_init : initX ∘ ePrep =
        joinBits (joinBits x (zeroStr (m * n))) (zeroStr aPrep) := funext fun s => by
      rw [Function.comp_apply, hePrep_apply]
      by_cases hs1 : s.1 < n
      · have h1 : (⟨s.1, by dsimp only [N, aTot]; omega⟩ : Fin N) =
            Fin.castAdd (aTot + 1) ⟨s.1, hs1⟩ := Fin.ext rfl
        have h2 : s = Fin.castAdd aPrep (Fin.castAdd (m * n) ⟨s.1, hs1⟩) := Fin.ext rfl
        dsimp only [initX]; rw [h1, joinBits_castAdd]
        conv_rhs => rw [h2, joinBits_castAdd, joinBits_castAdd]
      · have h1 : (⟨s.1, by dsimp only [N, aTot]; omega⟩ : Fin N) =
            Fin.natAdd n (⟨s.1 - n, by dsimp only [aTot]; omega⟩ : Fin (aTot + 1)) :=
          Fin.ext (by simp only [Fin.val_natAdd]; omega)
        dsimp only [initX]; rw [h1, joinBits_natAdd, zeroStr_apply]
        by_cases hs2 : s.1 < n + m * n
        · have h2 : s = Fin.castAdd aPrep (Fin.natAdd n ⟨s.1 - n, by omega⟩) :=
            Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
          rw [h2, joinBits_castAdd, joinBits_natAdd, zeroStr_apply]
        · have h2 : s = Fin.natAdd (n + m * n) ⟨s.1 - (n + m * n), by omega⟩ :=
            Fin.ext (by simp only [Fin.val_natAdd]; omega)
          rw [h2, joinBits_natAdd, zeroStr_apply]
    have hPrep_step : (Cprep.mapWires ePrep).eval (ket (initBasis (a := aTot) x)) =
        embedState eTest (zeroStr N)
          (tensorState (n := n + m * n) (m := aTest + 1)
            (tensorState (ket x) (rhoState t m x)) (ket (zeroStr (aTest + 1)))) := by
      rw [hinit]
      have hk : ket initX =
          embedState ePrep initX
            (ket (joinBits (joinBits x (zeroStr (m * n))) (zeroStr aPrep))) := by
        rw [embedState_ket, ← hcomp_init, glue_comp_of_agreeOff (AgreeOff.refl ePrep _)]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, hCprep_eval x]
      ext z
      rw [embedState_apply, embedState_apply]
      have h1_iff : (AgreeOff ePrep z initX ∧
          (splitBits (n := n + m * n) (m := aPrep) (z ∘ ePrep)).2 = zeroStr aPrep) ↔
          (AgreeOff eTest z (zeroStr N) ∧
          (splitBits (n := n + m * n) (m := aTest + 1) (z ∘ eTest)).2 = zeroStr (aTest + 1)) := by
        constructor
        · rintro ⟨hag, haP⟩
          refine ⟨fun q hnot => ?_, funext fun s => ?_⟩
          · rw [zeroStr_apply]
            have hge : n + m * n ≤ q.1 := by
              by_contra hlt; apply hnot ⟨q.1, by omega⟩
              apply Fin.ext; rw [heTest_apply, dite_eq_left (by dsimp; omega)]
            have hlt2 : q.1 < n + m * n + aPrep := by
              by_contra hge2; apply hnot ⟨q.1 - aPrep, by dsimp only [N, aTot] at q; omega⟩
              apply Fin.ext; rw [heTest_apply, dite_eq_right (by dsimp; omega)]; dsimp; omega
            have hv := congrFun haP ⟨q.1 - (n + m * n), by omega⟩
            rw [splitBits_snd, zeroStr_apply, Function.comp_apply, hePrep_apply] at hv
            convert hv using 2; exact Fin.ext (by simp; omega)
          · rw [splitBits_snd, zeroStr_apply, Function.comp_apply, heTest_apply]
            rw [dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
            have hnot : ∀ r : Fin ((n + m * n) + aPrep),
                ePrep r ≠ ⟨(Fin.natAdd (n + m * n) s).1 + aPrep, by
                  dsimp only [N, aTot]; omega⟩ := fun r hr => by
              have hv := congrArg Fin.val hr; rw [hePrep_apply] at hv; dsimp at hv; omega
            have hz := hag _ hnot
            have hnat : (⟨(Fin.natAdd (n + m * n) s).1 + aPrep, by
                dsimp only [N, aTot]; omega⟩ : Fin N) =
                Fin.natAdd n (⟨m * n + aPrep + s.1,
                  by dsimp only [aTot]; omega⟩ : Fin (aTot + 1)) :=
              Fin.ext (by simp; omega)
            dsimp only [initX] at hz
            rw [hnat, joinBits_natAdd, zeroStr_apply] at hz
            rwa [← hnat] at hz
        · rintro ⟨hag, haT⟩
          refine ⟨fun q hnot => ?_, funext fun s => ?_⟩
          · have hge : n + m * n + aPrep ≤ q.1 := by
              by_contra hlt; exact hnot ⟨q.1, by omega⟩ (Fin.ext (by rw [hePrep_apply]))
            have hnat : q = Fin.natAdd n (⟨q.1 - n,
                by dsimp only [N] at q; omega⟩ : Fin (aTot + 1)) :=
              Fin.ext (by simp only [Fin.val_natAdd]; omega)
            dsimp only [initX]; rw [hnat, joinBits_natAdd, zeroStr_apply, ← hnat]
            have hv := congrFun haT ⟨q.1 - (n + m * n + aPrep), by
              dsimp only [N, aTot] at q; omega⟩
            rw [splitBits_snd, zeroStr_apply, Function.comp_apply] at hv
            have heq : eTest (Fin.natAdd (n + m * n) (⟨q.1 - (n + m * n + aPrep), by
                dsimp only [N, aTot] at q; omega⟩ : Fin (aTest + 1))) = q := by
              apply Fin.ext; rw [heTest_apply, dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
              simp; omega
            rwa [heq] at hv
          · rw [splitBits_snd, zeroStr_apply, Function.comp_apply]
            have hnot : ∀ r : Fin ((n + m * n) + aTest + 1),
                eTest r ≠ ePrep (Fin.natAdd (n + m * n) s) := fun r hr => by
              have hv := congrArg Fin.val hr
              rw [heTest_apply, hePrep_apply] at hv
              by_cases h1 : r.1 < n + m * n
              · rw [dite_eq_left h1] at hv; simp at hv; omega
              · rw [dite_eq_right h1] at hv; simp at hv; omega
            simpa [zeroStr_apply] using hag _ hnot
      have hfst : (splitBits (n := n + m * n) (m := aPrep) (z ∘ ePrep)).1 =
          (splitBits (n := n + m * n) (m := aTest + 1) (z ∘ eTest)).1 := funext fun s => by
        simp only [splitBits_fst, Function.comp_apply]
        congr 1; apply Fin.ext
        rw [hePrep_apply, heTest_apply, dite_eq_left (by simp [s.2])]; simp
      simp only [tensorState_apply, ket_apply]
      rw [hfst]
      by_cases hc : AgreeOff eTest z (zeroStr N) ∧
          (splitBits (n := n + m * n) (m := aTest + 1) (z ∘ eTest)).2 = zeroStr (aTest + 1)
      · have h1 := h1_iff.mpr hc
        rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left hc.1, ite_eq_left hc.2]
      · have h1 : ¬(AgreeOff ePrep z initX ∧
            (splitBits (n := n + m * n) (m := aPrep) (z ∘ ePrep)).2 = zeroStr aPrep) :=
          fun h => hc (h1_iff.mp h)
        by_cases ha1 : AgreeOff ePrep z initX
        · have hb1 : (splitBits (n := n + m * n) (m := aPrep) (z ∘ ePrep)).2 ≠ zeroStr aPrep :=
            fun h => h1 ⟨ha1, h⟩
          rw [ite_eq_left ha1, ite_eq_right hb1, mul_zero]
          by_cases ha2 : AgreeOff eTest z (zeroStr N)
          · have hb2 : (splitBits (n := n + m * n) (m := aTest + 1) (z ∘ eTest)).2 ≠
                zeroStr (aTest + 1) := fun h => hc ⟨ha2, h⟩
            simp [ha2, hb2]
          · simp [ha2]
        · rw [ite_eq_right ha1]
          by_cases ha2 : AgreeOff eTest z (zeroStr N)
          · have hb2 : (splitBits (n := n + m * n) (m := aTest + 1) (z ∘ eTest)).2 ≠
                zeroStr (aTest + 1) := fun h => hc ⟨ha2, h⟩
            simp [ha2, hb2]
          · simp [ha2]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, hPrep_step, LayeredCircuit.eval_mapWires_embedState]
    -- `measureProb` of `embedState eTest (zeroStr N) v` on `last = true` equals `measureProb v` on
    -- `last = true`:
    rw [measureProb, measureProb]
    let v : Qubits ((n + m * n) + aTest + 1) :=
      Ctest.eval (tensorState (n := n + m * n) (m := aTest + 1)
        (tensorState (ket x) (rhoState t m x)) (ket (zeroStr (aTest + 1))))
    have heL : eTest (Fin.last ((n + m * n) + aTest)) = Fin.last (n + aTot) := by
      apply Fin.ext; rw [heTest_apply, dite_eq_right (by simp only [Fin.val_last]; omega)]
      simp [aTot]; omega
    have hterm : ∀ z ∈ lastQubitEvent n aTot true,
        ‖(embedState eTest (zeroStr N) v).ofLp z‖ ^ 2 =
          if AgreeOff eTest z (zeroStr N) then ‖v.ofLp (z ∘ eTest)‖ ^ 2 else 0 := fun z _ => by
      rw [embedState_apply]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun y _ => glue eTest y (zeroStr N))
      (fun y hy => by
        rw [Finset.mem_filter, mem_lastQubitEvent_iff]
        refine ⟨?_, agreeOff_glue eTest y (zeroStr N)⟩
        rw [← heL, glue_apply_emb]; exact mem_lastQubitEvent_iff.mp hy)
      (fun y₁ _ y₂ _ h => funext fun s => by
        have := congrFun h (eTest s); rwa [glue_apply_emb, glue_apply_emb] at this)
      (fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzE, hag⟩
        refine ⟨z ∘ eTest, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          glue_comp_of_agreeOff hag⟩
        rw [Function.comp_apply, heL]; exact (Finset.mem_filter.mp hzE).2)
      (fun y _ => by rw [show glue eTest y (zeroStr N) ∘ eTest = y from funext fun s =>
        glue_apply_emb eTest y (zeroStr N) s])
  -- Compare `Ctest` on `|x⟩|ρ_x⟩|0⟩` vs `|φ_x⟩|0⟩` via `measureProb_sub_le_two_mul_norm_sub`:
  let ψRho : Qubits ((n + m * n) + aTest + 1) :=
    Ctest.eval (tensorState (n := n + m * n) (m := aTest + 1)
      (tensorState (ket x) (rhoState t m x)) (ket (zeroStr (aTest + 1))))
  let ψPhi : Qubits ((n + m * n) + aTest + 1) :=
    Ctest.eval (tensorState (n := n + m * n) (m := aTest + 1)
      (phiState m x) (ket (zeroStr (aTest + 1))))
  have hnorm_rho : ‖ψRho‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_tensorState, norm_tensorState, norm_ket,
      norm_rhoState hn1 x, norm_ket]; norm_num
  have hnorm_phi : ‖ψPhi‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_tensorState, phiState_eq_tensorState, norm_tensorState,
      norm_ket, norm_wPhaseTensor hn1 x, norm_ket]; norm_num
  have hdist : ‖ψRho - ψPhi‖ ≤ Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 5) := by
    have hlin : ψRho - ψPhi =
        Ctest.eval (tensorState (n := n + m * n) (m := aTest + 1)
          (tensorState (ket x) (rhoState t m x - wPhaseTensor m x))
          (ket (zeroStr (aTest + 1)))) := by
      dsimp only [ψRho, ψPhi]
      rw [phiState_eq_tensorState]
      rw [← map_sub]
      congr 1; ext z
      simp only [WithLp.ofLp_sub, Pi.sub_apply, tensorState_apply]; ring
    rw [hlin, LinearIsometryEquiv.norm_map, norm_tensorState, norm_tensorState, norm_ket, norm_ket,
      one_mul, mul_one]
    exact clm_parallel_rep_trunc_2 c hn x
  have hdiff := measureProb_sub_le_two_mul_norm_sub ψRho ψPhi hnorm_rho hnorm_phi
    (lastQubitEvent (n + m * n) aTest true)
  have h2err : 2 * ‖ψRho - ψPhi‖ ≤ Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * ‖ψRho - ψPhi‖
        ≤ Real.exp 1 * Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 5) :=
          mul_le_mul h2e hdist (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) := by
          rw [← Real.exp_add]; congr 1; ring
  have hphi_prob : measureProb ψPhi (lastQubitEvent (n + m * n) aTest true) =
      (1 - (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ m := hCtest_prob x
  constructor
  · intro hEq
    have h0 : ((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ) = 0 := by
      have : (n : ℝ) = 2 * (weight x : ℝ) := by exact_mod_cast hEq.symm
      rw [this, sub_self, zero_div]
    rw [h0, zero_pow two_ne_zero, sub_zero, one_pow] at hphi_prob
    rw [hacc_eq]
    change _ ≤ measureProb ψRho (lastQubitEvent (n + m * n) aTest true)
    have := abs_sub_le_iff.mp hdiff
    linarith
  · intro hNe
    rw [hacc_eq]
    exact parallel_rep_trunc_soundness_arith hn hL_pos (weight_le_length x) hNe
      hphi_prob (hdiff.trans h2err)

/-- **Theorem `thm:parallel_rep_trunc`** (`arXiv:2601.03243`, §C.1):
for every `c ≥ 1`, there exist a constant depth `D` and a polynomially bounded size function `s(n)`
such that for every `n ≥ 2`, there is a `QAC` circuit `C` of depth `≤ D` and size `≤ s n` that
outputs `1` with probability at least `1 - 2 ^ (-(Nat.log 2 n + 1 : ℝ)^c)` when `2 * weight x = n`,
and outputs `0` with probability at least `min (((Nat.log 2 n + 1 : ℝ)^c) / (4 * n)) (1 / 4)`
when `2 * weight x ≠ n`. -/
theorem thm_parallel_rep_trunc (c : ℕ) (hc : 1 ≤ c) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, 2 ≤ n →
        let L := (Nat.log 2 n + 1) ^ c
        ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ D ∧ C.size ≤ s n ∧
          ∀ x : BitString n,
            (2 * weight x = n →
              1 - (2 : ℝ) ^ (-(L : ℝ)) ≤ acceptProb C x) ∧
            (2 * weight x ≠ n →
              min ((L : ℝ) / (4 * (n : ℝ))) (1 / 4) ≤ 1 - acceptProb C x) := by
  obtain ⟨D, s, hs_poly, hrun⟩ := parallel_rep_trunc_exp c hc
  refine ⟨D, s, hs_poly, fun n hn => ?_⟩
  obtain ⟨a, C, hCB, hCd, hCsz, hprob⟩ := hrun n hn
  refine ⟨a, C, hCB, hCd, hCsz, fun x => ⟨fun hEq => ?_, (hprob x).2⟩⟩
  have h1 := (hprob x).1 hEq
  let L : ℕ := (Nat.log 2 n + 1) ^ c
  have hexp_le : Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (L : ℝ) ≤ Real.exp (L : ℝ) := by
      rw [Real.rpow_natCast, ← mul_one (L : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2e L
    calc Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4)
        ≤ Real.exp (-(L : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)])
      _ = (Real.exp (L : ℝ))⁻¹ := Real.exp_neg _
      _ ≤ ((2 : ℝ) ^ (L : ℝ))⁻¹ := inv_anti₀ (by positivity) hpow
      _ = (2 : ℝ) ^ (-(L : ℝ)) := (Real.rpow_neg (by norm_num) _).symm
  linarith


end Papers.arxiv_2601_03243
