module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_11665.ListAll

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary Dimension Lower Bound (Appendix C) and Single- and Disjoint-Round `ExistFail`

This module formalizes:
1. **Appendix C** (`app:unitary-dim-lb-proof`, `main.tex:845-981`):
   - Lemma `lem:pumping` (`pumping_lemma`): pumping-style orthogonality of all-zero prefix states
     under any nonzero segment unitary.
   - Lemma `thm:unitary-dim-lb` (`unitary_dim_lb`): if `⟨ψ(0^n) | ψ(x)⟩ = 0` for all `x ≠ 0^n`,
     then `dim(H) ≥ n + 1` via `n + 1` pairwise orthogonal final states `|ψ(0^{n-k} 1^k)⟩`.
2. **Binary encoding and controlled-permutation block API** (`bitsToNat`, `natToBits`,
   `ctrlPerm`, `ctrlPermBlock`, `inducedAncillaBlock_ctrlPerm_ket`), shared with Appendix D
   (`FirstFail.lean`).
3. **Reversible modular counter** (`modIncPerm`, `modCounterRound`, `failCount`,
   `modCounterRound_readout_zero_iff`) and **Table 1 `ExistFail` complexity characterizations**
   (`tab:complexity`, `main.tex:238-240`):
   - Single-round tightness `S = Θ(log n)` (`single_round_exist_lb`,
     `single_round_exist_tightness`).
   - Disjoint multi-round tightness `S = Θ(log(1 + n / T))` (`multi_round_disjoint_exist_lb`,
     `multi_round_disjoint_exist_complexity`).
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum

/-! ### Private cast helpers for `segmentUnitary` and `prefixZeroState` -/

private theorem segmentUnitary_cast_len {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) {i ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ = ℓ₂)
    (h1 : i + ℓ₁ ≤ n) (h2 : i + ℓ₂ ≤ n)
    (w₁ : Fin ℓ₁ → Bool) (w₂ : Fin ℓ₂ → Bool)
    (hw : ∀ j : Fin ℓ₁, w₁ j = w₂ ⟨j.1, by omega⟩) :
    segmentUnitary U i ℓ₁ h1 w₁ = segmentUnitary U i ℓ₂ h2 w₂ := by
  subst hℓ
  exact segmentUnitary_congr U rfl (funext fun j => hw j)

private theorem prefixZeroState_cast {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h1 : k₁ ≤ n) (h2 : k₂ ≤ n) :
    prefixZeroState U k₁ h1 = prefixZeroState U k₂ h2 := by
  subst hk
  rfl

/-! ### Appendix C: Pumping lemma and unitary dimension lower bound -/

/-- **Lemma `lem:pumping` (`main.tex:873-912`)**:
Assume `⟨ψ(0^n) | ψ(x)⟩ = 0` for all `x ≠ 0^n`. Then for all `0 ≤ i < n`, `1 ≤ ℓ ≤ n - i`,
and every nonzero bit-string `u ∈ {0,1}^ℓ`, we have `⟨s_{i+ℓ} | T^{[i]}_u | s_i⟩ = 0`. -/
theorem pumping_lemma {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι)
    (horth : ∀ x : Fin n → Bool, x ≠ zeroBits n →
      inner ℂ (finalState U (zeroBits n)) (finalState U x) = 0)
    (i ℓ : ℕ) (hi : i < n) (hℓ : 1 ≤ ℓ) (hbound : i + ℓ ≤ n)
    (u : Fin ℓ → Bool) (hu : u ≠ zeroBits ℓ) :
    inner ℂ (prefixZeroState U (i + ℓ) hbound)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (segmentUnitary U i ℓ hbound u).1 (prefixZeroState U i (by omega))) = 0 := by
  let r : ℕ := n - (i + ℓ)
  have hr : i + ℓ + r = n := by omega
  let xbar : Fin n → Bool := fun j =>
    if h1 : j.1 < i then false
    else if h2 : j.1 < i + ℓ then u ⟨j.1 - i, by omega⟩
    else false
  have hxne : xbar ≠ zeroBits n := by
    intro heq
    apply hu
    ext k
    have hk : i + k.1 < n := by omega
    have hval := congrFun heq ⟨i + k.1, hk⟩
    have h1 : ¬ i + k.1 < i := by omega
    have h2 : i + k.1 < i + ℓ := by omega
    simp only [xbar, h1, h2, ↓reduceDIte, zeroBits_apply] at hval
    have hk_eq : (⟨i + k.1 - i, by omega⟩ : Fin ℓ) = k := by ext; dsimp; omega
    rw [hk_eq] at hval
    simpa [zeroBits_apply] using hval
  have h0 : inner ℂ (finalState U (zeroBits n)) (finalState U xbar) = 0 := horth xbar hxne
  have hseg_xbar : inputOperator U xbar =
      segmentUnitary U (i + ℓ) r (by omega) (zeroBits r) *
        (segmentUnitary U i ℓ hbound u * segmentUnitary U 0 i (by omega) (zeroBits i)) := by
    have hcat1 : ∀ j : Fin (i + ℓ + r),
        concatBits (concatBits (zeroBits i) u) (zeroBits r) j = xbar ⟨j.1, by omega⟩ := by
      intro j
      by_cases hj1 : j.1 < i + ℓ
      · rw [concatBits_left (ℓ₁ := i + ℓ) (ℓ₂ := r) _ _ j hj1]
        by_cases hj0 : j.1 < i
        · rw [concatBits_left (ℓ₁ := i) (ℓ₂ := ℓ) _ _ ⟨j.1, hj1⟩ hj0]
          simp [xbar, hj0, zeroBits_apply]
        · rw [concatBits_right (ℓ₁ := i) (ℓ₂ := ℓ) _ _ ⟨j.1, hj1⟩ (not_lt.mp hj0)]
          simp [xbar, hj0, hj1]
      · rw [concatBits_right (ℓ₁ := i + ℓ) (ℓ₂ := r) _ _ j (not_lt.mp hj1)]
        have hj0 : ¬ j.1 < i := by omega
        simp [xbar, hj0, hj1, zeroBits_apply]
    have hstep1 := segmentUnitary_append U 0 (i + ℓ) r (by omega)
      (concatBits (zeroBits i) u) (zeroBits r)
    have hstep2 := segmentUnitary_append U 0 i ℓ (by omega) (zeroBits i) u
    have h0n : segmentUnitary U 0 (i + ℓ + r) (by omega)
        (concatBits (concatBits (zeroBits i) u) (zeroBits r)) = inputOperator U xbar := by
      rw [inputOperator_eq]
      exact segmentUnitary_cast_len U hr _ _ _ _ hcat1
    rw [← h0n, hstep1, hstep2]
    have h1 : segmentUnitary U (0 + (i + ℓ)) r (by omega) (zeroBits r) =
        segmentUnitary U (i + ℓ) r (by omega) (zeroBits r) :=
      segmentUnitary_congr U (zero_add (i + ℓ)) rfl
    have h2 : segmentUnitary U (0 + i) ℓ (by omega) u =
        segmentUnitary U i ℓ hbound u :=
      segmentUnitary_congr U (zero_add i) rfl
    rw [h1, h2]
  have hpsi_xbar : finalState U xbar =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (segmentUnitary U (i + ℓ) r (by omega) (zeroBits r)).1
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (segmentUnitary U i ℓ hbound u).1 (prefixZeroState U i (by omega))) := by
    rw [finalState_eq, hseg_xbar, prefixZeroState_eq]
    have hcoe : (segmentUnitary U (i + ℓ) r (by omega) (zeroBits r) *
        (segmentUnitary U i ℓ hbound u * segmentUnitary U 0 i (by omega) (zeroBits i))).1 =
        (segmentUnitary U (i + ℓ) r (by omega) (zeroBits r)).1 *
          ((segmentUnitary U i ℓ hbound u).1 * (segmentUnitary U 0 i (by omega) (zeroBits i)).1) :=
      rfl
    rw [hcoe, map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hpsi_zero : finalState U (zeroBits n) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (segmentUnitary U (i + ℓ) r (by omega) (zeroBits r)).1
        (prefixZeroState U (i + ℓ) hbound) := by
    have hadd := prefixZeroState_add U (i + ℓ) r (by omega)
    have hsn : prefixZeroState U (i + ℓ + r) (by omega) = finalState U (zeroBits n) :=
      (prefixZeroState_cast U hr _ (le_refl n)).trans (prefixZeroState_n U)
    rw [← hsn, hadd]
  rw [hpsi_zero, hpsi_xbar,
    inner_toEuclideanCLM_unitary (segmentUnitary U (i + ℓ) r (by omega) (zeroBits r)).2] at h0
  exact h0

/-- **Lemma `thm:unitary-dim-lb` (`main.tex:848-981`)**:
Let `U` be a one-round finite-dimensional unitary transition system over Hilbert space
`EuclideanSpace ℂ ι`. If `⟨ψ(0^n) | ψ(x)⟩ = 0` for all `x ≠ 0^n`, then the `n + 1` states
`|t_k⟩ = |ψ(0^{n-k} 1^k)⟩` (`k = 0, ..., n`) are orthonormal, and hence `n + 1 ≤ Fintype.card ι`. -/
theorem unitary_dim_lb {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι)
    (horth : ∀ x : Fin n → Bool, x ≠ zeroBits n →
      inner ℂ (finalState U (zeroBits n)) (finalState U x) = 0) :
    n + 1 ≤ Fintype.card ι := by
  let xk : Fin (n + 1) → (Fin n → Bool) := fun k j => decide (n - k.1 ≤ j.1)
  let t : Fin (n + 1) → EuclideanSpace ℂ ι := fun k => finalState U (xk k)
  have hpair_lt : ∀ a b : Fin (n + 1), a.1 < b.1 → inner ℂ (t a) (t b) = 0 := by
    intro a b hab
    have ha_lt := a.2
    have hb_lt := b.2
    by_cases ha0 : a.1 = 0
    · have hxa : xk a = zeroBits n := by
        ext j
        have hj_lt := j.2
        simp only [xk, zeroBits_apply, decide_eq_false_iff_not]
        omega
      have hxb : xk b ≠ zeroBits n := by
        intro heq
        have hlt : n - b.1 < n := by omega
        have hval := congrFun heq ⟨n - b.1, hlt⟩
        simp only [xk, zeroBits_apply, decide_eq_false_iff_not] at hval
        omega
      dsimp only [t]
      rw [hxa]
      exact horth (xk b) hxb
    · have ha1 : 1 ≤ a.1 := by omega
      let oneBits : ∀ m : ℕ, Fin m → Bool := fun _ _ => true
      have hta : t a = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1)).1
          (prefixZeroState U (n - a.1) (by omega)) := by
        have hcat : ∀ j : Fin (n - a.1 + a.1),
            concatBits (zeroBits (n - a.1)) (oneBits a.1) j = xk a ⟨j.1, by omega⟩ := by
          intro j
          by_cases hj : j.1 < n - a.1
          · rw [concatBits_left (ℓ₁ := n - a.1) (ℓ₂ := a.1) _ _ j hj, zeroBits_apply]
            symm
            simp only [xk, decide_eq_false_iff_not]
            omega
          · rw [concatBits_right (ℓ₁ := n - a.1) (ℓ₂ := a.1) _ _ j (not_lt.mp hj)]
            symm
            simp only [xk, oneBits, decide_eq_true_eq]
            omega
        have hseg := segmentUnitary_append U 0 (n - a.1) a.1 (by omega)
          (zeroBits (n - a.1)) (oneBits a.1)
        have hlen : n - a.1 + a.1 = n := by omega
        have h0n : segmentUnitary U 0 (n - a.1 + a.1) (by omega)
            (concatBits (zeroBits (n - a.1)) (oneBits a.1)) = inputOperator U (xk a) := by
          rw [inputOperator_eq]
          exact segmentUnitary_cast_len U hlen _ _ _ _ hcat
        have hzero_add : segmentUnitary U (0 + (n - a.1)) a.1 (by omega) (oneBits a.1) =
            segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1) :=
          segmentUnitary_congr U (zero_add (n - a.1)) rfl
        rw [h0n, hzero_add] at hseg
        dsimp only [t]
        rw [finalState_eq, hseg, prefixZeroState_eq]
        have hcoe : (segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1) *
            segmentUnitary U 0 (n - a.1) (by omega) (zeroBits (n - a.1))).1 =
            (segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1)).1 *
              (segmentUnitary U 0 (n - a.1) (by omega) (zeroBits (n - a.1))).1 := rfl
        rw [hcoe, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have htb : t b = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1)).1
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (segmentUnitary U (n - b.1) (b.1 - a.1) (by omega) (oneBits (b.1 - a.1))).1
            (prefixZeroState U (n - b.1) (by omega))) := by
        have hcat : ∀ j : Fin (n - b.1 + (b.1 - a.1) + a.1),
            concatBits (concatBits (zeroBits (n - b.1)) (oneBits (b.1 - a.1))) (oneBits a.1) j =
              xk b ⟨j.1, by omega⟩ := by
          intro j
          by_cases hj1 : j.1 < n - b.1 + (b.1 - a.1)
          · rw [concatBits_left (ℓ₁ := n - b.1 + (b.1 - a.1)) (ℓ₂ := a.1) _ _ j hj1]
            by_cases hj0 : j.1 < n - b.1
            · rw [concatBits_left (ℓ₁ := n - b.1) (ℓ₂ := b.1 - a.1) _ _ ⟨j.1, hj1⟩ hj0,
                zeroBits_apply]
              symm
              simp only [xk, decide_eq_false_iff_not]
              omega
            · rw [concatBits_right (ℓ₁ := n - b.1) (ℓ₂ := b.1 - a.1) _ _ ⟨j.1, hj1⟩
                (not_lt.mp hj0)]
              symm
              simp only [xk, oneBits, decide_eq_true_eq]
              omega
          · rw [concatBits_right (ℓ₁ := n - b.1 + (b.1 - a.1)) (ℓ₂ := a.1) _ _ j
              (not_lt.mp hj1)]
            symm
            simp only [xk, oneBits, decide_eq_true_eq]
            omega
        have hstep1 := segmentUnitary_append U 0 (n - b.1 + (b.1 - a.1)) a.1 (by omega)
          (concatBits (zeroBits (n - b.1)) (oneBits (b.1 - a.1))) (oneBits a.1)
        have hstep2 := segmentUnitary_append U 0 (n - b.1) (b.1 - a.1) (by omega)
          (zeroBits (n - b.1)) (oneBits (b.1 - a.1))
        have hlen : n - b.1 + (b.1 - a.1) + a.1 = n := by omega
        have h0n : segmentUnitary U 0 (n - b.1 + (b.1 - a.1) + a.1) (by omega)
            (concatBits (concatBits (zeroBits (n - b.1)) (oneBits (b.1 - a.1))) (oneBits a.1)) =
            inputOperator U (xk b) := by
          rw [inputOperator_eq]
          exact segmentUnitary_cast_len U hlen _ _ _ _ hcat
        have hidx1 : segmentUnitary U (0 + (n - b.1 + (b.1 - a.1))) a.1 (by omega) (oneBits a.1) =
            segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1) :=
          segmentUnitary_congr U (by omega) rfl
        have hidx2 : segmentUnitary U (0 + (n - b.1)) (b.1 - a.1) (by omega) (oneBits (b.1 - a.1)) =
            segmentUnitary U (n - b.1) (b.1 - a.1) (by omega) (oneBits (b.1 - a.1)) :=
          segmentUnitary_congr U (zero_add _) rfl
        rw [h0n, hstep2, hidx1, hidx2] at hstep1
        dsimp only [t]
        rw [finalState_eq, hstep1, prefixZeroState_eq]
        have hcoe : (segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1) *
            (segmentUnitary U (n - b.1) (b.1 - a.1) (by omega) (oneBits (b.1 - a.1)) *
              segmentUnitary U 0 (n - b.1) (by omega) (zeroBits (n - b.1)))).1 =
            (segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1)).1 *
              ((segmentUnitary U (n - b.1) (b.1 - a.1) (by omega) (oneBits (b.1 - a.1))).1 *
                (segmentUnitary U 0 (n - b.1) (by omega) (zeroBits (n - b.1))).1) := rfl
        rw [hcoe, map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hta, htb,
        inner_toEuclideanCLM_unitary (segmentUnitary U (n - a.1) a.1 (by omega) (oneBits a.1)).2]
      have hne_one : oneBits (b.1 - a.1) ≠ zeroBits (b.1 - a.1) := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        simp [oneBits, zeroBits_apply] at h0
      have hsum_eq : n - b.1 + (b.1 - a.1) = n - a.1 := by omega
      have hpump := pumping_lemma U horth (n - b.1) (b.1 - a.1) (by omega) (by omega) (by omega)
        (oneBits (b.1 - a.1)) hne_one
      have hpref_eq : prefixZeroState U (n - b.1 + (b.1 - a.1)) (by omega) =
          prefixZeroState U (n - a.1) (by omega) :=
        prefixZeroState_cast U hsum_eq _ _
      rw [← hpref_eq]
      exact hpump
  have horthonorm : Orthonormal ℂ t := by
    refine ⟨fun k => norm_finalState U (xk k), fun a b hab => ?_⟩
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact hpair_lt a b hlt
    · exact inner_eq_zero_symm.mp (hpair_lt b a hgt)
  have hli : LinearIndependent ℂ t := horthonorm.linearIndependent
  have hcard : Fintype.card (Fin (n + 1)) ≤ Module.finrank ℂ (EuclideanSpace ℂ ι) :=
    hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace] using hcard

/-! ### Binary encoding and controlled-permutation block API -/

/-- Little-endian natural number value of an `ℓ`-bit string. -/
def bitsToNat {ℓ : ℕ} (x : Fin ℓ → Bool) : ℕ :=
  ∑ i : Fin ℓ, if x i then 2 ^ i.1 else 0

/-- Little-endian `ℓ`-bit binary representation of a natural number `k`. -/
def natToBits (ℓ k : ℕ) : Fin ℓ → Bool :=
  fun i => (k / 2 ^ i.1) % 2 == 1

theorem natToBits_apply (ℓ k : ℕ) (i : Fin ℓ) :
    natToBits ℓ k i = ((k / 2 ^ i.1) % 2 == 1) := by
  rfl

theorem natToBits_zero (ℓ : ℕ) : natToBits ℓ 0 = zeroBits ℓ := by
  ext i
  simp [natToBits, zeroBits_apply]

theorem bitsToNat_lt {ℓ : ℕ} (x : Fin ℓ → Bool) : bitsToNat x < 2 ^ ℓ := by
  induction ℓ with
  | zero => simp [bitsToNat]
  | succ ℓ ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin ℓ, if x i.castSucc then 2 ^ i.castSucc.1 else 0) =
        bitsToNat (fun i : Fin ℓ => x i.castSucc) := rfl
    have hlt := ih (fun i : Fin ℓ => x i.castSucc)
    have hlast : (if x (Fin.last ℓ) then 2 ^ (Fin.last ℓ).1 else 0) ≤ 2 ^ ℓ := by
      split_ifs <;> simp
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    omega

theorem bitsToNat_zeroBits (ℓ : ℕ) : bitsToNat (zeroBits ℓ) = 0 := by
  simp [bitsToNat, zeroBits_apply]

theorem bitsToNat_natToBits {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    bitsToNat (natToBits ℓ k) = k := by
  induction ℓ generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [bitsToNat]
  | succ ℓ ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have h0 : (if natToBits (ℓ + 1) k 0 then 2 ^ (0 : Fin (ℓ + 1)).1 else 0) = k % 2 := by
      simp only [natToBits, Fin.val_zero, pow_zero, Nat.div_one]
      have hmod := Nat.mod_lt k (by norm_num : 0 < 2)
      by_cases h1 : k % 2 = 1
      · simp [h1]
      · have h0' : k % 2 = 0 := by omega
        simp [h0']
    have htail : (∑ i : Fin ℓ, if natToBits (ℓ + 1) k i.succ then 2 ^ i.succ.1 else 0) =
        2 * bitsToNat (natToBits ℓ (k / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv : k / 2 ^ (i.1 + 1) = (k / 2) / 2 ^ i.1 := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hbit : natToBits (ℓ + 1) k i.succ = natToBits ℓ (k / 2) i := by
        simp [natToBits, hdiv]
      rw [hbit]
      split_ifs
      · simp [pow_succ']
      · simp
    rw [h0, htail, ih (by rw [pow_succ'] at hk; omega)]
    have hdm := Nat.div_add_mod k 2
    omega

theorem natToBits_bitsToNat {ℓ : ℕ} (x : Fin ℓ → Bool) :
    natToBits ℓ (bitsToNat x) = x := by
  induction ℓ with
  | zero => ext i; exact Fin.elim0 i
  | succ ℓ ih =>
    have hsplit : bitsToNat x = (if x 0 then 1 else 0) +
        2 * bitsToNat (fun i : Fin ℓ => x i.succ) := by
      rw [bitsToNat, Fin.sum_univ_succ, bitsToNat, Finset.mul_sum]
      have h0 : (if x 0 = true then 2 ^ (0 : Fin (ℓ + 1)).1 else 0) =
          if x 0 = true then 1 else 0 := by simp
      have htail : (∑ i : Fin ℓ, if x i.succ = true then 2 ^ i.succ.1 else 0) =
          ∑ i : Fin ℓ, 2 * (if x i.succ = true then 2 ^ i.1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [pow_succ']
      rw [h0, htail]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [natToBits, Fin.val_zero, pow_zero, Nat.div_one, hsplit]
      cases hx0 : x 0 <;> simp
    · have hdiv2 : bitsToNat x / 2 = bitsToNat (fun j : Fin ℓ => x j.succ) := by
        rw [hsplit]
        cases x 0
        · simp
        · simp; omega
      have hdiv : bitsToNat x / 2 ^ (j.1 + 1) = (bitsToNat x / 2) / 2 ^ j.1 := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hbit : natToBits (ℓ + 1) (bitsToNat x) j.succ =
          natToBits ℓ (bitsToNat (fun j : Fin ℓ => x j.succ)) j := by
        simp only [natToBits, Fin.val_succ, hdiv, hdiv2]
      rw [hbit, ih (fun j : Fin ℓ => x j.succ)]

/-- Controlled permutation on `ℓ` index qubits + `1` flag qubit (`Fin (ℓ + 1) → Bool`):
applies `σ₀` to the index qubits when `flag = false` and `σ₁` when `flag = true`. -/
def ctrlPerm {ℓ : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin ℓ → Bool)) :
    Equiv.Perm (Fin (ℓ + 1) → Bool) where
  toFun y :=
    let idx : Fin ℓ → Bool := fun i => y i.castSucc
    let flag : Bool := y (Fin.last ℓ)
    Fin.snoc (if flag then σ₁ idx else σ₀ idx) flag
  invFun y :=
    let idx : Fin ℓ → Bool := fun i => y i.castSucc
    let flag : Bool := y (Fin.last ℓ)
    Fin.snoc (if flag then σ₁⁻¹ idx else σ₀⁻¹ idx) flag
  left_inv y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · cases hf : y (Fin.last ℓ) <;> simp [hf, Fin.snoc_castSucc, Fin.snoc_last]
  right_inv y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · cases hf : y (Fin.last ℓ) <;> simp [hf, Fin.snoc_castSucc, Fin.snoc_last]

theorem ctrlPerm_snoc {ℓ : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin ℓ → Bool))
    (idx : Fin ℓ → Bool) (flag : Bool) :
    ctrlPerm σ₀ σ₁ (Fin.snoc idx flag) =
      Fin.snoc (if flag then σ₁ idx else σ₀ idx) flag := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [ctrlPerm]
  · simp [ctrlPerm, Fin.snoc_castSucc, Fin.snoc_last]

/-- Compute-act-uncompute block `[C_{i → fail}, V(σ₀, σ₁), C_{i → fail}]` acting on
`ℓ` index qubits and `1` flag qubit (`Fin.last ℓ`). -/
noncomputable def ctrlPermBlock {ℓ : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin ℓ → Bool)) :
    List (BlockOp (ℓ + 1)) :=
  [ .checker (Fin.last ℓ),
    .ancillaUnitary ⟨permMatrix (ctrlPerm σ₀ σ₁), permMatrix_mem_unitaryGroup _⟩,
    .checker (Fin.last ℓ) ]

theorem ctrlPermBlock_eq {ℓ : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin ℓ → Bool)) :
    ctrlPermBlock σ₀ σ₁ =
      [ .checker (Fin.last ℓ),
        .ancillaUnitary ⟨permMatrix (ctrlPerm σ₀ σ₁), permMatrix_mem_unitaryGroup _⟩,
        .checker (Fin.last ℓ) ] := by
  rfl

/-- Induced ancilla evolution of `ctrlPermBlock σ₀ σ₁` on `|idx⟩|0⟩`:
applies `σ₀` on pass (`b = false`) and `σ₁` on fail (`b = true`), restoring the flag to `|0⟩`. -/
theorem inducedAncillaBlock_ctrlPerm_ket {ℓ : ℕ} (σ₀ σ₁ : Equiv.Perm (Fin ℓ → Bool))
    (idx : Fin ℓ → Bool) (b : Bool) :
    Matrix.toEuclideanCLM (n := Fin (ℓ + 1) → Bool) (𝕜 := ℂ)
      (inducedAncillaBlock (ℓ + 1) (ctrlPermBlock σ₀ σ₁) b).1
      (ket (Fin.snoc idx false)) =
      ket (Fin.snoc (if b then σ₁ idx else σ₀ idx) false) := by
  have hflip : ∀ (v : Fin ℓ → Bool) (fl : Bool),
      Function.update (Fin.snoc (α := fun _ => Bool) v fl) (Fin.last ℓ)
          (!(Fin.snoc (α := fun _ => Bool) v fl (Fin.last ℓ))) =
        Fin.snoc (α := fun _ => Bool) v (!fl) := by
    intro v fl
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Function.update, Fin.castSucc_ne_last]
  cases b
  · simp only [ctrlPermBlock, inducedAncillaBlock_cons, inducedAncillaBlock_nil,
      inducedAncillaOp_checker_false, inducedAncillaOp_ancillaUnitary, one_mul, mul_one,
      Bool.false_eq_true, ↓reduceIte]
    rw [toEuclideanCLM_permMatrix_ket, ctrlPerm_snoc]
    simp
  · simp only [ctrlPermBlock, inducedAncillaBlock_cons, inducedAncillaBlock_nil,
      inducedAncillaOp_checker_true, inducedAncillaOp_ancillaUnitary, one_mul, ↓reduceIte]
    have hcoe : (((⟨ancillaBitFlip (ℓ + 1) (Fin.last ℓ), ancillaBitFlip_mem_unitaryGroup _ _⟩ :
          Matrix.unitaryGroup (Fin (ℓ + 1) → Bool) ℂ) *
        (⟨permMatrix (ctrlPerm σ₀ σ₁), permMatrix_mem_unitaryGroup _⟩ :
          Matrix.unitaryGroup (Fin (ℓ + 1) → Bool) ℂ) *
        (⟨ancillaBitFlip (ℓ + 1) (Fin.last ℓ), ancillaBitFlip_mem_unitaryGroup _ _⟩ :
          Matrix.unitaryGroup (Fin (ℓ + 1) → Bool) ℂ))).1 =
        ancillaBitFlip (ℓ + 1) (Fin.last ℓ) *
          permMatrix (ctrlPerm σ₀ σ₁) * ancillaBitFlip (ℓ + 1) (Fin.last ℓ) := rfl
    rw [hcoe, map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      toEuclideanCLM_ancillaBitFlip_ket, hflip, toEuclideanCLM_permMatrix_ket, ctrlPerm_snoc,
      Bool.not_false]
    simp only [↓reduceIte]
    rw [toEuclideanCLM_ancillaBitFlip_ket, hflip, Bool.not_true]

/-! ### Reversible modular counter instrumentation -/

/-- Permutation of `Fin ℓ → Bool` incrementing values `< M` modulo `M` and fixing values `≥ M`. -/
def modIncPerm (ℓ M : ℕ) (hM : M ≤ 2 ^ ℓ) : Equiv.Perm (Fin ℓ → Bool) where
  toFun x :=
    let v := bitsToNat x
    if v < M then natToBits ℓ ((v + 1) % M) else x
  invFun x :=
    let v := bitsToNat x
    if v < M then natToBits ℓ ((v + M - 1) % M) else x
  left_inv x := by
    dsimp only
    by_cases hv : bitsToNat x < M
    · have hMpos : 0 < M := by omega
      have hmod_lt : (bitsToNat x + 1) % M < M := Nat.mod_lt _ hMpos
      have hlt2 : (bitsToNat x + 1) % M < 2 ^ ℓ := lt_of_lt_of_le hmod_lt hM
      simp only [hv, ↓reduceIte, bitsToNat_natToBits hlt2, hmod_lt]
      have hback : ((bitsToNat x + 1) % M + M - 1) % M = bitsToNat x := by
        by_cases hwrap : bitsToNat x + 1 < M
        · rw [Nat.mod_eq_of_lt hwrap]
          have : bitsToNat x + 1 + M - 1 = bitsToNat x + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        · have heq : bitsToNat x + 1 = M := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hback, natToBits_bitsToNat]
    · simp [hv]
  right_inv x := by
    dsimp only
    by_cases hv : bitsToNat x < M
    · have hMpos : 0 < M := by omega
      have hmod_lt : (bitsToNat x + M - 1) % M < M := Nat.mod_lt _ hMpos
      have hlt2 : (bitsToNat x + M - 1) % M < 2 ^ ℓ := lt_of_lt_of_le hmod_lt hM
      simp only [hv, ↓reduceIte, bitsToNat_natToBits hlt2, hmod_lt]
      have hfwd : ((bitsToNat x + M - 1) % M + 1) % M = bitsToNat x := by
        by_cases hz : bitsToNat x = 0
        · have h1 : (bitsToNat x + M - 1) % M = M - 1 := by
            rw [hz, zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show M - 1 + 1 = M by omega, Nat.mod_self, hz]
        · have h1 : (bitsToNat x + M - 1) % M = bitsToNat x - 1 := by
            rw [show bitsToNat x + M - 1 = (bitsToNat x - 1) + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show bitsToNat x - 1 + 1 = bitsToNat x by omega, Nat.mod_eq_of_lt hv]
      rw [hfwd, natToBits_bitsToNat]
    · simp [hv]

theorem modIncPerm_natToBits {ℓ M v : ℕ} (hM : M ≤ 2 ^ ℓ) (hv : v < M) :
    modIncPerm ℓ M hM (natToBits ℓ v) = natToBits ℓ ((v + 1) % M) := by
  have hlt2 : v < 2 ^ ℓ := lt_of_lt_of_le hv hM
  simp [modIncPerm, bitsToNat_natToBits hlt2, hv]

/-- Reversible modular-counter instrumentation on enabled set `E` modulo `M` (`1 ≤ M`),
using `Nat.clog 2 M + 1` ancillas (`Nat.clog 2 M` counter qubits + 1 flag qubit). -/
noncomputable def modCounterRound (n M : ℕ) (E : Finset (Fin n)) : Instrumentation n :=
  let ℓ := Nat.clog 2 M
  have hM : M ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num : 1 < 2) M
  { ancillas := ℓ + 1
    enabled := E
    block := fun _ => ctrlPermBlock 1 (modIncPerm ℓ M hM)
    measured := Finset.univ.filter fun a : Fin (ℓ + 1) => a.1 < ℓ }

theorem modCounterRound_ancillas (n M : ℕ) (E : Finset (Fin n)) :
    (modCounterRound n M E).ancillas = Nat.clog 2 M + 1 := by
  rfl

theorem modCounterRound_enabled (n M : ℕ) (E : Finset (Fin n)) :
    (modCounterRound n M E).enabled = E := by
  rfl

/-- Number of failing assertions in `E` on failure pattern `F`. -/
def failCount {n : ℕ} (E : Finset (Fin n)) (F : Fin n → Bool) : ℕ :=
  (E.filter fun i => F i = true).card

theorem failCount_eq_zero_of_all_false {n : ℕ} (E : Finset (Fin n)) {F : Fin n → Bool}
    (hF : F = fun _ => false) : failCount E F = 0 := by
  simp [failCount, hF]

theorem failCount_le_card {n : ℕ} (E : Finset (Fin n)) (F : Fin n → Bool) :
    failCount E F ≤ E.card :=
  Finset.card_filter_le _ _

theorem failCount_pos_of_mem {n : ℕ} {E : Finset (Fin n)} {F : Fin n → Bool}
    {i : Fin n} (hiE : i ∈ E) (hFi : F i = true) : 0 < failCount E F :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiE, hFi⟩⟩

private theorem segmentUnitary_modCounterRound_ket {n M : ℕ} (hMpos : 1 ≤ M)
    (E : Finset (Fin n)) (F : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    let I := modCounterRound n M E
    let ℓ := Nat.clog 2 M
    Matrix.toEuclideanCLM (n := Fin I.ancillas → Bool) (𝕜 := ℂ)
      (segmentUnitary (inducedUTS I) 0 k (by omega) (fun j => F ⟨j.1, by omega⟩)).1
      (ket (zeroBits I.ancillas)) =
      ket (Fin.snoc (natToBits ℓ
        (((E.filter fun i => i.1 < k ∧ F i = true).card) % M)) false) := by
  intro I ℓ
  have hMle : M ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num : 1 < 2) M
  induction k with
  | zero =>
    rw [segmentUnitary_zero, OneMemClass.coe_one, map_one, one_apply_eq_self]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change zeroBits (ℓ + 1) (Fin.last ℓ) = Fin.snoc (α := fun _ => Bool) _ false (Fin.last ℓ)
      simp [zeroBits_apply]
    · change zeroBits (ℓ + 1) j.castSucc = Fin.snoc (α := fun _ => Bool) _ false j.castSucc
      simp [zeroBits_apply, natToBits]
  | succ k ih =>
    have hlt : k < n := by omega
    have hseg := segmentUnitary_succ (inducedUTS I) 0 k (by omega)
      (fun j : Fin (k + 1) => F ⟨j.1, by omega⟩)
    have hcoe : (segmentUnitary (inducedUTS I) 0 (k + 1) (by omega)
        (fun j => F ⟨j.1, by omega⟩)).1 =
        (inducedAncillaUnitary I ⟨k, hlt⟩ (F ⟨k, hlt⟩)).1 *
          (segmentUnitary (inducedUTS I) 0 k (by omega)
            (fun j => F ⟨j.1, by omega⟩)).1 := by
      simpa only [inducedUTS_trans, zero_add, Submonoid.coe_mul, Fin.val_castSucc] using
        congrArg Subtype.val hseg
    rw [hcoe, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih (by omega)]
    by_cases hen : (⟨k, hlt⟩ : Fin n) ∈ E
    · have hind : inducedAncillaUnitary I ⟨k, hlt⟩ (F ⟨k, hlt⟩) =
          inducedAncillaBlock (ℓ + 1) (ctrlPermBlock 1 (modIncPerm ℓ M hMle)) (F ⟨k, hlt⟩) := by
        rw [inducedAncillaUnitary_eq]
        dsimp only [I, modCounterRound, ℓ]
        simp only [hen, ↓reduceIte]
        rfl
      rw [hind]
      change Matrix.toEuclideanCLM (n := Fin (ℓ + 1) → Bool) (𝕜 := ℂ)
        (inducedAncillaBlock (ℓ + 1) (ctrlPermBlock 1 (modIncPerm ℓ M hMle)) (F ⟨k, hlt⟩)).1
        (ket (Fin.snoc (natToBits ℓ _) false)) = _
      rw [inducedAncillaBlock_ctrlPerm_ket]
      cases hFk : F ⟨k, hlt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]
        have hfilt : (E.filter fun i => i.1 < k + 1 ∧ F i = true) =
            (E.filter fun i => i.1 < k ∧ F i = true) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiE, hlt1, hFi⟩
            refine ⟨hiE, ?_, hFi⟩
            by_contra hge
            have heq : i = ⟨k, hlt⟩ := Fin.ext (show i.1 = k by omega)
            rw [heq, hFk] at hFi
            exact Bool.noConfusion hFi
          · rintro ⟨hiE, hltk, hFi⟩
            exact ⟨hiE, by omega, hFi⟩
        rw [hfilt]
      · simp only [↓reduceIte]
        have hltM : (E.filter fun i => i.1 < k ∧ F i = true).card % M < M :=
          Nat.mod_lt _ (by omega)
        rw [modIncPerm_natToBits hMle hltM]
        have hfilt : (E.filter fun i => i.1 < k + 1 ∧ F i = true) =
            insert ⟨k, hlt⟩ (E.filter fun i => i.1 < k ∧ F i = true) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hiE, hlt1, hFi⟩
            by_cases hik : i.1 = k
            · left; exact Fin.ext hik
            · right; exact ⟨hiE, by omega, hFi⟩
          · rintro (rfl | ⟨hiE, hltk, hFi⟩)
            · exact ⟨hen, Nat.lt_succ_self k, hFk⟩
            · exact ⟨hiE, by omega, hFi⟩
        have hnotmem : (⟨k, hlt⟩ : Fin n) ∉ E.filter (fun i => i.1 < k ∧ F i = true) := by
          simp
        rw [hfilt, Finset.card_insert_of_notMem hnotmem, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · have hnot : (⟨k, hlt⟩ : Fin n) ∉ I.enabled := hen
      rw [inducedAncillaUnitary_eq]
      simp only [hnot, ↓reduceIte, OneMemClass.coe_one, map_one]
      change (1 : EuclideanSpace ℂ (Fin (ℓ + 1) → Bool) →L[ℂ]
        EuclideanSpace ℂ (Fin (ℓ + 1) → Bool)) _ = _
      rw [one_apply_eq_self]
      have hfilt : (E.filter fun i => i.1 < k + 1 ∧ F i = true) =
          (E.filter fun i => i.1 < k ∧ F i = true) := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiE, hlt1, hFi⟩
          refine ⟨hiE, ?_, hFi⟩
          by_contra hge
          have heq : i = ⟨k, hlt⟩ := Fin.ext (show i.1 = k by omega)
          rw [heq] at hiE
          exact hen hiE
        · rintro ⟨hiE, hltk, hFi⟩
          exact ⟨hiE, by omega, hFi⟩
      rw [hfilt]

/-- On any program `Q` with deterministic failure pattern `F`, any positive-probability readout `r`
of `modCounterRound n M E` is all-zero if and only if `failCount E F % M = 0`. -/
theorem modCounterRound_readout_zero_iff {q n M : ℕ} (hMpos : 1 ≤ M) (E : Finset (Fin n))
    (Q : QuantumProgram q n) {F : Fin n → Bool} (hF : HasDeterministicFailurePattern Q F)
    (r : Readout (modCounterRound n M E))
    (hpos : 0 < readoutProb (modCounterRound n M E)
      (execFinalState (modCounterRound n M E) Q) r) :
    (r = fun _ => false) ↔ failCount E F % M = 0 := by
  classical
  let ℓ := Nat.clog 2 M
  have hMle : M ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num : 1 < 2) M
  let target : Fin (modCounterRound n M E).ancillas → Bool :=
    Fin.snoc (α := fun _ => Bool) (natToBits ℓ (failCount E F % M)) false
  have hfinal : finalState (inducedUTS (modCounterRound n M E)) F = ket target := by
    rw [finalState_eq, inputOperator_eq, inducedUTS_init]
    have h := segmentUnitary_modCounterRound_ket hMpos E F n (le_refl n)
    have hfilt : (E.filter fun i => i.1 < n ∧ F i = true) = (E.filter fun i => F i = true) := by
      ext i; simp
    rw [hfilt] at h
    exact h
  have hr_eq : r = restrictReadout (modCounterRound n M E) target := by
    rw [execFinalState_deterministic (modCounterRound n M E) Q hF,
      readoutProb_prodState (modCounterRound n M E) (norm_bareFinalState Q), hfinal] at hpos
    by_contra hne
    have hzero : measureProb (ket target)
        (Finset.univ.filter fun y => restrictReadout (modCounterRound n M E) y = r) = 0 := by
      rw [measureProb]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyr := (Finset.mem_filter.mp hy).2
      have hyn : y ≠ target := by
        intro heq; apply hne; rw [← hyr, heq]
      simp [ket_apply, hyn]
    have hpos' : 0 < measureProb (ket target)
        (Finset.univ.filter fun y => restrictReadout (modCounterRound n M E) y = r) := by
      convert hpos
    linarith
  rw [hr_eq]
  have hlt2 : failCount E F % M < 2 ^ ℓ := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hMle
  constructor
  · intro h
    have hbits : natToBits ℓ (failCount E F % M) = zeroBits ℓ := by
      ext j
      have hmem : j.castSucc ∈ (modCounterRound n M E).measured := by
        change j.castSucc ∈ Finset.univ.filter fun a : Fin (ℓ + 1) => a.1 < ℓ
        simp [j.2]
      have hj := congrFun h ⟨j.castSucc, hmem⟩
      rw [restrictReadout_apply] at hj
      simpa [target, Fin.snoc_castSucc, zeroBits_apply] using hj
    rw [← bitsToNat_natToBits hlt2, hbits, bitsToNat_zeroBits]
  · intro h0
    ext ⟨a, ha⟩
    rw [restrictReadout_apply]
    have ha_lt : a.1 < ℓ := by
      change a ∈ Finset.univ.filter fun b : Fin (ℓ + 1) => b.1 < ℓ at ha
      exact (Finset.mem_filter.mp ha).2
    have ha_eq : a = (⟨a.1, ha_lt⟩ : Fin ℓ).castSucc := by ext; rfl
    change Fin.snoc (α := fun _ => Bool) (natToBits ℓ (failCount E F % M)) false a = false
    rw [ha_eq, Fin.snoc_castSucc, h0, natToBits_zero, zeroBits_apply]

/-! ### Table 1: Single-round `ExistFail` tightness (`thm:single-round-exist-tightness`) -/

/-- Single-round `ExistFail` lower bound: any 1-round strategy solving `ExistFail` satisfies
`n + 1 ≤ 2 ^ S`, i.e., `Nat.clog 2 (n + 1) ≤ S` (Table 1, from `lem:reduction`,
`lem:answer-separation`, and `thm:unitary-dim-lb`). -/
theorem single_round_exist_lb {n : ℕ} (S : Strategy n 1)
    (hS : S.SolvesTask (@taskExist n)) :
    n + 1 ≤ 2 ^ S.spaceBudget ∧ Nat.clog 2 (n + 1) ≤ S.spaceBudget := by
  have huts := strategy_to_uts_reduction_exist S hS
  have horth : ∀ x : Fin n → Bool, x ≠ zeroBits n →
      inner ℂ (finalState ((inducedMultiUTS S).rounds 0) (zeroBits n))
        (finalState ((inducedMultiUTS S).rounds 0) x) = 0 := by
    intro x hx
    have hne : taskExist (zeroBits n) ≠ taskExist x := by
      have h0 : taskExist (zeroBits n) = false :=
        (taskExist_eq_false_iff _).mpr (funext (zeroBits_apply n))
      have h1 : taskExist x ≠ false := fun h =>
        hx (((taskExist_eq_false_iff x).mp h).trans (funext (zeroBits_apply n)).symm)
      rw [h0]
      exact h1.symm
    rcases answer_separation (inducedMultiUTS S) taskExist huts hne with ⟨t, _, ht⟩
    have ht0 : t = 0 := Subsingleton.elim t 0
    subst ht0
    exact ht
  have hdim : n + 1 ≤ Fintype.card (Fin (S.rounds 0).ancillas → Bool) :=
    unitary_dim_lb ((inducedMultiUTS S).rounds 0) horth
  have hpow : n + 1 ≤ 2 ^ (S.rounds 0).ancillas := by simpa using hdim
  have hle : n + 1 ≤ 2 ^ S.spaceBudget :=
    hpow.trans (Nat.pow_le_pow_right (by norm_num) (S.ancillas_le_spaceBudget 0))
  exact ⟨hle, (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle⟩

/-- **Table 1 (`thm:single-round-exist-tightness`, `main.tex:239`)**:
Single-round space complexity of `ExistFail` is tightly `Θ(log n)`:
every 1-round solver uses at least `⌈log₂(n + 1)⌉` ancillas, and the reversible modular counter
solves `ExistFail` in 1 round with `⌈log₂(n + 1)⌉ + 1` ancillas. -/
theorem single_round_exist_tightness (n : ℕ) :
    (∀ S : Strategy n 1, S.SolvesTask (@taskExist n) → Nat.clog 2 (n + 1) ≤ S.spaceBudget) ∧
    (∃ S : Strategy n 1, S.SolvesTask (@taskExist n) ∧ S.spaceBudget = Nat.clog 2 (n + 1) + 1) := by
  refine ⟨fun S hS => (single_round_exist_lb S hS).2, ?_⟩
  let S : Strategy n 1 := ⟨fun _ => modCounterRound n (n + 1) Finset.univ⟩
  refine ⟨S, ?_, ?_⟩
  · rw [Strategy.solvesTask_iff]
    refine ⟨fun R => decide (R 0 ≠ fun _ => false), fun q Q F hF R hpos => ?_⟩
    have h0pos : 0 < readoutProb (S.rounds 0) (execFinalState (S.rounds 0) Q) (R 0) := by
      rw [Strategy.transcriptProb_eq, Fin.prod_univ_one] at hpos
      exact hpos
    have hiff := modCounterRound_readout_zero_iff (n := n) (M := n + 1) (by omega)
      Finset.univ Q hF (R 0) h0pos
    have hlt : failCount Finset.univ F < n + 1 := by
      have hle := failCount_le_card (Finset.univ : Finset (Fin n)) F
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [Nat.mod_eq_of_lt hlt] at hiff
    cases hEx : taskExist F
    · rw [taskExist_eq_false_iff] at hEx
      rw [decide_eq_false_iff_not, not_not]
      exact hiff.mpr (failCount_eq_zero_of_all_false Finset.univ hEx)
    · rw [taskExist_eq_true_iff] at hEx
      rcases hEx with ⟨i, hi⟩
      have hcpos : 0 < failCount Finset.univ F := failCount_pos_of_mem (Finset.mem_univ i) hi
      rw [decide_eq_true_iff]
      intro hzero
      have hc0 := hiff.mp hzero
      omega
  · rw [Strategy.spaceBudget_eq]
    simp [S, modCounterRound_ancillas]

/-! ### Table 1: Disjoint multi-round `ExistFail` (`thm:multi-round-disjoint-exist-complexity`) -/

/-- Helper: restrict a 1-round UTS on `n` bits to an order-preserving subset `E` of size `m`,
fixing bits outside `E` to `0` (where disabled transitions are identities). -/
private noncomputable def restrictUTS {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (E : Finset (Fin n)) :
    UnitaryTransitionSystem E.card ι where
  trans j b := U.trans (E.orderEmbOfFin rfl j) b
  init := U.init
  init_norm := U.init_norm

private theorem finalState_restrictUTS_of_disabled_one {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : UnitaryTransitionSystem n ι) (E : Finset (Fin n))
    (hdis : ∀ i : Fin n, i ∉ E → ∀ b : Bool, U.trans i b = 1)
    (y : Fin E.card → Bool) :
    let lift : Fin n → Bool := fun i =>
      if h : i ∈ E then y ((E.orderIsoOfFin rfl).symm ⟨i, h⟩) else false
    finalState (restrictUTS U E) y = finalState U lift := by
  intro lift
  have hgen : ∀ (k : ℕ) (hk : k ≤ n),
      let cnt := (E.filter fun i : Fin n => i.1 < k).card
      have hcnt : cnt ≤ E.card := Finset.card_filter_le _ _
      segmentUnitary (restrictUTS U E) 0 cnt (by omega) (fun j => y ⟨j.1, by omega⟩) =
        segmentUnitary U 0 k (by omega) (fun j => lift ⟨j.1, by omega⟩) := by
    intro k hk
    induction k with
    | zero =>
      have hcnt0 : (E.filter fun i : Fin n => i.1 < 0).card = 0 := by simp
      dsimp only
      calc segmentUnitary (restrictUTS U E) 0 (E.filter fun i : Fin n => i.1 < 0).card
            (by omega) (fun j => y ⟨j.1, by omega⟩)
          = segmentUnitary (restrictUTS U E) 0 0 (by omega) (fun j => y ⟨j.1, by omega⟩) :=
              segmentUnitary_cast_len (restrictUTS U E) hcnt0 _ _ _ _ (fun _ => rfl)
        _ = 1 := segmentUnitary_zero _ _ _ _
        _ = segmentUnitary U 0 0 (by omega) (fun j => lift ⟨j.1, by omega⟩) :=
              (segmentUnitary_zero _ _ _ _).symm
    | succ k ih =>
      have hlt : k < n := by omega
      have hle : k ≤ n := by omega
      have ihk := ih hle
      have hR := segmentUnitary_succ U 0 k (by omega) (fun j : Fin (k + 1) => lift ⟨j.1, by omega⟩)
      dsimp only at ihk ⊢
      by_cases hkE : (⟨k, hlt⟩ : Fin n) ∈ E
      · have hfilt : (E.filter fun i : Fin n => i.1 < k + 1) =
            insert ⟨k, hlt⟩ (E.filter fun i : Fin n => i.1 < k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hiE, h1⟩
            by_cases hik : i.1 = k
            · left; exact Fin.ext hik
            · right; exact ⟨hiE, by omega⟩
          · rintro (rfl | ⟨hiE, h1⟩)
            · exact ⟨hkE, Nat.lt_succ_self k⟩
            · exact ⟨hiE, by omega⟩
        have hnotmem : (⟨k, hlt⟩ : Fin n) ∉ E.filter (fun i : Fin n => i.1 < k) := by simp
        have hcard_succ : (E.filter fun i : Fin n => i.1 < k + 1).card =
            (E.filter fun i : Fin n => i.1 < k).card + 1 := by
          rw [hfilt, Finset.card_insert_of_notMem hnotmem]
        let c := (E.filter fun i : Fin n => i.1 < k).card
        have hc_lt : c < E.card := by
          have : c + 1 ≤ E.card := hcard_succ ▸ Finset.card_filter_le _ _
          omega
        have hemb : E.orderEmbOfFin rfl ⟨c, hc_lt⟩ = ⟨k, hlt⟩ := by
          have hbij : (E.orderIsoOfFin rfl).symm ⟨⟨k, hlt⟩, hkE⟩ = ⟨c, hc_lt⟩ := by
            let idx := (E.orderIsoOfFin rfl).symm ⟨⟨k, hlt⟩, hkE⟩
            ext
            change idx.1 = (E.filter fun i : Fin n => i.1 < k).card
            have hset : (E.filter fun i : Fin n => i.1 < k) =
                (Finset.univ.filter fun j : Fin E.card => j.1 < idx.1).image
                  (E.orderEmbOfFin rfl) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hiE, hik⟩
                refine ⟨(E.orderIsoOfFin rfl).symm ⟨i, hiE⟩, ?_, ?_⟩
                · have hlt_sub : (⟨i, hiE⟩ : E) < ⟨⟨k, hlt⟩, hkE⟩ := hik
                  exact (E.orderIsoOfFin rfl).symm.strictMono hlt_sub
                · exact congrArg Subtype.val ((E.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiE⟩)
              · rintro ⟨j, hj, rfl⟩
                refine ⟨Finset.orderEmbOfFin_mem E rfl j, ?_⟩
                have hlt_j : j < idx := hj
                have hmono := (E.orderIsoOfFin rfl).strictMono hlt_j
                have hval : (E.orderIsoOfFin rfl idx).1 = ⟨k, hlt⟩ :=
                  congrArg Subtype.val ((E.orderIsoOfFin rfl).apply_symm_apply ⟨⟨k, hlt⟩, hkE⟩)
                change (E.orderIsoOfFin rfl j).1 < ⟨k, hlt⟩
                rw [← hval]
                exact hmono
            rw [hset, Finset.card_image_of_injective _ (E.orderEmbOfFin rfl).injective]
            have hfin_card : (Finset.univ.filter fun j : Fin E.card => j.1 < idx.1).card =
                idx.1 := by
              have hsub : (Finset.univ.filter fun j : Fin E.card => j.1 < idx.1) =
                  (Finset.range idx.1).attach.image
                    (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) idx.2⟩) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range]
                constructor
                · intro hj; exact ⟨j.1, hj, rfl⟩
                · rintro ⟨m, hm, rfl⟩; exact hm
              rw [hsub, Finset.card_image_of_injective]
              · simp
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            exact hfin_card.symm
          have happly := congrArg (fun j => (E.orderIsoOfFin rfl j).1) hbij
          simpa using happly.symm
        have hlift_k : lift ⟨k, hlt⟩ = y ⟨c, hc_lt⟩ := by
          simp only [lift, hkE, ↓reduceDIte]
          congr 1
          have hsub_eq : (⟨⟨k, hlt⟩, hkE⟩ : E) = E.orderIsoOfFin rfl ⟨c, hc_lt⟩ :=
            Subtype.ext hemb.symm
          exact (E.orderIsoOfFin rfl).symm_apply_eq.mpr hsub_eq
        have hL : segmentUnitary (restrictUTS U E) 0 (E.filter fun i => i.1 < k + 1).card
            (by omega) (fun j => y ⟨j.1, by omega⟩) =
            U.trans ⟨k, hlt⟩ (lift ⟨k, hlt⟩) *
              segmentUnitary (restrictUTS U E) 0 c (by omega) (fun j => y ⟨j.1, by omega⟩) := by
          have hcast : segmentUnitary (restrictUTS U E) 0 (E.filter fun i => i.1 < k + 1).card
              (by omega) (fun j => y ⟨j.1, by omega⟩) =
              segmentUnitary (restrictUTS U E) 0 (c + 1) (by omega)
                (fun j => y ⟨j.1, by omega⟩) :=
            segmentUnitary_cast_len (restrictUTS U E) hcard_succ _ _ _ _ (fun _ => rfl)
          rw [hcast, segmentUnitary_succ]
          simp only [restrictUTS, zero_add, hemb, hlift_k]
          rfl
        rw [hL, ihk]
        simpa only [zero_add, Fin.val_castSucc] using hR.symm
      · have hfilt : (E.filter fun i : Fin n => i.1 < k + 1) =
            (E.filter fun i : Fin n => i.1 < k) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiE, h1⟩
            refine ⟨hiE, ?_⟩
            by_contra hge
            have heq : i = ⟨k, hlt⟩ := Fin.ext (show i.1 = k by omega)
            rw [heq] at hiE
            exact hkE hiE
          · rintro ⟨hiE, h1⟩; exact ⟨hiE, by omega⟩
        have hR' : segmentUnitary U 0 (k + 1) (by omega) (fun j => lift ⟨j.1, by omega⟩) =
            segmentUnitary U 0 k (by omega) (fun j => lift ⟨j.1, by omega⟩) := by
          rw [hR]
          have h1 : U.trans ⟨0 + k, by omega⟩ (lift ⟨k, hlt⟩) = 1 := by
            have : (⟨0 + k, by omega⟩ : Fin n) = ⟨k, hlt⟩ := by ext; dsimp; omega
            rw [this]
            exact hdis ⟨k, hlt⟩ hkE _
          rw [h1, one_mul]
          rfl
        rw [hR', ← ihk]
        have hce : (E.filter fun i : Fin n => i.1 < k + 1).card =
            (E.filter fun i : Fin n => i.1 < k).card := by rw [hfilt]
        exact segmentUnitary_cast_len (restrictUTS U E) hce _ _ _ _ (fun _ => rfl)
  have hn := hgen n (le_refl n)
  have hfilt_n : (E.filter fun i : Fin n => i.1 < n) = E := by
    ext i; simp
  dsimp only at hn
  rw [finalState_eq, finalState_eq, inputOperator_eq, inputOperator_eq]
  have hinit : (restrictUTS U E).init = U.init := rfl
  rw [hinit]
  congr 2
  have hce : (E.filter fun i : Fin n => i.1 < n).card = E.card := by rw [hfilt_n]
  have hcast : segmentUnitary (restrictUTS U E) 0 E.card (by omega) y =
      segmentUnitary U 0 n (by omega) lift :=
    (segmentUnitary_cast_len (restrictUTS U E) hce.symm _ _ _ _ (fun _ => rfl)).trans hn
  exact congrArg Subtype.val hcast

/-- Disjoint multi-round `ExistFail` lower bound: any disjoint `T`-round strategy (`1 ≤ T`)
solving `ExistFail` satisfies `1 + ⌈n / T⌉ ≤ 2 ^ S`, i.e., `Nat.clog 2 (1 + ⌈n / T⌉) ≤ S`. -/
theorem multi_round_disjoint_exist_lb {n T : ℕ} (hT : 1 ≤ T) (S : Strategy n T)
    (hdisj : S.isDisjoint) (hS : S.SolvesTask (@taskExist n)) :
    1 + ceilDiv n T ≤ 2 ^ S.spaceBudget ∧ Nat.clog 2 (1 + ceilDiv n T) ≤ S.spaceBudget := by
  have huts := strategy_to_uts_reduction_exist S hS
  -- Step 1: Every assertion must be enabled in some round.
  have hcov : ∀ i : Fin n, ∃ t : Fin T, i ∈ (S.rounds t).enabled := by
    intro i
    by_contra hnone
    push Not at hnone
    let x : Fin n → Bool := fun j => decide (j = i)
    have hne : taskExist (zeroBits n) ≠ taskExist x := by
      have h0 : taskExist (zeroBits n) = false :=
        (taskExist_eq_false_iff _).mpr (funext (zeroBits_apply n))
      have h1 : taskExist x = true := (taskExist_eq_true_iff x).mpr ⟨i, by simp [x]⟩
      rw [h0, h1]; decide
    rcases answer_separation (inducedMultiUTS S) taskExist huts hne with ⟨t, _, ht⟩
    have hsame : finalState (inducedUTS (S.rounds t)) x =
        finalState (inducedUTS (S.rounds t)) (zeroBits n) := by
      rw [finalState_eq, finalState_eq, inputOperator_eq, inputOperator_eq]
      congr 2
      have hseg_eq : ∀ (k : ℕ) (hk : k ≤ n),
          segmentUnitary (inducedUTS (S.rounds t)) 0 k (by omega) (fun j => x ⟨j.1, by omega⟩) =
          segmentUnitary (inducedUTS (S.rounds t)) 0 k (by omega)
            (fun j => zeroBits n ⟨j.1, by omega⟩) := by
        intro k hk
        induction k with
        | zero => simp only [segmentUnitary_zero]
        | succ k ih =>
          rw [segmentUnitary_succ, segmentUnitary_succ]
          simp only [Fin.val_castSucc]
          rw [ih (by omega)]
          congr 1
          simp only [inducedUTS_trans, zero_add]
          by_cases hki : (⟨k, by omega⟩ : Fin n) = i
          · rw [hki, inducedAncillaUnitary_eq, inducedAncillaUnitary_eq]
            simp [hnone t]
          · have hxk : x ⟨k, by omega⟩ = false := by simp [x, hki]
            simp [hxk, zeroBits_apply]
      exact congrArg Subtype.val (hseg_eq n (le_refl n))
    rw [inducedMultiUTS_rounds, hsame, inner_self_eq_norm_sq_to_K, norm_finalState] at ht
    simp at ht
  -- Step 2: By disjointness and pigeonhole, some round enables at least `⌈n / T⌉` assertions.
  have hsum_card : ∑ t : Fin T, (S.rounds t).enabled.card = n := by
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion (fun t : Fin T => (S.rounds t).enabled) = Finset.univ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact hcov i
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro t₁ _ t₂ _ hne
      exact (Strategy.isDisjoint_iff S).mp hdisj t₁ t₂ hne
  have hex_large : ∃ t₀ : Fin T, ceilDiv n T ≤ (S.rounds t₀).enabled.card := by
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨⟨0, hT⟩, ?_⟩
      have hc0 : ceilDiv 0 T = 0 := by
        have hle := ceilDiv_mul_le 0 T
        by_contra hne
        have h1 : 1 ≤ ceilDiv 0 T := Nat.pos_of_ne_zero hne
        have h2 : T ≤ ceilDiv 0 T * T := by simpa using Nat.mul_le_mul_right T h1
        omega
      omega
    · have hceil_pos : 1 ≤ ceilDiv n T := by
        have hle := le_ceilDiv_mul (n := n) hT
        by_contra h0
        have hc0 : ceilDiv n T = 0 := by omega
        rw [hc0, zero_mul] at hle
        omega
      by_contra hlt
      push Not at hlt
      have hle_each : ∀ t : Fin T, (S.rounds t).enabled.card ≤ ceilDiv n T - 1 := fun t => by
        have := hlt t; omega
      have hsum_le : ∑ t : Fin T, (S.rounds t).enabled.card ≤ T * (ceilDiv n T - 1) := by
        calc ∑ t : Fin T, (S.rounds t).enabled.card
            ≤ ∑ _t : Fin T, (ceilDiv n T - 1) := Finset.sum_le_sum fun t _ => hle_each t
          _ = T * (ceilDiv n T - 1) := by simp
      have hprod_lt : (ceilDiv n T - 1) * T < n := by
        have h1 : (ceilDiv n T - 1) * T + T = ceilDiv n T * T := by
          have : (ceilDiv n T - 1 + 1) * T = ceilDiv n T * T := by
            congr 1; omega
          linarith [Nat.add_one_mul (ceilDiv n T - 1) T]
        have h2 := ceilDiv_mul_le n T
        omega
      have hcomm : T * (ceilDiv n T - 1) = (ceilDiv n T - 1) * T := Nat.mul_comm _ _
      omega
  rcases hex_large with ⟨t₀, ht₀⟩
  -- Step 3: Restrict round `t₀` to its enabled set `E₀`.
  let E₀ := (S.rounds t₀).enabled
  have hdis_t₀ : ∀ i : Fin n, i ∉ E₀ → ∀ b : Bool,
      (inducedUTS (S.rounds t₀)).trans i b = 1 := by
    intro i hi b
    rw [inducedUTS_trans, inducedAncillaUnitary_eq]
    simp [E₀, hi]
  have horth_res : ∀ y : Fin E₀.card → Bool, y ≠ zeroBits E₀.card →
      inner ℂ (finalState (restrictUTS (inducedUTS (S.rounds t₀)) E₀) (zeroBits E₀.card))
        (finalState (restrictUTS (inducedUTS (S.rounds t₀)) E₀) y) = 0 := by
    intro y hy
    let lift : Fin n → Bool := fun i =>
      if h : i ∈ E₀ then y ((E₀.orderIsoOfFin rfl).symm ⟨i, h⟩) else false
    have hlift_ne : lift ≠ zeroBits n := by
      intro heq
      apply hy
      ext j
      have hmem := Finset.orderEmbOfFin_mem E₀ rfl j
      have hval := congrFun heq (E₀.orderEmbOfFin rfl j)
      simp only [lift, hmem, ↓reduceDIte, zeroBits_apply] at hval
      have hsym : (E₀.orderIsoOfFin rfl).symm ⟨E₀.orderEmbOfFin rfl j, hmem⟩ = j :=
        (E₀.orderIsoOfFin rfl).symm_apply_apply j
      rw [hsym] at hval
      simpa [zeroBits_apply] using hval
    have hne_task : taskExist (zeroBits n) ≠ taskExist lift := by
      have h0 : taskExist (zeroBits n) = false :=
        (taskExist_eq_false_iff _).mpr (funext (zeroBits_apply n))
      have h1 : taskExist lift ≠ false := fun h =>
        hlift_ne (((taskExist_eq_false_iff _).mp h).trans (funext (zeroBits_apply n)).symm)
      rw [h0]; exact h1.symm
    rcases answer_separation (inducedMultiUTS S) taskExist huts hne_task with ⟨t, _, ht⟩
    have ht_eq : t = t₀ := by
      by_contra htne
      have hdisj_t : Disjoint (S.rounds t).enabled E₀ :=
        (Strategy.isDisjoint_iff S).mp hdisj t t₀ htne
      have hsame : finalState (inducedUTS (S.rounds t)) lift =
          finalState (inducedUTS (S.rounds t)) (zeroBits n) := by
        rw [finalState_eq, finalState_eq, inputOperator_eq, inputOperator_eq]
        congr 2
        have hseg_eq : ∀ (k : ℕ) (hk : k ≤ n),
            segmentUnitary (inducedUTS (S.rounds t)) 0 k (by omega)
              (fun j => lift ⟨j.1, by omega⟩) =
            segmentUnitary (inducedUTS (S.rounds t)) 0 k (by omega)
              (fun j => zeroBits n ⟨j.1, by omega⟩) := by
          intro k hk
          induction k with
          | zero => simp only [segmentUnitary_zero]
          | succ k ih =>
            rw [segmentUnitary_succ, segmentUnitary_succ]
            simp only [Fin.val_castSucc]
            rw [ih (by omega)]
            congr 1
            simp only [inducedUTS_trans, zero_add]
            by_cases hE : (⟨k, by omega⟩ : Fin n) ∈ E₀
            · have hnot : (⟨k, by omega⟩ : Fin n) ∉ (S.rounds t).enabled :=
                Finset.disjoint_right.mp hdisj_t hE
              rw [inducedAncillaUnitary_eq, inducedAncillaUnitary_eq]
              simp [hnot]
            · simp [lift, hE, zeroBits_apply]
        exact congrArg Subtype.val (hseg_eq n (le_refl n))
      rw [inducedMultiUTS_rounds, hsame, inner_self_eq_norm_sq_to_K, norm_finalState] at ht
      simp at ht
    subst ht_eq
    have hzero_lift : (fun i : Fin n =>
        if h : i ∈ E₀ then zeroBits E₀.card ((E₀.orderIsoOfFin rfl).symm ⟨i, h⟩) else false) =
        zeroBits n := by
      ext i; by_cases h : i ∈ E₀ <;> simp [h, zeroBits_apply]
    rw [finalState_restrictUTS_of_disabled_one (inducedUTS (S.rounds t)) E₀ hdis_t₀
        (zeroBits E₀.card),
      finalState_restrictUTS_of_disabled_one (inducedUTS (S.rounds t)) E₀ hdis_t₀ y,
      hzero_lift]
    rw [inducedMultiUTS_rounds] at ht
    exact ht
  have hdim : E₀.card + 1 ≤ Fintype.card (Fin (S.rounds t₀).ancillas → Bool) :=
    unitary_dim_lb (restrictUTS (inducedUTS (S.rounds t₀)) E₀) horth_res
  have hpow : E₀.card + 1 ≤ 2 ^ (S.rounds t₀).ancillas := by simpa using hdim
  have hE₀ : E₀.card = (S.rounds t₀).enabled.card := rfl
  have hle : 1 + ceilDiv n T ≤ 2 ^ S.spaceBudget := by
    have h1 : 1 + ceilDiv n T ≤ E₀.card + 1 := by omega
    exact h1.trans (hpow.trans (Nat.pow_le_pow_right (by norm_num) (S.ancillas_le_spaceBudget t₀)))
  exact ⟨hle, (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle⟩

/-- **Table 1 (`thm:multi-round-disjoint-exist-complexity`, `main.tex:240`)**:
For all `1 ≤ T`, the disjoint multi-round space complexity of `ExistFail` is tightly
`Θ(log(1 + n / T))`: every disjoint `T`-round solver uses at least `⌈log₂(1 + ⌈n / T⌉)⌉`
ancillas, and partitioning assertions into `T` disjoint blocks with a modular counter per block
uses `⌈log₂(1 + ⌈n / T⌉)⌉ + 1` ancillas. -/
theorem multi_round_disjoint_exist_complexity {n T : ℕ} (hT : 1 ≤ T) :
    (∀ S : Strategy n T, S.isDisjoint → S.SolvesTask (@taskExist n) →
      Nat.clog 2 (1 + ceilDiv n T) ≤ S.spaceBudget) ∧
    (∃ S : Strategy n T, S.isDisjoint ∧ S.SolvesTask (@taskExist n) ∧
      S.spaceBudget = Nat.clog 2 (1 + ceilDiv n T) + 1) := by
  refine ⟨fun S hdisj hS => (multi_round_disjoint_exist_lb hT S hdisj hS).2, ?_⟩
  let M := 1 + ceilDiv n T
  let S : Strategy n T := ⟨fun t => modCounterRound n M (partitionBlock n T t)⟩
  have hdisj : S.isDisjoint := by
    rw [Strategy.isDisjoint_iff]
    intro t₁ t₂ hne
    exact partitionBlock_disjoint n T hne
  have hsp : S.spaceBudget = Nat.clog 2 M + 1 := by
    rw [Strategy.spaceBudget_eq]
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => le_refl _
    · exact Finset.le_sup (f := fun t : Fin T => (S.rounds t).ancillas) (Finset.mem_univ ⟨0, hT⟩)
  refine ⟨S, hdisj, ?_, hsp⟩
  rw [Strategy.solvesTask_iff]
  refine ⟨fun R => decide (∃ t : Fin T, R t ≠ fun _ => false), fun q Q F hF R hpos => ?_⟩
  have hR_iff : ∀ t : Fin T,
      (R t = fun _ => false) ↔ failCount (partitionBlock n T t) F % M = 0 := by
    intro t
    have htpos : 0 < readoutProb (S.rounds t) (execFinalState (S.rounds t) Q) (R t) := by
      by_contra hle
      have h0 : readoutProb (S.rounds t) (execFinalState (S.rounds t) Q) (R t) = 0 :=
        le_antisymm (not_lt.mp hle) (readoutProb_nonneg _ _ _)
      have hp0 : S.transcriptProb Q R = 0 := by
        rw [Strategy.transcriptProb_eq]
        exact Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    exact modCounterRound_readout_zero_iff (by omega) (partitionBlock n T t) Q hF (R t) htpos
  cases hEx : taskExist F
  · rw [taskExist_eq_false_iff] at hEx
    rw [decide_eq_false_iff_not]
    push Not
    intro t
    rw [hR_iff t, failCount_eq_zero_of_all_false _ hEx, Nat.zero_mod]
  · rw [taskExist_eq_true_iff] at hEx
    rcases hEx with ⟨i, hi⟩
    rcases exists_mem_partitionBlock hT i with ⟨t, hi_mem⟩
    rw [decide_eq_true_iff]
    refine ⟨t, ?_⟩
    intro hzero
    have hmod0 := (hR_iff t).mp hzero
    have hltM : failCount (partitionBlock n T t) F < M := by
      have h1 := failCount_le_card (partitionBlock n T t) F
      have h2 := partitionBlock_card_le n T t
      omega
    rw [Nat.mod_eq_of_lt hltM] at hmod0
    have hpos_c := failCount_pos_of_mem hi_mem hi
    omega

end Papers.arxiv_2607_11665
