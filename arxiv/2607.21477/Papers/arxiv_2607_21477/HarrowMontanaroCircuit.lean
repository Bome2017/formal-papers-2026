module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21477.HarrowMontanaroCircuitStages

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harrow–Montanaro Two-Merlin Verifier Analysis and `QMA(k)` Inclusion

Exact quantum evaluation of `hmSimulatorFamily`, operator equality and separability of its
accepting operator (`UniformVerifierFamily.acceptOp`), the complexity-class inclusion
`QMA_m(k)_{σ,c} ⊆ QMA_{km}(2)_{1 - (1 - σ)² / 4, (1 + c) / 2}` (`prop:hm-improved-parameter`,
`eq:hm-improved-inclusion`), and concrete non-degenerate non-vacuity witnesses for *An Optimal
Analysis of the Product Test* (`arXiv:2607.21477`).

## Main definitions

* `Papers.arxiv_2607_21477.hmSimulatorAcceptMatrix`: matrix of
  `(hmSimulatorFamily V hw hk).acceptOp x` on the two-Merlin computational basis.

## Main results

* `Papers.arxiv_2607_21477.hmSimulatorFamily_acceptProb_eq`: on every input `x` and every
  two-Merlin witness state `Ψ`, the simulator accepts with probability `Re Tr(M_HM |Ψ⟩⟨Ψ|)`.
* `Papers.arxiv_2607_21477.hmSimulatorFamily_acceptOp_eq_and_separable`: exact equality of the
  simulator accepting operator with `M_HM` and separability across the two Merlins
  (`IsSeparableOp`).
* `Papers.arxiv_2607_21477.hm_improved_inclusion`:
  `QMA_m(k)_{σ,c} ⊆ QMA_{km}(2)_{1 - (1 - σ)² / 4, (1 + c) / 2}` (`eq:hm-improved-inclusion`).
* `Papers.arxiv_2607_21477.witness_exact_product_test_curve_bell`,
  `Papers.arxiv_2607_21477.witness_hm_improved_inclusion_nontrivial`: concrete non-degenerate
  joint-hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Matrix Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open scoped ComplexOrder

/-! ### Stage-by-stage quantum state evolution of `hmSimulatorFamily` -/

private def hmJoinW {M : ℕ} (w₁ w₂ : Fin M → Bool) : Fin (2 * M) → Bool :=
  BitString.blocksEquiv.symm fun r : Fin 2 => if r = 0 then w₁ else w₂

private noncomputable def hmCoeff3 {k p : ℕ} (Ψ : Qubits (2 * (k * p)))
    (c₁ : Bool) (s : Fin k → Bool) (w₁ w₂ : Fin (k * p) → Bool) : ℂ :=
  if c₁ then
    if s = fun _ => false then (2 : ℂ)⁻¹ * Ψ.ofLp (hmJoinW w₁ w₂) else 0
  else
    (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ k *
      ∑ r : Fin k → Bool,
        (∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
          Ψ.ofLp (hmJoinW (swapBlocks r w₁ w₂) (swapBlocks r w₂ w₁))

private noncomputable def hmSliceVec {k p : ℕ} (Ψ : Qubits (2 * (k * p)))
    (c₁ c₂ : Bool) (s : Fin k → Bool) (w_spec : Fin (k * p) → Bool) : Qubits (k * p) :=
  WithLp.toLp 2 fun w_run =>
    if c₁ && c₂ then hmCoeff3 Ψ c₁ s w_spec w_run else hmCoeff3 Ψ c₁ s w_run w_spec

private def hmSliceOut {n p k W : ℕ} (x : List Bool)
    (c₁ c₂ : Bool) (s : Fin k → Bool) (w_spec : Fin (k * p) → Bool) :
    Fin (hmWidth n p k W) → Bool :=
  hmBits (n := n) (p := p) (k := k) (W := W)
    x (fun _ => false) (fun _ => false) w_spec c₁ c₂ (c₁ && c₂) s

private theorem hmStage0_eq {p k W : ℕ} (x : List Bool) (Ψ : Qubits (2 * (k * p)))
    (hfit : x.length + 2 * (k * p) ≤ hmWidth x.length p k W) :
    embedState (blockEmb x.length hfit) (inputState (hmWidth x.length p k W) x) Ψ =
      ∑ w₁ : Fin (k * p) → Bool, ∑ w₂ : Fin (k * p) → Bool,
        Ψ.ofLp (hmJoinW w₁ w₂) •
          ket (hmBits (n := x.length) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ false false false (fun _ => false)) := by
  let n := x.length
  let M := k * p
  let O := n + 2 * M
  rw [embedState_eq_sum]
  let eJ : ((Fin M → Bool) × (Fin M → Bool)) ≃ (Fin (2 * M) → Bool) :=
    { toFun := fun q => hmJoinW q.1 q.2
      invFun := fun z => (BitString.block z 0, BitString.block z 1)
      left_inv := fun ⟨w₁, w₂⟩ => by
        ext i
        · simp [hmJoinW]
        · simp [hmJoinW]
      right_inv := fun z => by
        apply (BitString.blocksEquiv (m := 2) (k := M)).injective
        ext r i
        fin_cases r
        · simp [hmJoinW]
        · simp [hmJoinW] }
  rw [← Fintype.sum_equiv eJ
    (fun q => Ψ.ofLp (eJ q) • ket (glue (blockEmb x.length hfit) (eJ q)
      (inputState (hmWidth x.length p k W) x)))
    (fun z => Ψ.ofLp z • ket (glue (blockEmb x.length hfit) z
      (inputState (hmWidth x.length p k W) x)))
    (fun _ => rfl), Fintype.sum_prod_type]
  refine sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
  simp only [eJ, Equiv.coe_fn_mk]
  congr 1
  apply congrArg ket
  refine funext_readBit fun q => ?_
  by_cases hqN : q < hmWidth n p k W
  · by_cases h1 : q < n
    · rw [readBit_of_lt _ hqN, glue_blockEmb_apply, dite_eq_right (by dsimp only; omega),
        readBit_hmBits_of_lt_n _ _ _ _ _ _ _ _ h1]
      rfl
    · by_cases h2 : q < n + M
      · rw [readBit_of_lt _ hqN, glue_blockEmb_apply, dite_eq_left (by dsimp only; omega)]
        have hm1 := readBit_hmBits_m1 (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ false false false (fun _ => false) (t := q - n) (by omega)
        have hadd : n + (q - n) = q := by omega
        rw [hadd] at hm1
        rw [hm1]
        have hdiv : (q - n) / M = 0 := Nat.div_eq_of_lt (by omega)
        have hmod : (q - n) % M = q - n := Nat.mod_eq_of_lt (by omega)
        simp only [hmJoinW, BitString.blocksEquiv_symm_apply, finProdFinEquiv_symm_apply]
        have h0 : (⟨q - x.length, by omega⟩ : Fin (2 * (k * p))).divNat = 0 := Fin.ext hdiv
        rw [h0, ite_eq_left rfl]
        congr 1; exact Fin.ext hmod
      · by_cases h3 : q < O
        · rw [readBit_of_lt _ hqN, glue_blockEmb_apply, dite_eq_left (by dsimp only; omega)]
          have hm2 := readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ false false false (fun _ => false)
            (t := q - (n + M)) (by omega)
          have hadd : n + k * p + (q - (n + M)) = q := by dsimp only [M]; omega
          rw [hadd] at hm2
          rw [hm2]
          have hdiv : (q - n) / M = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have hmod : (q - n) % M = q - (n + M) := by
            have h := Nat.div_add_mod (q - n) M
            rw [hdiv, mul_one] at h
            omega
          simp only [hmJoinW, BitString.blocksEquiv_symm_apply, finProdFinEquiv_symm_apply]
          have h1' : (⟨q - x.length, by omega⟩ : Fin (2 * (k * p))).divNat ≠ 0 := by
            intro h
            have hv : (q - n) / M = 0 := congrArg Fin.val h
            omega
          rw [ite_eq_right h1']
          congr 1; exact Fin.ext hmod
        · rw [readBit_of_lt _ hqN, glue_blockEmb_apply, dite_eq_right (by dsimp only; omega),
            readBit_hmBits_of_ge_O_zero x w₁ w₂ (by omega)]
          simp only [inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show x.length ≤ q by omega), Option.getD_none]
  · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]

private theorem hmStage1_ket {n p k W : ℕ} (x : List Bool) (w₁ w₂ : Fin (k * p) → Bool) :
    let B := n + 2 * (k * p) + W
    Circuit.eval (Circuit.ofCodes (hmWidth n p k W) (hadamardCodes B 2 ++ hadamardCodes (B + 7) k))
      (ket (hmBits (n := n) (p := p) (k := k) (W := W)
        x (fun _ => false) w₁ w₂ false false false (fun _ => false))) =
      ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ r : Fin k → Bool,
        ((2 : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) •
          ket (hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ c₁ c₂ false r) := by
  intro B
  have hWge := hmWidth_ge n p k W
  have hB2 : B + 2 ≤ hmWidth n p k W := by dsimp only [B]; omega
  have hBq : B + 7 + k ≤ hmWidth n p k W := by dsimp only [B]; omega
  have hsqrt2sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    push_cast; rfl
  rw [Circuit.ofCodes_append, Circuit.eval_append, eval_hadamardCodes_ket hB2 _ (fun i => by
    rw [← readBit_fin (hmBits (n := n) (p := p) (k := k) (W := W)
      x (fun _ => false) w₁ w₂ false false false (fun _ => false)) (blockEmb B hB2 i)]
    fin_cases i
    · simpa [blockEmb_apply_val, B] using readBit_hmBits_coin (n := n) (p := p) (k := k) (W := W)
        x (fun _ => false) w₁ w₂ false false false (fun _ => false)
    · simpa [blockEmb_apply_val, B, Nat.add_comm] using
        readBit_hmBits_coin2 (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ false false false (fun _ => false))]
  simp only [map_sum, map_smul, hsqrt2sq]
  have hglue1 (b : Fin 2 → Bool) :
      glue (blockEmb B hB2) b
        (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ false false false (fun _ => false)) =
      hmBits (n := n) (p := p) (k := k) (W := W)
        x (fun _ => false) w₁ w₂ (b 0) (b 1) false (fun _ => false) := by
    refine funext_readBit fun q => ?_
    by_cases hqN : q < hmWidth n p k W
    · by_cases hqB : q = B
      · subst hqB
        rw [readBit_of_lt _ hqN, glue_blockEmb_apply, dite_eq_left (by dsimp only; omega)]
        have h0 : (⟨B - B, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
        rw [h0]
        exact (readBit_hmBits_coin (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ (b 0) (b 1) false (fun _ => false)).symm
      · by_cases hqB1 : q = B + 1
        · subst hqB1
          rw [readBit_of_lt _ hqN, glue_blockEmb_apply, dite_eq_left (by dsimp only; omega)]
          have h1 : (⟨B + 1 - B, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
          rw [h1]
          exact (readBit_hmBits_coin2 (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ (b 0) (b 1) false (fun _ => false)).symm
        · rw [readBit_of_lt _ hqN, glue_blockEmb_apply, dite_eq_right (by dsimp only; omega),
            ← readBit_of_lt (hmBits (n := n) (p := p) (k := k) (W := W)
              x (fun _ => false) w₁ w₂ false false false (fun _ => false)) hqN]
          exact readBit_hmBits_eq_of_ne_coins x (fun _ => false) w₁ w₂ false false (b 0) (b 1)
            false (fun _ => false) hqB hqB1
    · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  simp_rw [hglue1]
  have hinner (b : Fin 2 → Bool) :
      Circuit.eval (Circuit.ofCodes (hmWidth n p k W) (hadamardCodes (B + 7) k))
        (ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ (b 0) (b 1) false (fun _ => false))) =
      ∑ r : Fin k → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k •
        ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ (b 0) (b 1) false r) := by
    rw [eval_hadamardCodes_ket hBq _ (fun j => by
      rw [← readBit_fin (hmBits (n := n) (p := p) (k := k) (W := W)
        x (fun _ => false) w₁ w₂ (b 0) (b 1) false (fun _ => false)) (blockEmb (B + 7) hBq j)]
      simpa [blockEmb_apply_val, B, Nat.add_comm] using
        readBit_hmBits_q (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ (b 0) (b 1) false (fun _ => false) j)]
    refine sum_congr rfl fun r _ => ?_
    congr 1; apply congrArg ket; funext i
    rw [glue_blockEmb_apply]
    by_cases hi : B + 7 ≤ (i : ℕ) ∧ (i : ℕ) < B + 7 + k
    · rw [dite_eq_left hi]
      have hq := readBit_hmBits_q (n := n) (p := p) (k := k) (W := W)
        x (fun _ => false) w₁ w₂ (b 0) (b 1) false r ⟨(i : ℕ) - (B + 7), by omega⟩
      have hadd : n + 2 * (k * p) + W + 7 + ((i : ℕ) - (B + 7)) = (i : ℕ) := by
        dsimp only [B]; omega
      rw [hadd, readBit_fin] at hq
      exact hq.symm
    · rw [dite_eq_right hi]
      exact hmBits_eq_of_not_mem_q x (fun _ => false) w₁ w₂ (b 0) (b 1) false
        (fun _ => false) r hi
  simp_rw [hinner, smul_sum, smul_smul]
  let eB : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun q i => if i = 0 then q.1 else q.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv eB
    (fun q : Bool × Bool => ∑ r : Fin k → Bool,
      ((2 : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) •
        ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ q.1 q.2 false r))
    (fun b : Fin 2 → Bool => ∑ r : Fin k → Bool,
      ((2 : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) •
        ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ (b 0) (b 1) false r))
    (fun ⟨_, _⟩ => rfl), Fintype.sum_prod_type]

private theorem hmStage123_eq {p k W : ℕ} (x : List Bool) (hW : x.length + k * p ≤ W)
    (Ψ : Qubits (2 * (k * p)))
    (hfit : x.length + 2 * (k * p) ≤ hmWidth x.length p k W) :
    let n := x.length
    let B := n + 2 * (k * p) + W
    Circuit.eval
      (Circuit.ofCodes (hmWidth n p k W)
        (hadamardCodes B 2 ++ hadamardCodes (B + 7) k ++
          hmBlockCSwapCodes n p k B ++ hadamardCodes (B + 7) k))
      (embedState (blockEmb n hfit) (inputState (hmWidth n p k W) x) Ψ) =
    ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ s : Fin k → Bool,
      ∑ w₁ : Fin (k * p) → Bool, ∑ w₂ : Fin (k * p) → Bool,
        hmCoeff3 Ψ c₁ s w₁ w₂ •
          ket (hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ c₁ c₂ false s) := by
  intro n B
  let M := k * p
  let N := hmWidth n p k W
  let cH : ℂ := (2 : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
  have hBq : B + 7 + k ≤ N := by have := hmWidth_ge n p k W; dsimp only [N, B]; omega
  have hpowH : cH * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ k := by
    dsimp only [cH]
    rw [mul_assoc, ← mul_pow, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    push_cast; rfl
  -- Stage 1 output
  have hS1 :
      Circuit.eval (Circuit.ofCodes N (hadamardCodes B 2 ++ hadamardCodes (B + 7) k))
        (embedState (blockEmb n hfit) (inputState N x) Ψ) =
      ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ r : Fin k → Bool, ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool,
        (cH * Ψ.ofLp (hmJoinW w₁ w₂)) •
          ket (hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ c₁ c₂ false r) := by
    have hS1_ket (w₁ w₂ : Fin M → Bool) :
        Circuit.eval (Circuit.ofCodes N (hadamardCodes B 2 ++ hadamardCodes (B + 7) k))
          (ket (hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ false false false (fun _ => false))) =
        ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ r : Fin k → Bool, cH •
          ket (hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ c₁ c₂ false r) :=
      hmStage1_ket x w₁ w₂
    rw [hmStage0_eq x Ψ hfit, map_sum]
    simp_rw [map_sum, map_smul, hS1_ket, smul_sum, smul_smul]
    -- Reorder `(w₁, w₂, c₁, c₂, r)` -> `(c₁, c₂, r, w₁, w₂)`.
    have hreord (F : (Fin M → Bool) → (Fin M → Bool) → Bool → Bool → (Fin k → Bool) → Qubits N) :
        ∑ w₁, ∑ w₂, ∑ c₁, ∑ c₂, ∑ r, F w₁ w₂ c₁ c₂ r =
          ∑ c₁, ∑ c₂, ∑ r, ∑ w₁, ∑ w₂, F w₁ w₂ c₁ c₂ r := by
      have h1 : ∀ w₁, ∑ w₂, ∑ c₁, ∑ c₂, ∑ r, F w₁ w₂ c₁ c₂ r =
          ∑ c₁, ∑ c₂, ∑ r, ∑ w₂, F w₁ w₂ c₁ c₂ r := fun w₁ => by
        rw [sum_comm]; refine sum_congr rfl fun c₁ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun c₂ _ => ?_
        rw [sum_comm]
      simp_rw [h1]
      rw [sum_comm]; refine sum_congr rfl fun c₁ _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun c₂ _ => ?_
      rw [sum_comm]
    rw [hreord]
    refine sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
    rw [mul_comm]
  have hcswap_eval (c₁ c₂ : Bool) (r : Fin k → Bool) (w₁ w₂ : Fin M → Bool) :
      (Circuit.ofCodes N (hmBlockCSwapCodes n p k B)).eval
        (ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ c₁ c₂ false r)) =
      ket (if c₁ then
          hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false) w₁ w₂ c₁ c₂ false r
        else
          hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) (swapBlocks r w₁ w₂) (swapBlocks r w₂ w₁) c₁ c₂ false r) := by
    rw [Circuit.eval_ofCodes_ket (isClassical_hmBlockCSwapCodes hW),
      classicalRun_hmBlockCSwapCodes]
    cases c₁ <;> rfl
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofCodes_append, Circuit.eval_append, hS1]
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => ?_
  have hinner_cswap :
      ∑ r : Fin k → Bool, ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool,
        (cH * Ψ.ofLp (hmJoinW w₁ w₂)) •
          (Circuit.ofCodes (hmWidth n p k W) (hadamardCodes (B + 7) k)).eval
            ((Circuit.ofCodes (hmWidth n p k W) (hmBlockCSwapCodes n p k B)).eval
              (ket (hmBits (n := n) (p := p) (k := k) (W := W)
                x (fun _ => false) w₁ w₂ c₁ c₂ false r))) =
      ∑ r : Fin k → Bool, ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool,
        (cH * Ψ.ofLp (hmJoinW w₁ w₂)) •
          (Circuit.ofCodes N (hadamardCodes (B + 7) k)).eval
            (ket (if c₁ then
                hmBits (n := n) (p := p) (k := k) (W := W) x (fun _ => false) w₁ w₂ c₁ c₂ false r
              else
                hmBits (n := n) (p := p) (k := k) (W := W)
                  x (fun _ => false) (swapBlocks r w₁ w₂) (swapBlocks r w₂ w₁) c₁ c₂ false r)) :=
    sum_congr rfl fun r _ => sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => by
      congr 2; exact hcswap_eval c₁ c₂ r w₁ w₂
  rw [hinner_cswap]
  have hH3 (r : Fin k → Bool) (w₁ w₂ : Fin M → Bool) :
      Circuit.eval (Circuit.ofCodes N (hadamardCodes (B + 7) k))
        (ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ c₁ c₂ false r)) =
      ∑ s : Fin k → Bool,
        ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) •
        ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ c₁ c₂ false s) := by
    rw [eval_hadamardCodes_ket_any hBq]
    refine sum_congr rfl fun s _ => ?_
    have hphase :
        (∏ i : Fin k,
          if hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ c₁ c₂ false r (blockEmb (B + 7) hBq i) && s i
          then (-1 : ℂ) else 1) =
        ∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      have hq : hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ c₁ c₂ false r (blockEmb (B + 7) hBq i) = r i := by
        rw [← readBit_fin (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ c₁ c₂ false r) (blockEmb (B + 7) hBq i)]
        simpa [blockEmb_apply_val, B, Nat.add_comm] using
          readBit_hmBits_q (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ c₁ c₂ false r i
      rw [hq]
    rw [hphase]
    congr 1; apply congrArg ket; funext i
    rw [glue_blockEmb_apply]
    by_cases hi : B + 7 ≤ (i : ℕ) ∧ (i : ℕ) < B + 7 + k
    · rw [dite_eq_left hi]
      have hq := readBit_hmBits_q (n := n) (p := p) (k := k) (W := W)
        x (fun _ => false) w₁ w₂ c₁ c₂ false s ⟨(i : ℕ) - (B + 7), by omega⟩
      have hadd : n + 2 * (k * p) + W + 7 + ((i : ℕ) - (B + 7)) = (i : ℕ) := by
        dsimp only [B]; omega
      rw [hadd, readBit_fin] at hq
      exact hq.symm
    · rw [dite_eq_right hi]
      exact hmBits_eq_of_not_mem_q x (fun _ => false) w₁ w₂ c₁ c₂ false r s hi
  cases c₁
  · simp only [Bool.false_eq_true, ↓reduceIte, hH3, smul_sum, smul_smul]
    have hreidx (r : Fin k → Bool) :
        ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool, ∑ s : Fin k → Bool,
          ((cH * Ψ.ofLp (hmJoinW w₁ w₂)) *
            ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k)) •
          ket (hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) (swapBlocks r w₁ w₂) (swapBlocks r w₂ w₁) false c₂ false s) =
        ∑ s : Fin k → Bool, ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool,
          (((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ k) *
            ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
              Ψ.ofLp (hmJoinW (swapBlocks r w₁ w₂) (swapBlocks r w₂ w₁)))) •
          ket (hmBits (n := n) (p := p) (k := k) (W := W)
            x (fun _ => false) w₁ w₂ false c₂ false s) := by
      let eSw : ((Fin M → Bool) × (Fin M → Bool)) ≃ ((Fin M → Bool) × (Fin M → Bool)) :=
        { toFun := fun q => (swapBlocks r q.1 q.2, swapBlocks r q.2 q.1)
          invFun := fun q => (swapBlocks r q.1 q.2, swapBlocks r q.2 q.1)
          left_inv := fun ⟨a, b⟩ => Prod.ext (swapBlocks_involutive r a b)
            (swapBlocks_involutive r b a)
          right_inv := fun ⟨a, b⟩ => Prod.ext (swapBlocks_involutive r a b)
            (swapBlocks_involutive r b a) }
      rw [← Fintype.sum_prod_type']
      rw [Fintype.sum_equiv eSw _ (fun q => ∑ s : Fin k → Bool,
        (((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ k) *
          ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
            Ψ.ofLp (hmJoinW (swapBlocks r q.1 q.2) (swapBlocks r q.2 q.1)))) •
        ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) q.1 q.2 false c₂ false s)) (fun ⟨a, b⟩ => by
        refine sum_congr rfl fun s _ => ?_
        dsimp only [eSw, Equiv.coe_fn_mk]
        rw [swapBlocks_involutive r a b, swapBlocks_involutive r b a]
        congr 1
        calc
          cH * Ψ.ofLp (hmJoinW a b) * ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k)
            = (cH * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) *
              ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
                Ψ.ofLp (hmJoinW a b)) := by ring
          _ = _ := by rw [hpowH])]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => Fintype.sum_prod_type _
    simp_rw [hreidx]
    rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun w₁ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun w₂ _ => ?_
    rw [← sum_smul, ← mul_sum]
    rfl
  · simp only [↓reduceIte, hH3, smul_sum, smul_smul]
    have hreord2
        (F : (Fin k → Bool) → (Fin M → Bool) → (Fin M → Bool) → (Fin k → Bool) → Qubits N) :
        ∑ r, ∑ w₁, ∑ w₂, ∑ s, F r w₁ w₂ s = ∑ s, ∑ w₁, ∑ w₂, ∑ r, F r w₁ w₂ s := by
      have h1 : ∀ r, ∑ w₁, ∑ w₂, ∑ s, F r w₁ w₂ s = ∑ s, ∑ w₁, ∑ w₂, F r w₁ w₂ s := fun r => by
        have h2 : ∀ w₁, ∑ w₂, ∑ s, F r w₁ w₂ s = ∑ s, ∑ w₂, F r w₁ w₂ s := fun _ => sum_comm
        simp_rw [h2]; exact sum_comm
      simp_rw [h1]
      rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun w₁ _ => ?_
      rw [sum_comm]
    rw [hreord2]
    refine sum_congr rfl fun s _ => sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
    rw [← sum_smul]
    congr 1
    have hfac :
        ∑ r : Fin k → Bool,
          (cH * Ψ.ofLp (hmJoinW w₁ w₂)) *
            ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) =
        ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ k * Ψ.ofLp (hmJoinW w₁ w₂)) *
          ∑ r : Fin k → Bool, ∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1 := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      calc
        cH * Ψ.ofLp (hmJoinW w₁ w₂) * ((∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k)
          = (cH * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) * Ψ.ofLp (hmJoinW w₁ w₂) *
            (∏ i : Fin k, if r i && s i then (-1 : ℂ) else 1) := by ring
        _ = _ := by rw [hpowH]
    rw [hfac, sum_hadamard_phase]
    by_cases hs : s = fun _ => false
    · simp only [hs, ↓reduceIte, hmCoeff3]
      have hcancel : ((2 : ℂ)⁻¹) ^ k * (2 : ℂ) ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num), one_pow]
      calc
        (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ k * Ψ.ofLp (hmJoinW w₁ w₂) * (2 : ℂ) ^ k
          = (2 : ℂ)⁻¹ * (((2 : ℂ)⁻¹) ^ k * (2 : ℂ) ^ k) * Ψ.ofLp (hmJoinW w₁ w₂) := by ring
        _ = (2 : ℂ)⁻¹ * Ψ.ofLp (hmJoinW w₁ w₂) := by rw [hcancel, mul_one]
    · simp [hs, hmCoeff3]

private theorem hmStage12345_eq (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (x : List Bool) (Ψ : Qubits (2 * (k * m x.length)))
    (hfit : x.length + 2 * (k * m x.length) ≤ hmWidth x.length (m x.length) k (V.width x.length))
    (hOW : x.length + 2 * (k * m x.length) + V.width x.length ≤
      hmWidth x.length (m x.length) k (V.width x.length))
    (hW : x.length + k * m x.length ≤ V.width x.length) :
    let n := x.length
    let p := m n
    let M := k * p
    let W := V.width n
    let O := n + 2 * M
    let B := O + W
    let N := hmWidth n p k W
    Circuit.eval
      (Circuit.ofCodes N
        (hadamardCodes B 2 ++ hadamardCodes (B + 7) k ++ hmBlockCSwapCodes n p k B ++
          hadamardCodes (B + 7) k ++ hmRouteCodes n M O B ++ (V.gates n).map (GateCode.shift O)))
      (embedState (blockEmb n hfit) (inputState N x) Ψ) =
    ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool,
      embedState (blockEmb O hOW) (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec)
        ((Circuit.ofCodes W (V.gates n)).eval
          (embedState (blockEmb n hW) (inputState W x) (hmSliceVec Ψ c₁ c₂ s w_spec))) := by
  intro n p M W O B N
  have hglueO (u : Fin W → Bool) (c₁ c₂ : Bool) (s : Fin k → Bool) (w_spec : Fin M → Bool) :
      glue (blockEmb O hOW) u (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec) =
        hmBits (n := n) (p := p) (k := k) (W := W)
          x u (fun _ => false) w_spec c₁ c₂ (c₁ && c₂) s := by
    funext i
    rw [glue_blockEmb_apply]
    by_cases hi : O ≤ (i : ℕ) ∧ (i : ℕ) < B
    · rw [dite_eq_left hi]
      have h := readBit_hmBits_blockO (n := n) (p := p) (k := k) (W := W)
        x u (fun _ => false) w_spec c₁ c₂ (c₁ && c₂) s (t := (i : ℕ) - O) (by omega)
      have hadd : n + 2 * (k * p) + ((i : ℕ) - O) = (i : ℕ) := by dsimp only [O, M]; omega
      rw [hadd, readBit_fin] at h
      exact h.symm
    · rw [dite_eq_right hi]
      exact hmBits_eq_of_not_mem_blockO x (fun _ => false) u (fun _ => false) w_spec c₁ c₂
        (c₁ && c₂) s hi
  have hroute_eval (c₁ c₂ : Bool) (s : Fin k → Bool) (w₁ w₂ : Fin M → Bool) :
      (Circuit.ofCodes N (hmRouteCodes n M O B)).eval
        (ket (hmBits (n := n) (p := p) (k := k) (W := W)
          x (fun _ => false) w₁ w₂ c₁ c₂ false s)) =
      ket (hmBits (n := n) (p := p) (k := k) (W := W) x
        (glue (blockEmb n hW) (if c₁ && c₂ then w₂ else w₁) (inputState W x))
        (fun _ => false) (if c₁ && c₂ then w₁ else w₂) c₁ c₂ (c₁ && c₂) s) := by
    rw [Circuit.eval_ofCodes_ket (isClassical_hmRouteCodes hW),
      classicalRun_hmRouteCodes hW x rfl]
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofCodes_append, Circuit.eval_append,
    hmStage123_eq x hW Ψ hfit, Circuit.ofCodes_map_shift hOW (V.wellFormed n)]
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => sum_congr rfl fun s _ => ?_
  have happly_route :
      ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool,
        hmCoeff3 Ψ c₁ s w₁ w₂ •
          (Circuit.mapWires (blockEmb O hOW) (Circuit.ofCodes W (V.gates n))).eval
            ((Circuit.ofCodes N (hmRouteCodes n M O B)).eval
              (ket (hmBits (n := n) (p := p) (k := k) (W := W)
                x (fun _ => false) w₁ w₂ c₁ c₂ false s))) =
      ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool,
        hmCoeff3 Ψ c₁ s w₁ w₂ •
          (Circuit.mapWires (blockEmb O hOW) (Circuit.ofCodes W (V.gates n))).eval
            (ket (hmBits (n := n) (p := p) (k := k) (W := W) x
              (glue (blockEmb n hW) (if c₁ && c₂ then w₂ else w₁) (inputState W x))
              (fun _ => false) (if c₁ && c₂ then w₁ else w₂) c₁ c₂ (c₁ && c₂) s)) :=
    sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => by
      congr 2; exact hroute_eval c₁ c₂ s w₁ w₂
  rw [happly_route]
  have hswap_sum :
      ∑ w₁ : Fin M → Bool, ∑ w₂ : Fin M → Bool,
        hmCoeff3 Ψ c₁ s w₁ w₂ •
          (Circuit.mapWires (blockEmb O hOW) (Circuit.ofCodes W (V.gates n))).eval
            (ket (hmBits (n := n) (p := p) (k := k) (W := W) x
              (glue (blockEmb n hW) (if c₁ && c₂ then w₂ else w₁) (inputState W x))
              (fun _ => false) (if c₁ && c₂ then w₁ else w₂) c₁ c₂ (c₁ && c₂) s)) =
      ∑ w_spec : Fin M → Bool, ∑ w_run : Fin M → Bool,
        (hmSliceVec Ψ c₁ c₂ s w_spec).ofLp w_run •
          (Circuit.mapWires (blockEmb O hOW) (Circuit.ofCodes W (V.gates n))).eval
            (ket (glue (blockEmb O hOW) (glue (blockEmb n hW) w_run (inputState W x))
              (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec))) := by
    cases hcc : (c₁ && c₂)
    · rw [sum_comm]
      refine sum_congr rfl fun w_spec _ => sum_congr rfl fun w_run _ => ?_
      simp only [hmSliceVec, hcc, Bool.false_eq_true, ↓reduceIte, hglueO]
    · refine sum_congr rfl fun w_spec _ => sum_congr rfl fun w_run _ => ?_
      simp only [hmSliceVec, hcc, ↓reduceIte, hglueO]
  rw [hswap_sum]
  refine sum_congr rfl fun w_spec _ => ?_
  rw [← Circuit.eval_mapWires_embedState, embedState_eq_sum (blockEmb n hW), map_sum, map_sum]
  refine sum_congr rfl fun w_run _ => ?_
  rw [map_smul, map_smul, embedState_ket]

/-! ### Exact acceptance probability and operator equality of `hmSimulatorFamily` -/

/-- **Exact acceptance probability of `hmSimulatorFamily`**: on every input `x` and every
two-Merlin witness state `Ψ` (product or entangled), the simulator's acceptance probability equals
`Re Tr(M_HM |Ψ⟩⟨Ψ|)` where `M_HM = hmAcceptOperator (verifierAcceptMatrix V hw x)`. -/
theorem hmSimulatorFamily_acceptProb_eq (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k)
    (x : List Bool) (Ψ : Qubits (2 * (k * m x.length))) :
    (hmSimulatorFamily V hw hk).acceptProb x
      (castQubits (congrFun (hmSimulatorFamily_witnessLength V hw hk) x.length).symm Ψ) =
      (hmAcceptOperator (verifierAcceptMatrix V hw x) *
        pureState (unblockTwoState Ψ)).trace.re := by
  let n := x.length
  let p := m n
  let M := k * p
  let W := V.width n
  let O := n + 2 * M
  let B := O + W
  let N := hmWidth n p k W
  have hW : n + M ≤ W := by
    dsimp only [M, p, W]; rw [← congrFun hw n]; exact V.add_witnessLength_le n
  have hW0 : 0 < W := V.width_pos n
  have hWge := hmWidth_ge n p k W
  have hfit : n + 2 * M ≤ N := by dsimp only [N, M]; omega
  have hOW : O + W ≤ N := by dsimp only [N, O, M]; omega
  let eO : Fin W ↪ Fin N := blockEmb O hOW
  let Vout (c₁ c₂ : Bool) (s : Fin k → Bool) (w_spec : Fin M → Bool) : Qubits W :=
    (Circuit.ofCodes W (V.gates n)).eval
      (embedState (blockEmb n hW) (inputState W x) (hmSliceVec Ψ c₁ c₂ s w_spec))
  -- Split off Stage 6 (`hmFinalCodes`) and plug in `hmStage12345_eq`.
  rw [hmSimulatorFamily_acceptProb_eq_measureProb V hw hk x Ψ hfit]
  rw [hmCodes_split_final n p k W (V.gates n),
    Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.measureProb_eval_ofCodes (isClassical_hmFinalCodes hW0),
    hmStage12345_eq V x Ψ hfit hOW hW]
  set Φ₅ := ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool,
    embedState eO (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec)
      (Vout c₁ c₂ s w_spec)
  let c1Of (Y : Fin N → Bool) : Bool := readBit Y B
  let c2Of (Y : Fin N → Bool) : Bool := readBit Y (B + 1)
  let sOf (Y : Fin N → Bool) : Fin k → Bool := fun j => readBit Y (B + 7 + j)
  let wOf (Y : Fin N → Bool) : Fin M → Bool := fun i => readBit Y (n + M + i)
  have hslice_eq {Y : Fin N → Bool} {c₁ c₂ : Bool} {s : Fin k → Bool} {w_spec : Fin M → Bool}
      (hY : AgreeOff eO Y (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec)) :
      c₁ = c1Of Y ∧ c₂ = c2Of Y ∧ s = sOf Y ∧ w_spec = wOf Y := by
    have hbit {q : ℕ} (hqN : q < N) (hqO : ¬ (O ≤ q ∧ q < B)) :
        readBit Y q =
          readBit (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec) q := by
      rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN]
      refine hY ⟨q, hqN⟩ fun i hi => hqO ?_
      have hval := congrArg Fin.val hi
      simp only [eO, blockEmb_apply_val] at hval
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [c1Of]
      rw [hbit (by dsimp only [N, B, O, M]; omega) (by omega)]
      exact (readBit_hmBits_coin ..).symm
    · dsimp only [c2Of]
      rw [hbit (by dsimp only [N, B, O, M]; omega) (by omega)]
      exact (readBit_hmBits_coin2 ..).symm
    · funext j
      dsimp only [sOf]
      have hj := j.isLt
      rw [hbit (by dsimp only [N, B, O, M]; omega) (by omega)]
      exact (readBit_hmBits_q (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ j).symm
    · funext i
      dsimp only [wOf]
      have hi := i.isLt
      rw [hbit (by dsimp only [N, M]; omega) (by omega)]
      exact (readBit_hmBits_m2 (n := n) (p := p) (k := k) (W := W) _ _ _ _ _ _ _ _ hi).symm
  have hΦ₅_apply (Y : Fin N → Bool) :
      Φ₅.ofLp Y =
        if AgreeOff eO Y (hmSliceOut (n := n) (p := p) (k := k) (W := W) x
            (c1Of Y) (c2Of Y) (sOf Y) (wOf Y)) then
          (Vout (c1Of Y) (c2Of Y) (sOf Y) (wOf Y)).ofLp (Y ∘ eO)
        else 0 := by
    dsimp only [Φ₅]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, embedState_apply]
    by_cases hvalid : AgreeOff eO Y (hmSliceOut (n := n) (p := p) (k := k) (W := W) x
        (c1Of Y) (c2Of Y) (sOf Y) (wOf Y))
    · rw [ite_eq_left hvalid]
      rw [sum_eq_single (c1Of Y)]
      · rw [sum_eq_single (c2Of Y)]
        · rw [sum_eq_single (sOf Y)]
          · rw [sum_eq_single (wOf Y)]
            · rw [ite_eq_left hvalid]
            · intro w' _ hw'; exact ite_eq_right fun h => hw' (hslice_eq h).2.2.2
            · intro h; exact (h (mem_univ _)).elim
          · intro s' _ hs'
            refine sum_eq_zero fun w' _ => ite_eq_right fun h => hs' (hslice_eq h).2.2.1
          · intro h; exact (h (mem_univ _)).elim
        · intro c2' _ hc2'
          refine sum_eq_zero fun s' _ => sum_eq_zero fun w' _ =>
            ite_eq_right fun h => hc2' (hslice_eq h).2.1
        · intro h; exact (h (mem_univ _)).elim
      · intro c1' _ hc1'
        refine sum_eq_zero fun c2' _ => sum_eq_zero fun s' _ => sum_eq_zero fun w' _ =>
          ite_eq_right fun h => hc1' (hslice_eq h).1
      · intro h; exact (h (mem_univ _)).elim
    · rw [ite_eq_right hvalid]
      refine sum_eq_zero fun c₁ _ => sum_eq_zero fun c₂ _ => sum_eq_zero fun s _ =>
        sum_eq_zero fun w_spec _ => ite_eq_right fun h => ?_
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hslice_eq h
      exact hvalid h
  have hsum_by_slice :
      ∑ Y : Fin N → Bool,
        (if GateCode.classicalRun (hmFinalCodes k O B) Y ∈ accepting N then
          ‖Φ₅.ofLp Y‖ ^ 2 else 0) =
      ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool,
        ∑ u : Fin W → Bool,
          if (if c₁ then u ⟨0, hW0⟩ = true else s = fun _ => false) then
            ‖(Vout c₁ c₂ s w_spec).ofLp u‖ ^ 2 else 0 := by
    have hsplit_Y (Y : Fin N → Bool) :
        (if GateCode.classicalRun (hmFinalCodes k O B) Y ∈ accepting N then
          ‖Φ₅.ofLp Y‖ ^ 2 else 0) =
        ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool,
          if AgreeOff eO Y (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec) then
            if (if c₁ then (Y ∘ eO) ⟨0, hW0⟩ = true else s = fun _ => false) then
              ‖(Vout c₁ c₂ s w_spec).ofLp (Y ∘ eO)‖ ^ 2 else 0
          else 0 := by
      rw [hΦ₅_apply Y]
      by_cases hvalid : AgreeOff eO Y (hmSliceOut (n := n) (p := p) (k := k) (W := W) x
          (c1Of Y) (c2Of Y) (sOf Y) (wOf Y))
      · rw [ite_eq_left hvalid]
        have hclean : ∀ q, q = B + 4 ∨ q = B + 5 ∨ q = B + 6 ∨
            (B + 7 + k ≤ q ∧ q ≤ B + 7 + 2 * k) → readBit Y q = false := by
          intro q hq
          have hqN : q < N := by dsimp only [N, B, O, M] at *; omega
          rw [readBit_of_lt _ hqN]
          have h1 := hvalid ⟨q, hqN⟩ (fun i hi => by
            have := congrArg Fin.val hi
            simp only [eO, blockEmb_apply_val] at this
            omega)
          rw [h1, ← readBit_of_lt
            (hmSliceOut (n := n) (p := p) (k := k) (W := W) x
              (c1Of Y) (c2Of Y) (sOf Y) (wOf Y)) hqN]
          exact readBit_hmBits_ancilla_false x (fun _ => false) (fun _ => false) (wOf Y)
            (c1Of Y) (c2Of Y) (c1Of Y && c2Of Y) (sOf Y) hq
        have hacc := classicalRun_hmFinalCodes_accepting (n := n) (p := p) (k := k) (W := W)
          hW0 Y hclean
        have hreadO : readBit Y O = (Y ∘ eO) ⟨0, hW0⟩ := by
          rw [Function.comp_apply, readBit_of_lt _ (by dsimp only [N, O, M]; omega)]
          congr 1; ext; simp [eO]
        have hcond :
            (GateCode.classicalRun (hmFinalCodes k O B) Y ∈ accepting N) ↔
            (if c1Of Y then (Y ∘ eO) ⟨0, hW0⟩ = true else sOf Y = fun _ => false) := by
          rw [hacc]
          change (if c1Of Y then readBit Y O = true else ∀ j, sOf Y j = false) ↔ _
          rw [hreadO]
          cases c1Of Y
          · simp [funext_iff]
          · simp
        rw [if_congr hcond rfl rfl]
        symm
        rw [sum_eq_single (c1Of Y)]
        · rw [sum_eq_single (c2Of Y)]
          · rw [sum_eq_single (sOf Y)]
            · rw [sum_eq_single (wOf Y)]
              · rw [ite_eq_left hvalid]
              · intro w' _ hw'; exact ite_eq_right fun h => hw' (hslice_eq h).2.2.2
              · intro h; exact (h (mem_univ _)).elim
            · intro s' _ hs'
              refine sum_eq_zero fun w' _ => ite_eq_right fun h => hs' (hslice_eq h).2.2.1
            · intro h; exact (h (mem_univ _)).elim
          · intro c2' _ hc2'
            refine sum_eq_zero fun s' _ => sum_eq_zero fun w' _ =>
              ite_eq_right fun h => hc2' (hslice_eq h).2.1
          · intro h; exact (h (mem_univ _)).elim
        · intro c1' _ hc1'
          refine sum_eq_zero fun c2' _ => sum_eq_zero fun s' _ => sum_eq_zero fun w' _ =>
            ite_eq_right fun h => hc1' (hslice_eq h).1
        · intro h; exact (h (mem_univ _)).elim
      · rw [ite_eq_right hvalid]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self]
        symm
        refine sum_eq_zero fun c₁ _ => sum_eq_zero fun c₂ _ => sum_eq_zero fun s _ =>
          sum_eq_zero fun w_spec _ => ite_eq_right fun h => ?_
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hslice_eq h
        exact hvalid h
    simp_rw [hsplit_Y]
    rw [sum_comm]; refine sum_congr rfl fun c₁ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun c₂ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun w_spec _ => ?_
    exact sum_agreeOff_comp eO
      (hmSliceOut (n := n) (p := p) (k := k) (W := W) x c₁ c₂ s w_spec) fun u =>
        if (if c₁ then u ⟨0, hW0⟩ = true else s = fun _ => false) then
          ‖(Vout c₁ c₂ s w_spec).ofLp u‖ ^ 2 else 0
  rw [hsum_by_slice, Fintype.sum_bool]
  have hPT_branch :
      ∑ c₂ : Bool, ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool, ∑ u : Fin W → Bool,
        (if (if false then u ⟨0, hW0⟩ = true else s = fun _ => false) then
          ‖(Vout false c₂ s w_spec).ofLp u‖ ^ 2 else 0) =
      (1 / 2 : ℝ) * (productTestProjMatrix (fun _ : Fin k => Fin p → Bool) *
        pureState (unblockTwoState Ψ)).trace.re := by
    have hinner (c₂ : Bool) :
        ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool, ∑ u : Fin W → Bool,
          (if s = fun _ => false then ‖(Vout false c₂ s w_spec).ofLp u‖ ^ 2 else 0) =
        ∑ w_spec : Fin M → Bool, ‖hmSliceVec Ψ false c₂ (fun _ => false) w_spec‖ ^ 2 := by
      rw [sum_eq_single (fun _ : Fin k => false)]
      · refine sum_congr rfl fun w_spec _ => ?_
        simp only [↓reduceIte]
        rw [← EuclideanSpace.norm_sq_eq]
        dsimp only [Vout]
        rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
      · intro s _ hs
        simp [hs]
      · intro h; exact (h (mem_univ _)).elim
    simp only [Bool.false_eq_true, ↓reduceIte, hinner, Fintype.sum_bool]
    have hnorm_slice :
        ∑ w_spec : Fin M → Bool, ‖hmSliceVec Ψ false false (fun _ => false) w_spec‖ ^ 2 =
          (1 / 4 : ℝ) * ‖productTestProj (fun _ : Fin k => Fin p → Bool)
            (unblockTwoState Ψ)‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [mul_sum, Fintype.sum_prod_type]
      let eB := BitString.blocksEquiv (α := Bool) (m := k) (k := p)
      rw [sum_comm]
      refine Fintype.sum_equiv eB _ _ fun w_run => ?_
      refine Fintype.sum_equiv eB _ _ fun w_spec => ?_
      have hval : (hmSliceVec Ψ false false (fun _ => false) w_spec).ofLp w_run =
          (2 : ℂ)⁻¹ * (productTestProj (fun _ : Fin k => Fin p → Bool)
            (unblockTwoState Ψ)).ofLp (eB w_run, eB w_spec) := by
        simp only [hmSliceVec, Bool.false_eq_true, ↓reduceIte, hmCoeff3,
          Bool.and_false, mul_assoc, productTestProj_apply, unblockTwoState_apply]
        congr 1; congr 1
        let eSub : (Fin k → Bool) ≃ Finset (Fin k) :=
          { toFun := fun r => univ.filter fun i => r i = true
            invFun := fun S i => decide (i ∈ S)
            left_inv := fun r => funext fun i => by cases h : r i <;> simp [h]
            right_inv := fun S => by ext i; simp }
        refine Fintype.sum_equiv eSub _ _ fun r => ?_
        simp only [Finset.prod_const_one, one_mul, eSub, Equiv.coe_fn_mk]
        apply congrArg Ψ.ofLp
        apply (BitString.blocksEquiv (m := 2) (k := M)).injective
        funext b
        fin_cases b
        · simp only [hmJoinW, twoMerlinEquiv_symm_apply,
            BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm]
          rw [ite_eq_left (by decide), ite_eq_left (by decide)]
          apply (BitString.blocksEquiv (m := k) (k := p)).injective
          funext j
          simp only [BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm,
            block_swapBlocks, swapSubset_apply, mem_filter, mem_univ, true_and, eB]
        · simp only [hmJoinW, twoMerlinEquiv_symm_apply,
            BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm]
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]
          apply (BitString.blocksEquiv (m := k) (k := p)).injective
          funext j
          simp only [BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm,
            block_swapBlocks, swapSubset_apply, mem_filter, mem_univ, true_and, eB]
      rw [hval, norm_mul, mul_pow]
      have h2 : ‖(2 : ℂ)⁻¹‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
      rw [h2]
    have hnorm_slice' :
        ∑ w_spec : Fin M → Bool, ‖hmSliceVec Ψ false true (fun _ => false) w_spec‖ ^ 2 =
          ∑ w_spec : Fin M → Bool, ‖hmSliceVec Ψ false false (fun _ => false) w_spec‖ ^ 2 := rfl
    have hpt_trace :
        (productTestProjMatrix (fun _ : Fin k => Fin p → Bool) *
          pureState (unblockTwoState Ψ)).trace.re =
        ‖productTestProj (fun _ : Fin k => Fin p → Bool) (unblockTwoState Ψ)‖ ^ 2 := by
      have hsq : ((‖productTestProj (fun _ : Fin k => Fin p → Bool)
          (unblockTwoState Ψ)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (unblockTwoState Ψ)
          (productTestProj (fun _ : Fin k => Fin p → Bool) (unblockTwoState Ψ)) := by
        conv_rhs => rw [← productTestProj_idem]
        rw [← inner_productTestProj_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp [Complex.ofReal_pow]; rfl
      rw [← Complex.ofReal_re (‖productTestProj _ (unblockTwoState Ψ)‖ ^ 2), hsq,
        re_trace_mul_pureState, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      rw [productTestProj_eq_mulVec, mul_comm]
    rw [hnorm_slice', hnorm_slice, hpt_trace]
    ring
  have hVer_branch :
      ∑ c₂ : Bool, ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool, ∑ u : Fin W → Bool,
        (if (if true then u ⟨0, hW0⟩ = true else s = fun _ => false) then
          ‖(Vout true c₂ s w_spec).ofLp u‖ ^ 2 else 0) =
      (1 / 4 : ℝ) * (kroneckerMap (· * ·) (verifierAcceptMatrix V hw x) 1 *
        pureState (unblockTwoState Ψ)).trace.re +
      (1 / 4 : ℝ) * (kroneckerMap (· * ·) 1 (verifierAcceptMatrix V hw x) *
        pureState (unblockTwoState Ψ)).trace.re := by
    have hVout_acc (c₂ : Bool) (s : Fin k → Bool) (w_spec : Fin M → Bool) :
        ∑ u : Fin W → Bool,
            (if u ⟨0, hW0⟩ = true then ‖(Vout true c₂ s w_spec).ofLp u‖ ^ 2 else 0) =
          V.acceptProb x (castQubits (congrFun hw n).symm (hmSliceVec Ψ true c₂ s w_spec)) := by
      have heq := congrFun hw n
      have hmeas :
          ∑ u : Fin W → Bool,
              (if u ⟨0, hW0⟩ = true then ‖(Vout true c₂ s w_spec).ofLp u‖ ^ 2 else 0) =
            measureProb (Vout true c₂ s w_spec) (accepting W) := by
        rw [measureProb, ← sum_filter]
        refine sum_congr (by ext u; simp [mem_accepting hW0]) fun _ _ => rfl
      rw [hmeas]
      dsimp only [Vout, UniformVerifierFamily.acceptProb]
      congr 2
      have hcast_emb :
          embedState (V.witnessQubits n) (inputState W x)
            (castQubits heq.symm (hmSliceVec Ψ true c₂ s w_spec)) =
          embedState (blockEmb n hW) (inputState W x) (hmSliceVec Ψ true c₂ s w_spec) := by
        ext u
        simp only [embedState_apply, UniformVerifierFamily.witnessQubits]
        have hagree : AgreeOff (blockEmb n (V.add_witnessLength_le n)) u (inputState W x) ↔
            AgreeOff (blockEmb n hW) u (inputState W x) := by
          refine forall_congr' fun j => imp_congr ?_ Iff.rfl
          constructor
          · intro h i hi
            exact h (Fin.cast heq.symm i) (Fin.ext (by simpa using congrArg Fin.val hi))
          · intro h i hi
            exact h (Fin.cast heq i) (Fin.ext (by simpa using congrArg Fin.val hi))
        by_cases ha : AgreeOff (blockEmb n hW) u (inputState W x)
        · rw [ite_eq_left (hagree.mpr ha), ite_eq_left ha, castQubits_apply]
          exact congrArg (fun f => (hmSliceVec Ψ true c₂ s w_spec).ofLp f)
            (funext fun i => congrArg u (Fin.ext (by simp)))
        · rw [ite_eq_right (mt hagree.mp ha), ite_eq_right ha]
      exact hcast_emb.symm
    have hs_zero (c₂ : Bool) (s : Fin k → Bool) (hs : s ≠ fun _ => false) (w_spec : Fin M → Bool) :
        hmSliceVec Ψ true c₂ s w_spec = 0 := by
      ext w_run
      cases c₂ <;> simp [hmSliceVec, hmCoeff3, hs]
    simp only [↓reduceIte, hVout_acc]
    have hsum_s (c₂ : Bool) :
        ∑ s : Fin k → Bool, ∑ w_spec : Fin M → Bool,
          V.acceptProb x (castQubits (congrFun hw n).symm (hmSliceVec Ψ true c₂ s w_spec)) =
        ∑ w_spec : Fin M → Bool,
          (verifierAcceptMatrix V hw x *
            pureState (unblockState (hmSliceVec Ψ true c₂ (fun _ => false) w_spec))).trace.re := by
      rw [sum_eq_single (fun _ : Fin k => false)]
      · refine sum_congr rfl fun w_spec _ =>
          (re_trace_verifierAcceptMatrix_pureState V hw x _).symm
      · intro s _ hs
        refine sum_eq_zero fun w_spec _ => ?_
        rw [hs_zero c₂ s hs w_spec]
        have h0 : castQubits (congrFun hw n).symm (0 : Qubits M) = 0 := by
          ext z; simp [castQubits_apply]
        rw [h0]
        have hle := V.acceptProb_le x 0
        have hnn := V.acceptProb_nonneg x 0
        simp at hle
        linarith
      · intro h; exact (h (mem_univ _)).elim
    simp_rw [hsum_s]
    rw [Fintype.sum_bool]
    have h_m1 :
        ∑ w₂ : Fin M → Bool,
          (verifierAcceptMatrix V hw x *
            pureState (unblockState (hmSliceVec Ψ true false (fun _ => false) w₂))).trace.re =
        (1 / 4 : ℝ) * (kroneckerMap (· * ·) (verifierAcceptMatrix V hw x) 1 *
          pureState (unblockTwoState Ψ)).trace.re := by
      have hC :
          ∑ w₂ : Fin M → Bool,
            (verifierAcceptMatrix V hw x *
              pureState (unblockState (hmSliceVec Ψ true false (fun _ => false) w₂))).trace =
          (((1 / 4 : ℝ) : ℂ)) * (kroneckerMap (· * ·) (verifierAcceptMatrix V hw x) 1 *
            pureState (unblockTwoState Ψ)).trace := by
        dsimp only [p, M, n]
        generalize verifierAcceptMatrix V hw x = A
        have hcollapse (u₁ u₂ v₁ : Fin k → Fin (m x.length) → Bool) :
            (∑ v₂ : Fin k → Fin (m x.length) → Bool,
              A u₁ v₁ * (1 : Matrix (Fin k → Fin (m x.length) → Bool) _ ℂ) u₂ v₂ *
                pureState (unblockTwoState Ψ) (v₁, v₂) (u₁, u₂)) =
            A u₁ v₁ * pureState (unblockTwoState Ψ) (v₁, u₂) (u₁, u₂) := by
          rw [sum_eq_single u₂]
          · simp
          · intro v₂ _ hv₂; simp [Ne.symm hv₂]
          · intro h; exact (h (mem_univ _)).elim
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply,
          Fintype.sum_prod_type]
        simp_rw [hcollapse]
        simp only [mul_sum]
        rw [sum_comm]
        let eB := BitString.blocksEquiv (α := Bool) (m := k) (k := m x.length)
        refine sum_congr rfl fun u₁ _ => ?_
        refine Fintype.sum_equiv eB _ _ fun w₂ => ?_
        refine sum_congr rfl fun v₁ _ => ?_
        simp only [pureState_apply, unblockState_apply, hmSliceVec, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, hmCoeff3, unblockTwoState_apply, star_mul']
        have hjoin (u : Fin k → Fin (m x.length) → Bool) :
            hmJoinW (BitString.blocksEquiv.symm u) w₂ =
              (twoMerlinEquiv k (m x.length)).symm (u, eB w₂) := by
          simp [hmJoinW, twoMerlinEquiv_symm_apply, eB]
        rw [hjoin u₁, hjoin v₁]
        have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
        rw [h2]; push_cast; ring
      have hre := congrArg Complex.re hC
      rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hre
      exact hre
    have h_m2 :
        ∑ w₁ : Fin M → Bool,
          (verifierAcceptMatrix V hw x *
            pureState (unblockState (hmSliceVec Ψ true true (fun _ => false) w₁))).trace.re =
        (1 / 4 : ℝ) * (kroneckerMap (· * ·) 1 (verifierAcceptMatrix V hw x) *
          pureState (unblockTwoState Ψ)).trace.re := by
      have hC :
          ∑ w₁ : Fin M → Bool,
            (verifierAcceptMatrix V hw x *
              pureState (unblockState (hmSliceVec Ψ true true (fun _ => false) w₁))).trace =
          (((1 / 4 : ℝ) : ℂ)) * (kroneckerMap (· * ·) 1 (verifierAcceptMatrix V hw x) *
            pureState (unblockTwoState Ψ)).trace := by
        dsimp only [p, M, n]
        generalize verifierAcceptMatrix V hw x = A
        have hcollapse (u₁ u₂ : Fin k → Fin (m x.length) → Bool) :
            (∑ v₁ : Fin k → Fin (m x.length) → Bool,
              ∑ v₂ : Fin k → Fin (m x.length) → Bool,
                (1 : Matrix (Fin k → Fin (m x.length) → Bool) _ ℂ) u₁ v₁ * A u₂ v₂ *
                  pureState (unblockTwoState Ψ) (v₁, v₂) (u₁, u₂)) =
            ∑ v₂ : Fin k → Fin (m x.length) → Bool,
              A u₂ v₂ * pureState (unblockTwoState Ψ) (u₁, v₂) (u₁, u₂) := by
          rw [sum_eq_single u₁]
          · refine sum_congr rfl fun v₂ _ => by simp
          · intro v₁ _ hv₁
            exact sum_eq_zero fun v₂ _ => by simp [Ne.symm hv₁]
          · intro h; exact (h (mem_univ _)).elim
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply,
          Fintype.sum_prod_type]
        simp_rw [hcollapse]
        simp only [mul_sum]
        let eB := BitString.blocksEquiv (α := Bool) (m := k) (k := m x.length)
        refine Fintype.sum_equiv eB _ _ fun w₁ => ?_
        refine sum_congr rfl fun u₂ _ => ?_
        refine sum_congr rfl fun v₂ _ => ?_
        simp only [pureState_apply, unblockState_apply, hmSliceVec, Bool.and_self, ↓reduceIte,
          hmCoeff3, unblockTwoState_apply, star_mul']
        have hjoin (u : Fin k → Fin (m x.length) → Bool) :
            hmJoinW w₁ (BitString.blocksEquiv.symm u) =
              (twoMerlinEquiv k (m x.length)).symm (eB w₁, u) := by
          simp [hmJoinW, twoMerlinEquiv_symm_apply, eB]
        rw [hjoin u₂, hjoin v₂]
        have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
        rw [h2]; push_cast; ring
      have hre := congrArg Complex.re hC
      rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hre
      exact hre
    rw [h_m1, h_m2]
    ring
  rw [hVer_branch, hPT_branch, re_trace_hmAcceptOperator_pureState_any]
  ring

/-- The bipartite matrix of `(hmSimulatorFamily V hw hk).acceptOp x` expressed on the two-Merlin
basis `(Fin k → Fin (m |x|) → Bool) × (Fin k → Fin (m |x|) → Bool)`. -/
noncomputable def hmSimulatorAcceptMatrix (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k) (x : List Bool) :
    Matrix ((Fin k → Fin (m x.length) → Bool) × (Fin k → Fin (m x.length) → Bool))
      ((Fin k → Fin (m x.length) → Bool) × (Fin k → Fin (m x.length) → Bool)) ℂ :=
  fun u v =>
    inner ℂ
      (castQubits (congrFun (hmSimulatorFamily_witnessLength V hw hk) x.length).symm
        (ket ((twoMerlinEquiv k (m x.length)).symm u)))
      ((hmSimulatorFamily V hw hk).acceptOp x
        (castQubits (congrFun (hmSimulatorFamily_witnessLength V hw hk) x.length).symm
          (ket ((twoMerlinEquiv k (m x.length)).symm v))))

/-- **Exact accepting-operator equality and separability** (`prop:hm-improved-parameter`):
the `UniformVerifierFamily.acceptOp` matrix of `hmSimulatorFamily` equals
`hmAcceptOperator (verifierAcceptMatrix V hw x)` and is therefore separable across the two Merlins
(`IsSeparableOp`). -/
theorem hmSimulatorFamily_acceptOp_eq_and_separable (V : UniformVerifierFamily)
    {m : ℕ → ℕ} {k : ℕ} (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k) (x : List Bool) :
    hmSimulatorAcceptMatrix V hw hk x = hmAcceptOperator (verifierAcceptMatrix V hw x) ∧
    IsSeparableOp (hmSimulatorAcceptMatrix V hw hk x) := by
  let hwl : 2 * (k * m x.length) = (hmSimulatorFamily V hw hk).witnessLength x.length :=
    (congrFun (hmSimulatorFamily_witnessLength V hw hk) x.length).symm
  let A := hmSimulatorAcceptMatrix V hw hk x
  let B := hmAcceptOperator (verifierAcceptMatrix V hw x)
  have hHA : A.IsHermitian := by
    ext u v
    simp only [conjTranspose_apply, A, hmSimulatorAcceptMatrix]
    rw [← ((hmSimulatorFamily V hw hk).isPositive_acceptOp x).isSymmetric _ _, ← starRingEnd_apply,
      inner_conj_symm]
  have hHB : B.IsHermitian :=
    isHermitian_hmAcceptOperator (posSemidef_verifierAcceptMatrix V hw x).isHermitian
  have hquad_re (φ : EuclideanSpace ℂ
      ((Fin k → Fin (m x.length) → Bool) × (Fin k → Fin (m x.length) → Bool))) :
      (star φ.ofLp ⬝ᵥ (A - B) *ᵥ φ.ofLp).re = 0 := by
    let Ψ : Qubits (2 * (k * m x.length)) :=
      WithLp.toLp 2 fun z => φ.ofLp (twoMerlinEquiv k (m x.length) z)
    have hunb : unblockTwoState Ψ = φ := by
      ext ab; simp [unblockTwoState_apply, Ψ]
    have hA : (star φ.ofLp ⬝ᵥ A *ᵥ φ.ofLp).re =
        (hmSimulatorFamily V hw hk).acceptProb x (castQubits hwl Ψ) := by
      rw [← (hmSimulatorFamily V hw hk).re_inner_acceptOp x (castQubits hwl Ψ)]
      have hΨ : castQubits hwl Ψ = ∑ ab, φ.ofLp ab •
          castQubits hwl (ket ((twoMerlinEquiv k (m x.length)).symm ab)) := by
        ext z
        rw [castQubits_apply, WithLp.ofLp_sum, Finset.sum_apply]
        have hsingle (ab : (Fin k → Fin (m x.length) → Bool) × (Fin k → Fin (m x.length) → Bool)) :
            (φ.ofLp ab • castQubits hwl (ket ((twoMerlinEquiv k (m x.length)).symm ab))).ofLp z =
              if ab = twoMerlinEquiv k (m x.length) (z ∘ Fin.cast hwl) then
                φ.ofLp (twoMerlinEquiv k (m x.length) (z ∘ Fin.cast hwl)) else 0 := by
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, castQubits_apply, ket_apply]
          by_cases h : ab = twoMerlinEquiv k (m x.length) (z ∘ Fin.cast hwl)
          · subst h; simp
          · have hne : z ∘ Fin.cast hwl ≠ (twoMerlinEquiv k (m x.length)).symm ab := fun hz =>
              h (by rw [hz]; simp)
            simp [h, hne]
        simp_rw [hsingle]
        simp [Ψ]
      congr 1
      conv_rhs => rw [hΨ]
      rw [map_sum, sum_inner]
      simp only [inner_sum, map_smul, inner_smul_left, inner_smul_right, dotProduct, mulVec,
        Pi.star_apply, mul_sum, A, hmSimulatorAcceptMatrix, starRingEnd_apply]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    have hB : (star φ.ofLp ⬝ᵥ B *ᵥ φ.ofLp).re =
        (hmSimulatorFamily V hw hk).acceptProb x (castQubits hwl Ψ) := by
      rw [← re_trace_mul_pureState, ← hunb]
      exact (hmSimulatorFamily_acceptProb_eq V hw hk x Ψ).symm
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, hA, hB, sub_self]
  have hD : A - B = 0 := by
    have hHD : (A - B).IsHermitian := hHA.sub hHB
    have hquad (φ : EuclideanSpace ℂ
        ((Fin k → Fin (m x.length) → Bool) × (Fin k → Fin (m x.length) → Bool))) :
        star φ.ofLp ⬝ᵥ (A - B) *ᵥ φ.ofLp = 0 :=
      Complex.ext (hquad_re φ) (isHermitian_im_star_dotProduct_mulVec_eq_zero hHD φ.ofLp)
    ext u v
    have hbasis (w : (Fin k → Fin (m x.length) → Bool) × (Fin k → Fin (m x.length) → Bool)) :
        (A - B) w w = 0 := by
      have h := hquad (ket w)
      simpa [dotProduct, mulVec, ket_apply] using h
    have hsum : (A - B) u v + (A - B) v u = 0 := by
      have h := hquad (ket u + ket v)
      simp only [WithLp.ofLp_add, star_add, mulVec_add, dotProduct_add, add_dotProduct] at h
      have huu : star (ket u).ofLp ⬝ᵥ (A - B) *ᵥ (ket u).ofLp = (A - B) u u := by
        simp [dotProduct, mulVec, ket_apply]
      have hvv : star (ket v).ofLp ⬝ᵥ (A - B) *ᵥ (ket v).ofLp = (A - B) v v := by
        simp [dotProduct, mulVec, ket_apply]
      have huv : star (ket u).ofLp ⬝ᵥ (A - B) *ᵥ (ket v).ofLp = (A - B) u v := by
        simp [dotProduct, mulVec, ket_apply]
      have hvu : star (ket v).ofLp ⬝ᵥ (A - B) *ᵥ (ket u).ofLp = (A - B) v u := by
        simp [dotProduct, mulVec, ket_apply]
      rw [huu, hvv, huv, hvu, hbasis u, hbasis v] at h
      linear_combination h
    have hdiff : Complex.I * (A - B) u v - Complex.I * (A - B) v u = 0 := by
      have h := hquad (ket u + Complex.I • ket v)
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, star_add, star_smul,
        Complex.star_def, Complex.conj_I, mulVec_add, mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
      have huu : star (ket u).ofLp ⬝ᵥ (A - B) *ᵥ (ket u).ofLp = (A - B) u u := by
        simp [dotProduct, mulVec, ket_apply]
      have hvv : star (ket v).ofLp ⬝ᵥ (A - B) *ᵥ (ket v).ofLp = (A - B) v v := by
        simp [dotProduct, mulVec, ket_apply]
      have huv : star (ket u).ofLp ⬝ᵥ (A - B) *ᵥ (ket v).ofLp = (A - B) u v := by
        simp [dotProduct, mulVec, ket_apply]
      have hvu : star (ket v).ofLp ⬝ᵥ (A - B) *ᵥ (ket u).ofLp = (A - B) v u := by
        simp [dotProduct, mulVec, ket_apply]
      rw [huu, hvv, huv, hvu, hbasis u, hbasis v] at h
      linear_combination h
    have h2 : (2 : ℂ) * (A - B) u v = 0 := by
      linear_combination hsum - Complex.I * hdiff + ((A - B) u v - (A - B) v u) * Complex.I_sq
    have h0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simpa using h0
  have hAB : A = B := sub_eq_zero.mp hD
  refine ⟨hAB, ?_⟩
  change IsSeparableOp A
  rw [hAB]
  exact isSeparableOp_hmAcceptOperator (posSemidef_verifierAcceptMatrix V hw x)

/-! ### Proposition `prop:hm-improved-parameter` (`eq:hm-improved-inclusion`) -/

/-- **Proposition (`prop:hm-improved-parameter`, `eq:hm-improved-inclusion`)**:
for every message-length function `m`, every `k ≥ 1` (in particular every `k ≥ 2`), and soundness
and completeness parameters `σ, c` with `σ(n) ∈ [0, 1]`,
`QMA_m(k)_{σ,c} ⊆ QMA_{km}(2)_{1 - (1 - σ)² / 4, (1 + c) / 2}`.
The witnessing two-Merlin verifier `hmSimulatorFamily` has separable accepting operator across
the two Merlins (`hmSimulatorFamily_acceptOp_eq_and_separable`) and satisfies the same soundness
bound against arbitrary mixed unentangled two-Merlin strategies `ρ₁ ⊗ ρ₂` (`hm_soundness_mixed`). -/
theorem hm_improved_inclusion {α : Type} (enc : α ↪ List Bool)
    (m : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) {σ c : ℕ → ℝ}
    (hσ0 : ∀ n, 0 ≤ σ n) (hσ1 : ∀ n, σ n ≤ 1) :
    PromiseQMAk m k σ c enc ⊆
      PromiseQMAk (fun n => k * m n) 2
        (fun n => 1 - (1 - σ n) ^ 2 / 4)
        (fun n => (1 + c n) / 2) enc := by
  rintro Q ⟨V, hw, hV⟩
  refine ⟨hmSimulatorFamily V hw hk, hmSimulatorFamily_witnessLength V hw hk,
    fun a => ⟨fun ha => ?_, fun ha v hv => ?_⟩⟩
  · obtain ⟨v, hv, hcomp⟩ := (hV a).1 ha
    refine ⟨![merlinProdState v, merlinProdState v], fun i => ?_, ?_⟩
    · fin_cases i <;> exact norm_merlinProdState_of_unit hv
    · rw [hmSimulatorFamily_acceptProb_eq, unblockTwoState_merlinProdState,
        unblockState_merlinProdState]
      have hkr : pureState (prodState (multiProdState v) (multiProdState v)) =
          kroneckerMap (· * ·) (pureState (multiProdState v)) (pureState (multiProdState v)) := by
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
        ring
      rw [hkr]
      refine hm_completeness_pure (verifierAcceptMatrix V hw (enc a)) hv ?_
      rw [← unblockState_merlinProdState v, re_trace_verifierAcceptMatrix_pureState]
      exact hcomp
  · have hvec : v = ![v 0, v 1] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, hmSimulatorFamily_acceptProb_eq, unblockTwoState_merlinProdState]
    have hkr : pureState (prodState (unblockState (v 0)) (unblockState (v 1))) =
        kroneckerMap (· * ·) (pureState (unblockState (v 0))) (pureState (unblockState (v 1))) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
      ring
    rw [hkr]
    refine hm_soundness_pure hk (posSemidef_verifierAcceptMatrix V hw (enc a))
      (posSemidef_one_sub_verifierAcceptMatrix V hw (enc a)) (hσ0 _) (hσ1 _) (fun u hu => ?_)
      (by rw [norm_unblockState]; exact hv 0) (by rw [norm_unblockState]; exact hv 1)
    rw [← unblockState_merlinProdState u, re_trace_verifierAcceptMatrix_pureState]
    exact (hV a).2 ha u hu

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate witness for Theorem `thm:main-intro` (`exact_product_test_curve`):
the two-qubit Bell state (`n = 2`, `d = 2`) has unit norm, product overlap `ω = 1 / 2 ∈ (0, 1)`,
and product-test acceptance probability `PT_2 = 3 / 4 = (1 + s(1 / 2)) / 2`. -/
theorem witness_exact_product_test_curve_bell :
    let ψ := ofBipartiteState (maxEntangled (Fin 2))
    ‖ψ‖ = 1 ∧ productOverlap ψ = 1 / 2 ∧ productTestProb ψ = 3 / 4 ∧
      ptWorstCase 2 (1 / 2) = 3 / 4 := by
  have h1 : ‖ofBipartiteState (maxEntangled (Fin 2))‖ = 1 := by
    rw [norm_ofBipartiteState]
    exact norm_maxEntangled
  have h2 := maxEntangled_overlap_and_productTestProb (d := 2) (by norm_num)
  have h3 := ptWorstCase_inv_nat (n := 2) (d := 2) (by norm_num) (by norm_num)
  norm_num at h2 h3
  exact ⟨h1, h2.1, h2.2, h3⟩

/-- Non-degenerate witness for Proposition `prop:hm-improved-parameter` (`hm_improved_inclusion`):
a nontrivial promise problem (`yes = {true}`, `no = {false}`) belongs to
`PromiseQMAk (fun _ => 1) 2 (fun _ => 0) (fun _ => 1)` and hence, via `hm_improved_inclusion`,
to `PromiseQMAk (fun _ => 2) 2 (fun _ => 3 / 4) (fun _ => 1)` with strictly positive promise gap
`c* = 1 > 3 / 4 = σ*`. -/
theorem witness_hm_improved_inclusion_nontrivial :
    let enc : Bool ↪ List Bool := ⟨fun b => [b], fun a b h => by simpa using h⟩
    let Q : PromiseProblem Bool := PromiseProblem.ofSet {true}
    Q ∈ PromiseQMAk (fun _ => 1) 2 (fun _ => 0) (fun _ => 1) enc ∧
    Q ∈ PromiseQMAk (fun _ => 2) 2 (fun _ => 3 / 4) (fun _ => 1) enc := by
  intro enc Q
  let V : UniformVerifierFamily :=
    { width := fun n => n + 2
      gates := fun _ => []
      witnessLength := fun _ => 2
      computableInPolyTime_width := by fun_prop
      computableInPolyTime_gates := ComputableInPolyTime.const []
      computableInPolyTime_witnessLength := ComputableInPolyTime.const 2
      le_width := fun n => by omega
      width_pos := fun n => by omega
      wellFormed := fun _ _ hg => by simp at hg
      add_witnessLength_le := fun n => by omega }
  have hmem : Q ∈ PromiseQMAk (fun _ => 1) 2 (fun _ => 0) (fun _ => 1) enc := by
    refine ⟨V, rfl, fun a => ⟨fun ha => ?_, fun ha v hv => ?_⟩⟩
    · have ha' : a = true := by simpa [Q, PromiseProblem.ofSet] using ha
      subst ha'
      refine ⟨fun _ => ket (fun _ => false), fun _ => norm_ket _, ?_⟩
      rw [castQubits_rfl]
      change (1 : ℝ) ≤ measureProb
        (Circuit.eval (Circuit.ofCodes 3 [])
          (embedState (V.witnessQubits 1) (inputState 3 [true])
            (merlinProdState fun _ : Fin 2 => ket (fun _ : Fin 1 => false))))
        (accepting 3)
      have hstate : merlinProdState (fun _ : Fin 2 => ket (fun _ : Fin 1 => false)) =
          ket (fun _ : Fin (2 * 1) => false) := by
        ext z
        simp only [merlinProdState_apply, ket_apply]
        by_cases hz : z = fun _ => false
        · subst hz
          have hb (i : Fin 2) :
              BitString.block (fun _ : Fin (2 * 1) => false) i = fun _ => false := rfl
          simp [hb]
        · rw [ite_eq_right hz]
          have hex : ∃ i : Fin (2 * 1), z i = true := by
            by_contra h; push Not at h
            exact hz (funext fun i => Bool.eq_false_iff.mpr (h i))
          obtain ⟨i, hi⟩ := hex
          refine prod_eq_zero (mem_univ (finProdFinEquiv.symm i).1) ?_
          have hne : BitString.block z (finProdFinEquiv.symm i).1 ≠ fun _ => false := by
            intro heq
            have h0 := congrFun heq (finProdFinEquiv.symm i).2
            simp [BitString.block, hi] at h0
          rw [ite_eq_right hne]
      rw [hstate, Circuit.ofCodes_nil, Circuit.eval_nil, embedState_ket, measureProb_ket]
      have hmem0 :
          glue (V.witnessQubits 1) (fun _ => false) (inputState 3 [true]) ∈ accepting 3 := by
        rw [mem_accepting (by norm_num)]
        dsimp only [V, UniformVerifierFamily.witnessQubits]
        rw [glue_blockEmb_apply, dite_eq_right (by dsimp only; omega)]
        rfl
      rw [ite_eq_left hmem0]
    · have ha' : a = false := by
        have : a ∉ ({true} : Set Bool) := by simpa [Q, PromiseProblem.ofSet] using ha
        cases a <;> simp_all
      subst ha'
      rw [castQubits_rfl]
      change measureProb
        (Circuit.eval (Circuit.ofCodes 3 [])
          (embedState (V.witnessQubits 1) (inputState 3 [false]) (merlinProdState v)))
        (accepting 3) ≤ 0
      rw [Circuit.ofCodes_nil, Circuit.eval_nil, measureProb]
      refine le_of_eq (sum_eq_zero fun y hy => ?_)
      rw [embedState_apply]
      have hnot : ¬ AgreeOff (V.witnessQubits 1) y (inputState 3 [false]) := by
        intro hagree
        have hy0 : y ⟨0, by norm_num⟩ = true := (mem_accepting (by norm_num)).mp hy
        have h0 := hagree ⟨0, by norm_num⟩ (fun i hi => by
          have := congrArg Fin.val hi
          simp [UniformVerifierFamily.witnessQubits] at this)
        have h0' : y ⟨0, by norm_num⟩ = false := by
          simpa [inputState] using h0
        exact absurd (hy0.symm.trans h0') (by decide)
      simp [hnot]
  have hinc := hm_improved_inclusion enc (fun _ => 1) (k := 2) (by norm_num)
    (σ := fun _ => 0) (c := fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num) hmem
  have hsimp :
      PromiseQMAk (fun n => 2 * (1 : ℕ)) 2 (fun _ => 1 - (1 - (0 : ℝ)) ^ 2 / 4)
        (fun _ => (1 + (1 : ℝ)) / 2) enc =
      PromiseQMAk (fun _ => 2) 2 (fun _ => 3 / 4) (fun _ => 1) enc := by
    congr 1 <;> funext _ <;> norm_num
  rw [hsimp] at hinc
  exact ⟨hmem, hinc⟩

end Papers.arxiv_2607_21477

end
