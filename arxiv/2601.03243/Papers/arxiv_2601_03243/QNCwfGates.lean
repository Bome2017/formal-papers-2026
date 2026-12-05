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

public import Papers.arxiv_2601_03243.Gadgets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clean Parity, Controlled-$Z$, and Generalized Toffoli in $\mathsf{QNC}_{\mathrm{wf}}$

Constant-depth clean constructions of `Parity_s`, `CZ_k`, and `AND_s` over `QNCwfGateSet`
(via Fourier-phase decomposition and fanout), supporting `QTCCollapse.lean`
(`arXiv:2601.03243`, Corollaries `cor:exact_qtc0` and `cor:qtc0_exact_intro`).

## Main results

* `Papers.arxiv_2601_03243.qncwf_clean_parity`: clean exact parity in depth `≤ 3`.
* `Papers.arxiv_2601_03243.qncwf_clean_cz`: clean exact `CZ_k` in depth `≤ 9`.
* `Papers.arxiv_2601_03243.qncwf_clean_and`: clean exact `AND_s` in depth `≤ 11`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Direction 2: $\mathsf{QTC}^0 \subseteq \mathsf{QNC}^0_{\mathrm{wf}}$ -/

/-- Clean exact `Parity_s` in $\mathsf{QNC}_{\mathrm{wf}}$ of depth `≤ 3`, gate count
`≤ 2 * s + 3`, and `0` ancillas (`H^{⊗ (s+1)} · F_s · H^{⊗ (s+1)}`). -/
theorem qncwf_clean_parity (s : ℕ) :
    ∃ C : LayeredCircuit (s + 0 + 1),
      C.IsOver QNCwfGateSet ∧ C.depth ≤ 3 ∧ C.gateCount ≤ 2 * s + 3 ∧
      CleanComputes C (Cslib.parity s) := by
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨LayeredCircuit.empty 1, LayeredCircuit.isOver_empty _, by simp, by simp, ?_⟩
    rw [cleanComputes_iff]; intro x b
    simp [Cslib.parity, LayeredCircuit.run_eq_eval_ket]
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    let HL : LayeredCircuit (s + 1) := singleLayer (fun _ => Gate.hadamard)
    let wF : Fin (s + 1) ↪ Fin (s + 1) :=
      ⟨fun i => if h : i.1 = 0 then Fin.last s else ⟨i.1 - 1, by omega⟩,
       fun a b h => by
        have hv := congrArg Fin.val h; dsimp only at hv
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
          simp only [ha, hb, ↓reduceDIte, Fin.val_last] at hv
        · exact Fin.ext (by omega)
        · omega
        · omega
        · exact Fin.ext (by omega)⟩
    have hwF_apply : ∀ i : Fin (s + 1),
        wF i = if h : i.1 = 0 then Fin.last s else ⟨i.1 - 1, by omega⟩ := fun _ => rfl
    let gF : LayeredCircuit (s + 1) := LayeredCircuit.ofGate (placedFanoutGate (k := s) wF)
    let C : LayeredCircuit (s + 0 + 1) := (HL.comp gF).comp HL
    have hHLB : HL.IsOver QNCwfGateSet :=
      singleLayer_isOver _ fun _ =>
        QNCGateSet_subset_QNCwfGateSet (single_mem_QNCGateSet Gate.hadamard)
    refine ⟨C,
      LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_comp hHLB
          (LayeredCircuit.isOver_ofGate (placedFanoutGate_mem_QNCwfGateSet hs1 wF)))
        hHLB,
      by simp [C, HL, gF, singleLayer_depth],
      by simp [C, HL, gF, singleLayer_gateCount]; omega, ?_⟩
    rw [cleanComputes_iff]
    intro x b
    let inp : Fin (s + 1) → Bool := Function.update (initBasis (a := 0) x) (Fin.last s) b
    let out : Fin (s + 1) → Bool :=
      Function.update (initBasis (a := 0) x) (Fin.last s) (b ^^ Cslib.parity s x)
    have hgF_ket : ∀ u : Fin (s + 1) → Bool,
        gF.eval (ket u) = ket (fun j => if j = Fin.last s then u j else u j ^^ u (Fin.last s)) := by
      intro u
      dsimp only [gF]
      rw [LayeredCircuit.eval_ofGate, placedFanoutGate_eval_ket]
      congr 1; funext j
      have hw0 : wF 0 = Fin.last s := Fin.ext (by rw [hwF_apply]; simp)
      rw [hw0]
      by_cases hj : j = Fin.last s
      · subst hj
        have hno : ¬∃ i : Fin s, wF i.succ = Fin.last s := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi
          rw [hwF_apply, dite_eq_right (by simp)] at hv
          simp only [Fin.val_last] at hv; omega
        simp [hno]
      · have hex : ∃ i : Fin s, wF i.succ = j :=
          ⟨⟨j.1, by have := j.2; have : j.1 ≠ s := fun h => hj (Fin.ext h); omega⟩,
            Fin.ext (by rw [hwF_apply, dite_eq_right (by simp)]; simp)⟩
        simp [hj, hex]
    have hHL_apply : ∀ (v u : Fin (s + 1) → Bool),
        (HL.eval (ket v)).ofLp u =
          ((Real.sqrt 2 : ℂ)⁻¹) ^ (s + 1) *
            ∏ i : Fin (s + 1), if u i && v i then (-1 : ℂ) else 1 := fun v u => by
      dsimp only [HL]
      rw [singleLayer_eval_ket_apply]
      have hterm : ∀ i : Fin (s + 1),
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => u i) (fun _ => v i) =
            ((Real.sqrt 2 : ℂ)⁻¹) * (if u i && v i then (-1 : ℂ) else 1) := fun i => by
        rw [Gate.hadamard_apply]; cases u i <;> cases v i <;> simp
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hmid : gF.eval (HL.eval (ket inp)) = HL.eval (ket out) := by
      have hexp : ∀ v : Fin (s + 1) → Bool,
          HL.eval (ket v) = ∑ u : Fin (s + 1) → Bool, (HL.eval (ket v)).ofLp u • ket u :=
            fun v => by
        ext z; simp [WithLp.ofLp_sum, ket_apply]
      rw [hexp inp, map_sum, hexp out]
      let τ : (Fin (s + 1) → Bool) ≃ (Fin (s + 1) → Bool) :=
        Function.Involutive.toPerm
          (fun u j => if j = Fin.last s then u j else u j ^^ u (Fin.last s))
          (fun u => funext fun j => by by_cases hj : j = Fin.last s <;> simp [hj])
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, hgF_ket]
      have hττ : (fun j => if j = Fin.last s then τ u j else τ u j ^^ τ u (Fin.last s)) = u :=
        τ.symm_apply_apply u
      rw [hττ]
      congr 1
      rw [hHL_apply, hHL_apply]
      congr 1
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hτL : τ u (Fin.last s) = u (Fin.last s) := by
        change (if Fin.last s = Fin.last s then u (Fin.last s)
          else u (Fin.last s) ^^ u (Fin.last s)) = _
        simp
      have hτc : ∀ i : Fin s, τ u i.castSucc = (u i.castSucc ^^ u (Fin.last s)) := fun i => by
        change (if i.castSucc = Fin.last s then u i.castSucc
          else u i.castSucc ^^ u (Fin.last s)) = _
        simp [Fin.castSucc_ne_last i]
      have hinp_c : ∀ i : Fin s, inp i.castSucc = x i := fun i => by
        dsimp only [inp]
        rw [Function.update_of_ne (Fin.castSucc_ne_last i), initBasis_apply,
          dite_eq_left (by simp [i.2])]; rfl
      have hout_c : ∀ i : Fin s, out i.castSucc = x i := fun i => by
        dsimp only [out]
        rw [Function.update_of_ne (Fin.castSucc_ne_last i), initBasis_apply,
          dite_eq_left (by simp [i.2])]; rfl
      have hinp_L : inp (Fin.last s) = b := by simp [inp]
      have hout_L : out (Fin.last s) = (b ^^ Cslib.parity s x) := by simp [out]
      rw [hτL, hinp_L, hout_L]
      simp_rw [hτc, hinp_c, hout_c]
      cases huL : u (Fin.last s)
      · simp
      · simp only [Bool.xor_true, Bool.true_and]
        have hpar : (∏ i : Fin s, if x i = true then (-1 : ℂ) else 1) =
            if Cslib.parity s x = true then (-1 : ℂ) else 1 := by
          have hgen : ∀ S : Finset (Fin s),
              (∏ i ∈ S, if x i = true then (-1 : ℂ) else 1) =
                if Cslib.parityOn S x = true then (-1 : ℂ) else 1 := by
            intro S; induction S using Finset.induction with
            | empty => simp [Cslib.parityOn_empty]
            | @insert a S ha ih =>
              rw [Finset.prod_insert ha, ih, Cslib.parityOn_insert ha]
              cases x a <;> cases Cslib.parityOn S x <;> norm_num
          exact hgen Finset.univ
        have hstep : (∏ i : Fin s, if (!u i.castSucc && x i) = true then (-1 : ℂ) else 1) =
            (∏ i : Fin s, if (u i.castSucc && x i) = true then (-1 : ℂ) else 1) *
            (∏ i : Fin s, if x i = true then (-1 : ℂ) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          cases u i.castSucc <;> cases x i <;> norm_num
        rw [hstep, hpar, mul_assoc]
        congr 1
        cases b <;> cases Cslib.parity s x <;> norm_num
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp]
    change HL.eval (gF.eval (HL.eval (ket inp))) = ket out
    rw [hmid]
    exact singleLayer_eval_eval_of_mul_self _ (fun _ => Gate.hadamard_mul_self) (ket out)

/-- Exact Fourier-parity identity for the `k`-bit conjunction (`k ≥ 1`):
`∑_{∅ ≠ S ⊆ Fin k} (-1)^{|S| - 1} * (parityOn S x).toNat =
  2^{k - 1} * (if ∀ i, x i then 1 else 0)`. -/
private theorem sum_nonempty_parityOn_eq_and {k : ℕ} (hk : 1 ≤ k) (x : BitString k) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        (if Odd #S then (1 : ℝ) else -1) * ((Cslib.parityOn S x).toNat : ℝ)) =
      (2 : ℝ) ^ (k - 1) * (if ∀ i : Fin k, x i = true then (1 : ℝ) else 0) := by
  -- Helper: `(parityOn S x).toNat = (1 - ∏_{i ∈ S} (-1)^{x i}) / 2`:
  have hpar_val : ∀ S : Finset (Fin k),
      ((Cslib.parityOn S x).toNat : ℝ) = (1 - ∏ i ∈ S, if x i then (-1 : ℝ) else 1) / 2 := by
    intro S; induction S using Finset.induction with
    | empty => simp [Cslib.parityOn_empty]
    | @insert a S ha ih =>
      rw [Cslib.parityOn_insert ha, Finset.prod_insert ha]
      have hprod : (∏ i ∈ S, if x i = true then (-1 : ℝ) else 1) =
          1 - 2 * ((Cslib.parityOn S x).toNat : ℝ) := by linarith
      rw [hprod]
      cases x a <;> cases Cslib.parityOn S x <;> norm_num
  have hodd_pow : ∀ S : Finset (Fin k), S ≠ ∅ →
      (if Odd #S then (1 : ℝ) else -1) = -((-1 : ℝ) ^ #S) := fun S _ => by
    by_cases ho : Odd #S
    · rw [ite_eq_left ho, ho.neg_one_pow]; norm_num
    · rw [ite_eq_right ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]
  have hsum_all_sign : ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S = 0 := by
    have h := Finset.prod_add (fun _ : Fin k => (-1 : ℝ)) (fun _ : Fin k => (1 : ℝ)) Finset.univ
    have h0 : ∏ _i : Fin k, ((-1 : ℝ) + (1 : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by norm_num)
    rw [h0] at h
    have hpow : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ _i ∈ S, (-1 : ℝ)) * (∏ _i ∈ Finset.univ \ S, (1 : ℝ)) =
        ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S := by
      have hp : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext S; simp
      rw [hp]
      refine Finset.sum_congr rfl fun S _ => by simp
    rw [← hpow]
    exact h.symm
  have hsum_all_prod : ∑ S : Finset (Fin k),
      (-1 : ℝ) ^ #S * (∏ i ∈ S, if x i then (-1 : ℝ) else 1) =
      (2 : ℝ) ^ k * (if ∀ i : Fin k, x i = true then (1 : ℝ) else 0) := by
    have h := Finset.prod_add (fun i : Fin k => -(if x i then (-1 : ℝ) else 1))
      (fun _ : Fin k => (1 : ℝ)) Finset.univ
    have hlhs : ∏ i : Fin k, (-(if x i = true then (-1 : ℝ) else 1) + (1 : ℝ)) =
        (2 : ℝ) ^ k * (if ∀ i : Fin k, x i = true then (1 : ℝ) else 0) := by
      by_cases hall : ∀ i : Fin k, x i = true
      · rw [ite_eq_left hall, mul_one]
        have he : ∀ i : Fin k, -(if x i = true then (-1 : ℝ) else 1) + (1 : ℝ) = 2 := fun i => by
          rw [hall i]; norm_num
        simp [he]
      · rw [ite_eq_right hall, mul_zero]
        push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [hi₀]
    rw [hlhs] at h
    have hrhs : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ i ∈ S, -(if x i = true then (-1 : ℝ) else 1)) * (∏ _i ∈ Finset.univ \ S, (1 : ℝ)) =
        ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S * (∏ i ∈ S, if x i then (-1 : ℝ) else 1) := by
      have hp : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext S; simp
      rw [hp]
      refine Finset.sum_congr rfl fun S _ => by
        rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    rw [← hrhs]
    exact h.symm
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      (if Odd #S then (1 : ℝ) else -1) * ((Cslib.parityOn S x).toNat : ℝ) =
      ((-((-1 : ℝ) ^ #S)) + (-1 : ℝ) ^ #S * (∏ i ∈ S, if x i then (-1 : ℝ) else 1)) / 2 := by
    intro S hS
    rw [hodd_pow S (Finset.ne_of_mem_erase hS), hpar_val S]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hs1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅, (-1 : ℝ) ^ #S = -1 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin k))) (fun S => (-1 : ℝ) ^ #S)
      (Finset.mem_univ ∅)
    rw [hsum_all_sign, Finset.card_empty, pow_zero] at this; linarith
  have hs2 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      (-1 : ℝ) ^ #S * (∏ i ∈ S, if x i then (-1 : ℝ) else 1) =
      (2 : ℝ) ^ k * (if ∀ i : Fin k, x i = true then (1 : ℝ) else 0) - 1 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin k)))
      (fun S => (-1 : ℝ) ^ #S * (∏ i ∈ S, if x i then (-1 : ℝ) else 1)) (Finset.mem_univ ∅)
    rw [hsum_all_prod, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one] at this; linarith
  rw [hs1, hs2]
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [h2k]; ring

/-- Clean exact `CZ_k` (`k ≥ 1`) in $\mathsf{QNC}_{\mathrm{wf}}$ of depth `≤ 9`, ancillas
`(k + 1) * (2^k - 1)`, and gate count `≤ 6 * k * 2^k + 9 * 2^k`. -/
theorem qncwf_clean_cz (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : LayeredCircuit (k + (k * (2 ^ k - 1) + (2 ^ k - 1))),
      C.IsOver QNCwfGateSet ∧ C.depth ≤ 9 ∧
      C.gateCount ≤ 6 * k * 2 ^ k + 9 * 2 ^ k ∧
      ∀ x : BitString k,
        C.eval (ket (joinBits x (zeroStr (k * (2 ^ k - 1) + (2 ^ k - 1))))) =
          (if ∀ i : Fin k, x i = true then (-1 : ℂ) else 1) •
            ket (joinBits x (zeroStr (k * (2 ^ k - 1) + (2 ^ k - 1)))) := by
  let M : ℕ := 2 ^ k - 1
  have hM_pos : 1 ≤ M := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    dsimp only [M]; omega
  let aTot : ℕ := k * M + M
  let N : ℕ := k + aTot
  -- Bijection between `Fin M` and nonempty subsets of `Fin k` via `mask ↦ {i | (mask + 1).testBit
  -- i}`!
  let subsetOf (mask : Fin M) : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k => (mask.1 + 1).testBit i.1 = true
  let sList (mask : Fin M) : List (Fin k) :=
    (List.finRange k).filter fun i => (mask.1 + 1).testBit i.1
  have hsList_nodup : ∀ mask : Fin M, (sList mask).Nodup := fun mask =>
    (List.nodup_finRange k).filter _
  have hsList_toFinset : ∀ mask : Fin M, (sList mask).toFinset = subsetOf mask := fun mask => by
    ext i; simp [sList, subsetOf]
  have hsList_len : ∀ mask : Fin M, (sList mask).length = #(subsetOf mask) := fun mask => by
    rw [← hsList_toFinset mask, List.toFinset_card_of_nodup (hsList_nodup mask)]
  -- Wire layout:
  -- `0..k-1`: input `x_0..x_{k-1}`
  -- `k + mask*k + i`: copy `mask` of `x_i` (`mask : Fin M`, `i : Fin k`)
  -- `k + k*M + mask`: parity target `p_mask` (`mask : Fin M`)
  let eFan (i : Fin k) : Fin (M + 1) ↪ Fin N :=
    ⟨fun s =>
      if h0 : s.1 = 0 then ⟨i.1, by dsimp only [N, aTot]; omega⟩
      else ⟨k + (s.1 - 1) * k + i.1, by
        have : s.1 - 1 + 1 ≤ M := by omega
        dsimp only [N, aTot]; nlinarith [i.2]⟩,
     fun a b h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
        simp only [ha, hb, ↓reduceDIte] at hv
      · exact Fin.ext (by omega)
      · have := i.2; omega
      · have := i.2; omega
      · have hq := congrArg (· / k)
          (show k * (a.1 - 1) + i.1 = k * (b.1 - 1) + i.1 by nlinarith)
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2] at hq
        exact Fin.ext (by omega)⟩
  let ePar (mask : Fin M) : Fin ((sList mask).length + 0 + 1) ↪ Fin N :=
    ⟨fun s =>
      if hs : s.1 < (sList mask).length then
        ⟨k + mask.1 * k + ((sList mask)[s.1]'hs).1, by
          have h1 : mask.1 + 1 ≤ M := mask.2
          have h2 := ((sList mask)[s.1]'hs).2
          dsimp only [N, aTot]; nlinarith⟩
      else ⟨k + k * M + mask.1, by dsimp only [N, aTot]; omega⟩,
     fun a b h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases ha : a.1 < (sList mask).length <;> by_cases hb : b.1 < (sList mask).length <;>
        simp only [ha, hb, ↓reduceDIte] at hv
      · have hfin : (sList mask)[a.1]'ha = (sList mask)[b.1]'hb := Fin.ext (by omega)
        exact Fin.ext ((List.Nodup.getElem_inj_iff (hsList_nodup mask)).mp hfin)
      · have h1 : mask.1 + 1 ≤ M := mask.2
        have h2 := ((sList mask)[a.1]'ha).2; nlinarith
      · have h1 : mask.1 + 1 ≤ M := mask.2
        have h2 := ((sList mask)[b.1]'hb).2; nlinarith
      · exact Fin.ext (by omega)⟩
  have heFan_apply : ∀ (i : Fin k) (s : Fin (M + 1)), eFan i s =
      if h0 : s.1 = 0 then ⟨i.1, by dsimp only [N, aTot]; omega⟩
      else ⟨k + (s.1 - 1) * k + i.1, by
        have : s.1 - 1 + 1 ≤ M := by omega
        dsimp only [N, aTot]; nlinarith [i.2]⟩ := fun _ _ => rfl
  have hePar_apply : ∀ (mask : Fin M) (s : Fin ((sList mask).length + 0 + 1)), ePar mask s =
      if hs : s.1 < (sList mask).length then
        ⟨k + mask.1 * k + ((sList mask)[s.1]'hs).1, by
          have h1 : mask.1 + 1 ≤ M := mask.2
          have h2 := ((sList mask)[s.1]'hs).2
          dsimp only [N, aTot]; nlinarith⟩
      else ⟨k + k * M + mask.1, by dsimp only [N, aTot]; omega⟩ := fun _ _ => rfl
  have hFan_disj : ((List.finRange k).map fun i =>
      (LayeredCircuit.ofGate (placedFanoutGate (k := M) (Function.Embedding.refl _))).mapWires
        (eFan i)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange k).imp fun {i₁ i₂} hi =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq
        rw [heFan_apply, heFan_apply] at hv
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
          simp only [ha, hb, ↓reduceDIte] at hv
        · exact hi (Fin.ext hv)
        · have := i₁.2; omega
        · have := i₂.2; omega
        · have hmod := congrArg (· % k)
            (show (a.1 - 1) * k + i₁.1 = (b.1 - 1) * k + i₂.1 by omega)
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
          exact hi (Fin.ext hmod)) _ _
  have hPar_each : ∀ mask : Fin M,
      ∃ Cpar : LayeredCircuit ((sList mask).length + 0 + 1),
        Cpar.IsOver QNCwfGateSet ∧ Cpar.depth ≤ 3 ∧ Cpar.gateCount ≤ 2 * k + 3 ∧
        CleanComputes Cpar (Cslib.parity (sList mask).length) := fun mask => by
    obtain ⟨Cp, hB, hd, hg, hc⟩ := qncwf_clean_parity (sList mask).length
    have hlen : (sList mask).length ≤ k := by
      calc (sList mask).length ≤ (List.finRange k).length := List.length_filter_le _ _
        _ = k := by simp
    exact ⟨Cp, hB, hd, by omega, hc⟩
  choose Cpar hCparB hCparD hCparG hCparClean using hPar_each
  have hPar_disj : ((List.finRange M).map fun mask => (Cpar mask).mapWires (ePar mask)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange M).imp fun {m₁ m₂} hm =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq
        rw [hePar_apply, hePar_apply] at hv
        by_cases ha : a.1 < (sList m₁).length <;> by_cases hb : b.1 < (sList m₂).length <;>
          simp only [ha, hb, ↓reduceDIte] at hv
        · have h1 := ((sList m₁)[a.1]'ha).2; have h2 := ((sList m₂)[b.1]'hb).2
          have hq := congrArg (· / k)
            (show k * m₁.1 + ((sList m₁)[a.1]'ha).1 = k * m₂.1 + ((sList m₂)[b.1]'hb).1 by
              nlinarith)
          rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hq
          exact hm (Fin.ext (by omega))
        · have h1 : m₁.1 + 1 ≤ M := m₁.2; have h2 := ((sList m₁)[a.1]'ha).2; nlinarith
        · have h1 : m₂.1 + 1 ≤ M := m₂.2; have h2 := ((sList m₂)[b.1]'hb).2; nlinarith
        · exact hm (Fin.ext (by omega))) _ _
  let θMask (mask : Fin M) : ℝ :=
    if Odd #(subsetOf mask) then Real.pi / (2 : ℝ) ^ (k - 1) else -(Real.pi / (2 : ℝ) ^ (k - 1))
  let ePh : Fin M ↪ Fin N :=
    ⟨fun mask => ⟨k + k * M + mask.1, by dsimp only [N, aTot]; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let CFan : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange k).map fun i =>
      (LayeredCircuit.ofGate (placedFanoutGate (k := M) (Function.Embedding.refl _))).mapWires
        (eFan i)) hFan_disj
  let CParAll : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange M).map fun mask => (Cpar mask).mapWires (ePar mask))
      hPar_disj
  let CPh : LayeredCircuit N :=
    (singleLayer fun mask : Fin M => phaseGate (θMask mask)).mapWires ePh
  let P : LayeredCircuit N := CFan.comp CParAll
  let C : LayeredCircuit N := (P.comp CPh).comp P.dagger
  have hFanB : CFan.IsOver QNCwfGateSet :=
    LayeredCircuit.isOver_parallel _ hFan_disj fun D hD => by
      rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
      exact LayeredCircuit.isOver_mapWires _
        (LayeredCircuit.isOver_ofGate (placedFanoutGate_mem_QNCwfGateSet hM_pos _))
  have hParB : CParAll.IsOver QNCwfGateSet :=
    LayeredCircuit.isOver_parallel _ hPar_disj fun D hD => by
      rcases List.mem_map.mp hD with ⟨mask, _, rfl⟩
      exact LayeredCircuit.isOver_mapWires _ (hCparB mask)
  have hPB : P.IsOver QNCwfGateSet := LayeredCircuit.isOver_comp hFanB hParB
  have hPhB : CPh.IsOver QNCwfGateSet :=
    LayeredCircuit.isOver_mapWires ePh (singleLayer_isOver _ fun _ =>
      QNCGateSet_subset_QNCwfGateSet (single_mem_QNCGateSet _))
  refine ⟨C,
    LayeredCircuit.isOver_comp (LayeredCircuit.isOver_comp hPB hPhB)
      (LayeredCircuit.isOver_dagger gateSetInvClosed_QNCwf hPB), ?_, ?_, ?_⟩
  · have hd1 : CFan.depth ≤ 1 :=
      LayeredCircuit.depth_parallel_le _ hFan_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨_, _, rfl⟩; simp
    have hd2 : CParAll.depth ≤ 3 :=
      LayeredCircuit.depth_parallel_le _ hPar_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨mask, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact hCparD mask
    simp only [C, P, CPh, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
      LayeredCircuit.depth_mapWires, singleLayer_depth]
    omega
  · have hg1 : CFan.gateCount = k := by
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap : ((List.finRange k).map (LayeredCircuit.gateCount ∘ fun i =>
          (LayeredCircuit.ofGate (placedFanoutGate (k := M) (Function.Embedding.refl _))).mapWires
            (eFan i))) = (List.finRange k).map fun _ => 1 :=
        List.map_congr_left fun _ _ => by simp
      rw [hmap]; simp
    have hg2 : CParAll.gateCount ≤ M * (2 * k + 3) := by
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange M).map (LayeredCircuit.gateCount ∘ fun mask =>
            (Cpar mask).mapWires (ePar mask))).sum
          ≤ ((List.finRange M).map fun _ => 2 * k + 3).sum :=
            List.sum_le_sum fun mask _ => by
              simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hCparG mask
        _ = M * (2 * k + 3) := by simp
    have hMle : M ≤ 2 ^ k := by dsimp only [M]; omega
    simp only [C, P, CPh, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
      LayeredCircuit.gateCount_mapWires, singleLayer_gateCount, hg1]
    have h1 : M * (2 * k + 3) ≤ 2 ^ k * (2 * k + 3) := Nat.mul_le_mul_right _ hMle
    have h2 : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
    nlinarith
  · intro x
    let initX : Fin N → Bool := joinBits x (zeroStr aTot)
    let copiedX : Fin N → Bool := fun q =>
      if h1 : q.1 < k + k * M then x ⟨q.1 % k, Nat.mod_lt _ (by omega)⟩ else false
    let parState : Fin N → Bool := fun q =>
      if h1 : q.1 < k + k * M then x ⟨q.1 % k, Nat.mod_lt _ (by omega)⟩
      else Cslib.parityOn (subsetOf ⟨q.1 - (k + k * M), by dsimp only [N, aTot] at q; omega⟩) x
    have hconcat_app : ∀ (Xs Ys : List (LayeredCircuit N)) (φ : Qubits N),
        (LayeredCircuit.concat (Xs ++ Ys)).eval φ =
          (LayeredCircuit.concat Ys).eval ((LayeredCircuit.concat Xs).eval φ) := by
      intro Xs Ys; induction Xs with
      | nil => intro φ; simp
      | cons a Xs ih => intro φ; simp [ih]
    have hFan_eval : CFan.eval (ket initX) = ket copiedX := by
      dsimp only [CFan]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ k),
          (LayeredCircuit.concat (((List.finRange k).take l).map fun i =>
            (LayeredCircuit.ofGate (placedFanoutGate (k := M) (Function.Embedding.refl _))).mapWires
              (eFan i))).eval (ket initX) =
          ket (fun q : Fin N =>
            if q.1 < k + k * M ∧ q.1 % k < l then x ⟨q.1 % k, Nat.mod_lt _ (by omega)⟩
            else initX q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q; simp
        | succ l ihl =>
          have hlt : l < (List.finRange k).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            hconcat_app, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange]
          let i₀ : Fin k := ⟨l, hl⟩
          let y0 : Fin N → Bool := fun q =>
            if q.1 < k + k * M ∧ q.1 % k < l then x ⟨q.1 % k, Nat.mod_lt _ (by omega)⟩ else initX q
          have hcomp : y0 ∘ eFan i₀ = Fin.cons (x i₀) (zeroStr M) := by
            funext s
            rw [Function.comp_apply, heFan_apply]
            refine Fin.cases ?_ (fun j => ?_) s
            · rw [dite_eq_left (by simp), Fin.cons_zero]
              dsimp only [y0, i₀]
              have hnot : ¬(l < k + k * M ∧ l % k < l) := by rw [Nat.mod_eq_of_lt hl]; omega
              rw [ite_eq_right hnot]
              have he : (⟨l, by dsimp only [N, aTot]; omega⟩ : Fin N) = Fin.castAdd aTot i₀ :=
                Fin.ext rfl
              rw [he]; dsimp only [initX]; rw [joinBits_castAdd]
            · rw [dite_eq_right (by simp), Fin.cons_succ, zeroStr_apply]
              dsimp only [y0, i₀]
              simp only [Fin.val_succ]
              have hmod : (k + (j.1 + 1 - 1) * k + l) % k = l := by
                rw [show j.1 + 1 - 1 = j.1 by omega,
                  show k + j.1 * k + l = (1 + j.1) * k + l by ring,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
              have hnot : ¬(k + (j.1 + 1 - 1) * k + l < k + k * M ∧
                  (k + (j.1 + 1 - 1) * k + l) % k < l) := by rw [hmod]; omega
              rw [ite_eq_right hnot]
              have hjkM : j.1 * k + k ≤ k * M := by
                have h1 : (j.1 + 1) * k ≤ M * k := Nat.mul_le_mul_right k j.2
                rw [add_mul, one_mul, mul_comm M k] at h1
                exact h1
              have hj1 : (j.1 + 1 - 1) * k = j.1 * k := by rw [show j.1 + 1 - 1 = j.1 by omega]
              have hnat : (⟨k + (j.1 + 1 - 1) * k + l, by dsimp only [N, aTot]; omega⟩ :
                  Fin N) = Fin.natAdd k ⟨j.1 * k + l, by dsimp only [aTot]; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hnat]; dsimp only [initX]; rw [joinBits_natAdd, zeroStr_apply]
          have hk : ket y0 = embedState (eFan i₀) y0 (ket (Fin.cons (x i₀) (zeroStr M))) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eFan i₀) y0)]
          change ((LayeredCircuit.ofGate
            (placedFanoutGate (k := M) (Function.Embedding.refl _))).mapWires (eFan i₀)).eval
            (ket y0) = _
          rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_ofGate,
            placedFanoutGate_eval_ket, embedState_ket]
          congr 1; funext q
          by_cases hmem : ∃ s : Fin (M + 1), eFan i₀ s = q
          · obtain ⟨s, rfl⟩ := hmem
            rw [glue_apply_emb]
            refine Fin.cases ?_ (fun j => ?_) s
            · have hno : ¬∃ r : Fin M, (Function.Embedding.refl _) r.succ = (0 : Fin (M + 1)) := by
                rintro ⟨r, hr⟩; exact Fin.succ_ne_zero r hr
              simp only [hno, ↓reduceIte, Fin.cons_zero]
              have hv : (eFan i₀ 0 : ℕ) = l := by rw [heFan_apply, dite_eq_left (by simp)]
              have hcond : (eFan i₀ 0 : ℕ) < k + k * M ∧ (eFan i₀ 0 : ℕ) % k < l + 1 := by
                rw [hv, Nat.mod_eq_of_lt hl]; omega
              rw [ite_eq_left hcond]; congr 1; apply Fin.ext; dsimp only [i₀]
              rw [hv, Nat.mod_eq_of_lt hl]
            · have hex : ∃ r : Fin M, r.succ = j.succ := ⟨j, rfl⟩
              simp only [Function.Embedding.refl_apply, hex, ↓reduceIte, Fin.cons_succ,
                Fin.cons_zero, zeroStr_apply, Bool.false_xor]
              have hv : (eFan i₀ j.succ : ℕ) = k + j.1 * k + l := by
                rw [heFan_apply, dite_eq_right (by simp)]
                dsimp only [Fin.val_succ, i₀]
                rw [show j.1 + 1 - 1 = j.1 by omega]
              have hmod : (eFan i₀ j.succ : ℕ) % k = l := by
                rw [hv, show k + j.1 * k + l = (1 + j.1) * k + l by ring,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
              have hlt' : (eFan i₀ j.succ : ℕ) < k + k * M := by
                have h1 : (j.1 + 1) * k ≤ M * k := Nat.mul_le_mul_right k j.2
                rw [add_mul, one_mul, mul_comm M k] at h1
                omega
              have hcond : (eFan i₀ j.succ : ℕ) < k + k * M ∧ (eFan i₀ j.succ : ℕ) % k < l + 1 := by
                rw [hmod]; omega
              rw [ite_eq_left hcond]; congr 1; apply Fin.ext; exact hmod.symm
          · rw [glue_of_not (eFan i₀) _ _ (forall_not_of_not_exists hmem)]
            have hne_mod : q.1 < k + k * M → q.1 % k ≠ l := fun hq hqm => by
              apply hmem
              by_cases hqk : q.1 < k
              · refine ⟨0, Fin.ext ?_⟩
                rw [heFan_apply, dite_eq_left (by simp)]
                dsimp only [i₀]
                rw [Nat.mod_eq_of_lt hqk] at hqm; exact hqm.symm
              · let c := q.1 / k
                have hc1 : 1 ≤ c := Nat.div_pos (by omega) (by omega)
                have hc2 : c < M + 1 := Nat.div_lt_of_lt_mul (show q.1 < k * (M + 1) by nlinarith)
                refine ⟨⟨c, hc2⟩, Fin.ext ?_⟩
                have hnz : ¬(c = 0) := by omega
                rw [heFan_apply, dite_eq_right hnz]
                dsimp only [i₀]
                have hdm : k * c + q.1 % k = q.1 := Nat.div_add_mod q.1 k
                have hmul : k + (c - 1) * k = k * c := by
                  have hc_eq : c = (c - 1) + 1 := by omega
                  conv_rhs => rw [hc_eq]
                  ring
                omega
            dsimp only [y0]
            have hiff : (q.1 < k + k * M ∧ q.1 % k < l) ↔ (q.1 < k + k * M ∧ q.1 % k < l + 1) :=
              ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by have := hne_mod a; omega⟩⟩
            rw [if_congr hiff rfl rfl]
      have h := hstep k le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      by_cases h1 : q.1 < k + k * M
      · have hmod_lt : q.1 % k < k := Nat.mod_lt q.1 (by omega)
        simp [copiedX, h1, hmod_lt]
      · dsimp only [copiedX]
        rw [ite_eq_right (fun hc => h1 hc.1), dite_eq_right h1]
        have hnat : q = Fin.natAdd k ⟨q.1 - k, by dsimp only [N] at q; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hnat]; dsimp only [initX]; rw [joinBits_natAdd, zeroStr_apply]
    have hPar_eval : CParAll.eval (ket copiedX) = ket parState := by
      dsimp only [CParAll]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ M),
          (LayeredCircuit.concat (((List.finRange M).take l).map fun mask =>
            (Cpar mask).mapWires (ePar mask))).eval (ket copiedX) =
          ket (fun q : Fin N =>
            if k + k * M ≤ q.1 ∧ q.1 < k + k * M + l then parState q else copiedX q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q; simp
        | succ l ihl =>
          have hlt : l < (List.finRange M).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            hconcat_app, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
          let m₀ : Fin M := ⟨l, hl⟩
          let y0 : Fin N → Bool := fun q =>
            if k + k * M ≤ q.1 ∧ q.1 < k + k * M + l then parState q else copiedX q
          let xSub : BitString (sList m₀).length := fun j => x ((sList m₀)[j.1]'j.2)
          have hcomp : y0 ∘ ePar m₀ =
              Function.update (initBasis (a :=
                0) xSub) (Fin.last ((sList m₀).length + 0)) false := by
            funext s
            rw [Function.comp_apply, hePar_apply]
            by_cases hs : s.1 < (sList m₀).length
            · have hneL : s ≠ Fin.last ((sList m₀).length + 0) := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              rw [dite_eq_left hs, Function.update_of_ne hneL, initBasis_apply, dite_eq_left hs]
              have h1 : k + l * k + ((sList m₀)[s.1]'hs).1 < k + k * M := by
                have h2 := ((sList m₀)[s.1]'hs).2
                have h3 : (l + 1) * k ≤ M * k := Nat.mul_le_mul_right k hl
                rw [add_mul, one_mul, mul_comm M k] at h3
                omega
              have hnot : ¬(k + k * M ≤ k + l * k + ((sList m₀)[s.1]'hs).1 ∧
                  k + l * k + ((sList m₀)[s.1]'hs).1 < k + k * M + l) := by omega
              have hmod : (k + l * k + ((sList m₀)[s.1]'hs).1) % k = ((sList m₀)[s.1]'hs).1 := by
                rw [show k + l * k + ((sList m₀)[s.1]'hs).1 = (1 + l) * k + ((sList m₀)[s.1]'hs).1
                    by ring, Nat.mul_add_mod_self_right,
                  Nat.mod_eq_of_lt ((sList m₀)[s.1]'hs).2]
              simp only [y0, m₀, hnot, ↓reduceIte, copiedX, h1, ↓reduceDIte, xSub]
              congr 1; exact Fin.ext hmod
            · have hsL : s = Fin.last ((sList m₀).length + 0) := Fin.ext (by simp; omega)
              rw [dite_eq_right hs, hsL, Function.update_self]
              simp [y0, m₀, copiedX]
          have hpar_eq : Cslib.parity (sList m₀).length xSub = Cslib.parityOn (subsetOf m₀) x := by
            -- Both compute XOR of `x i` over `i ∈ sList m₀` (nodup, toFinset = `subsetOf m₀`)!
            have hgen : ∀ (L : List (Fin k)), L.Nodup →
                Cslib.parity L.length (fun j : Fin L.length => x (L[j.1]'j.2)) =
                  Cslib.parityOn L.toFinset x := by
              intro L hnd
              induction L with
              | nil => simp [Cslib.parity, Cslib.parityOn_empty]
              | cons a L ih =>
                rw [List.nodup_cons] at hnd
                rw [List.toFinset_cons, Cslib.parityOn_insert (by simpa using hnd.1)]
                have hsplit : Cslib.parityOn (Finset.univ : Finset (Fin (L.length + 1)))
                    (fun j : Fin (L.length + 1) => x ((a :: L)[j.1]'j.2)) =
                    (x a ^^ Cslib.parityOn (Finset.univ : Finset (Fin L.length))
                      (fun j : Fin L.length => x (L[j.1]'j.2))) := by
                  have h0 : (Finset.univ : Finset (Fin (L.length + 1))) =
                      insert 0 (Finset.univ.image Fin.succ) := by
                    ext j; refine Fin.cases (by simp) (fun r => by simp) j
                  have h0n : (0 : Fin (L.length + 1)) ∉ Finset.univ.image Fin.succ := by simp
                  rw [h0, Cslib.parityOn_insert h0n]
                  have himg : ∀ (S : Finset (Fin L.length)),
                      Cslib.parityOn (S.image Fin.succ)
                        (fun j : Fin (L.length + 1) => x ((a :: L)[j.1]'j.2)) =
                      Cslib.parityOn S (fun j : Fin L.length => x (L[j.1]'j.2)) := by
                    intro S; induction S using Finset.induction with
                    | empty => simp [Cslib.parityOn_empty]
                    | @insert r S hr ihr =>
                      rw [Finset.image_insert, Cslib.parityOn_insert (by simpa using hr),
                        Cslib.parityOn_insert hr, ihr]; rfl
                  rw [himg Finset.univ]; rfl
                exact hsplit.trans (congrArg (x a ^^ ·) (ih hnd.2))
            rw [← hsList_toFinset m₀]
            exact hgen (sList m₀) (hsList_nodup m₀)
          have hk : ket y0 = embedState (ePar m₀) y0
              (ket (Function.update (initBasis (a := 0) xSub)
                (Fin.last ((sList m₀).length + 0)) false)) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (ePar m₀) y0)]
          have hget : (List.finRange M)[l]'hlt = m₀ := by simp [m₀]
          rw [hget]
          change ((Cpar m₀).mapWires (ePar m₀)).eval (ket y0) = _
          rw [hk, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
            (cleanComputes_iff _ _).mp (hCparClean m₀) xSub false, Bool.false_xor, hpar_eq,
            embedState_ket]
          have heL : ePar m₀ (Fin.last ((sList m₀).length + 0)) =
              ⟨k + k * M + l, by dsimp only [N, aTot]; omega⟩ := by
            rw [hePar_apply, dite_eq_right (by simp)]
          congr 1; funext q
          by_cases hq : q = ⟨k + k * M + l, by dsimp only [N, aTot]; omega⟩
          · subst hq
            rw [← heL, glue_apply_emb, Function.update_self, heL]
            have hcond : k + k * M ≤ k + k * M + l ∧ k + k * M + l < k + k * M + (l + 1) := by omega
            have hnotlt : ¬(k + k * M + l < k + k * M) := by omega
            rw [ite_eq_left hcond]; dsimp only [parState]; rw [dite_eq_right hnotlt]
            congr 2; apply Fin.ext; dsimp [m₀]; omega
          · by_cases hmem : ∃ s, ePar m₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              have hne : s ≠ Fin.last ((sList m₀).length + 0) := fun h => hq (by rw [← heL, h])
              rw [glue_apply_emb, Function.update_of_ne hne]
              have hs := congrFun hcomp s
              simp only [Function.comp_apply, Function.update_of_ne hne] at hs
              rw [← hs]
              have hslt : s.1 < (sList m₀).length := by
                have := s.2; have : s.1 ≠ (sList m₀).length := fun h => hne (Fin.ext h); omega
              have hqlt : (ePar m₀ s : ℕ) < k + k * M := by
                rw [hePar_apply, dite_eq_left hslt]; dsimp only [m₀]
                have h2 := ((sList m₀)[s.1]'hslt).2
                have h3 : (l + 1) * k ≤ M * k := Nat.mul_le_mul_right k hl
                rw [add_mul, one_mul, mul_comm M k] at h3
                omega
              simp [y0, show ¬(k + k * M ≤ (ePar m₀ s : ℕ) ∧
                (ePar m₀ s : ℕ) < k + k * M + l) by omega,
                show ¬(k + k * M ≤ (ePar m₀ s : ℕ) ∧
                  (ePar m₀ s : ℕ) < k + k * M + (l + 1)) by omega]
            · rw [glue_of_not (ePar m₀) _ _ (forall_not_of_not_exists hmem)]
              have hne : q.1 ≠ k + k * M + l := fun h => hq (Fin.ext h)
              dsimp only [y0]
              by_cases h1 : k + k * M ≤ q.1 ∧ q.1 < k + k * M + l
              · simp [h1, show k + k * M ≤ q.1 ∧ q.1 < k + k * M + (l + 1) by omega]
              · simp [h1, show ¬(k + k * M ≤ q.1 ∧ q.1 < k + k * M + (l + 1)) by omega]
      have h := hstep M le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      by_cases h1 : q.1 < k + k * M
      · simp [parState, copiedX, h1, show ¬(k + k * M ≤ q.1 ∧ q.1 < k + k * M + M) by omega]
      · have hlt : q.1 < k + k * M + M := by dsimp only [N, aTot] at q; omega
        simp [show k + k * M ≤ q.1 ∧ q.1 < k + k * M + M by omega]
    have hP_eval : P.eval (ket initX) = ket parState := by
      simp only [P, LayeredCircuit.eval_comp, hFan_eval, hPar_eval]
    -- Phase layer `CPh` applies exact phase `∏_{mask} exp(i * θMask mask * (parityOn (subsetOf
    -- mask) x).toNat)`:
    have hPh_eval : CPh.eval (ket parState) =
        (if ∀ i : Fin k, x i = true then (-1 : ℂ) else 1) • ket parState := by
      have hket_par : ket parState = embedState ePh parState (ket (parState ∘ ePh)) := by
        rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl ePh parState)]
      rw [hket_par]
      dsimp only [CPh]
      rw [LayeredCircuit.eval_mapWires_embedState]
      have hsingle : (singleLayer fun mask : Fin M => phaseGate (θMask mask)).eval
            (ket (parState ∘ ePh)) =
          (∏ mask : Fin M, if (parState ∘ ePh) mask then Complex.exp ((θMask mask : ℂ) * Complex.I)
            else 1) • ket (parState ∘ ePh) := by
        ext z
        rw [singleLayer_eval_ket_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
        by_cases hz : z = parState ∘ ePh
        · subst hz; rw [ite_eq_left rfl, mul_one]
          refine Finset.prod_congr rfl fun mask _ => by simp [phaseGate_apply]
        · rw [ite_eq_right hz, mul_zero]
          have hex : ∃ mask : Fin M, z mask ≠ (parState ∘ ePh) mask := by
            by_contra h; push Not at h; exact hz (funext h)
          obtain ⟨mask₀, hmask₀⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ mask₀) ?_
          simp only [phaseGate_apply]
          cases ha : z mask₀ <;> cases hb : (parState ∘ ePh) mask₀
          · exact absurd (ha.trans hb.symm) hmask₀
          · rfl
          · rfl
          · exact absurd (ha.trans hb.symm) hmask₀
      rw [hsingle, map_smul, embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl ePh parState)]
      congr 1
      have hePh_apply : ∀ mask : Fin M, ePh mask =
          ⟨k + k * M + mask.1, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
      have hcomp_ph : ∀ mask : Fin M, (parState ∘ ePh) mask = Cslib.parityOn (subsetOf mask) x :=
        fun mask => by
          rw [Function.comp_apply, hePh_apply]
          dsimp only [parState]
          rw [dite_eq_right (by omega)]
          congr 2; apply Fin.ext; dsimp; omega
      simp_rw [hcomp_ph]
      have hexp_each : ∀ mask : Fin M,
          (if Cslib.parityOn (subsetOf mask) x =
            true then Complex.exp ((θMask mask : ℂ) * Complex.I)
            else 1) =
          Complex.exp (((θMask mask * ((Cslib.parityOn (subsetOf mask) x).toNat : ℝ) : ℝ) : ℂ) *
            Complex.I) := fun mask => by
        cases Cslib.parityOn (subsetOf mask) x <;> simp
      simp_rw [hexp_each, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
      -- Biject `Fin M` with `(Finset.univ : Finset (Finset (Fin k))).erase ∅` via `subsetOf`!
      have hbij_sum : ∑ mask : Fin M,
            θMask mask * ((Cslib.parityOn (subsetOf mask) x).toNat : ℝ) =
          (Real.pi / (2 : ℝ) ^ (k - 1)) *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
              (if Odd #S then (1 : ℝ) else -1) * ((Cslib.parityOn S x).toNat : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun mask _ => subsetOf mask)
          (fun mask _ => by
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro hempty
            have hne : mask.1 + 1 ≠ 0 := by omega
            have hlt : mask.1 + 1 < 2 ^ k := by
              have h1 := Nat.one_le_two_pow (n := k); dsimp only [M] at mask; omega
            have h0 : mask.1 + 1 = 0 := Nat.eq_of_testBit_eq fun i => by
              by_cases hik : i < k
              · have := Finset.eq_empty_iff_forall_notMem.mp hempty ⟨i, hik⟩
                simp only [subsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
                rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr this
              · rw [Nat.testBit_lt_two_pow
                    (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))),
                  Nat.zero_testBit]
            exact hne h0)
          (fun m₁ _ m₂ _ h => Fin.ext (by
            have h2p : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            have heq : m₁.1 + 1 = m₂.1 + 1 := Nat.eq_of_testBit_eq fun i => by
              by_cases hik : i < k
              · have := Finset.ext_iff.mp h ⟨i, hik⟩
                simp only [subsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
                cases a : (m₁.1 + 1).testBit i <;> cases b : (m₂.1 + 1).testBit i <;> simp_all
              · have hm1 : m₁.1 < 2 ^ k - 1 := m₁.2
                have h1 : m₁.1 + 1 < 2 ^ i := lt_of_lt_of_le (show m₁.1 + 1 < 2 ^ k by omega)
                  (Nat.pow_le_pow_right (by norm_num) (by omega))
                have hm2 : m₂.1 < 2 ^ k - 1 := m₂.2
                have h2 : m₂.1 + 1 < 2 ^ i := lt_of_lt_of_le (show m₂.1 + 1 < 2 ^ k by omega)
                  (Nat.pow_le_pow_right (by norm_num) (by omega))
                rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
            omega))
          (fun S hS => by
            have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hS
            let num : ℕ := ∑ i ∈ S, 2 ^ i.1
            have hnum_pos : 1 ≤ num := by
              obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
              have h1 : 1 ≤ 2 ^ i₀.1 := Nat.one_le_two_pow
              have h2 : 2 ^ i₀.1 ≤ num :=
                Finset.single_le_sum (f := fun i : Fin k => 2 ^ i.1) (fun _ _ => Nat.zero_le _) hi₀
              omega
            have hgeom_gen : ∀ m : ℕ, ∑ i : Fin m, 2 ^ i.1 = 2 ^ m - 1 := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                rw [Fin.sum_univ_castSucc]
                simp only [Fin.val_castSucc, Fin.val_last]
                rw [ihm]
                have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                rw [pow_succ]; omega
            have hnum_lt : num < 2 ^ k := by
              have hle : num ≤ ∑ i : Fin k, 2 ^ i.1 :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ S)
              have hgeom := hgeom_gen k
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              omega
            have htb : ∀ r : Fin k, num.testBit r.1 = decide (r ∈ S) := by
              intro r
              let Slo := S.filter fun i : Fin k => i.1 < r.1
              let Shi := S.filter fun i : Fin k => r.1 < i.1
              have hlo_lt : ∑ i ∈ Slo, 2 ^ i.1 < 2 ^ r.1 := by
                have hsub : ∑ i ∈ Slo, 2 ^ i.1 ≤ ∑ i : Fin r.1, 2 ^ i.1 := by
                  have hbij : ∑ i ∈ Slo, 2 ^ i.1 =
                      ∑ j ∈ Finset.univ.filter (fun j : Fin r.1 =>
                        (⟨j.1, lt_trans j.2 r.2⟩ : Fin k) ∈ Slo), 2 ^ j.1 := by
                    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
                      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩)
                      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := r.1)) h))
                      (fun j hj => ⟨⟨j.1, lt_trans j.2 r.2⟩, (Finset.mem_filter.mp hj).2, rfl⟩)
                      (fun _ _ => rfl)
                  rw [hbij]
                  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                have hgr := hgeom_gen r.1
                have : 1 ≤ 2 ^ r.1 := Nat.one_le_two_pow
                omega
              have hsplit_num : num = (∑ i ∈ Slo, 2 ^ i.1) +
                  2 ^ r.1 * ((if r ∈ S then 1 else 0) +
                    2 * (∑ i ∈ Shi, 2 ^ (i.1 - r.1 - 1))) := by
                have hpart1 : S = Slo ∪ (S.filter fun i : Fin k => ¬(i.1 < r.1)) :=
                  (Finset.filter_union_filter_not_eq _ S).symm
                have hdisj1 : Disjoint Slo (S.filter fun i : Fin k => ¬(i.1 < r.1)) :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
                have hpart2 : (S.filter fun i : Fin k => ¬(i.1 < r.1)) =
                    (S.filter fun i : Fin k => i = r) ∪ Shi := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_union, Shi, Fin.ext_iff]
                  constructor
                  · rintro ⟨hi, hge⟩; by_cases heq : i.1 = r.1
                    · exact Or.inl ⟨hi, heq⟩
                    · exact Or.inr ⟨hi, by omega⟩
                  · rintro (⟨hi, heq⟩ | ⟨hi, hgt⟩) <;> exact ⟨hi, by omega⟩
                have hdisj2 : Disjoint (S.filter fun i : Fin k => i = r) Shi :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 => by subst h1; omega
                have hsum_hi : ∑ i ∈ Shi, 2 ^ i.1 =
                    2 ^ r.1 * (2 * ∑ i ∈ Shi, 2 ^ (i.1 - r.1 - 1)) := by
                  rw [← mul_assoc, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hgt : r.1 < i.1 := (Finset.mem_filter.mp hi).2
                  rw [← pow_succ, ← pow_add, show r.1 + 1 + (i.1 - r.1 - 1) = i.1 by omega]
                have hsum_mid : ∑ i ∈ S.filter (fun i : Fin k => i = r), 2 ^ i.1 =
                    2 ^ r.1 * (if r ∈ S then 1 else 0) := by
                  by_cases hrS : r ∈ S
                  · have hsing : S.filter (fun i : Fin k => i = r) = {r} := by
                      ext i; simp only [Finset.mem_filter, Finset.mem_singleton,
                        and_iff_right_iff_imp]; intro h; subst h; exact hrS
                    rw [hsing, Finset.sum_singleton, ite_eq_left hrS, mul_one]
                  · have hemp : S.filter (fun i : Fin k => i = r) = ∅ := by
                      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false,
                        not_and]; intro hi heq; subst heq; exact hrS hi
                    rw [hemp, Finset.sum_empty, ite_eq_right hrS, mul_zero]
                dsimp only [num]
                conv_lhs => rw [hpart1]
                rw [Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2, hsum_mid, hsum_hi]
                ring
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hsplit_num, add_comm (∑ i ∈ Slo, 2 ^ i.1),
                Nat.mul_add_div (Nat.two_pow_pos r.1), Nat.div_eq_of_lt hlo_lt, add_zero]
              by_cases hrS : r ∈ S
              · simp [hrS, Nat.add_mul_mod_self_left]
              · simp [hrS]
            refine ⟨⟨num - 1, by dsimp only [M]; omega⟩, Finset.mem_univ _, ?_⟩
            ext i; simp only [subsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show num - 1 + 1 = num by omega, htb i, decide_eq_true_eq])
          (fun mask _ => by dsimp only [θMask]; split_ifs <;> ring)
      rw [hbij_sum, sum_nonempty_parityOn_eq_and hk x]
      have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      have hsimp : Real.pi / (2 : ℝ) ^ (k - 1) *
          ((2 : ℝ) ^ (k - 1) * (if ∀ i : Fin k, x i = true then (1 : ℝ) else 0)) =
          if ∀ i : Fin k, x i = true then Real.pi else 0 := by
        split_ifs
        · field_simp [h2ne]
        · simp
      rw [hsimp]
      by_cases hall : ∀ i : Fin k, x i = true
      · simp [hall, Complex.exp_pi_mul_I]
      · simp [hall]
    dsimp only [C]; rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, hP_eval, hPh_eval,
      map_smul, ← hP_eval, LayeredCircuit.eval_dagger_eval]

/-- Clean exact `AND_s` (`s ≥ 1`) in $\mathsf{QNC}_{\mathrm{wf}}$ of depth `≤ 11`, ancillas
`(s + 1) * (2^(s+1) - 1) + (2^(s+1) - 1)`, and gate count `≤ 6 * (s + 1) * 2^(s+1) + 9 * 2^(s+1) +
  2`. -/
theorem qncwf_clean_and (s : ℕ) (hs : 1 ≤ s) :
    ∃ (a : ℕ) (C : LayeredCircuit (s + a + 1)),
      C.IsOver QNCwfGateSet ∧ C.depth ≤ 11 ∧
      a ≤ (s + 2) * 2 ^ (s + 1) ∧ C.gateCount ≤ 6 * (s + 1) * 2 ^ (s + 1) + 9 * 2 ^ (s + 1) + 2 ∧
      CleanComputes C (fun y : BitString s => decide (∀ i : Fin s, y i = true)) := by
  let k : ℕ := s + 1
  let aCZ : ℕ := k * (2 ^ k - 1) + (2 ^ k - 1)
  obtain ⟨CCZ, hCZB, hCZd, hCZg, hCZeval⟩ := qncwf_clean_cz k (by omega)
  -- Reindex `k + aCZ` to `s + aCZ + 1` putting wire `s` (target!) at `Fin.last (s + aCZ)`:
  let σ : Fin (k + aCZ) ≃ Fin (s + aCZ + 1) :=
    { toFun := fun i =>
        if h1 : i.1 < s then ⟨i.1, by omega⟩
        else if h2 : i.1 = s then Fin.last (s + aCZ)
        else ⟨i.1 - 1, by dsimp only [k] at i; omega⟩
      invFun := fun j =>
        if h1 : j.1 < s then ⟨j.1, by dsimp only [k]; omega⟩
        else if h2 : j.1 < s + aCZ then ⟨j.1 + 1, by dsimp only [k]; omega⟩
        else ⟨s, by dsimp only [k]; omega⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        by_cases h1 : i.1 < s
        · simp [h1]
        · by_cases h2 : i.1 = s
          · simp only [h2, ↓reduceDIte]
            have ha : ¬(s + aCZ < s) := by omega
            simp [ha]
          · simp only [h1, h2, ↓reduceDIte]
            have ha : ¬(i.1 - 1 < s) := by omega
            have hb : i.1 - 1 < s + aCZ := by dsimp only [k] at i; omega
            simp only [ha, hb, ↓reduceDIte]; omega
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        by_cases h1 : j.1 < s
        · simp [h1]
        · by_cases h2 : j.1 < s + aCZ
          · simp only [h1, h2, ↓reduceDIte]
            have ha : ¬(j.1 + 1 < s) := by omega
            have hb : ¬(j.1 + 1 = s) := by omega
            simp only [ha, hb, ↓reduceDIte]; omega
          · simp only [h1, h2, ↓reduceDIte]
            have ha : ¬(s < s) := by omega
            simp only [ha, ↓reduceDIte, Fin.val_last]; omega }
  let e : Fin (k + aCZ) ↪ Fin (s + aCZ + 1) := σ.toEmbedding
  let gH : LayeredCircuit (s + aCZ + 1) := LayeredCircuit.ofGate (placedH (Fin.last (s + aCZ)))
  let C : LayeredCircuit (s + aCZ + 1) := (gH.comp (CCZ.mapWires e)).comp gH
  refine ⟨aCZ, C,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_ofGate (QNCGateSet_subset_QNCwfGateSet (placedH_mem_QNCGateSet _)))
        (LayeredCircuit.isOver_mapWires e hCZB))
      (LayeredCircuit.isOver_ofGate (QNCGateSet_subset_QNCwfGateSet (placedH_mem_QNCGateSet _))),
    by simp only [C, gH, LayeredCircuit.depth_comp, LayeredCircuit.depth_ofGate,
      LayeredCircuit.depth_mapWires]; omega,
    by dsimp only [aCZ, k]; have : 2 ^ (s + 1) - 1 ≤ 2 ^ (s + 1) := Nat.sub_le _ _; nlinarith,
    by simp only [C, gH, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_ofGate,
      LayeredCircuit.gateCount_mapWires]; dsimp only [k] at hCZg; omega, ?_⟩
  rw [cleanComputes_iff]
  intro y b
  have hcz_act : ∀ c : Bool,
      (CCZ.mapWires e).eval (ket (Function.update (initBasis (a :=
        aCZ) y) (Fin.last (s + aCZ)) c)) =
        (if (∀ i : Fin s, y i = true) ∧ c = true then (-1 : ℂ) else 1) •
          ket (Function.update (initBasis (a := aCZ) y) (Fin.last (s + aCZ)) c) := by
    intro c
    let y0 := Function.update (initBasis (a := aCZ) y) (Fin.last (s + aCZ)) c
    let yc : BitString k := fun i => if h : i.1 < s then y ⟨i.1, h⟩ else c
    have hcomp : y0 ∘ e = joinBits yc (zeroStr aCZ) := by
      funext i
      simp only [Function.comp_apply, e, Equiv.coe_toEmbedding, σ, Equiv.coe_fn_mk]
      by_cases h1 : i.1 < s
      · have hi' : i = Fin.castAdd aCZ ⟨i.1, by dsimp only [k]; omega⟩ := Fin.ext rfl
        have hneL : (⟨i.1, by omega⟩ : Fin (s + aCZ + 1)) ≠ Fin.last (s + aCZ) := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, ↓reduceDIte, y0, Function.update_of_ne hneL, initBasis_apply]
        conv_rhs => rw [hi', joinBits_castAdd]
        simp [yc, h1]
      · by_cases h2 : i.1 = s
        · have hi' : i = Fin.castAdd aCZ ⟨s, by dsimp only [k]; omega⟩ := Fin.ext h2
          rw [dite_eq_right h1, dite_eq_left h2]
          dsimp only [y0]
          rw [Function.update_self]
          conv_rhs => rw [hi', joinBits_castAdd]
          simp [yc]
        · have hi' : i = Fin.natAdd k ⟨i.1 - k, by dsimp only [k] at i ⊢; omega⟩ :=
            Fin.ext (by dsimp only [k, Fin.val_natAdd]; omega)
          have hneL : (⟨i.1 - 1, by dsimp only [k] at i; omega⟩ : Fin (s + aCZ + 1)) ≠
              Fin.last (s + aCZ) := fun h => by
            have := congrArg Fin.val h; simp at this; dsimp only [k] at i; omega
          simp only [h1, h2, ↓reduceDIte, y0, Function.update_of_ne hneL, initBasis_apply,
            show ¬(i.1 - 1 < s) by omega]
          conv_rhs => rw [hi', joinBits_natAdd]
          simp
    have hk : ket y0 = embedState e y0 (ket (joinBits yc (zeroStr aCZ))) := by
      rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl e y0)]
    rw [show Function.update (initBasis (a := aCZ) y) (Fin.last (s + aCZ)) c = y0 from rfl,
      hk, LayeredCircuit.eval_mapWires_embedState, hCZeval yc, map_smul, embedState_ket,
      ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl e y0)]
    congr 1
    have hiff : (∀ i : Fin k, yc i = true) ↔ ((∀ i : Fin s, y i = true) ∧ c = true) := by
      constructor
      · intro h
        exact ⟨fun i => by simpa [yc, i.2] using h ⟨i.1, by dsimp only [k]; omega⟩,
          by simpa [yc] using h ⟨s, by dsimp only [k]; omega⟩⟩
      · rintro ⟨hy, hc⟩ i; dsimp only [yc]
        split_ifs with hi
        · exact hy ⟨i.1, hi⟩
        · exact hc
    exact if_congr hiff rfl rfl
  have hupd : ∀ a c : Bool,
      Function.update (Function.update (initBasis (a := aCZ) y) (Fin.last (s + aCZ)) a)
        (Fin.last (s + aCZ)) c =
      Function.update (initBasis (a := aCZ) y) (Fin.last (s + aCZ)) c := fun _ _ =>
    Function.update_idem _ _ _
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, h2sq]
  rw [LayeredCircuit.run_eq_eval_ket]
  simp only [C, gH, LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate, placedH_eval_ket,
    Function.update_self, hupd, map_add, map_smul, hcz_act]
  by_cases hall : ∀ i : Fin s, y i = true
  · rw [decide_eq_true hall]
    have hallT : (∀ i : Fin s, y i = true) ↔ True := iff_true_intro hall
    cases b <;> simp only [hallT, and_false, and_true, Bool.false_eq_true,
      Bool.false_xor, Bool.true_xor, Bool.not_true, ↓reduceIte, one_mul, smul_add, smul_smul,
      neg_mul, mul_neg, neg_neg, hs2] <;>
      (ext z; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; field_simp [h2ne]; ring)
  · rw [decide_eq_false hall]
    have hallF : (∀ i : Fin s, y i = true) ↔ False := iff_false_intro hall
    cases b <;> simp only [hallF, false_and, Bool.false_eq_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, ↓reduceIte, one_mul, smul_add, smul_smul, neg_mul, mul_neg, neg_neg, hs2] <;>
      (ext z; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; field_simp [h2ne]; ring)


end Papers.arxiv_2601_03243
