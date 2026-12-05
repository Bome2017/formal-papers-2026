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


public import Papers.arxiv_2601_03243.AmplitudeAmp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base Exact $\mathsf{QAC}$ Nekomata Construction

This module proves the self-contained base exact $\mathsf{QAC}$ nekomata construction of constant
depth and size $O(r (2r)^r)$ (`base_qac_nekomata`) via parallel copies of
$U^{\otimes r} \mathsf{CZ}_r U^{\otimes r}$ and exact amplitude amplification, together with the
small-$n$ cat-state circuit (`small_cat_nekomata`) and Bernoulli lower bound.

## Main results

* `Papers.arxiv_2601_03243.small_cat_nekomata`: exact $n$-qubit cat state in depth $n$.
* `Papers.arxiv_2601_03243.base_qac_nekomata`: exact $r$-qubit nekomata in constant depth and
  size $O(r (2r)^r)$ for $r \ge 2$.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Exact `n`-qubit cat state `(1/√2)(|0^n⟩ + |1^n⟩)` prepared in depth `n` and gate count `n`
(used for small constant `n < 1024`). -/
theorem small_cat_nekomata (n : ℕ) :
    ∃ C : LayeredCircuit n,
      C.IsOver QACGateSet ∧ C.depth ≤ n ∧ C.gateCount ≤ n ∧
      IsNekomata n 0 (C.run (zeroStr n)) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨LayeredCircuit.empty 0, LayeredCircuit.isOver_empty _, by simp, by simp, ?_⟩
    rw [isNekomata_iff]
    let c₀ : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) + Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)
    let c₁ : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) - Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)
    have hc₀ : ‖c₀‖ = 1 := by
      have hsq : ‖c₀‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        simp only [c₀, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.normSq_ofReal, ← sq, hs2]
        ring_nf; rw [hs2]; norm_num
      nlinarith [norm_nonneg c₀]
    have hc₁ : ‖c₁‖ = 1 := by
      have hsq : ‖c₁‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        simp only [c₁, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.normSq_ofReal, ← sq, hs2]
        ring_nf; rw [hs2]; norm_num
      nlinarith [norm_nonneg c₁]
    refine ⟨c₀ • ket (zeroStr 0), c₁ • ket (zeroStr 0),
      by rw [norm_smul, hc₀, norm_ket, mul_one],
      by rw [norm_smul, hc₁, norm_ket, mul_one], ?_⟩
    ext z
    have hz0 : z = zeroStr 0 := Subsingleton.elim _ _
    have hs1 : (splitBits (n := 0) (m := 0) (zeroStr 0)).1 = zeroStr 0 := Subsingleton.elim _ _
    have hs2' : (splitBits (n := 0) (m := 0) (zeroStr 0)).2 = zeroStr 0 := Subsingleton.elim _ _
    have h01 : zeroStr 0 = oneStr 0 := Subsingleton.elim _ _
    rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_empty]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tensorState_apply, ket_apply, hz0, hs1, hs2', ↓reduceIte, mul_one]
    rw [ite_eq_left h01, one_mul, one_mul]
    have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    dsimp only [c₀, c₁]
    rw [show ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) + Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)) +
        ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) - Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)) =
        2 * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) by ring, hs2]
    norm_num
  · have hpos : 0 < n := by omega
    let H0 : LayeredCircuit n := LayeredCircuit.ofGate (placedH ⟨0, hpos⟩)
    let cnots : List (LayeredCircuit n) :=
      (List.finRange (n - 1)).map fun i =>
        LayeredCircuit.ofGate (placedCNOT ⟨0, hpos⟩ ⟨i.1 + 1, by omega⟩ (by
          intro h; have := congrArg Fin.val h; simp at this))
    let C : LayeredCircuit n := H0.comp (LayeredCircuit.concat cnots)
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · refine LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_ofGate (placedH_mem_QACGateSet _))
        (LayeredCircuit.isOver_concat fun D hD => ?_)
      rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
      exact LayeredCircuit.isOver_ofGate (placedCNOT_mem_QACGateSet _ _ _)
    · simp only [C, H0, LayeredCircuit.depth_comp, LayeredCircuit.depth_ofGate,
        LayeredCircuit.depth_concat, cnots, List.map_map]
      have hmap : ((List.finRange (n - 1)).map (LayeredCircuit.depth ∘ fun i =>
          LayeredCircuit.ofGate (placedCNOT ⟨0, hpos⟩ ⟨i.1 + 1, by omega⟩ (by
            intro h; have := congrArg Fin.val h; simp at this)))) =
          (List.finRange (n - 1)).map fun _ => 1 :=
        List.map_congr_left fun _ _ => by simp
      rw [hmap]; simp; omega
    · simp only [C, H0, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_ofGate,
        LayeredCircuit.gateCount_concat, cnots, List.map_map]
      have hmap : ((List.finRange (n - 1)).map (LayeredCircuit.gateCount ∘ fun i =>
          LayeredCircuit.ofGate (placedCNOT ⟨0, hpos⟩ ⟨i.1 + 1, by omega⟩ (by
            intro h; have := congrArg Fin.val h; simp at this)))) =
          (List.finRange (n - 1)).map fun _ => 1 :=
        List.map_congr_left fun _ _ => by simp
      rw [hmap]; simp; omega
    · rw [isNekomata_iff]
      refine ⟨ket (zeroStr 0), ket (zeroStr 0), norm_ket _, norm_ket _, ?_⟩
      have hconcat_zero : (LayeredCircuit.concat cnots).eval (ket (zeroStr n)) =
        ket (zeroStr n) := by
        have hstep : ∀ (L : List (Fin (n - 1))),
            (LayeredCircuit.concat (L.map fun i =>
              LayeredCircuit.ofGate (placedCNOT ⟨0, hpos⟩ ⟨i.1 + 1, by omega⟩ (by
                intro h; have := congrArg Fin.val h; simp at this)))).eval (ket (zeroStr n)) =
              ket (zeroStr n) := by
          intro L; induction L with
          | nil => simp
          | cons i L ih =>
            rw [List.map_cons, LayeredCircuit.concat_cons, LayeredCircuit.eval_comp,
              LayeredCircuit.eval_ofGate, placedCNOT_eval_ket]
            have hupd : Function.update (zeroStr n) ⟨i.1 + 1, by omega⟩
                (zeroStr n ⟨i.1 + 1, by omega⟩ ^^ zeroStr n ⟨0, hpos⟩) = zeroStr n := by
              funext j; by_cases hj : j = ⟨i.1 + 1, by omega⟩ <;> simp [hj]
            rw [hupd, ih]
        exact hstep (List.finRange (n - 1))
      have hconcat_one :
          (LayeredCircuit.concat cnots).eval
            (ket (Function.update (zeroStr n) ⟨0, hpos⟩ true)) = ket (oneStr n) := by
        have hstep : ∀ (k : ℕ) (hk : k ≤ n - 1),
            (LayeredCircuit.concat (((List.finRange (n - 1)).take k).map fun i =>
              LayeredCircuit.ofGate (placedCNOT ⟨0, hpos⟩ ⟨i.1 + 1, by omega⟩ (by
                intro h; have := congrArg Fin.val h; simp at this)))).eval
              (ket (Function.update (zeroStr n) ⟨0, hpos⟩ true)) =
              ket (fun j : Fin n => decide (j.1 ≤ k)) := by
          intro k hk
          induction k with
          | zero =>
            simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
              LayeredCircuit.eval_empty]
            congr 1; funext j
            by_cases hj : j = ⟨0, hpos⟩
            · subst hj; simp
            · have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
              simp [Function.update_of_ne hj, this]
          | succ k ih =>
            have hlt : k < (List.finRange (n - 1)).length := by simp; omega
            rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton]
            have hcat_app : ∀ (A B : List (LayeredCircuit n)) (ψ : Qubits n),
                (LayeredCircuit.concat (A ++ B)).eval ψ =
                  (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
              intro A B ψ
              induction A generalizing ψ with
              | nil => simp
              | cons a A ihA => simp [ihA]
            rw [hcat_app, ih (by omega)]
            simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
              LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, LayeredCircuit.eval_ofGate,
              placedCNOT_eval_ket, List.getElem_finRange, Fin.val_cast]
            congr 1; funext j
            by_cases hj : j = ⟨k + 1, by omega⟩
            · subst hj; simp
            · rw [Function.update_of_ne hj]
              have hne : j.1 ≠ k + 1 := fun h => hj (Fin.ext h)
              have hiff : j.1 ≤ k ↔ j.1 ≤ k + 1 := by omega
              exact decide_eq_decide.mpr hiff
        have h := hstep (n - 1) le_rfl
        rw [List.take_of_length_le (by simp)] at h
        rw [h]; congr 1; funext j
        have : j.1 ≤ n - 1 := by omega
        simp [this]
      rw [LayeredCircuit.run_eq_eval_ket]
      simp only [C, H0, LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate, placedH_eval_ket,
        zeroStr_apply]
      have hupd0 : Function.update (zeroStr n) ⟨0, hpos⟩ false = zeroStr n := by
        funext j; by_cases hj : j = ⟨0, hpos⟩ <;> simp [hj]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul, hupd0,
        hconcat_zero, hconcat_one]
      ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tensorState_apply, ket_apply,
        show (splitBits (n := n) (m := 0) z).1 = z from funext fun i => by simp [splitBits_fst],
        Subsingleton.elim (splitBits (n := n) (m := 0) z).2 (zeroStr 0), ↓reduceIte, mul_one]

/-- Elementary Bernoulli lower bound `(1 - x)^k ≥ 1 - k x` for `x ∈ [0, 1]`. -/
theorem one_sub_mul_le_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]

/-- Single-column `QAC` reflection gadget `U^{⊗ r} CZ_r U^{⊗ r}` with
`U = reflectYGate (arcsin √(1 / (2 r)))`. -/
private theorem base_qac_col_circuit (r : ℕ) (hr : 2 ≤ r) :
    let p : ℝ := (2 * (r : ℝ))⁻¹
    ∃ Col : LayeredCircuit r,
      Col.IsOver QACGateSet ∧ Col.depth ≤ 5 ∧ Col.gateCount ≤ 2 * r + 3 ∧
      (Col.run (zeroStr r)).ofLp (zeroStr r) = ((1 - 2 * p ^ r : ℝ) : ℂ) ∧
      ‖(Col.run (zeroStr r)).ofLp (oneStr r)‖ ^ 2 = 4 * p ^ r * (1 - p) ^ r := by
  let p : ℝ := (2 * (r : ℝ))⁻¹
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le : p ≤ 1 / 4 := by
    dsimp only [p]
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have : (2 : ℝ) ≤ r := (by exact_mod_cast hr); linarith)
  let θ : ℝ := Real.arcsin (Real.sqrt p)
  have hsqrt_le : Real.sqrt p ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hsinθ : Real.sin θ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) hsqrt_le
  have hcosθ : Real.cos θ = Real.sqrt (1 - p) := by
    rw [show θ = Real.arcsin (Real.sqrt p) from rfl, Real.cos_arcsin, Real.sq_sqrt hp_pos.le]
  let U1 : Gate 1 := reflectYGate θ
  let UL : LayeredCircuit r := singleLayer (fun _ => U1)
  let Col : LayeredCircuit r := (UL.comp (czCircuit r)).comp UL
  have hColB : Col.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp (singleLayer_isOver _ fun _ => single_mem_QACGateSet _)
        (czCircuit_isOver subset_rfl r))
      (singleLayer_isOver _ fun _ => single_mem_QACGateSet _)
  have hCold : Col.depth ≤ 5 := by
    simp only [Col, UL, LayeredCircuit.depth_comp, singleLayer_depth]
    linarith [czCircuit_depth_le r]
  have hColg : Col.gateCount ≤ 2 * r + 3 := by
    simp only [Col, UL, LayeredCircuit.gateCount_comp, singleLayer_gateCount]
    linarith [czCircuit_gateCount_le r]
  have hU1_sq : ∀ ψ : Qubits r, UL.eval (UL.eval ψ) = ψ := by
    have hU1_mul : U1 * U1 = 1 := by
      apply Subtype.ext; ext y x
      rw [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply]
      have hsum : (∑ z : Fin 1 → Bool, U1.1 y z * U1.1 z x) =
          U1.1 y (fun _ => true) * U1.1 (fun _ => true) x +
          U1.1 y (fun _ => false) * U1.1 (fun _ => false) x := by
        rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
          (fun b => U1.1 y (fun _ => b) * U1.1 (fun _ => b) x) _
          (fun _ => rfl), Fintype.sum_bool]
      rw [hsum]
      have heq : (y = x) ↔ y 0 = x 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
      rw [if_congr heq rfl rfl]
      have hsc : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq _
      simp only [U1, reflectYGate_apply]
      cases y 0 <;> cases x 0 <;> simp
      · linear_combination hsc
      · ring
      · ring
      · linear_combination hsc
    exact fun ψ => singleLayer_eval_eval_of_mul_self (fun _ => U1) (fun _ => hU1_mul) ψ
  have hCol_run : ∀ y : Fin r → Bool,
      (Col.run (zeroStr r)).ofLp y =
        (if y = zeroStr r then (1 : ℂ) else 0) -
          2 * ((Real.sqrt p : ℂ) ^ r) *
            ∏ i : Fin r, if y i then -(Real.sqrt (1 - p) : ℂ) else (Real.sqrt p : ℂ) := by
    have hcz_sub : ∀ ψ : Qubits r,
        (czCircuit r).eval ψ = ψ - (2 * ψ.ofLp (oneStr r)) • ket (oneStr r) := by
      intro ψ
      have hexp : ψ = ∑ x : Fin r → Bool, ψ.ofLp x • ket x := by
        ext w; simp [WithLp.ofLp_sum, ket_apply]
      conv_lhs => rw [hexp]
      rw [map_sum]
      ext w
      simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, czCircuit_eval_ket (by omega : 1 ≤
          r),
        ket_apply]
      have hiff : ∀ x : Fin r → Bool, (∀ i, x i = true) ↔ x = oneStr r := fun x =>
        ⟨fun h => funext fun i => by rw [h i, oneStr_apply],
         fun h i => by rw [h, oneStr_apply]⟩
      simp_rw [hiff]
      rw [Finset.sum_eq_single w]
      · by_cases hw : w = oneStr r <;> simp [hw]; ring
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ w) h
    have hUL0_one : (UL.eval (ket (zeroStr r))).ofLp (oneStr r) = (Real.sqrt p : ℂ) ^ r := by
      dsimp only [UL]; rw [singleLayer_eval_ket_apply]
      simp [U1, reflectYGate_apply, hsinθ]
    have hUL1 : ∀ y : Fin r → Bool,
        (UL.eval (ket (oneStr r))).ofLp y =
          ∏ i : Fin r, if y i then -(Real.sqrt (1 - p) : ℂ) else (Real.sqrt p : ℂ) := by
      intro y
      dsimp only [UL]; rw [singleLayer_eval_ket_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [U1, reflectYGate_apply, hcosθ, hsinθ]
    intro y
    rw [LayeredCircuit.run_eq_eval_ket]
    simp only [Col, LayeredCircuit.eval_comp, hcz_sub, map_sub, map_smul, hU1_sq, hUL0_one,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_apply,
      hUL1]
  have hCol_zero : (Col.run (zeroStr r)).ofLp (zeroStr r) = ((1 - 2 * p ^ r : ℝ) : ℂ) := by
    rw [hCol_run]
    simp only [↓reduceIte, zeroStr_apply, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hsq : ((Real.sqrt p : ℂ) ^ r) * ((Real.sqrt p : ℂ) ^ r) = (p : ℂ) ^ r := by
      rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le]
    push_cast; linear_combination -2 * hsq
  have hCol_one_norm :
      ‖(Col.run (zeroStr r)).ofLp (oneStr r)‖ ^ 2 = 4 * p ^ r * (1 - p) ^ r := by
    rw [hCol_run]
    have hne : oneStr r ≠ zeroStr r := by
      intro h; have := congrFun h ⟨0, by omega⟩; simp at this
    simp only [hne, ↓reduceIte, oneStr_apply, zero_sub, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, pow_mul, pow_mul,
      Real.sq_sqrt hp_pos.le, Real.sq_sqrt (by linarith : 0 ≤ 1 - p)]
    ring
  exact ⟨Col, hColB, hCold, hColg, hCol_zero, hCol_one_norm⟩

/-- Parallel `M`-column + row-`OR` grid circuit preparing an approximate `r`-qubit nekomata. -/
private theorem base_qac_grid_circuit (r M : ℕ) (hr : 2 ≤ r)
    (Col : LayeredCircuit r) (hColB : Col.IsOver QACGateSet) (hCold : Col.depth ≤ 5)
    (hColg : Col.gateCount ≤ 2 * r + 3) :
    let Gtot : ℕ := M * r
    let Ntot : ℕ := r + Gtot
    let eCol (j : Fin M) : Fin r ↪ Fin Ntot :=
      ⟨fun i => ⟨r + j.1 * r + i.1, by
        have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
        rw [add_mul, one_mul] at h1; dsimp only [Ntot, Gtot]; have := i.2; omega⟩,
       fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let rowOR (g : Fin Gtot → Bool) : Fin r → Bool :=
      fun i => decide (∃ j : Fin M, g ⟨j.1 * r + i.1, by
        have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
        rw [add_mul, one_mul] at h1; dsimp only [Gtot]; have := i.2; omega⟩ = true)
    ∃ V : LayeredCircuit Ntot,
      V.IsOver QACGateSet ∧ V.depth ≤ 8 ∧ V.gateCount ≤ 4 * M * r + 3 * M + 3 * r ∧
      ∀ z : Fin Ntot → Bool,
        (V.run (zeroStr Ntot)).ofLp z =
          if (splitBits (n := r) (m := Gtot) z).1 = rowOR (splitBits z).2 then
            ∏ j : Fin M, (Col.run (zeroStr r)).ofLp (joinBits (zeroStr r) (splitBits z).2 ∘ eCol j)
          else 0 := by
  intro Gtot Ntot eCol rowOR
  have heCol_apply : ∀ (j : Fin M) (i : Fin r), (eCol j i : ℕ) = r + j.1 * r + i.1 := fun _ _ => rfl
  let eRow (i : Fin r) : Fin (M + 1) ↪ Fin Ntot :=
    ⟨fun k =>
      if hk : k.1 < M then ⟨r + k.1 * r + i.1, by
        have h1 := Nat.mul_le_mul_right r (show k.1 + 1 ≤ M by omega)
        rw [add_mul, one_mul] at h1; dsimp only [Ntot, Gtot]; have := i.2; omega⟩
      else ⟨i.1, by omega⟩,
     fun a b h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      split_ifs at hv with ha hb hb
      · apply Fin.ext; dsimp only at hv
        have hmul : a.1 * r = b.1 * r := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hmul
      · dsimp only at hv; omega
      · dsimp only at hv; omega
      · exact Fin.ext (by omega)⟩
  have heRow_apply : ∀ (i : Fin r) (k : Fin (M + 1)),
      (eRow i k : ℕ) = if k.1 < M then r + k.1 * r + i.1 else i.1 := fun i k => by
    change (if hk : k.1 < M then (⟨r + k.1 * r + i.1, _⟩ : Fin Ntot) else ⟨i.1, _⟩).1 = _
    split_ifs <;> rfl
  have hCols_disj : ((List.finRange M).map fun j => Col.mapWires (eCol j)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange M).imp fun {j₁ j₂} hj =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq
        rw [heCol_apply, heCol_apply] at hv
        have hlt1 : a.1 < r := a.2; have hlt2 : b.1 < r := b.2
        have hq : j₁.1 = j₂.1 := by
          have h1 := congrArg (· / r) (show r * j₁.1 + a.1 = r * j₂.1 + b.1 by
            rw [mul_comm r j₁.1, mul_comm r j₂.1]; omega)
          rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2] at h1
          omega
        exact hj (Fin.ext hq)) _ _
  have hRows_disj : ((List.finRange r).map fun i => (orCircuit M).mapWires (eRow i)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange r).imp fun {i₁ i₂} hi =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq; rw [heRow_apply, heRow_apply] at hv
        split_ifs at hv with ha hb hb
        · have hmod := congrArg (· % r) (show a.1 * r + i₁.1 = b.1 * r + i₂.1 by omega)
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
          exact hi (Fin.ext hmod)
        · omega
        · omega
        · exact hi (Fin.ext hv)) _ _
  let LCols : LayeredCircuit Ntot :=
    LayeredCircuit.parallel ((List.finRange M).map fun j => Col.mapWires (eCol j)) hCols_disj
  let LRows : LayeredCircuit Ntot :=
    LayeredCircuit.parallel ((List.finRange r).map fun i => (orCircuit M).mapWires (eRow i))
      hRows_disj
  let V : LayeredCircuit Ntot := LCols.comp LRows
  have hVB : V.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_parallel _ hCols_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _ hColB)
      (LayeredCircuit.isOver_parallel _ hRows_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _ (orCircuit_isOver subset_rfl M))
  have hVd : V.depth ≤ 8 := by
    have hd1 : LCols.depth ≤ 5 :=
      LayeredCircuit.depth_parallel_le _ hCols_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact hCold
    have hd2 : LRows.depth ≤ 3 :=
      LayeredCircuit.depth_parallel_le _ hRows_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact orCircuit_depth_le M
    simp only [V, LayeredCircuit.depth_comp]; omega
  have hVg : V.gateCount ≤ 4 * M * r + 3 * M + 3 * r := by
    have hg1 : LCols.gateCount ≤ M * (2 * r + 3) := by
      dsimp only [LCols]; rw [LayeredCircuit.gateCount_parallel]
      calc (((List.finRange M).map fun j => Col.mapWires (eCol j)).map
              LayeredCircuit.gateCount).sum
          ≤ ((List.finRange M).map fun _ => 2 * r + 3).sum := by
            rw [List.map_map]
            refine List.sum_le_sum fun j _ => ?_
            simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hColg
        _ = M * (2 * r + 3) := by simp
    have hg2 : LRows.gateCount ≤ r * (2 * M + 3) := by
      dsimp only [LRows]; rw [LayeredCircuit.gateCount_parallel]
      calc (((List.finRange r).map fun i => (orCircuit M).mapWires (eRow i)).map
              LayeredCircuit.gateCount).sum
          ≤ ((List.finRange r).map fun _ => 2 * M + 3).sum := by
            rw [List.map_map]
            refine List.sum_le_sum fun i _ => ?_
            simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
            exact orCircuit_gateCount_le M
        _ = r * (2 * M + 3) := by simp
    simp only [V, LayeredCircuit.gateCount_comp]; nlinarith
  refine ⟨V, hVB, hVd, hVg, ?_⟩
  have hLCols_run : ∀ z : Fin Ntot → Bool,
      (LCols.run (zeroStr Ntot)).ofLp z =
        if (splitBits (n := r) (m := Gtot) z).1 = zeroStr r then
          ∏ j : Fin M, (Col.run (zeroStr r)).ofLp (z ∘ eCol j)
        else 0 := by
    have heCol_disj : ∀ {j₁ j₂ : Fin M}, j₁ ≠ j₂ → ∀ a b : Fin r, eCol j₁ a ≠ eCol j₂ b := by
      intro j₁ j₂ hj a b heq
      have hv := congrArg Fin.val heq; rw [heCol_apply, heCol_apply] at hv
      have h1 := congrArg (· / r) (show r * j₁.1 + a.1 = r * j₂.1 + b.1 by
        rw [mul_comm r j₁.1, mul_comm r j₂.1]; omega)
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt b.2] at h1
      exact hj (Fin.ext (by omega))
    have hLCols_gen : ∀ (L : List (Fin M)), L.Nodup → ∀ (y z : Fin Ntot → Bool),
        ((LayeredCircuit.concat (L.map fun j => Col.mapWires (eCol j))).eval (ket y)).ofLp z =
          if ∀ q : Fin Ntot, (∀ j ∈ L, ∀ i : Fin r, eCol j i ≠ q) → z q = y q then
            (L.map fun j => (Col.run (y ∘ eCol j)).ofLp (z ∘ eCol j)).prod
          else 0 := by
      intro L
      induction L with
      | nil =>
        intro _ y z
        simp only [List.map_nil, LayeredCircuit.concat_nil, LayeredCircuit.eval_empty, ket_apply,
          List.prod_nil]
        have hiff : z = y ↔ ∀ q : Fin Ntot, (∀ j ∈ ([] : List (Fin M)), ∀ i : Fin r, eCol j i ≠ q) →
            z q = y q := ⟨fun h q _ => congrFun h q, fun h => funext fun q => h q (by simp)⟩
        exact if_congr hiff rfl rfl
      | cons j L ih =>
        intro hnd y z
        obtain ⟨hjL, hndL⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, LayeredCircuit.concat_cons, LayeredCircuit.eval_comp,
          List.prod_cons]
        have hky : ket y = embedState (eCol j) y (ket (y ∘ eCol j)) := by
          rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCol j) y)]
        rw [hky, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
          embedState_eq_sum, map_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
        have hcomp_other : ∀ (u : BitString r) (j' : Fin M), j' ∈ L →
            glue (eCol j) u y ∘ eCol j' = y ∘ eCol j' := fun u j' hj' => funext fun i => by
          rw [Function.comp_apply, Function.comp_apply]
          exact glue_of_not (eCol j) u y fun a => heCol_disj (by rintro rfl; exact hjL hj') a i
        rw [Finset.sum_eq_single (z ∘ eCol j)]
        · rw [ih hndL]
          have hcond_iff :
              (∀ q : Fin Ntot, (∀ j' ∈ L, ∀ i : Fin r, eCol j' i ≠ q) →
                z q = glue (eCol j) (z ∘ eCol j) y q) ↔
              (∀ q : Fin Ntot, (∀ j' ∈ j :: L, ∀ i : Fin r, eCol j' i ≠ q) → z q = y q) := by
            constructor
            · intro h q hq
              have h1 := h q fun j' hj' => hq j' (List.mem_cons_of_mem j hj')
              rwa [glue_of_not (eCol j) _ y (hq j List.mem_cons_self)] at h1
            · intro h q hq
              by_cases hmem : ∃ i : Fin r, eCol j i = q
              · obtain ⟨i, rfl⟩ := hmem
                rw [glue_apply_emb, Function.comp_apply]
              · rw [glue_of_not (eCol j) _ y (forall_not_of_not_exists hmem)]
                refine h q fun j' hj' => ?_
                rcases List.mem_cons.mp hj' with rfl | hj'
                · exact forall_not_of_not_exists hmem
                · exact hq j' hj'
          rw [if_congr hcond_iff rfl rfl]
          have hprod_eq : (L.map fun j' =>
                (Col.run (glue (eCol j) (z ∘ eCol j) y ∘ eCol j')).ofLp (z ∘ eCol j')).prod =
              (L.map fun j' => (Col.run (y ∘ eCol j')).ofLp (z ∘ eCol j')).prod := by
            congr 1; refine List.map_congr_left fun j' hj' => ?_
            rw [hcomp_other (z ∘ eCol j) j' hj']
          rw [hprod_eq]
          split_ifs <;> simp
        · intro u _ hu
          rw [ih hndL]
          have hfalse : ¬(∀ q : Fin Ntot, (∀ j' ∈ L, ∀ i : Fin r, eCol j' i ≠ q) →
              z q = glue (eCol j) u y q) := by
            intro hall; apply hu; funext i
            have hi := hall (eCol j i) fun j' hj' a ha =>
              heCol_disj (by rintro rfl; exact hjL hj') i a ha.symm
            rw [glue_apply_emb] at hi
            exact hi.symm
          rw [ite_eq_right hfalse, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    intro z
    dsimp only [LCols]; rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_parallel]
    rw [hLCols_gen (List.finRange M) (List.nodup_finRange M)]
    have hcond : (∀ q : Fin Ntot, (∀ j ∈ List.finRange M, ∀ i : Fin r, eCol j i ≠ q) →
        z q = zeroStr Ntot q) ↔ (splitBits (n := r) (m := Gtot) z).1 = zeroStr r := by
      constructor
      · intro h; funext i
        rw [splitBits_fst, zeroStr_apply]
        have hq := h (Fin.castAdd Gtot i) fun j _ a ha => by
          have hv := congrArg Fin.val ha; rw [heCol_apply] at hv; simp at hv; omega
        simpa [zeroStr_apply] using hq
      · intro h q hq
        by_cases hqr : q.1 < r
        · have hi := congrFun h ⟨q.1, hqr⟩
          rw [splitBits_fst, zeroStr_apply] at hi
          have hqeq : q = Fin.castAdd Gtot ⟨q.1, hqr⟩ := Fin.ext rfl
          rw [hqeq, hi, zeroStr_apply]
        · exfalso
          have hsub : q.1 - r < M * r := by omega
          let j : Fin M := ⟨(q.1 - r) / r, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let a : Fin r := ⟨(q.1 - r) % r, Nat.mod_lt _ (by omega)⟩
          apply hq j (List.mem_finRange j) a
          apply Fin.ext; rw [heCol_apply]; dsimp only [j, a]
          have := Nat.div_add_mod (q.1 - r) r
          rw [Nat.mul_comm] at this; omega
    rw [if_congr hcond rfl rfl]
    split_ifs
    · have hmap : ((List.finRange M).map fun j =>
          (Col.run (zeroStr Ntot ∘ eCol j)).ofLp (z ∘ eCol j)) =
          (List.finRange M).map fun j => (Col.run (zeroStr r)).ofLp (z ∘ eCol j) := by
        refine List.map_congr_left fun j _ => ?_
        have hz0 : zeroStr Ntot ∘ eCol j = zeroStr r := funext fun i => by simp
        rw [hz0]
      rw [hmap, Finset.prod_eq_multiset_prod]
      change ((List.finRange M).map _).prod = _
      rw [← Multiset.prod_coe]; rfl
    · rfl
  have hLRows_ket : ∀ (g : Fin Gtot → Bool),
      LRows.eval (ket (joinBits (zeroStr r) g)) = ket (joinBits (rowOR g) g) := by
    intro g
    dsimp only [LRows]; rw [LayeredCircuit.eval_parallel]
    have hstep : ∀ (k : ℕ) (hk : k ≤ r),
        (LayeredCircuit.concat (((List.finRange r).take k).map fun i =>
          (orCircuit M).mapWires (eRow i))).eval (ket (joinBits (zeroStr r) g)) =
          ket (joinBits (fun i : Fin r => if i.1 < k then rowOR g i else false) g) := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
          LayeredCircuit.eval_empty, Nat.not_lt_zero, ↓reduceIte]
        rfl
      | succ k ih =>
        have hlt : k < (List.finRange r).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton]
        have hcat_app : ∀ (A B : List (LayeredCircuit Ntot)) (ψ : Qubits Ntot),
            (LayeredCircuit.concat (A ++ B)).eval ψ =
              (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
          intro A B ψ; induction A generalizing ψ with
          | nil => simp
          | cons a A ihA => simp [ihA]
        rw [hcat_app, ih (by omega)]
        simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
          LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange]
        let i₀ : Fin r := ⟨k, hk⟩
        let y0 : Fin Ntot → Bool :=
          joinBits (fun i : Fin r => if i.1 < k then rowOR g i else false) g
        have hky : ket y0 = embedState (eRow i₀) y0 (ket (y0 ∘ eRow i₀)) := by
          rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eRow i₀) y0)]
        change ((orCircuit M).mapWires (eRow i₀)).eval (ket y0) = _
        rw [hky, LayeredCircuit.eval_mapWires_embedState, orCircuit_eval_ket, embedState_ket]
        congr 1; funext q
        by_cases hq : q = ⟨k, by omega⟩
        · subst hq
          have he : eRow i₀ (Fin.last M) = ⟨k, by omega⟩ :=
            Fin.ext (by rw [heRow_apply]; simp [i₀])
          rw [← he, glue_apply_emb, Function.update_self]
          have hlast : (y0 ∘ eRow i₀) (Fin.last M) = false := by
            simp only [Function.comp_apply, he, y0,
              show (⟨k, by omega⟩ : Fin Ntot) = Fin.castAdd Gtot i₀ from Fin.ext rfl,
              joinBits_castAdd, i₀, lt_irrefl, ↓reduceIte]
          rw [hlast, Bool.false_xor]
          have hdec : decide (∃ j : Fin M, (y0 ∘ eRow i₀) j.castSucc = true) = rowOR g i₀ := by
            refine decide_eq_decide.mpr ⟨fun ⟨j, hj⟩ => ⟨j, ?_⟩, fun ⟨j, hj⟩ => ⟨j, ?_⟩⟩
            · have hej : eRow i₀ j.castSucc = Fin.natAdd r ⟨j.1 * r + k, by
                have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
                rw [add_mul, one_mul] at h1; dsimp only [Gtot]; omega⟩ :=
                Fin.ext (by rw [heRow_apply]; simp [i₀, j.2]; omega)
              rw [Function.comp_apply, hej] at hj
              dsimp only [y0] at hj
              rw [joinBits_natAdd] at hj
              exact hj
            · have hej : eRow i₀ j.castSucc = Fin.natAdd r ⟨j.1 * r + k, by
                have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
                rw [add_mul, one_mul] at h1; dsimp only [Gtot]; omega⟩ :=
                Fin.ext (by rw [heRow_apply]; simp [i₀, j.2]; omega)
              rw [Function.comp_apply, hej]
              dsimp only [y0]
              rw [joinBits_natAdd]
              exact hj
          rw [hdec]
          have hcast : eRow i₀ (Fin.last M) = Fin.castAdd Gtot i₀ := by
            rw [he]; exact Fin.ext rfl
          rw [hcast, joinBits_castAdd]
          simp [i₀]
        · by_cases hmem : ∃ t : Fin (M + 1), eRow i₀ t = q
          · obtain ⟨t, rfl⟩ := hmem
            have hne : t ≠ Fin.last M :=
              fun h => hq (by subst h; exact Fin.ext (by rw [heRow_apply]; simp [i₀]))
            rw [glue_apply_emb, Function.update_of_ne hne]
            have hge : r ≤ (eRow i₀ t : ℕ) := by
              have ht : t.1 < M := by
                have := t.2; have hne' : t.1 ≠ M := fun h => hne (Fin.ext h); omega
              rw [heRow_apply, ite_eq_left ht]; omega
            have hnat : eRow i₀ t = Fin.natAdd r ⟨(eRow i₀ t : ℕ) - r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [Function.comp_apply, hnat]
            dsimp only [y0]
            rw [joinBits_natAdd, joinBits_natAdd]
          · rw [glue_of_not (eRow i₀) _ _ (forall_not_of_not_exists hmem)]
            by_cases hqr : q.1 < r
            · have hcast : q = Fin.castAdd Gtot ⟨q.1, hqr⟩ := Fin.ext rfl
              have hne : q.1 ≠ k := fun h => hq (Fin.ext h)
              have hiff : q.1 < k ↔ q.1 < k + 1 := by omega
              dsimp only [y0]
              rw [hcast, joinBits_castAdd, joinBits_castAdd]
              exact if_congr hiff rfl rfl
            · have hnat : q = Fin.natAdd r ⟨q.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
              dsimp only [y0]
              rw [hnat, joinBits_natAdd, joinBits_natAdd]
    have h := hstep r le_rfl
    rw [List.take_of_length_le (by simp)] at h
    rw [h]; congr 1; funext q
    by_cases hqr : q.1 < r
    · have hcast : q = Fin.castAdd Gtot ⟨q.1, hqr⟩ := Fin.ext rfl
      rw [hcast, joinBits_castAdd, joinBits_castAdd, ite_eq_left hqr]
    · have hnat : q = Fin.natAdd r ⟨q.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hnat, joinBits_natAdd, joinBits_natAdd]
  have hsum : LCols.run (zeroStr Ntot) =
      ∑ g : Fin Gtot → Bool,
        (∏ j : Fin M, (Col.run (zeroStr r)).ofLp (joinBits (zeroStr r) g ∘ eCol j)) •
          ket (joinBits (zeroStr r) g) := by
    ext z
    rw [hLCols_run]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ket_apply]
    by_cases hz : (splitBits (n := r) (m := Gtot) z).1 = zeroStr r
    · rw [ite_eq_left hz]
      have hzj : z = joinBits (zeroStr r) (splitBits (n := r) (m := Gtot) z).2 := by
        funext q
        by_cases hqr : q.1 < r
        · have hcast : q = Fin.castAdd Gtot ⟨q.1, hqr⟩ := Fin.ext rfl
          have h1 := congrFun hz ⟨q.1, hqr⟩
          rw [splitBits_fst] at h1
          rw [hcast, joinBits_castAdd]; exact h1
        · have hnat : q = Fin.natAdd r ⟨q.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hnat, joinBits_natAdd, splitBits_snd]
      rw [Finset.sum_eq_single (splitBits (n := r) (m := Gtot) z).2]
      · simp [← hzj]
      · intro g _ hg
        have hne : z ≠ joinBits (zeroStr r) g := by
          intro h; apply hg; funext i
          have := congrFun (hzj.symm.trans h) (Fin.natAdd r i)
          simpa [splitBits_snd] using this.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hz]; symm
      refine Finset.sum_eq_zero fun g _ => ?_
      have hne : z ≠ joinBits (zeroStr r) g := by
        intro h; apply hz; funext i
        have := congrFun h (Fin.castAdd Gtot i)
        simpa [splitBits_fst] using this
      simp [hne]
  have hVsum : V.run (zeroStr Ntot) =
      ∑ g : Fin Gtot → Bool,
        (∏ j : Fin M, (Col.run (zeroStr r)).ofLp (joinBits (zeroStr r) g ∘ eCol j)) •
          ket (joinBits (rowOR g) g) := by
    dsimp only [V]
    rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_comp,
      ← LayeredCircuit.run_eq_eval_ket, hsum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, hLRows_ket]
  intro z
  rw [hVsum]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  rw [Finset.sum_eq_single (splitBits (n := r) (m := Gtot) z).2]
  · have heq : z = joinBits (rowOR (splitBits (n := r) (m := Gtot) z).2)
        (splitBits (n := r) (m := Gtot) z).2 ↔
        (splitBits (n := r) (m := Gtot) z).1 = rowOR (splitBits (n := r) (m := Gtot) z).2 := by
      constructor
      · intro h; funext i
        have := congrFun h (Fin.castAdd Gtot i)
        simpa [splitBits_fst] using this
      · intro h; funext q
        by_cases hqr : q.1 < r
        · have hcast : q = Fin.castAdd Gtot ⟨q.1, hqr⟩ := Fin.ext rfl
          have h1 := congrFun h ⟨q.1, hqr⟩
          rw [splitBits_fst] at h1
          rw [hcast, joinBits_castAdd]; exact h1
        · have hnat : q = Fin.natAdd r ⟨q.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hnat, joinBits_natAdd, splitBits_snd]
    rw [if_congr heq rfl rfl]
    split_ifs <;> simp
  · intro g _ hg
    have hne : z ≠ joinBits (rowOR g) g := by
      intro h; apply hg; funext i
      have := congrFun h (Fin.natAdd r i)
      simpa [splitBits_snd] using this.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Base `O(r (2r)^r)`-size constant-depth `QAC` exact nekomata** (self-contained):
applies `M = (2r)^r / 8 + 1` parallel copies of `U^{⊗ r} CZ_r U^{⊗ r}` with
`U = reflectYGate (arcsin √(1/(2r)))`, aggregates each row with `OR_M`, and amplifies to an
exact `r`-qubit nekomata using `nekomata_of_approx_nekomata` with `k = 3`. -/
theorem base_qac_nekomata (r : ℕ) (hr : 2 ≤ r) :
    ∃ (m : ℕ) (C : LayeredCircuit (r + m)),
      C.IsOver QACGateSet ∧ C.depth ≤ 110 ∧ C.gateCount ≤ 500 * (r * (2 * r) ^ r + r) ∧
      r + m ≤ 2 * r * (2 * r) ^ r + 10 ∧
      IsNekomata r m (C.run (zeroStr (r + m))) := by
  let p : ℝ := (2 * (r : ℝ))⁻¹
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le : p ≤ 1 / 4 := by
    dsimp only [p]; rw [one_div]
    exact inv_anti₀ (by norm_num) (by have : (2 : ℝ) ≤ r := (by exact_mod_cast hr); linarith)
  obtain ⟨Col, hColB, hCold, hColg, hCol_zero, hCol_one_norm⟩ := base_qac_col_circuit r hr
  let M : ℕ := (2 * r) ^ r / 8 + 1
  have hM_pos : 1 ≤ M := by omega
  have hM_ge : (1 / 8 : ℝ) ≤ (M : ℝ) * p ^ r := by
    have hpow : (2 * (r : ℝ)) ^ r * p ^ r = 1 := by
      rw [← mul_pow]; dsimp only [p]; rw [mul_inv_cancel₀ (by positivity), one_pow]
    have h8M : (2 * r) ^ r ≤ 8 * M := by dsimp only [M]; omega
    have h8M' : (2 * (r : ℝ)) ^ r ≤ 8 * (M : ℝ) := by exact_mod_cast h8M
    nlinarith [show (0 : ℝ) < p ^ r by positivity]
  have hM_le : (M : ℝ) * p ^ r ≤ 3 / 16 := by
    have hpow : (2 * (r : ℝ)) ^ r * p ^ r = 1 := by
      rw [← mul_pow]; dsimp only [p]; rw [mul_inv_cancel₀ (by positivity), one_pow]
    have h2r_ge : 16 ≤ (2 * r) ^ r := by
      have h4 : 4 ≤ 2 * r := by omega
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left h4 2
        _ ≤ (2 * r) ^ r := Nat.pow_le_pow_right (by omega) hr
    have h8M : 16 * M ≤ 3 * (2 * r) ^ r := by dsimp only [M]; omega
    have h8M' : 16 * (M : ℝ) ≤ 3 * (2 * (r : ℝ)) ^ r := by exact_mod_cast h8M
    nlinarith [show (0 : ℝ) < p ^ r by positivity]
  let Gtot : ℕ := M * r
  let Ntot : ℕ := r + Gtot
  let eCol (j : Fin M) : Fin r ↪ Fin Ntot :=
    ⟨fun i => ⟨r + j.1 * r + i.1, by
      have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
      rw [add_mul, one_mul] at h1; dsimp only [Ntot, Gtot]; have := i.2; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have heCol_apply : ∀ (j : Fin M) (i : Fin r), (eCol j i : ℕ) = r + j.1 * r + i.1 := fun _ _ => rfl
  let rowOR (g : Fin Gtot → Bool) : Fin r → Bool :=
    fun i => decide (∃ j : Fin M, g ⟨j.1 * r + i.1, by
      have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
      rw [add_mul, one_mul] at h1; dsimp only [Gtot]; have := i.2; omega⟩ = true)
  obtain ⟨V, hVB, hVd, hVg, hV_run⟩ := base_qac_grid_circuit r M hr Col hColB hCold hColg
  -- Extract unnormalized branches `u0`, `u1` on `|0^r⟩` and `|1^r⟩`, and bound `‖u0‖ ≥ 1/4`,
  -- `‖u1‖ ≥ 1/4` using ONLY Bernoulli's inequality!
  let u0 : Qubits Gtot :=
    WithLp.toLp 2 fun g => (V.run (zeroStr Ntot)).ofLp (joinBits (zeroStr r) g)
  let u1 : Qubits Gtot := WithLp.toLp 2 fun g => (V.run (zeroStr Ntot)).ofLp (joinBits (oneStr r) g)
  let ω : Qubits Ntot := WithLp.toLp 2 fun z =>
    if (splitBits (n := r) (m := Gtot) z).1 = zeroStr r ∨
        (splitBits (n := r) (m := Gtot) z).1 = oneStr r then 0
    else (V.run (zeroStr Ntot)).ofLp z
  have h1m2pr_nonneg : 0 ≤ 1 - 2 * p ^ r := by
    have hpr : p ^ r ≤ 1 / 16 := by
      calc p ^ r ≤ (1 / 4) ^ r := pow_le_pow_left₀ hp_pos.le hp_le r
        _ ≤ (1 / 4) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
        _ = 1 / 16 := by norm_num
    linarith
  have hpow_lb : (1 / 4 : ℝ) ≤ (1 - 2 * p ^ r) ^ (2 * M) := by
    have hbern := one_sub_mul_le_pow (by positivity : 0 ≤ 2 * p ^ r) (by linarith) (2 * M)
    have hcast : ((2 * M : ℕ) : ℝ) * (2 * p ^ r) = 4 * ((M : ℝ) * p ^ r) := by push_cast; ring
    rw [hcast] at hbern
    linarith
  have hu0_ge : (1 / 4 : ℝ) ≤ ‖u0‖ := by
    have hsq : (1 / 4 : ℝ) ≤ ‖u0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ‖u0.ofLp (zeroStr Gtot)‖ ^ 2 ≤ ∑ g : Fin Gtot → Bool, ‖u0.ofLp g‖ ^ 2 :=
        Finset.single_le_sum (f := fun g : Fin Gtot → Bool => ‖u0.ofLp g‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (zeroStr Gtot))
      have h0eq : u0.ofLp (zeroStr Gtot) = ((1 - 2 * p ^ r : ℝ) : ℂ) ^ M := by
        dsimp only [u0]; rw [WithLp.ofLp_toLp, hV_run]
        change (if (splitBits (n := r) (m := Gtot) (joinBits (zeroStr r) (zeroStr Gtot))).1 =
            rowOR (splitBits (n := r) (m := Gtot) (joinBits (zeroStr r) (zeroStr Gtot))).2 then
          ∏ j : Fin M, (Col.run (zeroStr r)).ofLp
            (joinBits (zeroStr r) (splitBits (n := r) (m := Gtot)
              (joinBits (zeroStr r) (zeroStr Gtot))).2 ∘ eCol j) else 0) = _
        have hsp1 : (splitBits (n := r) (m := Gtot) (joinBits (zeroStr r) (zeroStr Gtot))).1 =
            zeroStr r := funext fun i => by simp
        have hsp2 : (splitBits (n := r) (m := Gtot) (joinBits (zeroStr r) (zeroStr Gtot))).2 =
            zeroStr Gtot := funext fun i => by simp
        have hrow0 : rowOR (zeroStr Gtot) = zeroStr r := by
          funext i; simp [rowOR]
        rw [hsp1, hsp2, hrow0, ite_eq_left rfl]
        have hcol0 : ∀ j : Fin M, joinBits (zeroStr r) (zeroStr Gtot) ∘ eCol j = zeroStr r :=
          fun j => by
            funext i
            have hnat : eCol j i = Fin.natAdd r ⟨j.1 * r + i.1, by
                have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
                rw [add_mul, one_mul] at h1; dsimp only [Gtot]; have := i.2; omega⟩ :=
              Fin.ext (by rw [heCol_apply, Fin.val_natAdd]; dsimp only; omega)
            rw [Function.comp_apply, hnat, joinBits_natAdd, zeroStr_apply, zeroStr_apply]
        simp_rw [hcol0, hCol_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl
      rw [h0eq, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1m2pr_nonneg, ← pow_mul,
        mul_comm M 2] at hterm
      exact hpow_lb.trans hterm
    nlinarith [norm_nonneg u0]
  have hu1_ge : (1 / 4 : ℝ) ≤ ‖u1‖ := by
    let gStar (jstar : Fin M) : Fin Gtot → Bool := fun q => decide (q.1 / r = jstar.1)
    have hgStar_inj : Function.Injective gStar := by
      intro j₁ j₂ h
      have hq := congrFun h ⟨j₁.1 * r, by
        have h1 := Nat.mul_le_mul_right r (show j₁.1 + 1 ≤ M by omega)
        rw [add_mul, one_mul] at h1; dsimp only [Gtot]; omega⟩
      simp only [gStar, Nat.mul_div_cancel _ (by omega : 0 < r), decide_true] at hq
      exact Fin.ext (of_decide_eq_true hq.symm)
    have hgStar_row : ∀ jstar : Fin M, rowOR (gStar jstar) = oneStr r := by
      intro jstar; funext i
      simp only [rowOR, oneStr_apply, decide_eq_true_eq]
      refine ⟨jstar, ?_⟩
      simp only [gStar, decide_eq_true_eq]
      rw [mul_comm jstar.1 r, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt i.2, add_zero]
    have hgStar_col : ∀ (jstar j : Fin M),
        joinBits (zeroStr r) (gStar jstar) ∘ eCol j =
          if j = jstar then oneStr r else zeroStr r := by
      intro jstar j; funext i
      have hnat : eCol j i = Fin.natAdd r ⟨j.1 * r + i.1, by
          have h1 := Nat.mul_le_mul_right r (show j.1 + 1 ≤ M by omega)
          rw [add_mul, one_mul] at h1; dsimp only [Gtot]; have := i.2; omega⟩ :=
        Fin.ext (by rw [heCol_apply, Fin.val_natAdd]; dsimp only; omega)
      simp only [Function.comp_apply, hnat, joinBits_natAdd, gStar]
      have hdiv : (j.1 * r + i.1) / r = j.1 := by
        rw [mul_comm j.1 r, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt i.2, add_zero]
      rw [hdiv]
      by_cases hj : j = jstar
      · subst hj; simp
      · have hne : j.1 ≠ jstar.1 := fun h => hj (Fin.ext h)
        simp [hj, hne]
    have hnorm_gStar : ∀ jstar : Fin M,
        ‖u1.ofLp (gStar jstar)‖ ^ 2 =
          4 * p ^ r * (1 - p) ^ r * (1 - 2 * p ^ r) ^ (2 * (M - 1)) := by
      intro jstar
      dsimp only [u1]; rw [WithLp.ofLp_toLp, hV_run]
      change ‖(if (splitBits (n := r) (m := Gtot) (joinBits (oneStr r) (gStar jstar))).1 =
          rowOR (splitBits (n := r) (m := Gtot) (joinBits (oneStr r) (gStar jstar))).2 then
        ∏ j : Fin M, (Col.run (zeroStr r)).ofLp
          (joinBits (zeroStr r) (splitBits (n := r) (m := Gtot)
            (joinBits (oneStr r) (gStar jstar))).2 ∘ eCol j) else 0)‖ ^ 2 = _
      have hsp1 : (splitBits (n := r) (m := Gtot) (joinBits (oneStr r) (gStar jstar))).1 =
          oneStr r := funext fun i => by simp
      have hsp2 : (splitBits (n := r) (m := Gtot) (joinBits (oneStr r) (gStar jstar))).2 =
          gStar jstar := funext fun i => by simp
      rw [hsp1, hsp2, hgStar_row, ite_eq_left rfl]
      simp_rw [hgStar_col]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jstar)]
      simp only [↓reduceIte, norm_mul, mul_pow, hCol_one_norm]
      congr 1
      have hprod_other : (∏ j ∈ Finset.univ.erase jstar,
          (Col.run (zeroStr r)).ofLp (if j = jstar then oneStr r else zeroStr r)) =
          ((1 - 2 * p ^ r : ℝ) : ℂ) ^ (M - 1) := by
        calc ∏ j ∈ Finset.univ.erase jstar,
              (Col.run (zeroStr r)).ofLp (if j = jstar then oneStr r else zeroStr r)
            = ∏ _j ∈ Finset.univ.erase jstar, ((1 - 2 * p ^ r : ℝ) : ℂ) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [ite_eq_right (Finset.ne_of_mem_erase hj), hCol_zero]
          _ = ((1 - 2 * p ^ r : ℝ) : ℂ) ^ (M - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ jstar),
                Finset.card_univ, Fintype.card_fin]
      rw [hprod_other, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1m2pr_nonneg,
        ← pow_mul, mul_comm (M - 1) 2]
    have hsq : (1 / 16 : ℝ) ≤ ‖u1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : (∑ jstar : Fin M, ‖u1.ofLp (gStar jstar)‖ ^ 2) ≤
          ∑ g : Fin Gtot → Bool, ‖u1.ofLp g‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun g => ‖u1.ofLp g‖ ^ 2) (g := gStar)
          (fun a _ b _ h => hgStar_inj h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      simp_rw [hnorm_gStar] at hsub
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
      have h1mp : (1 / 2 : ℝ) ≤ (1 - p) ^ r := by
        have hb := one_sub_mul_le_pow hp_pos.le (by linarith) r
        have hrp : (r : ℝ) * p = 1 / 2 := by
          dsimp only [p]; field_simp [show (r : ℝ) ≠ 0 by positivity]
        linarith
      have hpow_m1 : (1 / 4 : ℝ) ≤ (1 - 2 * p ^ r) ^ (2 * (M - 1)) := by
        have hle : (1 - 2 * p ^ r) ^ (2 * M) ≤ (1 - 2 * p ^ r) ^ (2 * (M - 1)) :=
          pow_le_pow_of_le_one h1m2pr_nonneg (by linarith [show (0 : ℝ) ≤ p ^ r by positivity])
            (by omega)
        linarith
      have hprod_lb : (1 / 16 : ℝ) ≤
          (M : ℝ) * (4 * p ^ r * (1 - p) ^ r * (1 - 2 * p ^ r) ^ (2 * (M - 1))) := by
        have hstep1 : 4 * ((M : ℝ) * p ^ r) * (1 - p) ^ r * (1 - 2 * p ^ r) ^ (2 * (M - 1)) =
            (M : ℝ) * (4 * p ^ r * (1 - p) ^ r * (1 - 2 * p ^ r) ^ (2 * (M - 1))) := by ring
        rw [← hstep1]
        have h1 : (1 / 2 : ℝ) ≤ 4 * ((M : ℝ) * p ^ r) := by linarith
        have h2 : (1 / 4 : ℝ) ≤ 4 * ((M : ℝ) * p ^ r) * (1 - p) ^ r := by
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) r]
        nlinarith [pow_nonneg h1m2pr_nonneg (2 * (M - 1))]
      exact hprod_lb.trans hsub
    nlinarith [norm_nonneg u1]
  have hu0_pos : 0 < ‖u0‖ := by linarith
  have hu1_pos : 0 < ‖u1‖ := by linarith
  let φ₀ : Qubits Gtot := ((‖u0‖ : ℂ)⁻¹) • u0
  let φ₁ : Qubits Gtot := ((‖u1‖ : ℂ)⁻¹) • u1
  have hφ₀ : ‖φ₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu0_pos.le,
      inv_mul_cancel₀ hu0_pos.ne']
  have hφ₁ : ‖φ₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu1_pos.le,
      inv_mul_cancel₀ hu1_pos.ne']
  have hV_decomp : V.run (zeroStr Ntot) =
      (‖u0‖ : ℂ) • tensorState (ket (zeroStr r)) φ₀ +
        (‖u1‖ : ℂ) • tensorState (ket (oneStr r)) φ₁ + ω := by
    ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tensorState_apply, ket_apply, φ₀, φ₁, ω]
    have hdisj : zeroStr r ≠ oneStr r := by
      intro h; have := congrFun h ⟨0, by omega⟩; simp at this
    have hz_eq : ∀ b : Fin r → Bool, (splitBits (n := r) (m := Gtot) z).1 = b →
        joinBits b (splitBits (n := r) (m := Gtot) z).2 = z := by
      intro b hb; funext q
      by_cases hqr : q.1 < r
      · have hcast : q = Fin.castAdd Gtot ⟨q.1, hqr⟩ := Fin.ext rfl
        have h1 := congrFun hb ⟨q.1, hqr⟩
        rw [splitBits_fst] at h1
        rw [hcast, joinBits_castAdd]; exact h1.symm
      · have hnat : q = Fin.natAdd r ⟨q.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hnat, joinBits_natAdd, splitBits_snd]
    by_cases h0 : (splitBits (n := r) (m := Gtot) z).1 = zeroStr r
    · have hu0_val :
          u0.ofLp (splitBits (n := r) (m := Gtot) z).2 = (V.run (zeroStr Ntot)).ofLp z := by
        dsimp only [u0]; rw [WithLp.ofLp_toLp, hz_eq _ h0]
      simp only [h0, hdisj, ↓reduceIte, true_or, one_mul, zero_mul, mul_zero, add_zero, hu0_val]
      have hne : (‖u0‖ : ℂ) ≠ 0 := by exact_mod_cast hu0_pos.ne'
      field_simp [hne]
    · by_cases h1 : (splitBits (n := r) (m := Gtot) z).1 = oneStr r
      · have hu1_val :
            u1.ofLp (splitBits (n := r) (m := Gtot) z).2 = (V.run (zeroStr Ntot)).ofLp z := by
          dsimp only [u1]; rw [WithLp.ofLp_toLp, hz_eq _ h1]
        simp only [h1, hdisj.symm, ↓reduceIte, or_true, one_mul, zero_mul, mul_zero, zero_add,
          add_zero, hu1_val]
        have hne : (‖u1‖ : ℂ) ≠ 0 := by exact_mod_cast hu1_pos.ne'
        field_simp [hne]
      · simp [h0, h1]
  have hsin14 : Real.sin (Real.pi / (4 * (3 : ℕ) + 2)) ≤ 1 / 4 := by
    have hlt : Real.sin (Real.pi / 14) ≤ Real.pi / 14 :=
      Real.sin_le (by positivity)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hnorm : (Real.pi / (4 * (3 : ℕ) + 2)) = Real.pi / 14 := by push_cast; ring
    rw [hnorm]; linarith
  obtain ⟨C, hCB, hCd, hCg, hCnek⟩ := nekomata_of_approx_nekomata subset_rfl gateSetInvClosed_QAC
    V hVB hφ₀ hφ₁ (fun z hz => by simp [ω, hz]) hV_decomp 3 (hsin14.trans hu0_ge)
    (hsin14.trans hu1_ge)
  refine ⟨Gtot + 3, C, hCB, ?_, ?_, ?_, hCnek⟩
  · have : max V.depth 6 ≤ 8 := max_le hVd (by omega)
    omega
  · have hM_bd : M ≤ (2 * r) ^ r := by
      have h16 : 16 ≤ (2 * r) ^ r := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (2 * r) ^ r := Nat.pow_le_pow_right (by omega) hr
      dsimp only [M]; omega
    have hG_bd : Gtot ≤ r * (2 * r) ^ r := by
      dsimp only [Gtot]; exact (Nat.mul_le_mul_right r hM_bd).trans (by rw [mul_comm])
    have hVg' : V.gateCount ≤ 10 * (r * (2 * r) ^ r + r) := by
      have hMr : M * r ≤ r * (2 * r) ^ r := hG_bd
      have h4Mr : 4 * M * r = 4 * (M * r) := by ring
      have hMle : M ≤ r * (2 * r) ^ r := le_trans hM_bd (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have hCg' : C.gateCount ≤ 7 * V.gateCount + 20 * r + 6 * Gtot + 135 := by omega
    have h135 : 135 ≤ 68 * r := by omega
    omega
  · have hM_bd : M ≤ (2 * r) ^ r := by
      have h16 : 16 ≤ (2 * r) ^ r := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (2 * r) ^ r := Nat.pow_le_pow_right (by omega) hr
      dsimp only [M]; omega
    have hG_bd : Gtot ≤ r * (2 * r) ^ r := by
      dsimp only [Gtot]; exact (Nat.mul_le_mul_right r hM_bd).trans (by rw [mul_comm])
    have hr_le : r ≤ r * (2 * r) ^ r := Nat.le_mul_of_pos_right r (Nat.one_le_pow _ _ (by omega))
    have h2r : 2 * r * (2 * r) ^ r = 2 * (r * (2 * r) ^ r) := by ring
    omega


end Papers.arxiv_2601_03243
