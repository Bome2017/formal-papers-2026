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
public import Papers.arxiv_2601_03243.SymmetricAC0
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Exact $|W\rangle$ State Preparation and the $W$ Test for Hamming Weight

This module formalizes Section 4.1 (`sec:construct_w`) and Theorem `thm:exact_w` of
`arXiv:2601.03243`:

1. `thm_exact_w_1` / `thm_exact_w`: constant-depth polynomial-size `QAC` circuits cleanly
   preparing the `n`-qubit $|W\rangle$ state (`U |0^n⟩|0^a⟩ = |W⟩|0^a⟩`) via product-state
   warm-start, clean `EX_1` flagging (`SymmetricAC0.clean_exactWeight_polylog`), and exact
   amplitude amplification (`AmplitudeAmp.thm_flag_grover`).
2. `lem_w_test`: the $W$ test circuit cleanly evaluating
   `C |x, 0^{n+a}, b⟩ = |x⟩ ⊗ (((n - 2|x|)/n) |0^{n+a}⟩|b⟩ + √(1 - ((n - 2|x|)/n)^2) |φ_x⟩|b⊕1⟩)`.
3. `cor_general_w_test`: weak one-sided `QAC^0` test for arbitrary `EX_k` (`0 ≤ k ≤ n`) with
   perfect completeness and exact acceptance probability `1 - ((k - |x|)/n)^2 ≤ 1 - 1/n^2`
   when `|x| ≠ k`.

## Main results

* `Papers.arxiv_2601_03243.thm_exact_w_1`: Theorem `thm:exact_w_1`.
* `Papers.arxiv_2601_03243.thm_exact_w`: Theorem `thm:exact_w`.
* `Papers.arxiv_2601_03243.lem_w_test`: Lemma `lem:w_test`.
* `Papers.arxiv_2601_03243.cor_general_w_test`: Corollary `cor:general_w_test`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Exact $|W\rangle$ State Preparation (`thm:exact_w_1`, `thm:exact_w`) -/

/-- For every `n ≥ 2`, there exists `δ ∈ [0, 1]` such that `√(n · δ^{n-1} · (1 - δ)) = 1 / 2`. -/
private theorem exists_delta_w_overlap {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Real.sqrt ((n : ℝ) * δ ^ (n - 1) * (1 - δ)) = 1 / 2 := by
  let h : ℝ → ℝ := fun δ => Real.sqrt ((n : ℝ) * δ ^ (n - 1) * (1 - δ))
  have hcont : Continuous h := by fun_prop
  have h0 : h 0 = 0 := by
    dsimp only [h]
    rw [zero_pow (by omega : n - 1 ≠ 0)]
    simp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let δ₁ : ℝ := 1 - 1 / (n : ℝ)
  have hδ₁_nonneg : 0 ≤ δ₁ := by
    dsimp only [δ₁]
    have : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) hn_pos.le
    linarith
  have hδ₁_le : δ₁ ≤ 1 := by
    dsimp only [δ₁]
    have : 0 ≤ (1 : ℝ) / n := by positivity
    linarith
  have h1 : (1 / 2 : ℝ) ≤ h δ₁ := by
    let m : ℕ := n - 1
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn_eq : (n : ℝ) = (m : ℝ) + 1 := by
      have : n = m + 1 := by omega
      exact_mod_cast this
    have hδ₁_eq : δ₁ = (m : ℝ) / ((m : ℝ) + 1) := by
      dsimp only [δ₁]
      rw [hn_eq]
      field_simp [hn_pos.ne']
      ring
    have hinv_eq : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    have hexp_le : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m
          ≤ (Real.exp (1 / (m : ℝ))) ^ m := by
            refine pow_le_pow_left₀ (by positivity) ?_ m
            linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by congr 1; field_simp [hm_pos.ne']
    have hexp4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hpow_ge : (1 / 4 : ℝ) ≤ δ₁ ^ m := by
      have hpos_pow : 0 < (1 + 1 / (m : ℝ)) ^ m := by positivity
      have hinv : δ₁ ^ m = ((1 + 1 / (m : ℝ)) ^ m)⁻¹ := by
        rw [hδ₁_eq, ← inv_pow, ← hinv_eq, inv_div]
      rw [hinv]
      have hle4 : (1 + 1 / (m : ℝ)) ^ m ≤ 4 := hexp_le.trans hexp4
      rw [one_div]
      exact inv_anti₀ hpos_pow hle4
    have harg : (n : ℝ) * δ₁ ^ (n - 1) * (1 - δ₁) = δ₁ ^ m := by
      have h1sub : 1 - δ₁ = 1 / (n : ℝ) := by dsimp only [δ₁]; ring
      rw [h1sub]
      change (n : ℝ) * δ₁ ^ m * (1 / (n : ℝ)) = δ₁ ^ m
      field_simp [hn_pos.ne']
    dsimp only [h]
    rw [harg]
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsq]
    exact Real.sqrt_le_sqrt hpow_ge
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (h 0) (h δ₁) := ⟨by rw [h0]; norm_num, h1⟩
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδeq⟩ :=
    intermediate_value_Icc hδ₁_nonneg hcont.continuousOn hmem
  exact ⟨δ, hδ0, hδ1.trans hδ₁_le, hδeq⟩

/-- **Theorem `thm:exact_w_1`** (`arXiv:2601.03243`, §4.1):
there exist a constant depth `d` and a polynomially bounded size function `s(n)` such that for
every `n ≥ 1`, there is a `QAC` circuit `U` on `n + a` qubits of depth `≤ d` and size `≤ s n`
that cleanly prepares the `n`-qubit $|W\rangle$ state: `U |0^n⟩|0^a⟩ = |W⟩|0^a⟩`. -/
theorem thm_exact_w_1 :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (a : ℕ) (U : LayeredCircuit (n + a)),
          U.IsOver QACGateSet ∧ U.depth ≤ d ∧ U.size ≤ s n ∧ PreparesState U (wState n) := by
  obtain ⟨dEX, sEX, hsEX_poly, hEX⟩ := clean_exactWeight_polylog 0 1
  let sW (n : ℕ) : ℕ := 12 * sEX n + 14 * n + 40
  have hsW_poly : PolynomiallyBounded sW :=
    (((PolynomiallyBounded.const 12).mul hsEX_poly).add
      ((PolynomiallyBounded.const 14).mul PolynomiallyBounded.id)).add
      (PolynomiallyBounded.const 40)
  refine ⟨3 * (dEX + 2) + 6, sW, hsW_poly, fun n hn => ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    let U : LayeredCircuit (1 + 0) := LayeredCircuit.ofGate (placedNot 0)
    refine ⟨0, U, LayeredCircuit.isOver_ofGate (placedNot_mem_QACGateSet _),
      by simp [U], by simp [U, LayeredCircuit.size_eq_gateCount_add, sW], ?_⟩
    rw [preparesState_iff, LayeredCircuit.run_eq_eval_ket]
    dsimp only [U]
    rw [LayeredCircuit.eval_ofGate, placedNot_eval_ket]
    ext z
    simp only [tensorState_apply, ket_apply, wState_eq_smul_sum, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one,
      Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul]
    have hz2 : (splitBits (n := 1) (m := 0) z).2 = zeroStr 0 := funext fun i => Fin.elim0 i
    have hiff : z = Function.update (zeroStr (1 + 0)) 0 (!zeroStr (1 + 0) 0) ↔
        (splitBits (n := 1) (m := 0) z).1 = basisVec 0 := by
      constructor
      · rintro rfl; funext i; fin_cases i; simp [basisVec_apply]
      · intro h; funext i; fin_cases i
        have := congrFun h 0
        simpa [splitBits_fst, basisVec_apply] using this
    rw [if_congr hiff rfl rfl, hz2]
    simp
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨δ, hδ0, hδ1, hδ_eq⟩ := exists_delta_w_overlap hn2
    have h1sub : 0 ≤ 1 - δ := by linarith
    have hrt_le : Real.sqrt δ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    have hrt_ge : -1 ≤ Real.sqrt δ := by linarith [Real.sqrt_nonneg δ]
    let θ : ℝ := Real.arccos (Real.sqrt δ)
    have hcos : Real.cos θ = Real.sqrt δ := Real.cos_arccos hrt_ge hrt_le
    have hsin : Real.sin θ = Real.sqrt (1 - δ) := by
      rw [Real.sin_arccos, Real.sq_sqrt hδ0]
    obtain ⟨a₁, C_ex1, hEXB, hEXd, hEXs, hEXc⟩ := hEX n 1 (Or.inl (by simp))
    obtain ⟨C_not, hNotB, hNotd, hNotg, hNotc⟩ := clean_not_output hEXB hEXc
    let N : ℕ := (n + a₁) + 1
    let eR : Fin n ↪ Fin N :=
      ⟨fun i => ⟨i.1, by dsimp only [N]; omega⟩,
       fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heR_apply : ∀ i : Fin n, eR i = ⟨i.1, by dsimp only [N]; omega⟩ := fun _ => rfl
    let CRot : LayeredCircuit N := (singleLayer fun _ : Fin n => rotYGate θ).mapWires eR
    let V : LayeredCircuit N := CRot.comp C_not
    have hVB : V.IsOver QACGateSet :=
      LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_mapWires eR (singleLayer_isOver _ fun _ => single_mem_QACGateSet _))
        hNotB
    -- Compute `CRot |0^N⟩`: product state on `0..n-1`, zeros on `n..n+a₁`.
    have hCRot_run : CRot.eval (ket (zeroStr N)) =
        ∑ x : BitString n,
          (((Real.sqrt δ) ^ (n - weight x) * (Real.sqrt (1 - δ)) ^ (weight x) : ℝ) : ℂ) •
            ket (initBasis (a := a₁) x) := by
      have hk : ket (zeroStr N) = embedState eR (zeroStr N) (ket (zeroStr n)) := by
        rw [embedState_ket]; congr 1; funext q
        by_cases hq : q.1 < n
        · have he : q = eR ⟨q.1, hq⟩ := Fin.ext rfl; rw [he, glue_apply_emb]; simp
        · have hnot : ∀ i : Fin n, eR i ≠ q := fun i hi => by
            have := congrArg Fin.val hi; change i.1 = q.1 at this; omega
          rw [glue_of_not eR _ _ hnot]
      rw [hk]
      dsimp only [CRot]
      rw [LayeredCircuit.eval_mapWires_embedState, embedState_eq_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hglue : glue eR x (zeroStr N) = initBasis (a := a₁) x := by
        funext q
        by_cases hq : q.1 < n
        · have he : q = eR ⟨q.1, hq⟩ := Fin.ext rfl
          rw [he, glue_apply_emb, initBasis_apply, heR_apply, dite_eq_left hq]
        · have hnot : ∀ i : Fin n, eR i ≠ q := fun i hi => by
            have := congrArg Fin.val hi; change i.1 = q.1 at this; omega
          rw [glue_of_not eR _ _ hnot, zeroStr_apply, initBasis_apply, dite_eq_right hq]
      rw [hglue]
      congr 1
      rw [singleLayer_eval_ket_apply]
      have hprod : (∏ i : Fin n,
            (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => x i)
              (fun _ => zeroStr n i)) =
          ∏ i : Fin n, if x i = true then (Real.sqrt (1 - δ) : ℂ) else (Real.sqrt δ : ℂ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [zeroStr_apply, rotYGate_apply]
        cases x i <;> simp [hcos, hsin]
      rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard1 : #(Finset.univ.filter fun i : Fin n => x i = true) = weight x := rfl
      have hcard0 : #(Finset.univ.filter fun i : Fin n => ¬x i = true) = n - weight x := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i = true)
            (Finset.univ.filter fun i : Fin n => ¬x i = true) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hun : (Finset.univ.filter fun i : Fin n => x i = true) ∪
            (Finset.univ.filter fun i : Fin n => ¬x i = true) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin, hcard1] at hsum
        omega
      rw [hcard1, hcard0]
      push_cast; ring
    -- Apply `C_not` cleanly computing `fun x => !exactWeightFn n 1 x`:
    have hV_run : V.run (zeroStr N) =
        ∑ x : BitString n,
          (((Real.sqrt δ) ^ (n - weight x) * (Real.sqrt (1 - δ)) ^ (weight x) : ℝ) : ℂ) •
            ket (Function.update (initBasis (a := a₁) x) (Fin.last (n + a₁))
              (!exactWeightFn n 1 x)) := by
      rw [LayeredCircuit.run_eq_eval_ket]
      dsimp only [V]
      rw [LayeredCircuit.eval_comp, hCRot_run, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul]
      have hinit : initBasis (a := a₁) x =
          Function.update (initBasis (a := a₁) x) (Fin.last (n + a₁)) false := by
        funext q
        by_cases hq : q = Fin.last (n + a₁)
        · subst hq; simp [initBasis_apply]
        · simp [Function.update_of_ne hq]
      conv_lhs => rw [hinit]
      rw [← LayeredCircuit.run_eq_eval_ket,
        (cleanComputes_iff C_not _).mp hNotc x false, Bool.false_xor]
    -- Split into weight-1 (`|ψ₀⟩|0⟩`) and weight-≠1 (`u₁ |1⟩`):
    let ψ₀ : Qubits (n + a₁) := tensorState (wState n) (ket (zeroStr a₁))
    have hψ₀_norm : ‖ψ₀‖ = 1 := by
      rw [norm_tensorState, norm_wState hn, norm_ket, mul_one]
    let u1 : Qubits (n + a₁) := WithLp.toLp 2 fun z =>
      (V.run (zeroStr N)).ofLp (joinBits z (fun _ : Fin 1 => true))
    have hsin_pi6 : Real.sin (Real.pi / (4 * (1 : ℕ) + 2)) = 1 / 2 := by
      have : Real.pi / (4 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
      rw [this, Real.sin_pi_div_six]
    have hV_split : V.run (zeroStr N) =
        (Real.sin (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
          tensorState u1 (ket (oneStr 1)) := by
      rw [hsin_pi6]
      ext y
      by_cases hy : y (Fin.last (n + a₁)) = false
      · have hy0 : (splitBits (n := n + a₁) (m := 1) y).2 = zeroStr 1 := by
          funext j; fin_cases j; simp only [splitBits_snd, zeroStr_apply]; exact hy
        have h01 : zeroStr 1 ≠ oneStr 1 := fun h => by have := congrFun h 0; simp at this
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          tensorState_apply, ket_apply, hy0, h01, ↓reduceIte, mul_one, mul_zero, add_zero]
        rw [hV_run]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ket_apply]
        let x₀ : BitString n := (splitBits (n := n) (m := a₁)
          (splitBits (n := n + a₁) (m := 1) y).1).1
        have hterm_zero : ∀ x : BitString n, x ≠ x₀ →
            (((Real.sqrt δ) ^ (n - weight x) * (Real.sqrt (1 - δ)) ^ (weight x) : ℝ) : ℂ) *
              (if y = Function.update (initBasis (a := a₁) x) (Fin.last (n + a₁))
                  (!exactWeightFn n 1 x) then 1 else 0) = 0 := by
          intro x hx
          have hne : y ≠ Function.update (initBasis (a := a₁) x) (Fin.last (n + a₁))
              (!exactWeightFn n 1 x) := by
            intro heq; apply hx; funext i
            have hi := congrFun heq ⟨i.1, by omega⟩
            have hneL : (⟨i.1, by omega⟩ : Fin N) ≠ Fin.last (n + a₁) := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_left i.2] at hi
            exact hi.symm
          rw [ite_eq_right hne, mul_zero]
        rw [Finset.sum_eq_single x₀ (fun x _ hx => hterm_zero x hx)
          (fun h => absurd (Finset.mem_univ _) h)]
        -- Compare both sides on `y` with `y (last) = false`:
        have hanc_eq : (∀ j : Fin a₁, y ⟨n + j.1, by omega⟩ = false) ↔
            (splitBits (n := n) (m := a₁) (splitBits (n := n + a₁) (m :=
              1) y).1).2 = zeroStr a₁ := by
          constructor
          · intro h; funext j; simp only [splitBits_snd, splitBits_fst, zeroStr_apply]
            exact h j
          · intro h j
            have hj := congrFun h j
            simp only [splitBits_snd, splitBits_fst, zeroStr_apply] at hj
            rwa [show (⟨n + j.1, by omega⟩ : Fin N) = Fin.castAdd 1 (Fin.natAdd n j) from
              Fin.ext rfl]
        have hy_eq_iff :
            (y = Function.update (initBasis (a := a₁) x₀) (Fin.last (n + a₁))
                (!exactWeightFn n 1 x₀)) ↔
              (exactWeightFn n 1 x₀ = true ∧
                (splitBits (n := n) (m := a₁) (splitBits (n := n + a₁) (m := 1) y).1).2 =
                  zeroStr a₁) := by
          rw [← hanc_eq]
          constructor
          · intro heq
            have hlast := congrFun heq (Fin.last (n + a₁))
            rw [hy, Function.update_self] at hlast
            have hex1 : exactWeightFn n 1 x₀ = true := by
              cases h : exactWeightFn n 1 x₀ <;> simp [h] at hlast ⊢
            refine ⟨hex1, fun j => ?_⟩
            have hj := congrFun heq ⟨n + j.1, by omega⟩
            have hneL : (⟨n + j.1, by omega⟩ : Fin N) ≠ Fin.last (n + a₁) := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [Function.update_of_ne hneL, initBasis_apply,
              dite_eq_right (by dsimp only; omega)] at hj
            exact hj
          · rintro ⟨hex1, hanc⟩
            funext q
            by_cases hqL : q = Fin.last (n + a₁)
            · subst hqL; simp [hy, hex1]
            · rw [Function.update_of_ne hqL, initBasis_apply]
              by_cases hqn : q.1 < n
              · simp only [hqn, ↓reduceDIte, x₀, splitBits_fst]; rfl
              · simp only [hqn, ↓reduceDIte]
                have hlt : q.1 - n < a₁ := by
                  have := q.2; have hne : q.1 ≠ n + a₁ := fun h => hqL (Fin.ext h); omega
                have hq' : q = ⟨n + (q.1 - n), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hq']; exact hanc ⟨q.1 - n, hlt⟩
        rw [if_congr hy_eq_iff rfl rfl]
        by_cases hcond : exactWeightFn n 1 x₀ = true ∧
            (splitBits (n := n) (m := a₁) (splitBits (n := n + a₁) (m := 1) y).1).2 = zeroStr a₁
        · rw [ite_eq_left hcond, mul_one]
          have hw1 : weight x₀ = 1 := exactWeightFn_eq_true_iff.mp hcond.1
          have hcoeff : (Real.sqrt δ) ^ (n - weight x₀) * (Real.sqrt (1 - δ)) ^ (weight x₀) =
              (1 / 2 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ := by
            rw [hw1, pow_one]
            have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
            have hpow_rt : Real.sqrt (δ ^ (n - 1)) = (Real.sqrt δ) ^ (n - 1) := by
              induction (n - 1) with
              | zero => simp
              | succ t ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
            have hlhs : Real.sqrt ((n : ℝ) * δ ^ (n - 1) * (1 - δ)) =
                Real.sqrt (n : ℝ) * ((Real.sqrt δ) ^ (n - 1) * Real.sqrt (1 - δ)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                hpow_rt, mul_assoc]
            rw [hlhs] at hδ_eq
            have := congrArg (fun t => t * (Real.sqrt (n : ℝ))⁻¹) hδ_eq
            field_simp [hsq_pos.ne'] at this ⊢
            linarith
          have hwState_val : (wState n).ofLp x₀ = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
            rw [wState_eq_smul_sum]
            simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
              smul_eq_mul, ket_apply]
            have hcard : #{i : Fin n | x₀ i = true} = 1 := hw1
            obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
            have hx0_eq : x₀ = basisVec i₀ := by
              funext j
              have hmem : j ∈ Finset.univ.filter (fun i : Fin n => x₀ i = true) ↔ j = i₀ := by
                rw [hi₀, Finset.mem_singleton]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              rw [basisVec_apply]
              cases hj : x₀ j <;> simp_all
            rw [Finset.sum_eq_single i₀]
            · simp [hx0_eq]
            · intro j _ hji
              have hne : x₀ ≠ basisVec j := by
                rw [hx0_eq]; intro h
                have : j = i₀ := by simpa [basisVec_apply] using congrFun h j
                exact hji this
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hcoeff]
          simp only [ψ₀, tensorState_apply, hcond.2, ket_apply, ↓reduceIte, mul_one]
          change _ = ((1 / 2 : ℝ) : ℂ) * (wState n).ofLp x₀
          rw [hwState_val]
          push_cast; ring
        · rw [ite_eq_right hcond, mul_zero]
          symm
          simp only [ψ₀, tensorState_apply, ket_apply]
          by_cases hanc : (splitBits (n := n) (m := a₁)
              (splitBits (n := n + a₁) (m := 1) y).1).2 = zeroStr a₁
          · have hnot1 : weight x₀ ≠ 1 := fun hw1 =>
              hcond ⟨exactWeightFn_eq_true_iff.mpr hw1, hanc⟩
            have hw0 : (wState n).ofLp x₀ = 0 := by
              rw [wState_eq_smul_sum]
              simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
                smul_eq_mul, ket_apply]
              have hsum0 : ∑ i : Fin n, (if x₀ = basisVec i then (1 : ℂ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                have hne : x₀ ≠ basisVec i := by
                  intro h; apply hnot1; rw [h, weight]
                  have : (Finset.univ.filter fun j : Fin n => basisVec i j = true) = {i} := by
                    ext j; simp [basisVec_apply]
                  rw [this, Finset.card_singleton]
                simp [hne]
              rw [hsum0, mul_zero]
            change ((1 / 2 : ℝ) : ℂ) * ((wState n).ofLp x₀ * _) = 0
            rw [hw0, zero_mul, mul_zero]
          · simp [hanc]
      · have hytrue : y (Fin.last (n + a₁)) = true := by
          cases h : y (Fin.last (n + a₁)) with
          | false => exact absurd h hy
          | true => rfl
        have hy1 : (splitBits (n := n + a₁) (m := 1) y).2 = oneStr 1 := by
          funext j; fin_cases j; simp only [splitBits_snd, oneStr_apply]; exact hytrue
        have h10 : oneStr 1 ≠ zeroStr 1 := fun h => by have := congrFun h 0; simp at this
        have hyj : y = joinBits (splitBits (n := n + a₁) (m := 1) y).1 (fun _ : Fin 1 => true) := by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · rw [hytrue, show Fin.last (n + a₁) = Fin.natAdd (n + a₁) 0 from rfl, joinBits_natAdd]
          · simp [show i.castSucc = Fin.castAdd 1 i from rfl]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          tensorState_apply, ket_apply, hy1, h10, ↓reduceIte, mul_zero, zero_add, mul_one,
          u1, ← hyj]
    have hcos_pi6 : Real.cos (Real.pi / (4 * (1 : ℕ) + 2)) = Real.sqrt 3 / 2 := by
      have : Real.pi / (4 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
      rw [this, Real.cos_pi_div_six]
    have hcos_pos : 0 < Real.cos (Real.pi / (4 * (1 : ℕ) + 2)) := by
      rw [hcos_pi6]; positivity
    have hu1_norm : ‖u1‖ = Real.cos (Real.pi / (4 * (1 : ℕ) + 2)) := by
      have h1 : ‖V.run (zeroStr N)‖ ^ 2 = 1 := by rw [LayeredCircuit.norm_run, one_pow]
      rw [hV_split, EuclideanSpace.norm_sq_eq] at h1
      have hsplit_z : ∀ z : Fin N → Bool,
          ‖((Real.sin (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
            tensorState u1 (ket (oneStr 1))).ofLp z‖ ^ 2 =
          ‖((Real.sin (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) •
            tensorState ψ₀ (ket (zeroStr 1))).ofLp z‖ ^ 2 +
          ‖(tensorState u1 (ket (oneStr 1))).ofLp z‖ ^ 2 := by
        intro z
        simp only [WithLp.ofLp_add, Pi.add_apply]
        by_cases h0 : (splitBits z).2 = zeroStr 1
        · have hne : (splitBits z).2 ≠ oneStr 1 := by
            rw [h0]; intro h; have := congrFun h 0; simp at this
          have hz1 : (tensorState u1 (ket (oneStr 1))).ofLp z = 0 := by
            simp [tensorState_apply, ket_apply, hne]
          rw [hz1, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
        · have hz0 : ((Real.sin (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) •
              tensorState ψ₀ (ket (zeroStr 1))).ofLp z = 0 := by
            simp [tensorState_apply, ket_apply, h0]
          rw [hz0, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
      simp_rw [hsplit_z] at h1
      rw [Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
        norm_smul, norm_tensorState, hψ₀_norm, norm_tensorState, norm_ket, norm_ket, mul_one,
        mul_one, Complex.norm_real, hsin_pi6, Real.norm_of_nonneg (by norm_num)] at h1
      have hsq : ‖u1‖ ^ 2 = Real.cos (Real.pi / (4 * (1 : ℕ) + 2)) ^ 2 := by
        rw [hcos_pi6]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [norm_nonneg u1, hcos_pos]
    let ψ₁ : Qubits (n + a₁) := ((Real.cos (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ)⁻¹) • u1
    have hψ₁_norm : ‖ψ₁‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcos_pos.le, hu1_norm,
        inv_mul_cancel₀ hcos_pos.ne']
    have hV_form : V.run (zeroStr N) =
        (Real.sin (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) • tensorState ψ₀ (ket (zeroStr 1)) +
          (Real.cos (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) • tensorState ψ₁ (ket (oneStr 1)) := by
      rw [hV_split]
      congr 1
      ext z
      simp only [tensorState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ψ₁]
      have hne : (Real.cos (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) ≠ 0 := by
        exact_mod_cast hcos_pos.ne'
      field_simp [hne]
    obtain ⟨CG, hCGB, hCGd, hCGg, hCGrun⟩ :=
      thm_flag_grover (fun _ h => h) gateSetInvClosed_QAC V hVB hψ₀_norm hψ₁_norm 1 hV_form
    have hN_eq : N = n + (a₁ + 1) := by dsimp only [N]; omega
    let eCast : Fin N ↪ Fin (n + (a₁ + 1)) := (finCongr hN_eq).toEmbedding
    let U : LayeredCircuit (n + (a₁ + 1)) := CG.mapWires eCast
    refine ⟨a₁ + 1, U, LayeredCircuit.isOver_mapWires eCast hCGB, ?_, ?_, ?_⟩
    · have hVd : V.depth ≤ dEX + 2 := by
        simp only [V, CRot, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires,
          singleLayer_depth]
        omega
      rw [LayeredCircuit.depth_mapWires]; omega
    · have hEXg : C_ex1.gateCount ≤ sEX n :=
        le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hEXs
      have hEXa : a₁ ≤ sEX n :=
        le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hEXs
      have hVg : V.gateCount ≤ sEX n + n + 1 := by
        simp only [V, CRot, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_mapWires,
          singleLayer_gateCount]
        omega
      rw [LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.gateCount_mapWires]
      dsimp only [sW]; omega
    · rw [preparesState_iff]
      have hUrun : U.run (zeroStr (n + (a₁ + 1))) =
          embedState eCast (zeroStr (n + (a₁ + 1))) (CG.run (zeroStr N)) := by
        have hk : ket (zeroStr (n + (a₁ + 1))) =
            embedState eCast (zeroStr (n + (a₁ + 1))) (ket (zeroStr N)) := by
          rw [embedState_ket]; congr 1; funext j
          obtain ⟨i, rfl⟩ : ∃ i, eCast i = j :=
            ⟨(finCongr hN_eq).symm j, (finCongr hN_eq).apply_symm_apply j⟩
          simp
        dsimp only [U]
        rw [LayeredCircuit.run_eq_eval_ket, hk, LayeredCircuit.eval_mapWires_embedState,
          LayeredCircuit.run_eq_eval_ket]
      rw [hUrun, hCGrun]
      ext z
      have hagree : AgreeOff eCast z (zeroStr (n + (a₁ + 1))) := fun j hj => by
        exfalso; exact hj ((finCongr hN_eq).symm j) ((finCongr hN_eq).apply_symm_apply j)
      rw [embedState_apply, ite_eq_left hagree]
      simp only [ψ₀, tensorState_apply, ket_apply]
      have h1 : (splitBits (n := n) (m := a₁) (splitBits (n := n + a₁) (m := 1) (z ∘ eCast)).1).1 =
          (splitBits (n := n) (m := a₁ + 1) z).1 := by
        funext i; simp only [splitBits_fst, Function.comp_apply, eCast, Equiv.coe_toEmbedding,
          finCongr_apply]; congr 1
      have hiff :
          ((splitBits (n := n) (m := a₁) (splitBits (n := n + a₁) (m := 1) (z ∘ eCast)).1).2 =
              zeroStr a₁ ∧
            (splitBits (n := n + a₁) (m := 1) (z ∘ eCast)).2 = zeroStr 1) ↔
          (splitBits (n := n) (m := a₁ + 1) z).2 = zeroStr (a₁ + 1) := by
        constructor
        · rintro ⟨ha, hb⟩; funext j
          rw [splitBits_snd, zeroStr_apply]
          by_cases hj : j.1 < a₁
          · have := congrFun ha ⟨j.1, hj⟩
            simp only [splitBits_snd, splitBits_fst, Function.comp_apply, eCast,
              Equiv.coe_toEmbedding, finCongr_apply, zeroStr_apply] at this
            convert this using 2; exact Fin.ext rfl
          · have hj' : j.1 = a₁ := by omega
            have := congrFun hb 0
            simp only [splitBits_snd, Function.comp_apply, eCast, Equiv.coe_toEmbedding,
              finCongr_apply, zeroStr_apply] at this
            convert this using 2; exact Fin.ext (by simp [hj'])
        · intro h
          constructor
          · funext j
            have := congrFun h ⟨j.1, by omega⟩
            simp only [splitBits_snd, splitBits_fst, Function.comp_apply, eCast,
              Equiv.coe_toEmbedding, finCongr_apply, zeroStr_apply] at this ⊢
            convert this using 2; exact Fin.ext rfl
          · funext j; fin_cases j
            have := congrFun h ⟨a₁, by omega⟩
            simp only [splitBits_snd, Function.comp_apply, eCast, Equiv.coe_toEmbedding,
              finCongr_apply, zeroStr_apply] at this ⊢
            convert this using 2; exact Fin.ext (by simp)
      rw [h1]
      by_cases hcond : (splitBits (n := n) (m := a₁ + 1) z).2 = zeroStr (a₁ + 1)
      · have hpair := hiff.mpr hcond
        simp [hcond, hpair.1, hpair.2]
      · have hnpair : ¬((splitBits (n := n) (m := a₁)
              (splitBits (n := n + a₁) (m := 1) (z ∘ eCast)).1).2 = zeroStr a₁ ∧
            (splitBits (n := n + a₁) (m := 1) (z ∘ eCast)).2 = zeroStr 1) :=
          fun hp => hcond (hiff.mp hp)
        by_cases ha : (splitBits (n := n) (m := a₁)
            (splitBits (n := n + a₁) (m := 1) (z ∘ eCast)).1).2 = zeroStr a₁
        · have hb : (splitBits (n := n + a₁) (m := 1) (z ∘ eCast)).2 ≠ zeroStr 1 :=
            fun h => hnpair ⟨ha, h⟩
          simp [hcond, ha, hb]
        · simp [hcond, ha]

/-- **Theorem `thm:exact_w`** (`arXiv:2601.03243`, §1):
exact preparation of the `n`-qubit $|W\rangle$ state in $\mathsf{QAC}^0$. -/
theorem thm_exact_w :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (a : ℕ) (U : LayeredCircuit (n + a)),
          U.IsOver QACGateSet ∧ U.depth ≤ d ∧ U.size ≤ s n ∧ PreparesState U (wState n) :=
  thm_exact_w_1

/-! ### The $W$ Test for Hamming Weight (`lem:w_test`, `cor:general_w_test`) -/

/-- **Lemma `lem:w_test`** (`arXiv:2601.03243`, §4.1):
there exist a constant depth `d` and a polynomially bounded size function `s(n)` such that for
every `n ≥ 1`, there is a `QAC` circuit `C` on `n + (n + a) + 1` qubits of depth `≤ d` and size
`≤ s n` satisfying, for every `x : BitString n` and `b : Bool`,
`C |x, 0^{n+a}, b⟩ = ((n - 2|x|)/n) |x, 0^{n+a}, b⟩ + √(1 - ((n - 2|x|)/n)^2) |x, φ_x, b ⊕ 1⟩`,
for a unit state `φ_x : Qubits (n + a)` orthogonal to `|0^{n+a}⟩`. -/
theorem lem_w_test :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (a : ℕ) (C : LayeredCircuit (n + (n + a) + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ s n ∧
          ∀ (x : BitString n) (b : Bool),
            ∃ φ : Qubits (n + a), ‖φ‖ = 1 ∧ φ.ofLp (zeroStr (n + a)) = 0 ∧
              C.run (Function.update (initBasis (a := n + a) x) (Fin.last (n + (n + a))) b) =
                ((((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ) : ℝ) : ℂ) •
                  ket (Function.update (initBasis (a := n + a) x) (Fin.last (n + (n + a))) b) +
                (Real.sqrt (1 - (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)) ^ 2) : ℂ) •
                  tensorState (tensorState (ket x) φ) (ket (fun _ : Fin 1 => !b)) := by
  obtain ⟨dW, sW, hsW_poly, hW⟩ := thm_exact_w_1
  let sTop (n : ℕ) : ℕ := 5 * sW n + 8 * n + 10
  have hsTop_poly : PolynomiallyBounded sTop :=
    (((PolynomiallyBounded.const 5).mul hsW_poly).add
      ((PolynomiallyBounded.const 8).mul PolynomiallyBounded.id)).add
      (PolynomiallyBounded.const 10)
  refine ⟨2 * dW + 6, sTop, hsTop_poly, fun n hn => ?_⟩
  obtain ⟨a, U, hUB, hUd, hUs, hUprep⟩ := hW n hn
  let N : ℕ := n + (n + a) + 1
  let eU : Fin (n + a) ↪ Fin N :=
    ⟨fun i => ⟨n + i.1, by dsimp only [N]; omega⟩,
     fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eOR : Fin ((n + a) + 1) ↪ Fin N :=
    ⟨fun i => ⟨n + i.1, by dsimp only [N]; omega⟩,
     fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eCZ (i : Fin n) : Fin 2 ↪ Fin N :=
    ⟨fun j => if j =
      0 then ⟨i.1, by dsimp only [N]; omega⟩ else ⟨n + i.1, by dsimp only [N]; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h
      fin_cases s₁ <;> fin_cases s₂
      · rfl
      · change i.1 = n + i.1 at hv; omega
      · change n + i.1 = i.1 at hv; omega
      · rfl⟩
  have hCZ_disj : ((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i j} hij =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun s₁ s₂ heq => by
        have hv := congrArg Fin.val heq
        fin_cases s₁ <;> fin_cases s₂
        · change i.1 = j.1 at hv; exact hij (Fin.ext hv)
        · change i.1 = n + j.1 at hv; omega
        · change n + i.1 = j.1 at hv; omega
        · change n + i.1 = n + j.1 at hv; exact hij (Fin.ext (by omega))) _ _
  let CU : LayeredCircuit N := U.mapWires eU
  let CCZ : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i))
      hCZ_disj
  let COR : LayeredCircuit N := (orCircuit (n + a)).mapWires eOR
  let C : LayeredCircuit N := ((CU.comp CCZ).comp CU.dagger).comp COR
  have hCZB : CCZ.IsOver QACGateSet :=
    LayeredCircuit.isOver_parallel _ hCZ_disj fun D hD => by
      rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
      exact LayeredCircuit.isOver_mapWires _ (czCircuit_isOver (fun _ h => h) 2)
  refine ⟨a, C,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_mapWires eU hUB) hCZB)
        (LayeredCircuit.isOver_dagger gateSetInvClosed_QAC (LayeredCircuit.isOver_mapWires eU hUB)))
      (LayeredCircuit.isOver_mapWires eOR (orCircuit_isOver (fun _ h => h) (n + a))), ?_, ?_, ?_⟩
  · have hCZd : CCZ.depth ≤ 3 :=
      LayeredCircuit.depth_parallel_le _ hCZ_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact czCircuit_depth_le 2
    simp only [C, CU, COR, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
      LayeredCircuit.depth_mapWires]
    linarith [orCircuit_depth_le (n + a)]
  · have hCZg : CCZ.gateCount ≤ 3 * n := by
      rw [LayeredCircuit.gateCount_parallel]
      calc (((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i)).map
              LayeredCircuit.gateCount).sum
          ≤ ((List.finRange n).map fun _ => 3).sum := by
            rw [List.map_map]; refine List.sum_le_sum fun _ _ => ?_
            simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
            exact czCircuit_gateCount_le 2
        _ = 3 * n := by simp [Nat.mul_comm]
    have hUg : U.gateCount ≤ sW n := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hUs
    have hUa : a ≤ sW n := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hUs
    rw [LayeredCircuit.size_eq_gateCount_add]
    simp only [C, CU, COR, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
      LayeredCircuit.gateCount_mapWires]
    dsimp only [sTop]
    linarith [orCircuit_gateCount_le (n + a)]
  · intro x b
    let x0 : Fin N → Bool := Function.update (initBasis (a := n + a) x) (Fin.last (n + (n + a))) b
    let Wx : Qubits n :=
      ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
        ∑ i : Fin n, (if x i then (-1 : ℂ) else 1) • ket (basisVec i)
    let α : ℝ := ((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hα_sq_le : α ^ 2 ≤ 1 := by
      have hw_le : (weight x : ℝ) ≤ (n : ℝ) := by exact_mod_cast weight_le_length x
      have hw_nn : (0 : ℝ) ≤ (weight x : ℝ) := Nat.cast_nonneg _
      have habs : |α| ≤ 1 := by
        dsimp only [α]
        rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos, abs_le]
        constructor <;> linarith
      have h0 : 0 ≤ |α| := abs_nonneg α
      nlinarith [sq_abs α]
    -- Inner product `⟨W, W_x⟩ = α` and `‖W_x‖ = 1`:
    have hWx_norm : ‖Wx‖ = 1 := by
      have hsq : ‖Wx‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hval : ∀ z : Fin n → Bool,
            ‖Wx.ofLp z‖ ^ 2 = if ∃ i : Fin n, z = basisVec i then (n : ℝ)⁻¹ else 0 := by
          intro z
          dsimp only [Wx]
          simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
            smul_eq_mul, ket_apply]
          by_cases hmem : ∃ i : Fin n, z = basisVec i
          · obtain ⟨i₀, rfl⟩ := hmem
            rw [ite_eq_left ⟨i₀, rfl⟩, Finset.sum_eq_single i₀]
            · simp only [↓reduceIte, mul_one]
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              have hpm : ‖if x i₀ = true then (-1 : ℂ) else 1‖ = 1 := by cases x i₀ <;> simp
              rw [hpm, mul_one, inv_pow, Real.sq_sqrt hn_pos.le]
            · intro j _ hji
              have hne : basisVec i₀ ≠ basisVec j := fun h => by
                have : j = i₀ := by simpa [basisVec_apply] using congrFun h j
                exact hji this
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hmem]
            have hsum0 : ∑ i : Fin n, (if x i = true then (-1 : ℂ) else 1) *
                (if z = basisVec i then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hne : z ≠ basisVec i := fun h => hmem ⟨i, h⟩
              simp [hne]
            rw [hsum0, mul_zero, norm_zero, zero_pow two_ne_zero]
        simp_rw [hval]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        have hcard : #(Finset.univ.filter fun z : Fin n → Bool => ∃ i : Fin n, z = basisVec i) =
            n := by
          refine (Finset.card_bij (fun z hz => (Finset.mem_filter.mp hz).2.choose)
            (fun _ _ => Finset.mem_univ _)
            (fun z₁ hz₁ z₂ hz₂ h => by
              have h1 := (Finset.mem_filter.mp hz₁).2.choose_spec
              have h2 := (Finset.mem_filter.mp hz₂).2.choose_spec
              rw [h1, h2, h])
            (fun i _ => by
              have hmem : basisVec i ∈ Finset.univ.filter
                  (fun z : Fin n → Bool => ∃ j : Fin n, z = basisVec j) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
              refine ⟨basisVec i, hmem, ?_⟩
              have hs := (Finset.mem_filter.mp hmem).2.choose_spec
              have heq : i = (Finset.mem_filter.mp hmem).2.choose := by
                simpa [basisVec_apply] using congrFun hs i
              exact heq.symm)).trans (Fintype.card_fin n)
        rw [hcard]
        exact mul_inv_cancel₀ hn_pos.ne'
      nlinarith [norm_nonneg Wx]
    have hinner_W_Wx : inner ℂ (wState n) Wx = (α : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hterm : ∀ z : Fin n → Bool,
          Wx.ofLp z * star ((wState n).ofLp z) =
            if h : ∃ i : Fin n, z = basisVec i then
              ((n : ℂ)⁻¹) * (if x h.choose then (-1 : ℂ) else 1)
            else 0 := by
        intro z
        by_cases hmem : ∃ i : Fin n, z = basisVec i
        · let i₀ : Fin n := hmem.choose
          have hi₀ : z = basisVec i₀ := hmem.choose_spec
          rw [dite_eq_left hmem]
          have hW_z : (wState n).ofLp z = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
            rw [wState_eq_smul_sum]
            simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
              smul_eq_mul, ket_apply]
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro j _ hji
              have hne : z ≠ basisVec j := fun h => by
                have : j = i₀ := by simpa [basisVec_apply] using congrFun (hi₀.symm.trans h) j
                exact hji this
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hWx_z : Wx.ofLp z =
              ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (if x i₀ then (-1 : ℂ) else 1) := by
            dsimp only [Wx]
            simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
              smul_eq_mul, ket_apply]
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro j _ hji
              have hne : z ≠ basisVec j := fun h => by
                have : j = i₀ := by simpa [basisVec_apply] using congrFun (hi₀.symm.trans h) j
                exact hji this
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hW_z, hWx_z]
          have hstar : star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
            rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
          rw [hstar, mul_right_comm, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le]
          rfl
        · rw [dite_eq_right hmem]
          have hW_z : (wState n).ofLp z = 0 := by
            rw [wState_eq_smul_sum]
            simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
              smul_eq_mul, ket_apply]
            have h0 : ∑ i : Fin n, (if z = basisVec i then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by simp [show z ≠ basisVec i from fun h => hmem ⟨i, h⟩]
            rw [h0, mul_zero]
          rw [hW_z, star_zero, mul_zero]
      simp_rw [Pi.star_apply, hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Fin n → Bool => ∃ i : Fin n, z = basisVec i)]
      have hzero : ∑ z ∈ Finset.univ.filter
            (fun z : Fin n → Bool => ¬∃ i : Fin n, z = basisVec i),
          (if h : ∃ i : Fin n, z = basisVec i then
            ((n : ℂ)⁻¹) * (if x h.choose then (-1 : ℂ) else 1) else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => dite_eq_right (Finset.mem_filter.mp hz).2
      rw [hzero, add_zero]
      have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∃ i : Fin n, z = basisVec i),
          (if h : ∃ i : Fin n, z = basisVec i then
            ((n : ℂ)⁻¹) * (if x h.choose then (-1 : ℂ) else 1) else 0) =
          ∑ i : Fin n, ((n : ℂ)⁻¹) * (if x i then (-1 : ℂ) else 1) := by
        refine Finset.sum_bij (fun z hz => (Finset.mem_filter.mp hz).2.choose)
          (fun _ _ => Finset.mem_univ _)
          (fun z₁ hz₁ z₂ hz₂ h => by
            rw [(Finset.mem_filter.mp hz₁).2.choose_spec,
              (Finset.mem_filter.mp hz₂).2.choose_spec, h])
          (fun i _ => by
            have hmem : basisVec i ∈ Finset.univ.filter
                (fun z : Fin n → Bool => ∃ j : Fin n, z = basisVec j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
            refine ⟨basisVec i, hmem, ?_⟩
            have hs := (Finset.mem_filter.mp hmem).2.choose_spec
            have heq : i = (Finset.mem_filter.mp hmem).2.choose := by
              simpa [basisVec_apply] using congrFun hs i
            exact heq.symm)
          (fun z hz => by simp [(Finset.mem_filter.mp hz).2])
      rw [hbij, ← Finset.mul_sum]
      have hsum_pm : (∑ i : Fin n, if x i = true then (-1 : ℂ) else 1) =
          ((n : ℂ) - 2 * (weight x : ℂ)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have h1 : #(Finset.univ.filter fun i : Fin n => x i = true) = weight x := rfl
        have h0 : #(Finset.univ.filter fun i : Fin n => ¬x i = true) = n - weight x := by
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i = true)
              (Finset.univ.filter fun i : Fin n => ¬x i = true) :=
            Finset.disjoint_filter.mpr fun _ _ ha hb => hb ha
          have hun : (Finset.univ.filter fun i : Fin n => x i = true) ∪
              (Finset.univ.filter fun i : Fin n => ¬x i = true) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          have hs := Finset.card_union_of_disjoint hdisj
          rw [hun, Finset.card_univ, Fintype.card_fin, h1] at hs; omega
        rw [h1, h0, Nat.cast_sub (weight_le_length x)]
        ring
      rw [hsum_pm]
      dsimp only [α]
      push_cast; rw [div_eq_inv_mul]
    -- Orthogonal decomposition `Wx = α • wState n + √(1 - α^2) • Wperp`:
    let rawPerp : Qubits n := Wx - (α : ℂ) • wState n
    have horth_raw : inner ℂ (wState n) rawPerp = 0 := by
      simp only [rawPerp, inner_sub_right, inner_smul_right, hinner_W_Wx,
        inner_self_eq_norm_sq_to_K, norm_wState hn]
      norm_num
    have hnorm_raw : ‖rawPerp‖ = Real.sqrt (1 - α ^ 2) := by
      have hsq : ‖rawPerp‖ ^ 2 = 1 - α ^ 2 := by
        have h1 : (‖rawPerp‖ ^ 2 : ℂ) = inner ℂ rawPerp rawPerp := by
          rw [inner_self_eq_norm_sq_to_K]; rfl
        have h2 : inner ℂ rawPerp rawPerp = ((1 - α ^ 2 : ℝ) : ℂ) := by
          have hWx_W : inner ℂ Wx (wState n) = (α : ℂ) := by
            rw [← inner_conj_symm, hinner_W_Wx, Complex.conj_ofReal]
          have h11 : inner ℂ Wx Wx = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hWx_norm]; simp
          have h12 : inner ℂ Wx ((α : ℂ) • wState n) = (α : ℂ) * (α : ℂ) := by
            rw [inner_smul_right, hWx_W]
          have h21 : inner ℂ ((α : ℂ) • wState n) Wx = (α : ℂ) * (α : ℂ) := by
            rw [inner_smul_left, Complex.conj_ofReal, hinner_W_Wx]
          have h22 : inner ℂ ((α : ℂ) • wState n) ((α : ℂ) • wState n) = (α : ℂ) * (α : ℂ) := by
            rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
              inner_self_eq_norm_sq_to_K, norm_wState hn]; simp
          dsimp only [rawPerp]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, h11, h12, h21, h22]
          push_cast; ring
        have h3 : ((‖rawPerp‖ ^ 2 : ℝ) : ℂ) = ((1 - α ^ 2 : ℝ) : ℂ) := by
          simpa using h1.trans h2
        exact Complex.ofReal_injective h3
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    -- Choose normalized `φ : Qubits (n + a)` orthogonal to `|0^{n+a}⟩`:
    let β : ℝ := Real.sqrt (1 - α ^ 2)
    let φ : Qubits (n + a) :=
      if β = 0 then ket (oneStr (n + a))
      else U.dagger.eval (tensorState (((β : ℂ)⁻¹) • rawPerp) (ket (zeroStr a)))
    have hφ_norm : ‖φ‖ = 1 := by
      dsimp only [φ]
      by_cases hβ0 : β = 0
      · simp [hβ0, norm_ket]
      · simp only [hβ0, ↓reduceIte]
        rw [LinearIsometryEquiv.norm_map, norm_tensorState, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm_raw, norm_ket, mul_one,
          inv_mul_cancel₀ hβ0]
    have hφ_zero : φ.ofLp (zeroStr (n + a)) = 0 := by
      dsimp only [φ]
      by_cases hβ0 : β = 0
      · simp only [hβ0, ↓reduceIte, ket_apply]
        have hne : zeroStr (n + a) ≠ oneStr (n + a) := fun h => by
          have := congrFun h ⟨0, by omega⟩; simp at this
        simp [hne]
      · simp only [hβ0, ↓reduceIte]
        have hinner_eq : inner ℂ (ket (zeroStr (n + a)))
            (U.dagger.eval (tensorState (((β : ℂ)⁻¹) • rawPerp) (ket (zeroStr a)))) =
            (U.dagger.eval (tensorState (((β : ℂ)⁻¹) • rawPerp) (ket (zeroStr a)))).ofLp
              (zeroStr (n + a)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Finset.sum_eq_single (zeroStr (n + a))]
          · simp [ket_apply]
          · intro y _ hy; simp [ket_apply, hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hinner_eq, (U.eval.inner_map_map _ _).symm, LayeredCircuit.eval_eval_dagger,
          ← LayeredCircuit.run_eq_eval_ket, preparesState_iff.mp hUprep]
        -- Inner product of tensor products: `⟨W, β⁻¹ • rawPerp⟩ * ⟨0^a, 0^a⟩ = 0`!
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        let eqv : (Fin (n + a) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) :=
          { toFun := splitBits, invFun := fun p => joinBits p.1 p.2,
            left_inv := joinBits_splitBits, right_inv := fun ⟨_, _⟩ => splitBits_joinBits _ _ }
        rw [Fintype.sum_equiv eqv _ (fun p =>
          ((((β : ℂ)⁻¹) • rawPerp).ofLp p.1 * (ket (zeroStr a)).ofLp p.2) *
            star ((wState n).ofLp p.1 * (ket (zeroStr a)).ofLp p.2))
          (fun z => by simp [eqv, tensorState_apply]), Fintype.sum_prod_type]
        have hfactor : ∑ u : Fin n → Bool, ∑ v : Fin a → Bool,
            ((((β : ℂ)⁻¹) • rawPerp).ofLp u * (ket (zeroStr a)).ofLp v) *
              star ((wState n).ofLp u * (ket (zeroStr a)).ofLp v) =
            (∑ u : Fin n → Bool, (((β : ℂ)⁻¹) • rawPerp).ofLp u * star ((wState n).ofLp u)) *
            (∑ v : Fin a → Bool, (ket (zeroStr a)).ofLp v * star ((ket (zeroStr a)).ofLp v)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_mul']; ring
        rw [hfactor]
        have hleft : (∑ u : Fin n → Bool,
            (((β : ℂ)⁻¹) • rawPerp).ofLp u * star ((wState n).ofLp u)) = 0 := by
          have := inner_smul_right (wState n) rawPerp ((β : ℂ)⁻¹)
          rw [horth_raw, mul_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
          simpa only [Pi.star_apply] using this
        rw [hleft, zero_mul]
    -- Show `U† (|W_x⟩ ⊗ |0^a⟩) = α |0^{n+a}⟩ + β |φ⟩`:
    have hUdag_Wx : U.dagger.eval (tensorState Wx (ket (zeroStr a))) =
        (α : ℂ) • ket (zeroStr (n + a)) + (β : ℂ) • φ := by
      have hdecomp : tensorState Wx (ket (zeroStr a)) =
          (α : ℂ) • tensorState (wState n) (ket (zeroStr a)) +
            tensorState rawPerp (ket (zeroStr a)) := by
        ext z; simp [rawPerp, tensorState_apply]; split_ifs <;> ring
      rw [hdecomp, map_add, map_smul, ← preparesState_iff.mp hUprep,
        LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_dagger_eval]
      congr 1
      dsimp only [φ]
      by_cases hβ0 : β = 0
      · have hraw0 : rawPerp = 0 := norm_eq_zero.mp (hnorm_raw.trans hβ0)
        have ht0 : tensorState rawPerp (ket (zeroStr a)) = 0 := by
          ext z; simp [hraw0, tensorState_apply]
        rw [hβ0, ht0, map_zero, Complex.ofReal_zero, zero_smul]
      · simp only [hβ0, ↓reduceIte]
        have hts : tensorState (((β : ℂ)⁻¹) • rawPerp) (ket (zeroStr a)) =
            ((β : ℂ)⁻¹) • tensorState rawPerp (ket (zeroStr a)) := by
          ext z; simp [tensorState_apply]
        rw [hts, map_smul, smul_smul]
        have hne : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0
        rw [mul_inv_cancel₀ hne, one_smul]
    -- Now trace `CU`, `CCZ`, `CU†`, `COR` on `ket x0`!
    have hcomp_x0 : x0 ∘ eU = zeroStr (n + a) := by
      funext i
      have hne : eU i ≠ Fin.last (n + (n + a)) := fun h => by
        have hv := congrArg Fin.val h; change n + i.1 = n + (n + a) at hv; omega
      have hge : ¬(eU i : ℕ) < n := by change ¬(n + i.1 < n); omega
      simp [x0, Function.update_of_ne hne, initBasis_apply, hge]
    have hCU : CU.eval (ket x0) = embedState eU x0 (tensorState (wState n) (ket (zeroStr a))) := by
      have hk : ket x0 = embedState eU x0 (ket (zeroStr (n + a))) := by
        rw [embedState_ket, ← hcomp_x0, glue_comp_of_agreeOff (AgreeOff.refl eU x0)]
      dsimp only [CU]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
        preparesState_iff.mp hUprep]
    have hCCZ_ket : ∀ (y : Fin N → Bool),
        CCZ.eval (ket y) =
          (∏ i : Fin n, if y ⟨i.1, by omega⟩ && y ⟨n + i.1, by omega⟩ then (-1 : ℂ) else 1) •
            ket y := by
      intro y
      dsimp only [CCZ]
      rw [LayeredCircuit.eval_parallel]
      have hlist : ∀ (L : List (Fin n)),
          (LayeredCircuit.concat (L.map fun i => (czCircuit 2).mapWires (eCZ i))).eval (ket y) =
            (L.map fun i =>
              if y ⟨i.1, by omega⟩ && y ⟨n + i.1, by omega⟩ then (-1 : ℂ) else 1).prod •
              ket y := by
        intro L
        induction L with
        | nil => simp
        | cons i L ih =>
          rw [List.map_cons, LayeredCircuit.concat_cons, LayeredCircuit.eval_comp]
          have hstep : ((czCircuit 2).mapWires (eCZ i)).eval (ket y) =
              (if y ⟨i.1, by omega⟩ && y ⟨n + i.1, by omega⟩ then (-1 : ℂ) else 1) • ket y := by
            have hk : ket y = embedState (eCZ i) y (ket (y ∘ eCZ i)) := by
              rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCZ i) y)]
            rw [hk, LayeredCircuit.eval_mapWires_embedState, czCircuit_eval_ket (by omega : 1 ≤ 2),
              map_smul, embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCZ i) y)]
            congr 1
            have hiff : (∀ j : Fin 2, (y ∘ eCZ i) j = true) ↔
                (y ⟨i.1, by omega⟩ && y ⟨n + i.1, by omega⟩) = true := by
              rw [Fin.forall_fin_two, Bool.and_eq_true]; rfl
            exact if_congr hiff rfl rfl
          rw [hstep, map_smul, ih, smul_smul, List.map_cons, List.prod_cons]
      rw [hlist (List.finRange n), Finset.prod_eq_multiset_prod]; rfl
    have hCCZ_W : CCZ.eval (CU.eval (ket x0)) =
        embedState eU x0 (tensorState Wx (ket (zeroStr a))) := by
      rw [hCU]
      conv_lhs => rw [embedState_eq_sum]
      rw [map_sum]
      conv_rhs => rw [embedState_eq_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, hCCZ_ket, smul_smul]
      by_cases hmem : ∃ i : Fin n, (splitBits (n := n) (m := a) u).1 = basisVec i
      · obtain ⟨i₀, hi₀⟩ := hmem
        have hprod : (∏ i : Fin n,
            if glue eU u x0 ⟨i.1, by omega⟩ && glue eU u x0 ⟨n + i.1, by omega⟩
            then (-1 : ℂ) else 1) = if x i₀ then (-1 : ℂ) else 1 := by
          rw [Finset.prod_eq_single i₀]
          · have he : (⟨n + i₀.1, by omega⟩ : Fin N) = eU (Fin.castAdd a i₀) := Fin.ext rfl
            have hnot : ∀ j : Fin (n + a), eU j ≠ ⟨i₀.1, by omega⟩ := fun j hj => by
              have hv := congrArg Fin.val hj; change n + j.1 = i₀.1 at hv; omega
            have hneL : (⟨i₀.1, by omega⟩ : Fin N) ≠ Fin.last (n + (n + a)) := fun h => by
              have hv := congrArg Fin.val h; change i₀.1 = n + (n + a) at hv; omega
            rw [he, glue_apply_emb, glue_of_not eU _ _ hnot]
            have hu1 : u (Fin.castAdd a i₀) = true := by
              simpa [splitBits_fst, basisVec_apply] using congrFun hi₀ i₀
            simp [x0, Function.update_of_ne hneL, initBasis_apply, i₀.2, hu1]
          · intro j _ hji
            have he : (⟨n + j.1, by omega⟩ : Fin N) = eU (Fin.castAdd a j) := Fin.ext rfl
            rw [he, glue_apply_emb]
            have hu0 : u (Fin.castAdd a j) = false := by
              simpa [splitBits_fst, basisVec_apply, hji] using congrFun hi₀ j
            simp [hu0]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hprod]
        congr 1
        simp only [tensorState_apply]
        have hW_val : (wState n).ofLp (splitBits u).1 = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
          rw [wState_eq_smul_sum]
          simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
            smul_eq_mul, ket_apply]
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hji
            have hne : (splitBits u).1 ≠ basisVec j := fun h => by
              have : j = i₀ := by simpa [basisVec_apply] using congrFun (hi₀.symm.trans h) j
              exact hji this
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hWx_val : Wx.ofLp (splitBits u).1 =
            ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (if x i₀ then (-1 : ℂ) else 1) := by
          dsimp only [Wx]
          simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
            smul_eq_mul, ket_apply]
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hji
            have hne : (splitBits u).1 ≠ basisVec j := fun h => by
              have : j = i₀ := by simpa [basisVec_apply] using congrFun (hi₀.symm.trans h) j
              exact hji this
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hW_val, hWx_val]; ring
      · have hW0 : (wState n).ofLp (splitBits u).1 = 0 := by
          rw [wState_eq_smul_sum]
          simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
            smul_eq_mul, ket_apply]
          have h0 : ∑ i : Fin n, (if (splitBits u).1 = basisVec i then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              simp [show (splitBits u).1 ≠ basisVec i from fun h => hmem ⟨i, h⟩]
          rw [h0, mul_zero]
        have hWx0 : Wx.ofLp (splitBits u).1 = 0 := by
          dsimp only [Wx]
          simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
            smul_eq_mul, ket_apply]
          have h0 : ∑ i : Fin n, (if x i = true then (-1 : ℂ) else 1) *
              (if (splitBits u).1 = basisVec i then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              simp [show (splitBits u).1 ≠ basisVec i from fun h => hmem ⟨i, h⟩]
          rw [h0, mul_zero]
        simp [tensorState_apply, hW0, hWx0]
    have hOR_step : ∀ u : Fin (n + a) → Bool,
        COR.eval (ket (glue eU u x0)) =
          ket (glue eU u (Function.update x0 (Fin.last (n + (n + a)))
            (b ^^ decide (u ≠ zeroStr (n + a))))) := by
      intro u
      let y := glue eU u x0
      have hcomp : y ∘ eOR = joinBits u (fun _ : Fin 1 => b) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hne : ∀ k : Fin (n + a), eU k ≠ eOR (Fin.last (n + a)) := fun k hk => by
            have hv := congrArg Fin.val hk; change n + k.1 = n + (n + a) at hv; omega
          have heq : eOR (Fin.last (n + a)) = Fin.last (n + (n + a)) := Fin.ext rfl
          simp only [Function.comp_apply, y]
          rw [glue_of_not eU _ _ hne, heq]
          simp only [x0, Function.update_self,
            show Fin.last (n + a) = Fin.natAdd (n + a) 0 from Fin.ext rfl, joinBits_natAdd]
        · have heq : eOR j.castSucc = eU j := Fin.ext rfl
          simp only [Function.comp_apply, y, heq, glue_apply_emb]
          rw [show j.castSucc = Fin.castAdd 1 j from rfl, joinBits_castAdd]
      have hk : ket y = embedState eOR y (ket (joinBits u (fun _ : Fin 1 => b))) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eOR y)]
      rw [show glue eU u x0 = y from rfl, hk]
      dsimp only [COR]
      rw [LayeredCircuit.eval_mapWires_embedState, orCircuit_eval_ket, embedState_ket]
      congr 1
      have hiff : (∃ i : Fin (n + a), joinBits u (fun _ : Fin 1 => b) i.castSucc = true) ↔
          u ≠ zeroStr (n + a) := by
        simp only [show ∀ i : Fin (n + a), i.castSucc = Fin.castAdd 1 i from fun _ => rfl,
          joinBits_castAdd, ne_eq, funext_iff, not_forall, Bool.not_eq_false, zeroStr_apply]
      funext j
      by_cases hj1 : j = Fin.last (n + (n + a))
      · subst hj1
        have heq : Fin.last (n + (n + a)) = eOR (Fin.last (n + a)) := Fin.ext rfl
        have hneU : ∀ k : Fin (n + a), eU k ≠ Fin.last (n + (n + a)) := fun k hk => by
          have hv := congrArg Fin.val hk; change n + k.1 = n + (n + a) at hv; omega
        rw [heq, glue_apply_emb, ← heq, glue_of_not eU _ _ hneU, Function.update_self,
          Function.update_self, show Fin.last (n + a) = Fin.natAdd (n + a) 0 from Fin.ext rfl,
          joinBits_natAdd, decide_eq_decide.mpr hiff]
      · by_cases hj2 : ∃ k : Fin (n + a), eU k = j
        · obtain ⟨k, rfl⟩ := hj2
          have heq : eU k = eOR k.castSucc := Fin.ext rfl
          have hne : k.castSucc ≠ Fin.last (n + a) := Fin.castSucc_ne_last k
          rw [heq, glue_apply_emb, Function.update_of_ne hne, ← heq, glue_apply_emb,
            show k.castSucc = Fin.castAdd 1 k from rfl, joinBits_castAdd]
        · have hnotOR : ∀ i : Fin (n + a + 1), eOR i ≠ j := fun i hi => by
            refine Fin.lastCases ?_ (fun k => ?_) i hi
            · intro h; apply hj1; rw [← h]; exact Fin.ext rfl
            · intro h; exact hj2 ⟨k, by rw [← h]; exact Fin.ext rfl⟩
          rw [glue_of_not eOR _ _ hnotOR, glue_of_not eU _ _ (forall_not_of_not_exists hj2),
            Function.update_of_ne hj1,
            show y j = x0 j from glue_of_not eU _ _ (forall_not_of_not_exists hj2)]
    refine ⟨φ, hφ_norm, hφ_zero, ?_⟩
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, LayeredCircuit.eval_comp]
    rw [show Function.update (initBasis (a := n + a) x) (Fin.last (n + (n + a))) b = x0 from rfl]
    rw [hCCZ_W, show CU.dagger = U.dagger.mapWires eU from LayeredCircuit.dagger_mapWires eU U,
      LayeredCircuit.eval_mapWires_embedState, hUdag_Wx, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul]
    congr 1
    · congr 1
      rw [embedState_ket, hOR_step]
      have hf : decide (zeroStr (n + a) ≠ zeroStr (n + a)) = false := by simp
      rw [hf, Bool.xor_false]
      congr 1; funext j
      by_cases hj : ∃ k : Fin (n + a), eU k = j
      · obtain ⟨k, rfl⟩ := hj
        rw [glue_apply_emb, zeroStr_apply]
        have := congrFun hcomp_x0 k
        simpa [Function.comp_apply] using this.symm
      · rw [glue_of_not eU _ _ (forall_not_of_not_exists hj)]
        by_cases hL : j = Fin.last (n + (n + a))
        · subst hL; simp [x0]
        · simp [Function.update_of_ne hL]
    · congr 1
      rw [embedState_eq_sum, map_sum]
      simp_rw [map_smul, hOR_step]
      ext z
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply, tensorState_apply]
      have hterm : ∀ u : Fin (n + a) → Bool,
          φ.ofLp u * (if z = glue eU u (Function.update x0 (Fin.last (n + (n + a)))
              (b ^^ decide (u ≠ zeroStr (n + a)))) then 1 else 0) =
          φ.ofLp u * (if z = glue eU u (Function.update x0 (Fin.last (n + (n + a))) (!b))
              then 1 else 0) := by
        intro u
        by_cases hu : u = zeroStr (n + a)
        · subst hu; rw [hφ_zero, zero_mul, zero_mul]
        · simp [hu]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (z ∘ eU)]
      · have hiff : z = glue eU (z ∘ eU) (Function.update x0 (Fin.last (n + (n + a))) (!b)) ↔
            (splitBits (n := n) (m := n + a) (splitBits (n := n + (n + a)) (m := 1) z).1).1 = x ∧
            (splitBits (n := n + (n + a)) (m := 1) z).2 = (fun _ : Fin 1 => !b) := by
          constructor
          · intro h
            constructor
            · funext i
              have hi := congrFun h ⟨i.1, by omega⟩
              have hnot : ∀ k : Fin (n + a), eU k ≠ ⟨i.1, by omega⟩ := fun k hk => by
                have := congrArg Fin.val hk; change n + k.1 = i.1 at this; omega
              have hneL : (⟨i.1, by omega⟩ : Fin N) ≠ Fin.last (n + (n + a)) := fun h' => by
                have := congrArg Fin.val h'; simp at this; omega
              rw [glue_of_not eU _ _ hnot, Function.update_of_ne hneL] at hi
              have hi' : z ⟨i.1, by omega⟩ = x i := by
                simpa [x0, Function.update_of_ne hneL, initBasis_apply, i.2] using hi
              rw [splitBits_fst, splitBits_fst]
              convert hi' using 2; exact Fin.ext rfl
            · funext i; fin_cases i
              have hL := congrFun h (Fin.last (n + (n + a)))
              have hnot : ∀ k : Fin (n + a), eU k ≠ Fin.last (n + (n + a)) := fun k hk => by
                have := congrArg Fin.val hk; change n + k.1 = n + (n + a) at this; omega
              rw [glue_of_not eU _ _ hnot, Function.update_self] at hL
              rw [splitBits_snd]
              convert hL using 2; exact Fin.ext rfl
          · rintro ⟨hx, hb⟩
            funext q
            by_cases hq1 : q.1 < n
            · have hnot : ∀ k : Fin (n + a), eU k ≠ q := fun k hk => by
                have := congrArg Fin.val hk; change n + k.1 = q.1 at this; omega
              have hneL : q ≠ Fin.last (n + (n + a)) := fun h' => by
                have := congrArg Fin.val h'; simp at this; omega
              rw [glue_of_not eU _ _ hnot, Function.update_of_ne hneL]
              have hxi := congrFun hx ⟨q.1, hq1⟩
              simp only [splitBits_fst] at hxi
              simpa [x0, Function.update_of_ne hneL, initBasis_apply, hq1] using hxi
            · by_cases hq2 : q.1 < n + (n + a)
              · have heU_apply : ∀ k : Fin (n + a),
                    eU k = ⟨n + k.1, by dsimp only [N]; omega⟩ := fun _ => rfl
                have he : q = eU ⟨q.1 - n, by omega⟩ :=
                  Fin.ext (by rw [heU_apply]; dsimp only; omega)
                rw [he, glue_apply_emb]; rfl
              · have hL : q = Fin.last (n + (n + a)) := Fin.ext (by simp; omega)
                subst hL
                have hnot : ∀ k : Fin (n + a), eU k ≠ Fin.last (n + (n + a)) := fun k hk => by
                  have := congrArg Fin.val hk; change n + k.1 = n + (n + a) at this; omega
                rw [glue_of_not eU _ _ hnot, Function.update_self]
                have h0 := congrFun hb 0
                simp only [splitBits_snd] at h0
                convert h0 using 2; exact Fin.ext rfl
        rw [if_congr hiff rfl rfl]
        have hcomp_eq : z ∘ eU =
            (splitBits (n := n) (m := n + a) (splitBits (n := n + (n + a)) (m := 1) z).1).2 := by
          funext i; simp only [Function.comp_apply, eU, splitBits_snd, splitBits_fst]; rfl
        rw [hcomp_eq]
        by_cases h1 : (splitBits (n := n) (m := n + a)
              (splitBits (n := n + (n + a)) (m := 1) z).1).1 = x <;>
          by_cases h2 : (splitBits (n := n + (n + a)) (m := 1) z).2 = (fun _ : Fin 1 => !b) <;>
          simp [h1, h2]
      · intro u _ hu
        have hne : z ≠ glue eU u (Function.update x0 (Fin.last (n + (n + a))) (!b)) := by
          intro heq; apply hu; funext k
          have := congrFun heq (eU k); rw [glue_apply_emb] at this; exact this.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Corollary `cor:general_w_test`** (`arXiv:2601.03243`, §4.1):
for every `n ≥ 1` and `0 ≤ k ≤ n`, there is a constant-depth polynomial-size `QAC` circuit
weakly deciding `EX_k` with perfect completeness and exact acceptance probability
`1 - ((k - |x|) / n)^2` (hence rejection probability `((k - |x|) / n)^2 ≥ 1 / n^2` whenever
`|x| ≠ k`). -/
theorem cor_general_w_test :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (n k : ℕ), 1 ≤ n → k ≤ n →
        ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ s n ∧
          (∀ x : BitString n, exactWeightFn n k x = true → acceptProb C x = 1) ∧
          (∀ x : BitString n, acceptProb C x =
            1 - (((k : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2) ∧
          (∀ x : BitString n, exactWeightFn n k x = false →
            1 / (n : ℝ) ^ 2 ≤ measureProb (C.run (initBasis x)) (lastQubitEvent n a false)) := by
  obtain ⟨dW, sW, hsW_poly, hW⟩ := lem_w_test
  let s2 (n : ℕ) : ℕ := sW (2 * n) + n + 4
  have hs2_poly : PolynomiallyBounded s2 :=
    ((hsW_poly.comp ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id)).add
      PolynomiallyBounded.id).add (PolynomiallyBounded.const 4)
  refine ⟨dW + 1, s2, hs2_poly, fun n k hn hkn => ?_⟩
  obtain ⟨a, Cw, hCwB, hCwd, hCws, hCwrun⟩ := hW (2 * n) (by omega)
  let aTot : ℕ := n + (2 * n + a)
  let N : ℕ := n + aTot + 1
  have hNeq : 2 * n + (2 * n + a) + 1 = N := by dsimp only [N, aTot]; omega
  let ePad : Fin n ↪ Fin N :=
    ⟨fun i => ⟨n + i.1, by dsimp only [N, aTot]; omega⟩,
     fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let Cpad : LayeredCircuit N :=
    (singleLayer fun i : Fin n => if i.1 < n - k then Gate.not else 1).mapWires ePad
  let eW : Fin (2 * n + (2 * n + a) + 1) ↪ Fin N := (finCongr hNeq).toEmbedding
  let C : LayeredCircuit N := Cpad.comp (Cw.mapWires eW)
  have hexact : ∀ x : BitString n,
      acceptProb C x = 1 - (((k : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2 := by
    intro x
    let y : BitString (2 * n) := fun i =>
      if h1 : i.1 < n then x ⟨i.1, h1⟩ else decide (i.1 - n < n - k)
    have hwy : weight y = weight x + (n - k) := by
      rw [weight, weight]
      let S1 := Finset.univ.filter fun i : Fin (2 * n) => i.1 < n ∧ y i = true
      let S2 := Finset.univ.filter fun i : Fin (2 * n) => ¬(i.1 < n) ∧ y i = true
      have hun : (Finset.univ.filter fun i : Fin (2 * n) => y i = true) = S1 ∪ S2 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
        tauto
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      rw [hun, Finset.card_union_of_disjoint hdisj]
      have h1 : #S1 = #{i : Fin n | x i = true} :=
        Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
          (fun i hi => by
            have h := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [y, h.1] using h.2)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, by
            simp [y, j.2, (Finset.mem_filter.mp hj).2]⟩, Fin.ext rfl⟩)
      have h2 : #S2 = n - k :=
        (Finset.card_bij (fun i hi => (⟨i.1 - n, by
            have h := (Finset.mem_filter.mp hi).2
            have h2' := h.2; simp only [y, h.1, ↓reduceDIte, decide_eq_true_eq] at h2'
            exact h2'⟩ : Fin (n - k)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => Fin.ext (by
            have ha1 := (Finset.mem_filter.mp ha).2.1
            have hb1 := (Finset.mem_filter.mp hb).2.1
            have := congrArg Fin.val h; dsimp at this; omega))
          (fun j _ => ⟨⟨n + j.1, by have := j.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by
              have hnot : ¬(n + j.1 < n) := by omega
              simp [y, hnot, j.2]⟩, Fin.ext (by dsimp; omega)⟩)).trans
          (Fintype.card_fin (n - k))
      rw [h1, h2]
    have hCpad : Cpad.eval (ket (initBasis (a := aTot) x)) =
        ket (initBasis (a := 2 * n + a) y ∘ (finCongr hNeq).symm) := by
      have hePad_apply : ∀ i : Fin n,
          ePad i = ⟨n + i.1, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
      have hcomp : initBasis (a := aTot) x ∘ ePad = zeroStr n := by
        funext i
        rw [Function.comp_apply, hePad_apply, initBasis_apply, zeroStr_apply,
          dite_eq_right (by dsimp only; omega)]
      have hk : ket (initBasis (a := aTot) x) =
          embedState ePad (initBasis (a := aTot) x) (ket (zeroStr n)) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl ePad _)]
      rw [hk]
      dsimp only [Cpad]
      rw [LayeredCircuit.eval_mapWires_embedState]
      have hsingle : (singleLayer fun i : Fin n =>
            if i.1 < n - k then Gate.not else 1).eval (ket (zeroStr n)) =
          ket (fun i : Fin n => decide (i.1 < n - k)) := by
        ext z
        rw [singleLayer_eval_ket_apply, ket_apply]
        have hprod : (∏ i : Fin n,
              ((if i.1 < n - k then Gate.not else 1 : Gate 1) :
                Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z i) (fun _ => zeroStr n i)) =
            ∏ i : Fin n, if z i = decide (i.1 < n - k) then (1 : ℂ) else 0 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i.1 < n - k
          · simp only [hi, ↓reduceIte, decide_true, zeroStr_apply, Gate.not, Gate.ofInvolutive,
              Gate.ofPerm_apply]
            change (if (fun _ : Fin 1 => z i) = (fun _ : Fin 1 => true) then (1 : ℂ) else 0) = _
            refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
          · simp only [hi, ↓reduceIte, decide_false, zeroStr_apply]
            change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z i) (fun _ => false) = _
            rw [Matrix.one_apply]
            refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
        rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        by_cases hz : z = fun i : Fin n => decide (i.1 < n - k)
        · subst hz; simp
        · rw [ite_eq_right hz]
          have hne : #(Finset.univ.filter fun i : Fin n => ¬z i = decide (i.1 < n - k)) ≠ 0 := by
            rw [Finset.card_ne_zero]
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
            apply hz; funext i
            simpa using Finset.eq_empty_iff_forall_notMem.mp h i
          exact zero_pow hne
      rw [hsingle, embedState_ket]
      congr 1; funext q
      by_cases hq1 : q.1 < n
      · have hnot : ∀ i : Fin n, ePad i ≠ q := fun i hi => by
          have := congrArg Fin.val hi; change n + i.1 = q.1 at this; omega
        rw [glue_of_not ePad _ _ hnot]
        simp [initBasis_apply, hq1, y, show q.1 < 2 * n by omega]
      · by_cases hq2 : q.1 < 2 * n
        · have he : q = ePad ⟨q.1 - n, by omega⟩ :=
            Fin.ext (by rw [hePad_apply]; dsimp only; omega)
          conv_lhs => rw [he]
          rw [glue_apply_emb, Function.comp_apply, initBasis_apply]
          have hv : ((finCongr hNeq).symm q : ℕ) = q.1 := rfl
          rw [dite_eq_left (by rw [hv]; exact hq2)]
          dsimp only [y]
          rw [dite_eq_right (by rw [hv]; exact hq1)]
          simp only [hv]
        · have hnot : ∀ i : Fin n, ePad i ≠ q := fun i hi => by
            have := congrArg Fin.val hi; change n + i.1 = q.1 at this; omega
          rw [glue_of_not ePad _ _ hnot]
          simp [initBasis_apply, hq1, hq2]
    obtain ⟨φ, hφ_norm, _, hCw_y⟩ := hCwrun y false
    have hinit_f : Function.update (initBasis (a := 2 * n + a) y)
        (Fin.last (2 * n + (2 * n + a))) false = initBasis (a := 2 * n + a) y := by
      funext q; by_cases hq : q = Fin.last _ <;> simp [hq, initBasis_apply, Function.update_of_ne]
    rw [hinit_f, Bool.not_false] at hCw_y
    have hrun_C : C.run (initBasis x) =
        embedState eW (zeroStr N) (Cw.run (initBasis y)) := by
      rw [LayeredCircuit.run_eq_eval_ket]
      dsimp only [C]
      rw [LayeredCircuit.eval_comp, hCpad]
      have hk : ket (initBasis (a := 2 * n + a) y ∘ (finCongr hNeq).symm) =
          embedState eW (zeroStr N) (ket (initBasis (a := 2 * n + a) y)) := by
        rw [embedState_ket]; congr 1; funext q
        have hmem : ∃ i, eW i = q := ⟨(finCongr hNeq).symm q, by simp [eW]⟩
        obtain ⟨i, rfl⟩ := hmem
        rw [glue_apply_emb]; simp [eW]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
    have hα_eq : ((2 * n : ℕ) - 2 * (weight y : ℝ)) / ((2 * n : ℕ) : ℝ) =
        ((k : ℝ) - (weight x : ℝ)) / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [hwy, Nat.cast_add, Nat.cast_sub hkn]
      push_cast; field_simp [hn_ne]; ring
    rw [acceptProb_eq_measureProb, hrun_C, hCw_y, hα_eq]
    let α : ℝ := ((k : ℝ) - (weight x : ℝ)) / (n : ℝ)
    have hα_sq_le : α ^ 2 ≤ 1 := by
      have hw_le : (weight x : ℝ) ≤ (n : ℝ) := by exact_mod_cast weight_le_length x
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have habs : |α| ≤ 1 := by
        dsimp only [α]; rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos, abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (weight x), Nat.cast_nonneg (α := ℝ) k]
      have h0 : 0 ≤ |α| := abs_nonneg α
      nlinarith [sq_abs α]
    rw [measureProb]
    have hsum : (∑ z ∈ lastQubitEvent n aTot true,
        ‖(embedState eW (zeroStr N) ((α : ℂ) • ket (initBasis (a := 2 * n + a) y) +
          (Real.sqrt (1 - α ^ 2) : ℂ) •
            tensorState (tensorState (ket y) φ) (ket (fun _ : Fin 1 => true)))).ofLp z‖ ^ 2) =
        ∑ w ∈ lastQubitEvent (2 * n) (2 * n + a) true,
          ‖((α : ℂ) • ket (initBasis (a := 2 * n + a) y) +
            (Real.sqrt (1 - α ^ 2) : ℂ) •
              tensorState (tensorState (ket y) φ) (ket (fun _ : Fin 1 => true))).ofLp w‖ ^ 2 :=
      Finset.sum_bij (fun (z : Fin N → Bool) (_ : z ∈ lastQubitEvent n aTot true) => z ∘ eW)
        (fun z hz => by
          simp only [mem_lastQubitEvent_iff] at hz ⊢
          have heL : eW (Fin.last (2 * n + (2 * n + a))) = Fin.last (n + aTot) :=
            Fin.ext (by simp [eW, aTot])
          simpa [Function.comp_apply, heL] using hz)
        (fun z₁ _ z₂ _ h => funext fun q => by
          have := congrFun h ((finCongr hNeq).symm q)
          simpa [Function.comp_apply, eW] using this)
        (fun w hw => ⟨w ∘ (finCongr hNeq).symm, by
            simp only [mem_lastQubitEvent_iff] at hw ⊢
            have heL : (finCongr hNeq).symm (Fin.last (n + aTot)) =
                Fin.last (2 * n + (2 * n + a)) := Fin.ext (by simp [aTot])
            simpa [Function.comp_apply, heL] using hw,
          funext fun i => by simp [Function.comp_apply, eW]⟩)
        (fun z _ => by
          have hagree : AgreeOff eW z (zeroStr N) := fun j hj => by
            exfalso; exact hj ((finCongr hNeq).symm j) (by simp [eW])
          rw [embedState_apply, ite_eq_left hagree])
    rw [hsum]
    have hterm : ∀ w ∈ lastQubitEvent (2 * n) (2 * n + a) true,
        ‖((α : ℂ) • ket (initBasis (a := 2 * n + a) y) +
          (Real.sqrt (1 - α ^ 2) : ℂ) •
            tensorState (tensorState (ket y) φ) (ket (fun _ : Fin 1 => true))).ofLp w‖ ^ 2 =
        (1 - α ^ 2) * ‖(tensorState (ket y) φ).ofLp (splitBits w).1‖ ^ 2 := by
      intro w hw
      have hwT : w (Fin.last (2 * n + (2 * n + a))) = true := (Finset.mem_filter.mp hw).2
      have hne_init : w ≠ initBasis (a := 2 * n + a) y := fun h => by
        have := congrFun h (Fin.last (2 * n + (2 * n + a)))
        rw [hwT, initBasis_apply, dite_eq_right (by simp)] at this
        simp at this
      have hlast : (splitBits (n := 2 * n + (2 * n + a)) (m :=
        1) w).2 = (fun _ : Fin 1 => true) := by
        funext i; fin_cases i; exact hwT
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply, hne_init, ↓reduceIte, mul_zero, zero_add, tensorState_apply, hlast, mul_one,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith : 0 ≤ 1 - α ^ 2)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_norm : ∑ w ∈ lastQubitEvent (2 * n) (2 * n + a) true,
        ‖(tensorState (ket y) φ).ofLp (splitBits w).1‖ ^ 2 = 1 := by
      have hbij : ∑ w ∈ lastQubitEvent (2 * n) (2 * n + a) true,
          ‖(tensorState (ket y) φ).ofLp (splitBits w).1‖ ^ 2 =
          ∑ u : Fin (2 * n + (2 * n + a)) → Bool, ‖(tensorState (ket y) φ).ofLp u‖ ^ 2 :=
        Finset.sum_bij (fun w _ => (splitBits w).1)
          (fun _ _ => Finset.mem_univ _)
          (fun w₁ hw₁ w₂ hw₂ h => funext fun q => by
            refine Fin.lastCases ?_ (fun i => ?_) q
            · rw [(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2]
            · simpa [splitBits_fst, show i.castSucc = Fin.castAdd 1 i from rfl] using congrFun h i)
          (fun u _ => ⟨joinBits u (fun _ : Fin 1 => true),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [show Fin.last (2 * n + (2 * n + a)) =
                Fin.natAdd (2 * n + (2 * n + a)) 0 from rfl, joinBits_natAdd]⟩,
            by simp⟩)
          (fun _ _ => rfl)
      rw [hbij, ← EuclideanSpace.norm_sq_eq, norm_tensorState, norm_ket, hφ_norm]; norm_num
    rw [hsum_norm, mul_one]
  refine ⟨aTot, C,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_mapWires ePad (singleLayer_isOver _ fun _ => single_mem_QACGateSet _))
      (LayeredCircuit.isOver_mapWires eW hCwB), ?_, ?_, ?_, hexact, ?_⟩
  · simp only [C, Cpad, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires, singleLayer_depth]
    omega
  · rw [LayeredCircuit.size_eq_gateCount_add] at hCws ⊢
    simp only [C, Cpad, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_mapWires,
      singleLayer_gateCount]
    dsimp only [s2, aTot] at hCws ⊢; omega
  · intro x hx
    rw [hexact x, exactWeightFn_eq_true_iff.mp hx]; norm_num
  · intro x hx
    rw [rejectProb_eq_one_sub_acceptProb, hexact x]
    have hne : weight x ≠ k := fun hw => by
      have := exactWeightFn_eq_true_iff.mpr hw; simp [this] at hx
    have h1 : (1 : ℝ) ≤ |((k : ℝ) - (weight x : ℝ))| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (1 : ℝ) ≤ (k : ℝ) - (weight x : ℝ) := by
          have : weight x + 1 ≤ k := hlt; exact_mod_cast (by omega : 1 ≤ (k : ℤ) - weight x)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (1 : ℝ) ≤ (weight x : ℝ) - (k : ℝ) := by
          have : k + 1 ≤ weight x := hgt; exact_mod_cast (by omega : 1 ≤ (weight x : ℤ) - k)
        rw [abs_of_neg (by linarith)]; linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : (1 : ℝ) ≤ ((k : ℝ) - (weight x : ℝ)) ^ 2 := by
      nlinarith [sq_abs ((k : ℝ) - weight x)]
    have hdiv : 1 / (n : ℝ) ^ 2 ≤ (((k : ℝ) - (weight x : ℝ)) / (n : ℝ)) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hsq (by positivity)
    linarith

end Papers.arxiv_2601_03243
