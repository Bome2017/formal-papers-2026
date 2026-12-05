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

public import Papers.arxiv_2601_03243.CopyLift
public import Papers.arxiv_2601_03243.TruncParallelRep
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Copy Complexity Corollaries and Probabilistic Parity in $\mathsf{QAC}^0$

Proves Corollary `cor:parallel_rep_trunc` of `arXiv:2601.03243` (§C.1).

## Main results

* `Papers.arxiv_2601_03243.cor_parallel_rep_trunc_single`: single-copy weak `EX_k` tester with
  completeness `1 - exp(-L - log₂ n - 4)` and rejection probability `≥ min (L / (8 n)) (1 / 4)`.
* `Papers.arxiv_2601_03243.cor_parallel_rep_trunc_amp`: parametric amplification to `EX_k` with
  `n / polylog(n)` copies and error `≤ exp(-T)`.
* `Papers.arxiv_2601_03243.cor_parallel_rep_trunc`: Corollary `cor:parallel_rep_trunc`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Elementary Growth and Exponential Helpers -/

/-- Any constant times `((Nat.log 2 n + 1)^d)^4` is eventually bounded by `n`. -/
private theorem polylog_pow_four_le_eventually (K d : ℕ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → (K : ℝ) * ((Nat.log 2 n + 1 : ℝ) ^ d) ^ 4 ≤ (n : ℝ) := by
  let K' : ℕ := max K 1
  let d' : ℕ := 4 * d
  let C : ℕ := K' * 2 ^ d' * 8 ^ (d' + 1) * (d' + 1).factorial + 2
  refine ⟨max 4 (2 ^ C), le_max_left _ _, fun n hn => ?_⟩
  have h2C : 2 ^ C ≤ n := le_trans (le_max_right _ _) hn
  have hm_ge : C ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h2C
  have hpow_le : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  let m : ℕ := Nat.log 2 n
  have hm_pos : 1 ≤ m := by dsimp only [m, C] at hm_ge ⊢; omega
  have hK_le : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_left K 1
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (show 0 < K' by omega)
  have hm1_le : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    linarith
  have hpow4 : ((m + 1 : ℝ) ^ d) ^ 4 = (m + 1 : ℝ) ^ d' := by
    rw [← pow_mul]; dsimp only [d']; ring_nf
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hm_div_C : (1 : ℝ) ≤ (m : ℝ) / (C : ℝ) := by
    rw [one_le_div hC_pos]; exact_mod_cast hm_ge
  have hfac_bound : (((m : ℝ) / 8) ^ (d' + 1)) / ((d' + 1).factorial : ℝ) ≤
      Real.exp ((m : ℝ) / 8) :=
    Real.pow_div_factorial_le_exp ((m : ℝ) / 8) (by positivity) (d' + 1)
  have hcoeff_le : (K' : ℝ) * (2 : ℝ) ^ d' * (8 : ℝ) ^ (d' + 1) * ((d' + 1).factorial : ℝ) ≤
      (C : ℝ) := by
    have : K' * 2 ^ d' * 8 ^ (d' + 1) * (d' + 1).factorial ≤ C := by dsimp only [C]; omega
    exact_mod_cast this
  have hstep1 : (K : ℝ) * ((m + 1 : ℝ) ^ d) ^ 4 ≤ Real.exp ((m : ℝ) / 8) := by
    rw [hpow4]
    have h1 : (K : ℝ) * (m + 1 : ℝ) ^ d' ≤ (K' : ℝ) * (2 * (m : ℝ)) ^ d' :=
      mul_le_mul hK_le (pow_le_pow_left₀ (by positivity) hm1_le d') (by positivity) hK'_pos.le
    have h2 : (K' : ℝ) * (2 * (m : ℝ)) ^ d' ≤
        (K' : ℝ) * (2 * (m : ℝ)) ^ d' * ((m : ℝ) / (C : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hm_div_C
    have h3 : (K' : ℝ) * (2 * (m : ℝ)) ^ d' * ((m : ℝ) / (C : ℝ)) =
        (((K' : ℝ) * (2 : ℝ) ^ d' * (8 : ℝ) ^ (d' + 1) * ((d' + 1).factorial : ℝ)) / (C : ℝ)) *
          ((((m : ℝ) / 8) ^ (d' + 1)) / ((d' + 1).factorial : ℝ)) := by
      have hfac_ne : ((d' + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [mul_pow, div_pow, pow_succ (m : ℝ), pow_succ (8 : ℝ)]
      field_simp [hC_pos.ne', hfac_ne]
    have hrat : ((K' : ℝ) * (2 : ℝ) ^ d' * (8 : ℝ) ^ (d' + 1) * ((d' + 1).factorial : ℝ)) /
        (C : ℝ) ≤ 1 := (div_le_one hC_pos).mpr hcoeff_le
    calc (K : ℝ) * (m + 1 : ℝ) ^ d'
        ≤ (K' : ℝ) * (2 * (m : ℝ)) ^ d' := h1
      _ ≤ (K' : ℝ) * (2 * (m : ℝ)) ^ d' * ((m : ℝ) / (C : ℝ)) := h2
      _ = (((K' : ℝ) * (2 : ℝ) ^ d' * (8 : ℝ) ^ (d' + 1) * ((d' + 1).factorial : ℝ)) / (C : ℝ)) *
            ((((m : ℝ) / 8) ^ (d' + 1)) / ((d' + 1).factorial : ℝ)) := h3
      _ ≤ 1 * Real.exp ((m : ℝ) / 8) :=
            mul_le_mul hrat hfac_bound (by positivity) (by norm_num)
      _ = Real.exp ((m : ℝ) / 8) := one_mul _
  have hexp_le : Real.exp ((m : ℝ) / 8) ≤ (2 : ℝ) ^ m := by
    have he1 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 / 8 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h3 : Real.exp (1 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hpow : Real.exp ((m : ℝ) / 8) = (Real.exp (1 / 8 : ℝ)) ^ m := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he1 m
  have h2m_le : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hpow_le
  exact hstep1.trans (hexp_le.trans h2m_le)

/-- `Real.exp (-t) ≤ 2 ^ (-t)` for `t ≥ 0`. -/
theorem exp_neg_le_two_rpow_neg {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ (2 : ℝ) ^ (-t) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- `Nat.log 2 n` is polynomially bounded (in fact `≤ n`). -/
private theorem poly_log_add_one_pow (c : ℕ) :
    PolynomiallyBounded (fun n => (Nat.log 2 n + 1) ^ c) :=
  ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow c).mono
    (Filter.Eventually.of_forall fun n =>
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_le_self 2 n) 1) c)

/-! ### Part 1: Single-Copy Weak `EX_k` Tester (`cor:parallel_rep_trunc`, Part 1) -/

/-- Single-copy weak `EX_k` tester obtained by padding `x : BitString n` with `n - k` ones and `k`
zeros to length `2 n` and invoking `parallel_rep_trunc_exp`. -/
theorem cor_parallel_rep_trunc_single (c : ℕ) (hc : 1 ≤ c) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (n k : ℕ), 1 ≤ n → k ≤ n →
        let L := (Nat.log 2 n + 1) ^ c
        ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ D ∧ C.size ≤ s n ∧
          ∀ x : BitString n,
            (weight x = k →
              1 - Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 4) ≤ acceptProb C x) ∧
            (weight x ≠ k →
              min ((L : ℝ) / (8 * (n : ℝ))) (1 / 4) ≤ 1 - acceptProb C x) := by
  obtain ⟨D0, s0, hs0_poly, hrun⟩ := parallel_rep_trunc_exp c hc
  let sTop (n : ℕ) : ℕ := 2 * s0 (2 * n) + 1
  have hsTop_poly : PolynomiallyBounded sTop :=
    ((PolynomiallyBounded.const 2).mul
      (hs0_poly.comp ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id))).add
      (PolynomiallyBounded.const 1)
  refine ⟨D0 + 1, sTop, hsTop_poly, fun n k hn hkn => ?_⟩
  obtain ⟨a0, C0, hC0B, hC0d, hC0sz, hC0prob⟩ := hrun (2 * n) (by omega)
  let a : ℕ := n + a0
  let N : ℕ := n + a + 1
  let padGates (q : Fin N) : Gate 1 :=
    if n ≤ q.1 ∧ q.1 < n + (n - k) then Gate.not else 1
  let padLayer : LayeredCircuit N := singleLayer padGates
  let eId : Fin (2 * n + a0 + 1) ↪ Fin N :=
    ⟨fun s => ⟨s.1, by dsimp only [N, a]; omega⟩,
     fun s₁ s₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heId_apply : ∀ s : Fin (2 * n + a0 + 1),
      eId s = ⟨s.1, by dsimp only [N, a]; omega⟩ := fun _ => rfl
  let C : LayeredCircuit N := padLayer.comp (C0.mapWires eId)
  have hCB : C.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp (singleLayer_isOver _ fun _ => single_mem_QACGateSet _)
      (LayeredCircuit.isOver_mapWires eId hC0B)
  have hCd : C.depth ≤ D0 + 1 := by
    simp only [C, padLayer, LayeredCircuit.depth_comp, singleLayer_depth,
      LayeredCircuit.depth_mapWires]
    omega
  have hCsz : C.size ≤ sTop n := by
    have h0 : C0.gateCount + (2 * n + a0 + 1) ≤ s0 (2 * n) := by
      rw [← LayeredCircuit.size_eq_gateCount_add]; exact hC0sz
    rw [LayeredCircuit.size_eq_gateCount_add]
    dsimp only [C, padLayer, sTop, N, a]
    simp only [LayeredCircuit.gateCount_comp, singleLayer_gateCount,
      LayeredCircuit.gateCount_mapWires]
    omega
  refine ⟨a, C, hCB, hCd, hCsz, fun x => ?_⟩
  let xPad : BitString (2 * n) := fun i =>
    if hi : i.1 < n then x ⟨i.1, hi⟩ else decide (i.1 < n + (n - k))
  have hpad_wt : weight xPad = weight x + (n - k) := by
    have hpart : (Finset.univ.filter fun i : Fin (2 * n) => xPad i = true) =
        (Finset.univ.filter fun i : Fin (2 * n) => i.1 < n ∧ xPad i = true) ∪
        (Finset.univ.filter fun i : Fin (2 * n) => ¬(i.1 < n) ∧ xPad i = true) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : i.1 < n <;> simp [h]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (2 * n) => i.1 < n ∧ xPad i = true)
        (Finset.univ.filter fun i : Fin (2 * n) => ¬(i.1 < n) ∧ xPad i = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
    have hcard1 : #(Finset.univ.filter fun i : Fin (2 * n) => i.1 < n ∧ xPad i = true) =
        weight x := by
      rw [weight]
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
        (fun i hi => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [xPad, h1] using h2)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
        (fun i hi => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.2, by
          simp only [xPad, i.2, ↓reduceDIte]; exact (Finset.mem_filter.mp hi).2⟩⟩,
          Fin.ext rfl⟩)
    have hcard2 : #(Finset.univ.filter fun i : Fin (2 * n) => ¬(i.1 < n) ∧ xPad i = true) =
        n - k := by
      refine (Finset.card_bij (fun i hi => (⟨i.1 - n, by
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          simp only [xPad, h1, ↓reduceDIte, decide_eq_true_eq] at h2; omega⟩ : Fin (n - k)))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2.1
          have h2 := (Finset.mem_filter.mp hi₂).2.1
          have hv := congrArg (Fin.val (n := n - k)) h; dsimp at hv; exact Fin.ext (by omega))
        (fun j _ => ⟨⟨n + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by dsimp; omega, by simp [xPad, show ¬(n + j.1 < n) by omega, show n + j.1 < n + (n - k)
            by omega]⟩⟩, Fin.ext (by dsimp; omega)⟩)).trans (Fintype.card_fin (n - k))
    rw [weight, hpart, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  have hpad_eval : padLayer.eval (ket (initBasis (a := a) x)) =
      ket (fun q : Fin N => initBasis (a := a0) xPad ⟨q.1, by dsimp only [N, a] at q; omega⟩) := by
    ext z
    rw [show padLayer = singleLayer padGates from rfl, singleLayer_eval_ket_apply, ket_apply]
    have hfac : ∀ q : Fin N,
        (padGates q).1 (fun _ => z q) (fun _ => initBasis (a := a) x q) =
          if z q = initBasis (a :=
            a0) xPad ⟨q.1, by dsimp only [N, a] at q; omega⟩ then 1 else 0 := by
      intro q
      dsimp only [padGates]
      by_cases h1 : n ≤ q.1 ∧ q.1 < n + (n - k)
      · rw [ite_eq_left h1]
        have hinit : initBasis (a := a) x q = false := by
          rw [initBasis_apply, dite_eq_right (by omega)]
        have hxp : initBasis (a := a0) xPad ⟨q.1, by dsimp only [N, a] at q; omega⟩ = true := by
          rw [initBasis_apply, dite_eq_left (by dsimp; omega)]
          simp [xPad, show ¬(q.1 < n) by omega, h1.2]
        rw [hinit, hxp]
        simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
      · rw [ite_eq_right h1]
        have heq : initBasis (a := a) x q =
            initBasis (a := a0) xPad ⟨q.1, by dsimp only [N, a] at q; omega⟩ := by
          rw [initBasis_apply, initBasis_apply]
          by_cases hqn : q.1 < n
          · rw [dite_eq_left hqn, dite_eq_left (by dsimp; omega)]; simp [xPad, hqn]
          · rw [dite_eq_right hqn]
            by_cases hq2 : q.1 < 2 * n
            · rw [dite_eq_left (by dsimp; omega)]; simp only [xPad, hqn, ↓reduceDIte]
              symm; exact decide_eq_false (by omega)
            · rw [dite_eq_right (by dsimp; omega)]
        rw [heq]
        change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) _ _ = _
        rw [Matrix.one_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
    simp_rw [hfac]
    by_cases hz : z = fun q : Fin N =>
        initBasis (a := a0) xPad ⟨q.1, by dsimp only [N, a] at q; omega⟩
    · rw [hz, ite_eq_left rfl]; exact Finset.prod_eq_one fun q _ => by simp
    · rw [ite_eq_right hz]
      have hex : ∃ q : Fin N,
          z q ≠ initBasis (a := a0) xPad ⟨q.1, by dsimp only [N, a] at q; omega⟩ := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      obtain ⟨q₀, hq₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by rw [ite_eq_right hq₀])
  have hacc : acceptProb C x = acceptProb C0 xPad := by
    rw [acceptProb_eq_measureProb, acceptProb_eq_measureProb,
      LayeredCircuit.run_eq_eval_ket, LayeredCircuit.run_eq_eval_ket]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, hpad_eval]
    have hgl : ket (fun q : Fin N => initBasis (a :=
      a0) xPad ⟨q.1, by dsimp only [N, a] at q; omega⟩) =
        embedState eId (zeroStr N) (ket (initBasis (a := a0) xPad)) := by
      rw [embedState_ket]; congr 1; funext q
      have hq : q = eId ⟨q.1, by dsimp only [N, a] at q; omega⟩ := Fin.ext rfl
      conv_rhs => rw [hq, glue_apply_emb]
    rw [hgl, LayeredCircuit.eval_mapWires_embedState, measureProb, measureProb]
    have heL : eId (Fin.last (2 * n + a0)) = Fin.last (n + a) :=
      Fin.ext (by rw [heId_apply]; simp [a]; omega)
    have hsurj : ∀ q : Fin N, ∃ s : Fin (2 * n + a0 + 1), eId s = q := fun q =>
      ⟨⟨q.1, by dsimp only [N, a] at q; omega⟩, Fin.ext rfl⟩
    refine Finset.sum_bij (fun z _ => z ∘ eId)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Function.comp_apply, heL]; exact (Finset.mem_filter.mp hz).2⟩)
      (fun z₁ _ z₂ _ h => funext fun q => by
        obtain ⟨s, rfl⟩ := hsurj q; exact congrFun h s)
      (fun y hy => ⟨fun q => y ⟨q.1, by dsimp only [N, a] at q; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 := (Finset.mem_filter.mp hy).2
          have : (⟨(Fin.last (n + a) : ℕ), by dsimp only [a]; omega⟩ : Fin (2 * n + a0 + 1)) =
              Fin.last (2 * n + a0) := Fin.ext (by simp [a]; omega)
          dsimp only; rwa [this]⟩,
        funext fun s => rfl⟩)
      (fun z _ => by
        have hag : AgreeOff eId z (zeroStr N) := fun q hq => by
          obtain ⟨s, rfl⟩ := hsurj q; exact absurd rfl (hq s)
        rw [embedState_apply, ite_eq_left hag])
  have hlog_le : Nat.log 2 n ≤ Nat.log 2 (2 * n) := Nat.log_mono_right (by omega)
  have hL_le : (Nat.log 2 n + 1) ^ c ≤ (Nat.log 2 (2 * n) + 1) ^ c :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hlog_le 1) c
  have hL_leR : ((Nat.log 2 n + 1) ^ c : ℝ) ≤ ((Nat.log 2 (2 * n) + 1) ^ c : ℝ) := by
    exact_mod_cast hL_le
  have hlog_leR : (Nat.log 2 n : ℝ) ≤ (Nat.log 2 (2 * n) : ℝ) := by exact_mod_cast hlog_le
  rw [hacc]
  have hC0p := hC0prob xPad
  constructor
  · intro hwk
    have h2w : 2 * weight xPad = 2 * n := by omega
    have h1 := hC0p.1 h2w
    have hexp : Real.exp (-(((Nat.log 2 (2 * n) + 1) ^ c : ℕ) : ℝ) -
        (Nat.log 2 (2 * n) : ℝ) - 4) ≤
        Real.exp (-(((Nat.log 2 n + 1) ^ c : ℕ) : ℝ) - (Nat.log 2 n : ℝ) - 4) :=
      Real.exp_le_exp.mpr (by push_cast at hL_leR ⊢; linarith)
    linarith
  · intro hne
    have h2w : 2 * weight xPad ≠ 2 * n := by omega
    have h1 := hC0p.2 h2w
    have hmin : min (((Nat.log 2 n + 1) ^ c : ℝ) / (8 * (n : ℝ))) (1 / 4) ≤
        min (((Nat.log 2 (2 * n) + 1) ^ c : ℝ) / (4 * ((2 * n : ℕ) : ℝ))) (1 / 4) := by
      refine min_le_min ?_ le_rfl
      have hden : 4 * ((2 * n : ℕ) : ℝ) = 8 * (n : ℝ) := by push_cast; ring
      rw [hden]
      exact div_le_div_of_nonneg_right hL_leR (by positivity)
    push_cast at hmin h1 ⊢
    exact hmin.trans h1

/-! ### Part 2: Parametric Copy Amplification for `EX_k` (`cor:parallel_rep_trunc`, Part 2) -/

/-- `placedGenToffoli (Function.Embedding.refl _)` cleanly computes `AND_R`. -/
private theorem cleanComputes_genToffoli_refl (R : ℕ) :
    CleanComputes (n := R) (a := 0)
      (LayeredCircuit.ofGate (placedGenToffoli (Function.Embedding.refl (Fin (R + 1)))))
      (fun y : BitString R => decide (∀ i : Fin R, y i = true)) := by
  rw [cleanComputes_iff]
  intro y b
  rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate, placedGenToffoli_eval_ket]
  congr 1; funext q
  simp only [Function.Embedding.refl_apply]
  rw [show Fin.last (R + 0) = Fin.last R from rfl]
  by_cases hq : q = Fin.last R
  · subst hq
    rw [Function.update_self, Function.update_self, Function.update_self]
    congr 1; apply decide_eq_decide.mpr
    refine forall_congr' fun i => ?_
    rw [Function.update_of_ne (Fin.castSucc_ne_last i), initBasis_apply, Fin.val_castSucc,
      dite_eq_left i.2]
  · rw [Function.update_of_ne hq, Function.update_of_ne hq, Function.update_of_ne hq]

/-- Completeness arithmetic for `cor_parallel_rep_trunc_amp`. -/
private theorem amp_completeness_arith {cErr cSave n : ℕ}
    (hcE : 1 ≤ cErr) (hcS : 1 ≤ cSave) (hn : 2 ≤ n) {p : ℝ}
    (h1 : 1 - Real.exp (-(((Nat.log 2 n + 1) ^ (cErr + cSave + 6) : ℕ) : ℝ) -
        (Nat.log 2 n : ℝ) - 4) ≤ p) :
    let Lerr := (Nat.log 2 n + 1) ^ cErr
    let Lrun := (Nat.log 2 n + 1) ^ (cErr + cSave + 6)
    let T := 2 * Lerr + 2 * (Nat.log 2 n + 1) + 8
    let R := (8 * n * T) / Lrun + 1 + 4 * T
    1 - Real.exp (-(T : ℝ)) ≤ p ^ R := by
  intro Lerr Lrun T R
  let ε : ℝ := Real.exp (-((Lrun : ℕ) : ℝ) - (Nat.log 2 n : ℝ) - 4)
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ (Lrun : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    linarith)
  have hbern : 1 - (R : ℝ) * ε ≤ (1 - ε) ^ R := by
    have hb := one_add_mul_le_pow (a := -ε) (by linarith) R
    have heq : 1 + -ε = 1 - ε := by ring
    rw [heq] at hb; linarith
  have hpow_ge : (1 - ε) ^ R ≤ p ^ R := pow_le_pow_left₀ (by linarith) h1 R
  have hR_le : (R : ℝ) ≤ 13 * (n : ℝ) * (T : ℝ) := by
    have hT1 : 1 ≤ T := by dsimp only [T]; omega
    have hdiv : (8 * n * T) / Lrun ≤ 8 * n * T := Nat.div_le_self _ _
    have hnat : R ≤ 13 * n * T := by
      dsimp only [R]
      have h5T : 1 + 4 * T ≤ 5 * T := by omega
      have h5n : 5 * T ≤ 5 * (n * T) := by
        have := Nat.mul_le_mul_right T (show 1 ≤ n by omega); omega
      have h13 : 13 * n * T = 8 * n * T + 5 * (n * T) := by ring
      omega
    exact_mod_cast hnat
  have hn_lt : (n : ℝ) ≤ Real.exp ((Nat.log 2 n : ℝ) + 1) := by
    have hnat : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hcast : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hnat.le
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := hcast
      _ ≤ (Real.exp 1) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp ((Nat.log 2 n : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
  have h13_le : (13 : ℝ) ≤ Real.exp 3 := by
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (13 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h27 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2T_le : 2 * T ≤ Lrun := by
    have hb2 : 2 ≤ Nat.log 2 n + 1 := by
      have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    have hb_le : Nat.log 2 n + 1 ≤ Lerr := by
      dsimp only [Lerr]
      calc Nat.log 2 n + 1 = (Nat.log 2 n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Nat.log 2 n + 1) ^ cErr := Nat.pow_le_pow_right (by omega) hcE
    have hLerr2 : 2 ≤ Lerr := le_trans hb2 hb_le
    have hT8 : T ≤ 8 * Lerr := by dsimp only [T]; omega
    have hpow_ge : 128 ≤ (Nat.log 2 n + 1) ^ (cSave + 6) := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ (Nat.log 2 n + 1) ^ 7 := Nat.pow_le_pow_left hb2 7
        _ ≤ (Nat.log 2 n + 1) ^ (cSave + 6) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLrun_eq : Lrun = Lerr * (Nat.log 2 n + 1) ^ (cSave + 6) := by
      dsimp only [Lrun, Lerr]; rw [← pow_add, Nat.add_assoc]
    have h128 : 128 * Lerr ≤ Lrun := by
      rw [hLrun_eq, mul_comm 128]; exact Nat.mul_le_mul_left Lerr hpow_ge
    omega
  have hT_exp : (T : ℝ) ≤ Real.exp (T : ℝ) := by linarith [Real.add_one_le_exp (T : ℝ)]
  have hRε_le : (R : ℝ) * ε ≤ Real.exp (-(T : ℝ)) := by
    calc (R : ℝ) * ε
        ≤ (13 * (n : ℝ) * (T : ℝ)) * ε := mul_le_mul_of_nonneg_right hR_le hε_pos.le
      _ ≤ (Real.exp 3 * Real.exp ((Nat.log 2 n : ℝ) + 1) * Real.exp (T : ℝ)) * ε := by
          have h12 : 13 * (n : ℝ) ≤ Real.exp 3 * Real.exp ((Nat.log 2 n : ℝ) + 1) :=
            mul_le_mul h13_le hn_lt (by positivity) (Real.exp_pos _).le
          have h123 : 13 * (n : ℝ) * (T : ℝ) ≤
              Real.exp 3 * Real.exp ((Nat.log 2 n : ℝ) + 1) * Real.exp (T : ℝ) :=
            mul_le_mul h12 hT_exp (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h123 hε_pos.le
      _ = Real.exp ((T : ℝ) - (Lrun : ℝ)) := by
          dsimp only [ε]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(T : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h2TR : 2 * (T : ℝ) ≤ (Lrun : ℝ) := by exact_mod_cast h2T_le
          linarith
  linarith

/-- Soundness arithmetic for `cor_parallel_rep_trunc_amp`. -/
private theorem amp_soundness_arith {cErr cSave n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp_nn : 0 ≤ p)
    (h1 : min ((((Nat.log 2 n + 1) ^ (cErr + cSave + 6) : ℕ) : ℝ) / (8 * (n : ℝ))) (1 / 4) ≤
      1 - p) :
    let Lerr := (Nat.log 2 n + 1) ^ cErr
    let Lrun := (Nat.log 2 n + 1) ^ (cErr + cSave + 6)
    let T := 2 * Lerr + 2 * (Nat.log 2 n + 1) + 8
    let R := (8 * n * T) / Lrun + 1 + 4 * T
    p ^ R ≤ Real.exp (-(T : ℝ)) := by
  intro Lerr Lrun T R
  let δ : ℝ := min (((Lrun : ℕ) : ℝ) / (8 * (n : ℝ))) (1 / 4)
  have hacc_le : p ≤ 1 - δ := by linarith
  have h1mδ : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hRδ : (T : ℝ) ≤ (R : ℝ) * δ := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg R)]
    refine le_min ?_ ?_
    · have hLrun_pos : (0 : ℝ) < (Lrun : ℝ) := by dsimp only [Lrun]; positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hR_ge : 8 * n * T < R * Lrun := by
        have hdm := Nat.div_add_mod (8 * n * T) Lrun
        have hmod := Nat.mod_lt (8 * n * T) (show 0 < Lrun by dsimp only [Lrun]; positivity)
        have hR1 : (8 * n * T) / Lrun + 1 ≤ R := Nat.le_add_right _ _
        have hmul := Nat.mul_le_mul_right Lrun hR1
        rw [add_mul, one_mul, mul_comm ((8 * n * T) / Lrun) Lrun] at hmul
        omega
      have hR_geR : 8 * (n : ℝ) * (T : ℝ) ≤ (R : ℝ) * (Lrun : ℝ) := by exact_mod_cast hR_ge.le
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    · have hR_ge : 4 * T ≤ R := Nat.le_add_left _ _
      have hR_geR : 4 * (T : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
      linarith
  calc p ^ R
      ≤ (Real.exp (-δ)) ^ R := pow_le_pow_left₀ hp_nn (hacc_le.trans h1mδ) R
    _ = Real.exp (-((R : ℝ) * δ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(T : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Parametric copy amplification of `cor_parallel_rep_trunc_single`: for any `cErr cSave ≥ 1`,
returns a depth bound `D`, polynomial size bound `s`, copy count `m(n) ≤ n / (log₂ n + 1)^cSave`
(eventually), and for every `n ≥ 2` and `k ≤ n`, a `QAC` circuit on `m n * n` input qubits deciding
`EX_k` on `repeatCopies (m n) x` with BOTH completeness error and soundness error at most
`Real.exp (-(2 * (Nat.log 2 n + 1)^cErr + 2 * (Nat.log 2 n + 1) + 8))`. -/
theorem cor_parallel_rep_trunc_amp (cErr cSave : ℕ) (hcE : 1 ≤ cErr) (hcS : 1 ≤ cSave) :
    ∃ (D : ℕ) (s m : ℕ → ℕ) (N₀ : ℕ),
      PolynomiallyBounded s ∧ PolynomiallyBounded m ∧
      (∀ n, 1 ≤ m n) ∧
      4 ≤ N₀ ∧
      (∀ n : ℕ, N₀ ≤ n → (m n : ℝ) ≤ (n : ℝ) / ((Nat.log 2 n + 1 : ℝ) ^ cSave)) ∧
      ∀ (n k : ℕ), 2 ≤ n → k ≤ n →
        let T := 2 * (Nat.log 2 n + 1) ^ cErr + 2 * (Nat.log 2 n + 1) + 8
        ∃ (a : ℕ) (C : LayeredCircuit (m n * n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ D ∧ C.size ≤ s n ∧
          ∀ x : BitString n,
            (weight x = k → 1 - Real.exp (-(T : ℝ)) ≤ acceptProb C (repeatCopies (m n) x)) ∧
            (weight x ≠ k → acceptProb C (repeatCopies (m n) x) ≤ Real.exp (-(T : ℝ))) := by
  let cRun : ℕ := cErr + cSave + 6
  obtain ⟨D1, s1, hs1_poly, hrun1⟩ := cor_parallel_rep_trunc_single cRun (by omega)
  let Lerr (n : ℕ) : ℕ := (Nat.log 2 n + 1) ^ cErr
  let Lrun (n : ℕ) : ℕ := (Nat.log 2 n + 1) ^ cRun
  let Tfn (n : ℕ) : ℕ := 2 * Lerr n + 2 * (Nat.log 2 n + 1) + 8
  let mFn (n : ℕ) : ℕ := (8 * n * Tfn n) / Lrun n + 1 + 4 * Tfn n
  have hlog_poly : PolynomiallyBounded (fun n => Nat.log 2 n + 1) :=
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).mono
      (Filter.Eventually.of_forall fun n => Nat.add_le_add_right (Nat.log_le_self 2 n) 1)
  have hT_poly : PolynomiallyBounded Tfn :=
    (((PolynomiallyBounded.const 2).mul (poly_log_add_one_pow cErr)).add
      ((PolynomiallyBounded.const 2).mul hlog_poly)).add
      (PolynomiallyBounded.const 8)
  have hm_poly : PolynomiallyBounded mFn :=
    ((((PolynomiallyBounded.const 8).mul PolynomiallyBounded.id).mul hT_poly).add
      ((PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 4).mul hT_poly))).mono
      (Filter.Eventually.of_forall fun n => by
        dsimp only [mFn]
        have hdiv : (8 * n * Tfn n) / Lrun n ≤ 8 * n * Tfn n := Nat.div_le_self _ _
        omega)
  have hm_pos : ∀ n, 1 ≤ mFn n := fun n =>
    Nat.le_add_right_of_le (Nat.le_add_left 1 _)
  obtain ⟨N₀, hN₀_ge, hN₀_bd⟩ := polylog_pow_four_le_eventually 130 (cErr + cSave)
  let sTop (n : ℕ) : ℕ := mFn n * (2 * s1 n + 2) + 2
  have hsTop_poly : PolynomiallyBounded sTop :=
    (hm_poly.mul (((PolynomiallyBounded.const 2).mul hs1_poly).add
      (PolynomiallyBounded.const 2))).add (PolynomiallyBounded.const 2)
  refine ⟨D1 + 1, sTop, mFn, N₀, hsTop_poly, hm_poly, hm_pos, hN₀_ge, ?_, ?_⟩
  · -- Copy bound `mFn n ≤ n / (log₂ n + 1)^cSave` for `n ≥ N₀`:
    intro n hn
    have hn4 : 4 ≤ n := le_trans hN₀_ge hn
    have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    let b : ℕ := Nat.log 2 n + 1
    have hb3 : 3 ≤ b := by dsimp only [b]; omega
    have hLerr_ge : 3 ≤ Lerr n := by
      dsimp only [Lerr]
      calc 3 ≤ b ^ 1 := by simp [b]; omega
        _ ≤ b ^ cErr := Nat.pow_le_pow_right (by omega) hcE
    have hT_le : Tfn n ≤ 16 * Lerr n := by
      have hb_le : b ≤ Lerr n := by
        dsimp only [Lerr]
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ cErr := Nat.pow_le_pow_right (by omega) hcE
      dsimp only [Tfn]; omega
    have hdiv_le : (((8 * n * Tfn n) / Lrun n : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * ((n : ℝ) / ((b : ℝ) ^ cSave)) := by
      have hLrun_pos : (0 : ℝ) < (Lrun n : ℝ) := by dsimp only [Lrun]; positivity
      have hcast : (((8 * n * Tfn n) / Lrun n : ℕ) : ℝ) ≤
          (8 * (n : ℝ) * (Tfn n : ℝ)) / (Lrun n : ℝ) := by
        have hnat := Nat.div_mul_le_self (8 * n * Tfn n) (Lrun n)
        have hR : (((8 * n * Tfn n) / Lrun n : ℕ) : ℝ) * (Lrun n : ℝ) ≤
            8 * (n : ℝ) * (Tfn n : ℝ) := by exact_mod_cast hnat
        exact (le_div_iff₀ hLrun_pos).mpr hR
      have hLrun_eq : (Lrun n : ℝ) = (Lerr n : ℝ) * (b : ℝ) ^ cSave * (b : ℝ) ^ 6 := by
        dsimp only [Lrun, Lerr, cRun, b]; push_cast; rw [pow_add, pow_add]
      have hb6 : (256 : ℝ) ≤ (b : ℝ) ^ 6 := by
        have hb3R : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
        calc (256 : ℝ) ≤ 3 ^ 6 := by norm_num
          _ ≤ (b : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hb3R 6
      have hT_leR : (Tfn n : ℝ) ≤ 16 * (Lerr n : ℝ) := by exact_mod_cast hT_le
      have h1 : (8 * (n : ℝ) * (Tfn n : ℝ)) / (Lrun n : ℝ) ≤
          (1 / 2 : ℝ) * ((n : ℝ) / ((b : ℝ) ^ cSave)) := by
        rw [hLrun_eq, div_le_iff₀ (by positivity)]
        have hstep : (1 / 2 : ℝ) * ((n : ℝ) / ((b : ℝ) ^ cSave)) *
            ((Lerr n : ℝ) * (b : ℝ) ^ cSave * (b : ℝ) ^ 6) =
            (1 / 2 : ℝ) * (n : ℝ) * (Lerr n : ℝ) * (b : ℝ) ^ 6 := by
          field_simp [show (b : ℝ) ^ cSave ≠ 0 by positivity]
        rw [hstep]
        have hLpos : (0 : ℝ) ≤ (n : ℝ) * (Lerr n : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hb6 hLpos]
      exact hcast.trans h1
    have hrem_le : ((1 + 4 * Tfn n : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) / ((b : ℝ) ^ cSave)) := by
      have h1 : 1 + 4 * Tfn n ≤ 65 * Lerr n := by omega
      have h1R : ((1 + 4 * Tfn n : ℕ) : ℝ) ≤ 65 * (Lerr n : ℝ) := by exact_mod_cast h1
      have hbd := hN₀_bd n hn
      have hpow1 : (b : ℝ) ^ (cErr + cSave) ≤ ((b : ℝ) ^ (cErr + cSave)) ^ 4 := by
        have hge1 : (1 : ℝ) ≤ (b : ℝ) ^ (cErr + cSave) :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
        exact le_self_pow₀ hge1 (by norm_num)
      have hprod : (130 : ℝ) * ((Lerr n : ℝ) * (b : ℝ) ^ cSave) ≤ (n : ℝ) := by
        have heq : (Lerr n : ℝ) * (b : ℝ) ^ cSave = (b : ℝ) ^ (cErr + cSave) := by
          dsimp only [Lerr, b]; push_cast; rw [pow_add]
        rw [heq]
        have hbd' : (130 : ℝ) * ((b : ℝ) ^ (cErr + cSave)) ^ 4 ≤ (n : ℝ) := by
          simpa [b] using hbd
        nlinarith
      rw [show (1 / 2 : ℝ) * ((n : ℝ) / ((b : ℝ) ^ cSave)) = (n : ℝ) / (2 * (b : ℝ) ^ cSave)
        by ring, le_div_iff₀ (by positivity)]
      calc ((1 + 4 * Tfn n : ℕ) : ℝ) * (2 * (b : ℝ) ^ cSave)
          ≤ (65 * (Lerr n : ℝ)) * (2 * (b : ℝ) ^ cSave) :=
            mul_le_mul_of_nonneg_right h1R (by positivity)
        _ = 130 * ((Lerr n : ℝ) * (b : ℝ) ^ cSave) := by ring
        _ ≤ (n : ℝ) := hprod
    have hm_split : (mFn n : ℝ) = (((8 * n * Tfn n) / Lrun n : ℕ) : ℝ) +
        ((1 + 4 * Tfn n : ℕ) : ℝ) := by
      dsimp only [mFn]; push_cast; ring
    have hb_cast : ((b : ℝ) ^ cSave) = ((Nat.log 2 n : ℝ) + 1) ^ cSave := by
      dsimp only [b]; push_cast; rfl
    rw [hb_cast] at hdiv_le hrem_le
    rw [hm_split]
    linarith
  · -- Construct the amplified circuit for `n ≥ 2` and `k ≤ n`:
    intro n k hn hkn
    let R : ℕ := mFn n
    have hR_pos : 1 ≤ R := hm_pos n
    obtain ⟨a1, C1, hC1B, hC1d, hC1sz, hC1prob⟩ := hrun1 n k (by omega) hkn
    let Qand : LayeredCircuit (R + 0 + 1) :=
      LayeredCircuit.ofGate (placedGenToffoli (Function.Embedding.refl (Fin (R + 1))))
    have hQandB : Qand.IsOver QACGateSet :=
      LayeredCircuit.isOver_ofGate (placedGenToffoli_mem_QACGateSet hR_pos _)
    have hQand_clean : CleanComputes (n := R) (a := 0) Qand
        (fun y : BitString R => decide (∀ i : Fin R, y i = true)) :=
      cleanComputes_genToffoli_refl R
    obtain ⟨Craw, hCrawB, hCrawd, hCrawg, _, hCrawExact⟩ :=
      compose_disjoint_children (K := R) (aQ := 0) (fun _ => n) (fun _ => a1) (fun _ => C1)
        (fun _ => hC1B) Qand hQandB
    let inTot : ℕ := ∑ _j : Fin R, n
    let aTot : ℕ := (∑ _j : Fin R, (a1 + 1)) + 0
    have hin_eq : inTot = R * n := by simp [inTot]
    have ha_eq : aTot = R * (a1 + 1) := by simp [aTot]
    let eCast : Fin (inTot + aTot + 1) ↪ Fin (R * n + aTot + 1) :=
      ⟨fun s => ⟨s.1, by omega⟩, fun s₁ s₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heCast_apply : ∀ s : Fin (inTot + aTot + 1), eCast s = ⟨s.1, by omega⟩ := fun _ => rfl
    let C : LayeredCircuit (R * n + aTot + 1) := Craw.mapWires eCast
    have hCB : C.IsOver QACGateSet := LayeredCircuit.isOver_mapWires eCast hCrawB
    have hCd : C.depth ≤ D1 + 1 := by
      rw [show C = Craw.mapWires eCast from rfl, LayeredCircuit.depth_mapWires]
      have hsup : (Finset.univ.sup fun _j : Fin R => C1.depth) ≤ D1 :=
        Finset.sup_le fun _ _ => hC1d
      have hQd : Qand.depth = 1 := LayeredCircuit.depth_ofGate _
      omega
    have hCsz : C.size ≤ sTop n := by
      have h1 : C1.gateCount + (n + a1 + 1) ≤ s1 n := by
        rw [← LayeredCircuit.size_eq_gateCount_add]; exact hC1sz
      have hsumG : (∑ _j : Fin R, C1.gateCount) = R * C1.gateCount := by simp
      have hQg : Qand.gateCount = 1 := LayeredCircuit.gateCount_ofGate _
      rw [LayeredCircuit.size_eq_gateCount_add]
      dsimp only [C, sTop]
      rw [LayeredCircuit.gateCount_mapWires]
      change Craw.gateCount + (R * n + aTot + 1) ≤ R * (2 * s1 n + 2) + 2
      rw [hCrawg, hsumG, hQg, ha_eq]
      have hmul1 : R * (n + (a1 + 1) + C1.gateCount) ≤ R * (2 * s1 n + 2) :=
        Nat.mul_le_mul_left R (by omega)
      have hexp : R * (n + (a1 + 1) + C1.gateCount) =
          R * n + R * (a1 + 1) + R * C1.gateCount := by ring
      omega
    refine ⟨aTot, C, hCB, hCd, hCsz, fun x => ?_⟩
    -- Exact product identity: `acceptProb C (repeatCopies R x) = (acceptProb C1 x) ^ R`!
    have hacc_prod : acceptProb C (repeatCopies R x) = (acceptProb C1 x) ^ R := by
      let xIn : BitString inTot := fun q => repeatCopies R x ⟨q.1, by omega⟩
      have hacc_cast : acceptProb C (repeatCopies R x) =
          measureProb (Craw.run (initBasis (a := aTot) xIn)) (lastQubitEvent inTot aTot true) := by
        rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket,
          LayeredCircuit.run_eq_eval_ket]
        have hsurj : ∀ q : Fin (R * n + aTot + 1), ∃ s : Fin (inTot + aTot + 1), eCast s = q :=
          fun q => ⟨⟨q.1, by omega⟩, Fin.ext rfl⟩
        have hinit : ket (initBasis (a := aTot) (repeatCopies R x)) =
            embedState eCast (zeroStr (R * n + aTot + 1)) (ket (initBasis (a := aTot) xIn)) := by
          rw [embedState_ket]; congr 1; funext q
          have hq : q = eCast ⟨q.1, by omega⟩ := Fin.ext rfl
          conv_rhs => rw [hq, glue_apply_emb]
          rw [initBasis_apply, initBasis_apply]
          by_cases h1 : q.1 < R * n
          · rw [dite_eq_left h1, dite_eq_left (by dsimp; omega)]
          · rw [dite_eq_right h1, dite_eq_right (by dsimp; omega)]
        dsimp only [C]
        rw [hinit, LayeredCircuit.eval_mapWires_embedState, measureProb, measureProb]
        have heL : eCast (Fin.last (inTot + aTot)) = Fin.last (R * n + aTot) :=
          Fin.ext (by rw [heCast_apply]; simp [hin_eq])
        refine Finset.sum_bij (fun z _ => z ∘ eCast)
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Function.comp_apply, heL]; exact (Finset.mem_filter.mp hz).2⟩)
          (fun z₁ _ z₂ _ h => funext fun q => by
            obtain ⟨s, rfl⟩ := hsurj q; exact congrFun h s)
          (fun y hy => ⟨fun q => y ⟨q.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_filter.mp hy).2
              have : (⟨(Fin.last (R * n + aTot) : ℕ), by omega⟩ : Fin (inTot + aTot + 1)) =
                  Fin.last (inTot + aTot) := Fin.ext (by simp [hin_eq])
              dsimp only; rwa [this]⟩,
            funext fun s => rfl⟩)
          (fun z _ => by
            have hag : AgreeOff eCast z (zeroStr (R * n + aTot + 1)) := fun q hq => by
              obtain ⟨s, rfl⟩ := hsurj q; exact absurd rfl (hq s)
            rw [embedState_apply, ite_eq_left hag])
      rw [hacc_cast, hCrawExact _ hQand_clean xIn true]
      have hfilt : (Finset.univ.filter fun y : BitString R =>
          decide (∀ i : Fin R, y i = true) = true) = {oneStr R} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          decide_eq_true_eq, funext_iff, oneStr_apply]
      rw [hfilt, Finset.sum_singleton]
      have hblk : ∀ j : Fin R,
          (fun i : Fin n => xIn ⟨prefixSum (fun _ : Fin R => n) j.1 + i.1, by
            have h1 := prefixSum_mono (fun _ : Fin R => n) (show j.1 + 1 ≤ R from j.2)
            rw [prefixSum_succ, prefixSum_full] at h1; omega⟩) = x := fun j => by
        funext i
        have hp : prefixSum (fun _ : Fin R => n) j.1 = j.1 * n := by
          have hgen : ∀ l ≤ R, prefixSum (fun _ : Fin R => n) l = l * n := fun l hl => by
            induction l with
            | zero => simp [prefixSum_zero]
            | succ l ih =>
              rw [prefixSum_succ (fun _ : Fin R => n) ⟨l, by omega⟩, ih (by omega), Nat.succ_mul]
          exact hgen j.1 j.2.le
        dsimp only [xIn]
        have hidx : (⟨prefixSum (fun _ : Fin R => n) j.1 + i.1, by
            have h1 := prefixSum_mono (fun _ : Fin R => n) (show j.1 + 1 ≤ R from j.2)
            rw [prefixSum_succ, prefixSum_full] at h1; omega⟩ : Fin (R * n)) =
            ⟨j.1 * n + i.1, tpr_mul_add_lt j.2 i.2⟩ := Fin.ext (by simp [hp])
        rw [hidx, repeatCopies_apply]
      have hterm : ∀ j : Fin R,
          measureProb ((C1).run (initBasis fun i : Fin n =>
            xIn ⟨prefixSum (fun _ : Fin R => n) j.1 + i.1, by
              have h1 := prefixSum_mono (fun _ : Fin R => n) (show j.1 + 1 ≤ R from j.2)
              rw [prefixSum_succ, prefixSum_full] at h1; omega⟩))
            (lastQubitEvent n a1 (oneStr R j)) = acceptProb C1 x := fun j => by
        rw [hblk j, oneStr_apply, acceptProb_eq_measureProb]
      rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hacc_prod]
    have hC1p := hC1prob x
    exact ⟨fun hwk => amp_completeness_arith hcE hcS hn (hC1p.1 hwk),
      fun hne => amp_soundness_arith hn (acceptProb_nonneg _ _) (hC1p.2 hne)⟩

/-- Exact 1-bit `EX_k` circuit for `n = 1` (`k ∈ {0, 1}`), depth `≤ 2`, size `≤ 4`. -/
theorem exact_ex_one_bit (k : ℕ) (hk : k ≤ 1) :
    ∃ (C : LayeredCircuit (1 + 0 + 1)),
      C.IsOver QACGateSet ∧ C.depth ≤ 2 ∧ C.size ≤ 4 ∧
      ∀ x : BitString 1,
        acceptProb C x = if weight x = k then 1 else 0 := by
  have hwt : ∀ x : BitString 1, weight x = (x 0).toNat := fun x => by
    rw [weight, Finset.card_filter, Fin.sum_univ_one]; cases x 0 <;> simp
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · let C : LayeredCircuit (1 + 0 + 1) :=
      (LayeredCircuit.ofGate (placedCNOT 0 1 (by decide))).comp
        (LayeredCircuit.ofGate (placedNot 1))
    refine ⟨C,
      LayeredCircuit.isOver_comp (LayeredCircuit.isOver_ofGate (placedCNOT_mem_QACGateSet _ _ _))
        (LayeredCircuit.isOver_ofGate (placedNot_mem_QACGateSet _)),
      by simp [C], by rw [LayeredCircuit.size_eq_gateCount_add]; simp [C], fun x => ?_⟩
    rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket]
    simp only [C, LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate, placedCNOT_eval_ket,
      placedNot_eval_ket, measureProb_ket]
    have h0 : initBasis (a := 0) x 0 = x 0 := by rw [initBasis_apply, dite_eq_left (by decide)]; rfl
    have h1 : initBasis (a := 0) x 1 = false := by rw [initBasis_apply, dite_eq_right (by decide)]
    rw [h0, h1, Bool.false_xor, Function.update_self, Function.update_idem, hwt]
    have hmem : (Function.update (initBasis (a := 0) x) 1 (!x 0) ∈
        lastQubitEvent 1 0 true) ↔ (x 0).toNat = 0 := by
      simp only [mem_lastQubitEvent_iff,
        show Fin.last (1 + 0) = (1 : Fin 2) from rfl, Function.update_self]
      cases x 0 <;> simp
    rw [if_congr hmem rfl rfl]
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    let C : LayeredCircuit (1 + 0 + 1) := LayeredCircuit.ofGate (placedCNOT 0 1 (by decide))
    refine ⟨C, LayeredCircuit.isOver_ofGate (placedCNOT_mem_QACGateSet _ _ _),
      by simp [C], by rw [LayeredCircuit.size_eq_gateCount_add]; simp [C], fun x => ?_⟩
    rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket]
    simp only [C, LayeredCircuit.eval_ofGate, placedCNOT_eval_ket, measureProb_ket]
    have h0 : initBasis (a := 0) x 0 = x 0 := by rw [initBasis_apply, dite_eq_left (by decide)]; rfl
    have h1 : initBasis (a := 0) x 1 = false := by rw [initBasis_apply, dite_eq_right (by decide)]
    rw [h0, h1, Bool.false_xor, hwt]
    have hmem : (Function.update (initBasis (a := 0) x) 1 (x 0) ∈
        lastQubitEvent 1 0 true) ↔ (x 0).toNat = 1 := by
      simp only [mem_lastQubitEvent_iff,
        show Fin.last (1 + 0) = (1 : Fin 2) from rfl, Function.update_self]
      cases x 0 <;> simp
    rw [if_congr hmem rfl rfl]

/-- **Corollary `cor:parallel_rep_trunc`** (`arXiv:2601.03243`, §C.1):
for every `c ≥ 1`, there exist constant depths `D₁, D₂`, polynomial size bounds `s₁, s₂`, and a
copy count `m(n) ≤ n / (Nat.log 2 n + 1)^c` (for all sufficiently large `n`) such that for every
`n ≥ 1` and `0 ≤ k ≤ n`, setting `L = (Nat.log 2 n + 1)^c`:
1. Single-copy `QAC` circuit of depth `≤ D₁` and size `≤ s₁ n` accepting `EX_k(x) = 1` with prob
   `≥ 1 - 2^{-L}` and rejecting `EX_k(x) = 0` with prob `≥ min (L / (8 * n)) (1 / 4)`.
2. `m(n)`-copy `QAC` circuit of depth `≤ D₂` and size `≤ s₂ n` deciding `EX_k` on
   `repeatCopies (m n) x` with completeness `≥ 1 - 2^{-L}` and soundness `≤ 2^{-L}`. -/
theorem cor_parallel_rep_trunc (c : ℕ) (hc : 1 ≤ c) :
    (∃ (D₁ : ℕ) (s₁ : ℕ → ℕ), PolynomiallyBounded s₁ ∧
      ∀ (n k : ℕ), 1 ≤ n → k ≤ n →
        let L := (Nat.log 2 n + 1) ^ c
        ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ D₁ ∧ C.size ≤ s₁ n ∧
          ∀ x : BitString n,
            (exactWeightFn n k x = true → 1 - (2 : ℝ) ^ (-(L : ℝ)) ≤ acceptProb C x) ∧
            (exactWeightFn n k x = false →
              min ((L : ℝ) / (8 * (n : ℝ))) (1 / 4) ≤ 1 - acceptProb C x)) ∧
    (∃ (D₂ : ℕ) (s₂ m : ℕ → ℕ) (N₀ : ℕ),
      PolynomiallyBounded s₂ ∧ PolynomiallyBounded m ∧
      (∀ n, 1 ≤ m n) ∧
      (∀ n : ℕ, N₀ ≤ n → (m n : ℝ) ≤ (n : ℝ) / ((Nat.log 2 n + 1 : ℝ) ^ c)) ∧
      ∀ (n k : ℕ), 1 ≤ n → k ≤ n →
        let L := (Nat.log 2 n + 1) ^ c
        ∃ (a : ℕ) (C : LayeredCircuit (m n * n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ D₂ ∧ C.size ≤ s₂ n ∧
          ∀ x : BitString n,
            (exactWeightFn n k x = true →
              1 - (2 : ℝ) ^ (-(L : ℝ)) ≤ acceptProb C (repeatCopies (m n) x)) ∧
            (exactWeightFn n k x = false →
              acceptProb C (repeatCopies (m n) x) ≤ (2 : ℝ) ^ (-(L : ℝ)))) := by
  constructor
  · obtain ⟨D₁, s₁, hs₁, hrun₁⟩ := cor_parallel_rep_trunc_single c hc
    refine ⟨D₁, s₁, hs₁, fun n k hn hkn => ?_⟩
    obtain ⟨a, C, hCB, hCd, hCsz, hprob⟩ := hrun₁ n k hn hkn
    refine ⟨a, C, hCB, hCd, hCsz, fun x => ⟨fun ht => ?_, fun hf => ?_⟩⟩
    · have hwk : weight x = k := exactWeightFn_eq_true_iff.mp ht
      have h1 := (hprob x).1 hwk
      have hexp : Real.exp (-(((Nat.log 2 n + 1) ^ c : ℕ) : ℝ) - (Nat.log 2 n : ℝ) - 4) ≤
          (2 : ℝ) ^ (-(((Nat.log 2 n + 1) ^ c : ℕ) : ℝ)) := by
        refine (Real.exp_le_exp.mpr (by
          have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
          linarith)).trans (exp_neg_le_two_rpow_neg (Nat.cast_nonneg _))
      linarith
    · have hne : weight x ≠ k := exactWeightFn_eq_false_iff.mp hf
      exact (hprob x).2 hne
  · obtain ⟨D₂, s₂, mRaw, N₀, hs₂, hmRaw, hmPos, hN₀_ge, hN₀_bd, hrun₂⟩ :=
      cor_parallel_rep_trunc_amp c c hc hc
    let mFn (n : ℕ) : ℕ := if n ≤ 1 then 1 else mRaw n
    have hm_poly : PolynomiallyBounded mFn :=
      (hmRaw.add (PolynomiallyBounded.const 1)).mono
        (Filter.Eventually.of_forall fun n => by dsimp only [mFn]; split_ifs <;> omega)
    have hmFn_pos : ∀ n, 1 ≤ mFn n := fun n => by
      dsimp only [mFn]; split_ifs
      · exact le_rfl
      · exact hmPos n
    let sTop (n : ℕ) : ℕ := s₂ n + 4
    have hsTop : PolynomiallyBounded sTop := hs₂.add (PolynomiallyBounded.const 4)
    refine ⟨max D₂ 2, sTop, mFn, N₀, hsTop, hm_poly, hmFn_pos,
      fun n hn => by
        have hgt : ¬(n ≤ 1) := by omega
        dsimp only [mFn]; rw [ite_eq_right hgt]; exact hN₀_bd n hn,
      fun n k hn hkn => ?_⟩
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨C, hCB, hCd, hCsz, hacc⟩ := exact_ex_one_bit k hkn
      have hm1 : mFn 1 = 1 := by simp [mFn]
      let e1 : Fin (1 + 0 + 1) ↪ Fin (mFn 1 * 1 + 0 + 1) :=
        ⟨fun s => ⟨s.1, by have := s.2; simp [hm1]; omega⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have he1_apply : ∀ s : Fin (1 + 0 + 1),
          e1 s = ⟨s.1, by have := s.2; simp [hm1]; omega⟩ := fun _ => rfl
      refine ⟨0, C.mapWires e1, LayeredCircuit.isOver_mapWires e1 hCB,
        by rw [LayeredCircuit.depth_mapWires]; omega, ?_, ?_⟩
      · rw [LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.gateCount_mapWires]
        rw [LayeredCircuit.size_eq_gateCount_add] at hCsz
        dsimp only [sTop]; simp only [hm1, one_mul]; omega
      · intro x
        have hrep : repeatCopies (mFn 1) x =
            fun i : Fin (mFn 1 * 1) => x ⟨i.1, by have := i.2; simp [hm1] at this; omega⟩ := by
          funext i
          let r0 : Fin (mFn 1) := ⟨0, by simp [hm1]⟩
          have hi : i = ⟨r0.1 * 1 + (0 : Fin 1).1, by simp [hm1, r0]⟩ :=
            Fin.ext (by have := i.2; simp [hm1, r0] at this ⊢)
          rw [hi, repeatCopies_apply]; congr 1
        have hacc' : acceptProb (n := mFn 1 * 1) (a := 0) (C.mapWires e1)
            (repeatCopies (mFn 1) x) = acceptProb (n := 1) (a := 0) C x := by
          have hsurj : ∀ q : Fin (mFn 1 * 1 + 0 + 1), ∃ s : Fin (1 + 0 + 1), e1 s = q :=
            fun q => ⟨⟨q.1, by have := q.2; simp [hm1] at this; omega⟩, Fin.ext rfl⟩
          rw [acceptProb_eq_measureProb, acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket,
            LayeredCircuit.run_eq_eval_ket]
          have hinit : ket (initBasis (a := 0) (repeatCopies (mFn 1) x)) =
              embedState e1 (zeroStr _) (ket (initBasis (a := 0) x)) := by
            rw [embedState_ket]; congr 1; funext q
            obtain ⟨s, rfl⟩ := hsurj q
            rw [glue_apply_emb, initBasis_apply, initBasis_apply, he1_apply]
            by_cases hs : s.1 < 1
            · rw [dite_eq_left (by simp [hm1, hs]), dite_eq_left hs, hrep]
            · rw [dite_eq_right (by simp [hm1, hs]), dite_eq_right hs]
          rw [hinit, LayeredCircuit.eval_mapWires_embedState, measureProb, measureProb]
          have heL : e1 (Fin.last (1 + 0)) = Fin.last (mFn 1 * 1 + 0) :=
            Fin.ext (by rw [he1_apply]; simp [hm1])
          refine Finset.sum_bij (fun z _ => z ∘ e1)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Function.comp_apply, heL]; exact (Finset.mem_filter.mp hz).2⟩)
            (fun z₁ _ z₂ _ h => funext fun q => by obtain ⟨s, rfl⟩ := hsurj q; exact congrFun h s)
            (fun y hy => ⟨fun q => y ⟨q.1, by have := q.2; simp [hm1] at this; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 := (Finset.mem_filter.mp hy).2
                have : (⟨(Fin.last (mFn 1 * 1 + 0) : ℕ), by simp [hm1]⟩ : Fin (1 + 0 + 1)) =
                    Fin.last (1 + 0) := Fin.ext (by simp [hm1])
                dsimp only; rwa [this]⟩, funext fun s => rfl⟩)
            (fun z _ => by
              have hag : AgreeOff e1 z (zeroStr _) := fun q hq => by
                obtain ⟨s, rfl⟩ := hsurj q; exact absurd rfl (hq s)
              rw [embedState_apply, ite_eq_left hag])
        rw [hacc', hacc x]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(((Nat.log 2 1 + 1) ^ c : ℕ) : ℝ)) := by positivity
        constructor
        · intro ht
          have hwk : weight x = k := exactWeightFn_eq_true_iff.mp ht
          rw [ite_eq_left hwk]; linarith
        · intro hf
          have hne : weight x ≠ k := exactWeightFn_eq_false_iff.mp hf
          rw [ite_eq_right hne]; exact hpos
    · have hn2 : 2 ≤ n := by omega
      have hgt : ¬(n ≤ 1) := by omega
      have hm_eq : mFn n = mRaw n := by dsimp only [mFn]; rw [ite_eq_right hgt]
      obtain ⟨a, C, hCB, hCd, hCsz, hprob⟩ := hrun₂ n k hn2 hkn
      rw [hm_eq]
      refine ⟨a, C, hCB, le_trans hCd (le_max_left _ _), by dsimp only [sTop]; omega, fun x => ?_⟩
      let L : ℕ := (Nat.log 2 n + 1) ^ c
      let T : ℕ := 2 * L + 2 * (Nat.log 2 n + 1) + 8
      have hLT : (L : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show L ≤ T by dsimp only [T]; omega)
      have hexp : Real.exp (-(T : ℝ)) ≤ (2 : ℝ) ^ (-(L : ℝ)) :=
        (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_two_rpow_neg (Nat.cast_nonneg L))
      constructor
      · intro ht
        have hwk : weight x = k := exactWeightFn_eq_true_iff.mp ht
        linarith [(hprob x).1 hwk]
      · intro hf
        have hne : weight x ≠ k := exactWeightFn_eq_false_iff.mp hf
        exact ((hprob x).2 hne).trans hexp

end Papers.arxiv_2601_03243
