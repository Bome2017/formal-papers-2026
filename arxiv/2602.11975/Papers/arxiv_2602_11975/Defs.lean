module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_11975.TensorDefs
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Core Definitions for Multi-Mode Tensor Complexity

This module extends `Papers.arxiv_2602_11975.TensorDefs` with conciseness preservation under
Kronecker powers, the uniform rank exponent `ω(T)`, weighted-wire arithmetic circuits and their
complexity measures (`ArithCircuit`, `circuitComplexity`, `asympCircuit`, `circuitExponent`),
rectangular matrix multiplication tensors and exponents (`mmTensor`, `rectMatMulExp`, `matMulExp`),
and bridges to `Cslib.Tensor`.
-/

public section

namespace Papers.arxiv_2602_11975

open scoped BigOperators Topology
open Finset Filter

/-- Conciseness is preserved under Kronecker powers. -/
theorem Tensor.IsConcise.kronPow {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {X : ι → Type*} {T : Tensor F X} (hT : T.IsConcise) (k : ℕ) :
    (T.kronPow k).IsConcise := by
  classical
  intro i
  induction k with
  | zero =>
    rw [linearIndependent_iff']
    intro s g hsum a ha
    have h1 := congrFun hsum (fun _ => Fin.elim0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Tensor.flattening_apply,
      Tensor.kronPow_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    have hs : s = {a} := by
      ext b
      simp [Subsingleton.elim b a, ha]
    rw [hs, Finset.sum_singleton] at h1
    exact h1
  | succ k ih =>
    rw [linearIndependent_iff']
    intro s g hsum f hf
    let heads : Finset (X i) := s.image (fun u => u 0)
    have hslot0 : ∀ (restRest : ∀ j : {j : ι // j ≠ i}, Fin k → X j.1)
        (x₀ : X i), x₀ ∈ heads →
        ∑ f' ∈ s.filter (fun u => u 0 = x₀),
          g f' * (T.kronPow k).flattening i (fun t => f' t.succ) restRest = 0 := by
      intro restRest
      have hlin := (linearIndependent_iff'.mp (hT i)) heads
        (fun x₀ => ∑ f' ∈ s.filter (fun u => u 0 = x₀),
          g f' * (T.kronPow k).flattening i (fun t => f' t.succ) restRest)
      refine fun x₀ hx₀ => hlin ?_ x₀ hx₀
      funext rest0
      let rest : ∀ j : {j : ι // j ≠ i}, Fin (k + 1) → X j.1 :=
        fun j => Fin.cons (rest0 j) (restRest j)
      have h0 := congrFun hsum rest
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin (k + 1) → X i => u 0)
        (fun u hu => Finset.mem_image_of_mem _ hu)]
      refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun f' hf' => ?_
      have hx0 : f' 0 = x₀ := (Finset.mem_filter.mp hf').2
      rw [mul_assoc]
      congr 1
      have hsplit : (T.kronPow (k + 1)).flattening i f' rest =
          T.flattening i x₀ rest0 * (T.kronPow k).flattening i (fun t => f' t.succ) restRest := by
        simp only [Tensor.flattening_apply, Tensor.kronPow_apply, Fin.prod_univ_succ]
        congr 1
        · congr 1
          funext j
          by_cases hji : j = i
          · subst hji; simp [hx0]
          · simp [hji, rest]
        · refine Finset.prod_congr rfl fun t _ => ?_
          congr 1
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, rest]
      rw [mul_comm]
      exact hsplit.symm
    let fiber : Finset (Fin (k + 1) → X i) := s.filter (fun u => u 0 = f 0)
    let tail : (Fin (k + 1) → X i) → (Fin k → X i) := fun u t => u t.succ
    have hinj : ∀ u ∈ fiber, ∀ v ∈ fiber, tail u = tail v → u = v := by
      intro u hu v hv huv
      funext t
      refine Fin.cases ?_ (fun t' => congrFun huv t') t
      exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    have hlin2 := (linearIndependent_iff'.mp ih) (fiber.image tail)
      (fun u => ∑ f' ∈ fiber.filter (fun w => tail w = u), g f')
    have hsum2 :
        ∑ u ∈ fiber.image tail,
          (∑ f' ∈ fiber.filter (fun w => tail w = u), g f') •
            (T.kronPow k).flattening i u = 0 := by
      funext restRest
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp_rw [Finset.sum_mul]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := fiber) (t := fiber.image tail)
        (g := tail) (fun u hu => Finset.mem_image_of_mem tail hu)
        (f := fun f' => g f' * (T.kronPow k).flattening i (tail f') restRest)
      have hcongr :
          ∑ u ∈ fiber.image tail,
            ∑ f' ∈ fiber.filter (fun w => tail w = u),
              g f' * (T.kronPow k).flattening i u restRest =
          ∑ u ∈ fiber.image tail,
            ∑ f' ∈ fiber.filter (fun w => tail w = u),
              g f' * (T.kronPow k).flattening i (tail f') restRest :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun f' hf' => by
          rw [(Finset.mem_filter.mp hf').2]
      rw [hcongr, hfib]
      exact hslot0 restRest (f 0) (Finset.mem_image_of_mem _ hf)
    have hf_mem : f ∈ fiber := Finset.mem_filter.mpr ⟨hf, rfl⟩
    have hres := hlin2 hsum2 (tail f) (Finset.mem_image_of_mem tail hf_mem)
    rw [Finset.sum_eq_single f] at hres
    · exact hres
    · intro w hw hne
      have hwf := Finset.mem_filter.mp hw
      exact absurd (hinj w hwf.1 f hf_mem hwf.2) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hf_mem, (rfl : tail f = tail f)⟩) hnot

theorem card_le_asympRank_of_isConcise {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {T : Tensor F X} (hT : T.IsConcise) (i : ι) :
    (Fintype.card (X i) : ℝ) ≤ asympRank T := by
  refine ge_of_tendsto (tendsto_asympRank T) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hcard : (Fintype.card (X i) : ℝ) ^ k ≤ (tensorRank (T.kronPow k) : ℝ) := by
    have h1 := card_le_tensorRank_of_isConcise (hT.kronPow k) i
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  calc (Fintype.card (X i) : ℝ)
      = ((Fintype.card (X i) : ℝ) ^ (k : ℝ)) ^ (k : ℝ)⁻¹ := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hkpos.ne', Real.rpow_one]
    _ = ((Fintype.card (X i) : ℝ) ^ k) ^ (k : ℝ)⁻¹ := by rw [Real.rpow_natCast]
    _ ≤ (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hcard (by positivity)

/-- The rank exponent `ω(T) = inf {β ≥ 0 | R(T^{⊗ k}) = O(n^{β k})}` of a uniform `d`-tensor
`T ∈ (F ^ n) ^ (⊗ d)`. -/
@[expose] noncomputable def rankExponent {F : Type*} [CommSemiring F] {d n : ℕ}
    (T : UniformTensor F d n) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    (tensorRank (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))}

/-- For any uniform tensor `T ∈ (F ^ n) ^ (⊗ d)` with `n ≥ 2` and `R̃(T) ≥ 1`, we have
`R̃(T) = n ^ ω(T)`. -/
theorem asympRank_eq_rpow_rankExponent {F : Type*} [CommSemiring F] {d n : ℕ}
    (hn : 2 ≤ n) (T : UniformTensor F d n) (h1 : 1 ≤ asympRank T) :
    asympRank T = (n : ℝ) ^ (rankExponent T) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  let β₀ := Real.log (asympRank T) / Real.log (n : ℝ)
  have hβ₀_nonneg : 0 ≤ β₀ := div_nonneg (Real.log_nonneg h1) hlog_pos.le
  have hpowβ₀ : (n : ℝ) ^ β₀ = asympRank T := by
    rw [Real.rpow_def_of_pos hn0, mul_div_cancel₀ _ hlog_pos.ne',
      Real.exp_log (lt_of_lt_of_le zero_lt_one h1)]
  suffices hEq : rankExponent T = β₀ by rw [hEq, hpowβ₀]
  let S := {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    (tensorRank (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))}
  have hBdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  have hNonempty : S.Nonempty := by
    refine ⟨d, Nat.cast_nonneg d, 1, fun k _ => ?_⟩
    rw [one_mul]
    have hcard := tensorRank_le_of_hasRankLe (hasRankLe_card (T.kronPow k))
    have hc : Fintype.card (∀ _ : Fin d, Fin k → Fin n) = n ^ (d * k) := by
      simp [Fintype.card_pi, Finset.prod_const, ← pow_mul, mul_comm]
    rw [hc] at hcard
    calc (tensorRank (T.kronPow k) : ℝ) ≤ ((n ^ (d * k) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (n : ℝ) ^ ((d : ℝ) * (k : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmem : β₀ + ε ∈ S := by
      refine ⟨by linarith, ?_⟩
      have hlt : asympRank T < (n : ℝ) ^ (β₀ + ε) := by
        rw [← hpowβ₀]
        exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
      have hev := (tendsto_asympRank T).eventually (gt_mem_nhds hlt)
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨K, hK⟩
      let M : ℝ := (Finset.range (K + 1)).sup' ⟨0, by simp⟩
        (fun k => (tensorRank (T.kronPow k) : ℝ)) + 1
      refine ⟨max M 1, fun k hk => ?_⟩
      by_cases hkK : K ≤ k
      · have hkn := hK k hkK
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hstep : (tensorRank (T.kronPow k) : ℝ) ≤ (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hkn.le hkpos.le
          rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hkpos.ne', Real.rpow_one,
            ← Real.rpow_mul hn0.le] at this
          exact this
        calc (tensorRank (T.kronPow k) : ℝ)
            ≤ 1 * (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) := by simpa using hstep
          _ ≤ max M 1 * (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right M 1) (Real.rpow_nonneg hn0.le _)
      · have hklt : k < K + 1 := by omega
        have hleM : (tensorRank (T.kronPow k) : ℝ) ≤ M := by
          have h1' : (tensorRank (T.kronPow k) : ℝ) ≤
              (Finset.range (K + 1)).sup' ⟨0, by simp⟩ (fun j => (tensorRank (T.kronPow j) : ℝ)) :=
            Finset.le_sup' (fun j => (tensorRank (T.kronPow j) : ℝ)) (Finset.mem_range.mpr hklt)
          linarith
        have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) :=
          Real.one_le_rpow hn1.le (by positivity)
        calc (tensorRank (T.kronPow k) : ℝ)
            ≤ M := hleM
          _ ≤ max M 1 := le_max_left M 1
          _ = max M 1 * 1 := (mul_one _).symm
          _ ≤ max M 1 * (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow1 (by positivity)
    exact csInf_le hBdd hmem
  · refine le_csInf hNonempty fun β hβ => ?_
    rcases hβ with ⟨hβ0, C, hC⟩
    have hCpos : 0 < max C 1 := by positivity
    have hlim : Tendsto (fun k : ℕ => (max C 1) ^ (k : ℝ)⁻¹ * (n : ℝ) ^ β) atTop
        (𝓝 (1 * (n : ℝ) ^ β)) := by
      refine Tendsto.mul ?_ tendsto_const_nhds
      have h0 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hcont : ContinuousAt (fun x : ℝ => (max C 1) ^ x) 0 :=
        (Real.continuous_const_rpow hCpos.ne').continuousAt
      simpa [Function.comp_def] using hcont.tendsto.comp h0
    rw [one_mul] at hlim
    have hle : asympRank T ≤ (n : ℝ) ^ β := by
      refine le_of_tendsto_of_tendsto (tendsto_asympRank T) hlim ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1' : (tensorRank (T.kronPow k) : ℝ) ≤
          max C 1 * (n : ℝ) ^ (β * (k : ℝ)) :=
        (hC k hk).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hn0.le _))
      calc (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹
          ≤ (max C 1 * (n : ℝ) ^ (β * (k : ℝ))) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1' (by positivity)
        _ = (max C 1) ^ (k : ℝ)⁻¹ * ((n : ℝ) ^ (β * (k : ℝ))) ^ (k : ℝ)⁻¹ :=
            Real.mul_rpow hCpos.le (Real.rpow_nonneg hn0.le _)
        _ = (max C 1) ^ (k : ℝ)⁻¹ * (n : ℝ) ^ β := by
            rw [← Real.rpow_mul hn0.le, mul_assoc, mul_inv_cancel₀ hkpos.ne', mul_one]
    rw [← hpowβ₀] at hle
    exact (Real.rpow_le_rpow_left_iff hn1).mp hle

/-! ### Weighted-wire arithmetic circuits -/

/-- A gate at topological index `i` in a weighted-wire arithmetic circuit over `F` in variables
`σ`. Incoming wires carry field weights and connect strictly earlier gates `j < i`. -/
inductive ArithGate (F : Type*) (σ : Type*) (i : ℕ) : Type _
  | input (x : σ)
  | const (c : F)
  | add (wires : List (Fin i × F))
  | mul (wires : List (Fin i × F))

/-- The number of incoming wires of a gate. -/
@[expose] def ArithGate.wireCount {F σ : Type*} {i : ℕ} : ArithGate F σ i → ℕ
  | .input _ => 0
  | .const _ => 0
  | .add ws => ws.length
  | .mul ws => ws.length

@[simp] theorem ArithGate.wireCount_input {F σ : Type*} {i : ℕ} (x : σ) :
    (ArithGate.input x : ArithGate F σ i).wireCount = 0 := rfl

@[simp] theorem ArithGate.wireCount_const {F σ : Type*} {i : ℕ} (c : F) :
    (ArithGate.const c : ArithGate F σ i).wireCount = 0 := rfl

@[simp] theorem ArithGate.wireCount_add {F σ : Type*} {i : ℕ} (ws : List (Fin i × F)) :
    (ArithGate.add ws : ArithGate F σ i).wireCount = ws.length := rfl

@[simp] theorem ArithGate.wireCount_mul {F σ : Type*} {i : ℕ} (ws : List (Fin i × F)) :
    (ArithGate.mul ws : ArithGate F σ i).wireCount = ws.length := rfl

/-- A single-output weighted-wire arithmetic circuit over `F` in variables `σ`, represented as a
topologically ordered DAG with `numGates` gates and output gate `output`. -/
structure ArithCircuit (F : Type*) (σ : Type*) where
  /-- Number of gates in the DAG. -/
  numGates : ℕ
  /-- Gate specification at each topological index `i : Fin numGates`. -/
  gates : ∀ i : Fin numGates, ArithGate F σ i.1
  /-- Index of the designated output gate. -/
  output : Fin numGates

/-- The size of a weighted-wire arithmetic circuit is its total number of wires. -/
@[expose] def ArithCircuit.size {F σ : Type*} (C : ArithCircuit F σ) : ℕ :=
  ∑ i : Fin C.numGates, (C.gates i).wireCount

theorem ArithCircuit.size_eq_sum {F σ : Type*} (C : ArithCircuit F σ) :
    C.size = ∑ i : Fin C.numGates, (C.gates i).wireCount := rfl

/-- Evaluate gate `i` of a weighted-wire arithmetic circuit as a formal polynomial in
`MvPolynomial σ F`. -/
@[expose] noncomputable def ArithCircuit.evalGateAux {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) : ∀ (i : ℕ), i < C.numGates → MvPolynomial σ F
  | i, hi =>
    match C.gates ⟨i, hi⟩ with
    | .input x => MvPolynomial.X x
    | .const c => MvPolynomial.C c
    | .add ws =>
      (ws.map fun p => MvPolynomial.C p.2 * C.evalGateAux p.1.1 (Nat.lt_trans p.1.2 hi)).sum
    | .mul ws =>
      (ws.map fun p => MvPolynomial.C p.2 * C.evalGateAux p.1.1 (Nat.lt_trans p.1.2 hi)).prod
termination_by i => i

/-- The formal polynomial computed at gate `i : Fin C.numGates`. -/
@[expose] noncomputable def ArithCircuit.evalGate {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) (i : Fin C.numGates) : MvPolynomial σ F :=
  C.evalGateAux i.1 i.2

/-- The formal polynomial computed at the output gate of `C`. -/
@[expose] noncomputable def ArithCircuit.eval {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) : MvPolynomial σ F :=
  C.evalGate C.output

theorem ArithCircuit.eval_eq_evalGate {F σ : Type*} [CommSemiring F] (C : ArithCircuit F σ) :
    C.eval = C.evalGate C.output := rfl

theorem ArithCircuit.evalGate_input {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) (i : Fin C.numGates) {x : σ} (h : C.gates i = .input x) :
    C.evalGate i = MvPolynomial.X x := by
  unfold ArithCircuit.evalGate ArithCircuit.evalGateAux
  rw [h]

theorem ArithCircuit.evalGate_const {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) (i : Fin C.numGates) {c : F} (h : C.gates i = .const c) :
    C.evalGate i = MvPolynomial.C c := by
  unfold ArithCircuit.evalGate ArithCircuit.evalGateAux
  rw [h]

theorem ArithCircuit.evalGate_add {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) (i : Fin C.numGates) {ws : List (Fin i.1 × F)}
    (h : C.gates i = .add ws) :
    C.evalGate i =
      (ws.map fun p => MvPolynomial.C p.2 * C.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩).sum := by
  unfold ArithCircuit.evalGate
  conv_lhs => unfold ArithCircuit.evalGateAux
  rw [h]

theorem ArithCircuit.evalGate_mul {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) (i : Fin C.numGates) {ws : List (Fin i.1 × F)}
    (h : C.gates i = .mul ws) :
    C.evalGate i =
      (ws.map fun p => MvPolynomial.C p.2 * C.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩).prod := by
  unfold ArithCircuit.evalGate
  conv_lhs => unfold ArithCircuit.evalGateAux
  rw [h]

/-- The arithmetic circuit complexity `C(P)` of a polynomial `P : MvPolynomial σ F`: the minimum
wire count of a weighted-wire arithmetic circuit computing `P`. -/
@[expose] noncomputable def polyCircuitComplexity {F σ : Type*} [CommSemiring F]
    (P : MvPolynomial σ F) : ℕ :=
  sInf {s : ℕ | ∃ C : ArithCircuit F σ, C.eval = P ∧ C.size = s}

/-- The arithmetic circuit complexity `C(T)` of a tensor `T`: the minimum wire count of a
weighted-wire arithmetic circuit computing `T.toMvPolynomial`. -/
@[expose] noncomputable def circuitComplexity {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) : ℕ :=
  polyCircuitComplexity T.toMvPolynomial

theorem circuitComplexity_eq {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    circuitComplexity T = polyCircuitComplexity T.toMvPolynomial := rfl

/-- The asymptotic circuit complexity `C̃(T) = limsup_{k → ∞} C(T^{⊗ k})^{1/k}`. -/
@[expose] noncomputable def asympCircuit {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) : ℝ :=
  Filter.limsup (fun k : ℕ => (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹) Filter.atTop

theorem asympCircuit_eq_limsup {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    asympCircuit T =
      Filter.limsup (fun k : ℕ => (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹)
        Filter.atTop := rfl

/-- The circuit exponent `η(T) = inf {β ≥ 0 | C(T^{⊗ k}) = O(n^{β k})}` of a uniform `d`-tensor
`T ∈ (F ^ n) ^ (⊗ d)`. -/
@[expose] noncomputable def circuitExponent {F : Type*} [CommSemiring F] {d n : ℕ}
    (T : UniformTensor F d n) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))}

theorem circuitExponent_eq_sInf {F : Type*} [CommSemiring F] {d n : ℕ}
    (T : UniformTensor F d n) :
    circuitExponent T = sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} := rfl

/-! ### Matrix multiplication tensors, exponents, and Cslib bridges -/

/-- The mode index family for the `a × b` by `b × c` matrix multiplication tensor
`⟨a, b, c⟩`. -/
@[expose] def mmModes (a b c : ℕ) : Fin 3 → Type
  | 0 => Fin a × Fin b
  | 1 => Fin b × Fin c
  | 2 => Fin c × Fin a

instance (a b c : ℕ) (i : Fin 3) : Fintype (mmModes a b c i) :=
  match i with
  | 0 => inferInstanceAs (Fintype (Fin a × Fin b))
  | 1 => inferInstanceAs (Fintype (Fin b × Fin c))
  | 2 => inferInstanceAs (Fintype (Fin c × Fin a))

instance (a b c : ℕ) (i : Fin 3) : DecidableEq (mmModes a b c i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq (Fin a × Fin b))
  | 1 => inferInstanceAs (DecidableEq (Fin b × Fin c))
  | 2 => inferInstanceAs (DecidableEq (Fin c × Fin a))

/-- The rectangular matrix multiplication tensor `⟨a, b, c⟩` over `F`, with entry `1` at
`((i, j), (j', k), (k', i'))` when `j = j'`, `k = k'`, `i = i'`, and `0` otherwise. -/
@[expose] def mmTensor (F : Type*) [Semiring F] (a b c : ℕ) : Tensor F (mmModes a b c) :=
  fun idx =>
    if (idx 0).2 = (idx 1).1 ∧ (idx 1).2 = (idx 2).1 ∧ (idx 2).2 = (idx 0).1 then 1 else 0

theorem mmTensor_apply (F : Type*) [Semiring F] (a b c : ℕ) (idx : ∀ i, mmModes a b c i) :
    mmTensor F a b c idx =
      if (idx 0).2 = (idx 1).1 ∧ (idx 1).2 = (idx 2).1 ∧ (idx 2).2 = (idx 0).1 then 1 else 0 :=
  rfl

/-- The exponent of rectangular matrix multiplication `ω(t)`: the infimum of `β` such that
`R(⟨n, ⌈n^t⌉, n⟩) = O(n^β)`. -/
@[expose] noncomputable def rectMatMulExp (F : Type*) [CommSemiring F] (t : ℝ) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ t)) n) : ℝ) ≤ C * (n : ℝ) ^ β}

theorem rectMatMulExp_eq_sInf (F : Type*) [CommSemiring F] (t : ℝ) :
    rectMatMulExp F t = sInf {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (tensorRank (mmTensor F n (Nat.ceil ((n : ℝ) ^ t)) n) : ℝ) ≤ C * (n : ℝ) ^ β} := rfl

/-- The exponent of square matrix multiplication `ω = ω(1)` defined via tensor rank. -/
@[expose] noncomputable def matMulExp (F : Type*) [CommSemiring F] : ℝ :=
  rectMatMulExp F 1

theorem matMulExp_eq_rectMatMulExp (F : Type*) [CommSemiring F] :
    matMulExp F = rectMatMulExp F 1 := rfl

/-- Convert a 3-tensor in `Cslib.Tensor F X Y Z` to a `Fin 3`-mode `Tensor F ![X, Y, Z]`. -/
@[expose] def ofCslibTensor.{u} {F : Type*} {X Y Z : Type u} (T : Cslib.Tensor F X Y Z) :
    Tensor F ![X, Y, Z] :=
  fun idx => T (idx 0) (idx 1) (idx 2)

/-- Convert a `Fin 3`-mode `Tensor F ![X, Y, Z]` to a `Cslib.Tensor F X Y Z`. -/
@[expose] def toCslibTensor.{u} {F : Type*} {X Y Z : Type u} (T : Tensor F ![X, Y, Z]) :
    Cslib.Tensor F X Y Z :=
  fun x y z => T fun i => match i with | 0 => x | 1 => y | 2 => z

theorem hasRankLe_of_cslib_rank.{u} {F : Type*} {X Y Z : Type u} [CommSemiring F]
    {T : Cslib.Tensor F X Y Z} {r : ℕ}
    (h : Cslib.Tensor.Rank r T) : HasRankLe (ofCslibTensor T) r := by
  rcases h with ⟨α, β, γ, hT⟩
  refine ⟨fun _ => 1, fun k i => match i with
    | 0 => fun x => α k x
    | 1 => fun y => β k y
    | 2 => fun z => γ z k, ?_⟩
  funext idx
  simp only [ofCslibTensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul,
    Tensor.rankOne_apply, Fin.prod_univ_three]
  rw [← hT]
  simp only [Cslib.Tensor.restrict, Cslib.Tensor.unit]
  have hsum : ∀ x y z,
      (∑ x' : Fin r, ∑ y' : Fin r, ∑ z' : Fin r,
        α x' x * β y' y * γ z z' * (if x' = y' ∧ y' = z' then (1 : F) else 0)) =
      ∑ k : Fin r, α k x * β k y * γ z k := by
    intro x y z
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [mul_assoc]
      · intro z' _ hzk
        simp [Ne.symm hzk]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    · intro y' _ hyk
      refine Finset.sum_eq_zero fun z' _ => ?_
      simp [Ne.symm hyk]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  simpa [mul_assoc] using hsum (idx 0) (idx 1) (idx 2)

end Papers.arxiv_2602_11975
