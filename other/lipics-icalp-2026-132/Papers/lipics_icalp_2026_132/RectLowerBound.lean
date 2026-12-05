module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Data.Nat.Log
public import Papers.lipics_icalp_2026_132.Basic

import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Arithmetic.VP
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Hypercube Upper Bounds and Rectangle-Cover Lower Bounds over Min-Plus Semirings (`§3`)

This module supplies the two core engines behind the `VP = VNP^{[r(n)]}` vs. `VP ≠ VNP^{[r(n)]}`
dichotomy (**Theorem 1** and **Remark 7** of `lipics-icalp-2026-132`) over `MinPlusReal` (`R`) and
`MinPlusNNReal` (`R⁺`):

1. **Monotonicity Upper Bound (`hypercubeFunSum_eq_sum_complemented`,
   `exists_circuit_of_hypercubeFunSum`, `vnpComp_eq_vpFun_of_log_bound`)**:
   In any `MinTropical R`, every uncomplemented Boolean hypercube bit is minimized at `1` (`true`,
   tropical weight `0`), so `hypercubeFunSum` depends only on the `2 ^ r` assignments to the `r`
   complemented hypercube variables. When `r(n) = O(log n)` this gives polynomial-size circuits
   (`VNPComp S r = VPFun S`); in general it yields `≤ 2 ^ (r' n) * (s n + 3) + 1`-gate circuits.

2. **Rectangle-Cover Circuit Lower Bound (`circuit_rectangle_cover`,
   `circuit_rectangle_cover_real`, `circuit_rectangle_cover_nnreal`)**:
   For any `D`-uniform family `M` of `D`-element subsets of `Fin N` (`3 ≤ D`), any arithmetic
   circuit `C` over `MinPlusReal` or `MinPlusNNReal` functionally computing
   `subsetPoly M = ∑_{m ∈ M} ∏_{i ∈ m} X_i` induces a cover `m ↦ (g(m), A(m), B(m))` with
   `g(m) < C.size`, `A(m) ∩ B(m) = ∅`, `A(m) ∪ B(m) = m`, `D / 3 < |A(m)| ≤ 2 * (D / 3)`, and
   `∀ m₁ m₂, g(m₁) = g(m₂) → ∃ m' ∈ M, m' ⊆ A(m₁) ∪ B(m₂)`.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Part 1: Monotonicity reduction for complemented hypercube sums (`§3`) -/

section HypercubeUpper

/-- Canonical padded hypercube assignment agreeing with `σ : Fin r → Bool` on the first `r`
positions and setting all remaining uncomplemented positions `j ≥ r` to `true` (`1`, weight `0`). -/
@[expose] def paddedHypercubeAssign {q r : ℕ} (σ : Fin r → Bool) : Fin q → Bool :=
  fun j => if hj : j.val < r then σ ⟨j.val, hj⟩ else true

theorem hypercubeInput_pad_le {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {n q r : ℕ} (hr : r ≤ q) (x : Fin n → MinTropical R) (e : Fin q → Bool) :
    let σ : Fin r → Bool := fun k => e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩
    ∀ i : Fin (n + q + r),
      hypercubeInput r hr x (paddedHypercubeAssign σ) i ≤ hypercubeInput r hr x e i := by
  intro σ i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simp [hypercubeInput_eq]
    | right j =>
      simp only [hypercubeInput_eq, Fin.append_left, Fin.append_right]
      dsimp only [paddedHypercubeAssign]
      split_ifs with hj
      · rfl
      · simpa using one_le_boolToSemiring (R := R) (e j)
  | right k =>
    simp only [hypercubeInput_eq, Fin.append_right, paddedHypercubeAssign, k.isLt, ↓reduceDIte]
    rfl

private theorem minTropical_untrop_sum {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {ι : Type*} (s : Finset ι) (f : ι → MinTropical R) :
    (∑ i ∈ s, f i).untrop = s.inf (fun i => (f i).untrop) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MinTropical.untrop_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.inf_insert, ← ih]
    rfl

private theorem minTropical_sum_le_of_mem {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {ι : Type*} (s : Finset ι) (f : ι → MinTropical R) {a : ι} (ha : a ∈ s) :
    ∑ i ∈ s, f i ≤ f a := by
  change (∑ i ∈ s, f i).untrop ≤ (f a).untrop
  rw [minTropical_untrop_sum]
  exact Finset.inf_le ha

private theorem minTropical_le_sum_iff {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {ι : Type*} (s : Finset ι) (f : ι → MinTropical R) (c : MinTropical R) :
    c ≤ ∑ i ∈ s, f i ↔ ∀ i ∈ s, c ≤ f i := by
  change c.untrop ≤ (∑ i ∈ s, f i).untrop ↔ ∀ i ∈ s, c.untrop ≤ (f i).untrop
  rw [minTropical_untrop_sum, Finset.le_inf_iff]

/-- In any `MinTropical R`, a hypercube sum over `q` bits with `r` complemented collapses to a
sum over only the `2 ^ r` assignments to the `r` complemented bits. -/
theorem hypercubeFunSum_eq_sum_complemented {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {n q r : ℕ} (hr : r ≤ q) (g : MvPolynomial (Fin (n + q + r)) (MinTropical R))
    (x : Fin n → MinTropical R) :
    hypercubeFunSum q r hr g x =
      ∑ σ : Fin r → Bool,
        MvPolynomial.eval (hypercubeInput r hr x (paddedHypercubeAssign σ)) g := by
  rw [hypercubeFunSum_eq]
  apply le_antisymm
  · rw [minTropical_le_sum_iff]
    intro σ _
    exact minTropical_sum_le_of_mem (Finset.univ : Finset (Fin q → Bool)) _
      (Finset.mem_univ (paddedHypercubeAssign σ))
  · rw [minTropical_le_sum_iff]
    intro e _
    let σ : Fin r → Bool := fun k => e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩
    refine le_trans (minTropical_sum_le_of_mem (Finset.univ : Finset (Fin r → Bool)) _
      (Finset.mem_univ σ)) ?_
    exact mvPolynomial_eval_mono g (hypercubeInput_pad_le hr x e)

private def constZeroOneProgram (K : Type*) [Zero K] [One K] (n : ℕ) :
    Program (arithSignature K) n 2 :=
  ((Program.empty : Program (arithSignature K) n 0).gate ⟨.const 0, Fin.elim0⟩).gate
    ⟨.const 1, Fin.elim0⟩

private theorem eval_constZeroOneProgram {K : Type*} [CommSemiring K] {n : ℕ} (x : Fin n → K) :
    (constZeroOneProgram K n).trace (arithInterpretation K) x (.gate 0) = 0 ∧
    (constZeroOneProgram K n).trace (arithInterpretation K) x (.gate 1) = 1 := by
  constructor
  · have h0 : (.gate (0 : Fin 2) : Wire n 2) = (Wire.gate 0).castSucc := rfl
    rw [constZeroOneProgram, h0, Program.trace_gate_castSucc]
    have hl : (Wire.gate (0 : Fin 1) : Wire n 1) = .gate (Fin.last 0) := rfl
    rw [hl]
    exact Program.eval_gate_last _ _ _ _
  · have h1 : (.gate (1 : Fin 2) : Wire n 2) = .gate (Fin.last 1) := rfl
    rw [constZeroOneProgram, h1]
    exact Program.eval_gate_last _ _ _ _

private def feedHypercubeCircuit (K : Type*) [Zero K] [One K] {n q r : ℕ}
    (σ : Fin r → Bool) :
    Circuit (arithSignature K) n (n + q + r) where
  size := 2
  program := constZeroOneProgram K n
  outputs i :=
    if h1 : i.val < n then .input ⟨i.val, h1⟩
    else if h2 : i.val < n + q then
      if paddedHypercubeAssign (q := q) σ ⟨i.val - n, by omega⟩ then .gate 1 else .gate 0
    else
      if !(σ ⟨i.val - (n + q), by omega⟩) then .gate 1 else .gate 0

private theorem eval_feedHypercubeCircuit {K : Type*} [CommSemiring K] {n q r : ℕ}
    (hr : r ≤ q) (σ : Fin r → Bool) (x : Fin n → K) :
    (feedHypercubeCircuit K (q := q) σ).eval (arithInterpretation K) x =
      hypercubeInput r hr x (paddedHypercubeAssign σ) := by
  have hcz := eval_constZeroOneProgram (K := K) x
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      have hi : (Fin.castAdd r (Fin.castAdd q i)).val < n := by simp
      dsimp only [Circuit.eval, feedHypercubeCircuit]
      rw [Function.comp_apply]
      split_ifs
      simp [hypercubeInput_eq]
    | right j =>
      have h1 : ¬ ((Fin.castAdd r (Fin.natAdd n j)).val < n) := by simp
      have h2 : (Fin.castAdd r (Fin.natAdd n j)).val < n + q := by simp
      have hpad : hypercubeInput (K := K) r hr x (paddedHypercubeAssign σ)
          (Fin.castAdd r (Fin.natAdd n j)) =
          boolToSemiring (paddedHypercubeAssign σ j) := by
        simp [hypercubeInput_eq]
      rw [hpad]
      dsimp only [Circuit.eval, feedHypercubeCircuit]
      rw [Function.comp_apply]
      have hsub : (⟨(Fin.castAdd r (Fin.natAdd n j)).val - n, by omega⟩ : Fin q) = j :=
        Fin.ext (by simp)
      split_ifs with ha
      · rw [hsub] at ha
        rw [ha]
        exact hcz.2
      · rw [hsub] at ha
        cases hval : paddedHypercubeAssign (q := q) σ j
        · simp only [boolToSemiring_false]
          exact hcz.1
        · exact absurd hval ha
  | right k =>
    have h1 : ¬ ((Fin.natAdd (n + q) k).val < n) := by simp; omega
    have h2 : ¬ ((Fin.natAdd (n + q) k).val < n + q) := by simp
    have hlt : k.val < r := k.isLt
    have hk : paddedHypercubeAssign (q := q) σ ⟨k.val, Nat.lt_of_lt_of_le hlt hr⟩ = σ k := by
      simp [paddedHypercubeAssign, hlt]
    have hpad : hypercubeInput (K := K) r hr x (paddedHypercubeAssign σ)
        (Fin.natAdd (n + q) k) = boolToSemiring (!(σ k)) := by
      simp [hypercubeInput_eq, hk]
    rw [hpad]
    dsimp only [Circuit.eval, feedHypercubeCircuit]
    rw [Function.comp_apply]
    have hsub : (⟨(Fin.natAdd (n + q) k).val - (n + q), by omega⟩ : Fin r) = k :=
      Fin.ext (by simp)
    split_ifs with ha
    · rw [hsub] at ha
      rw [ha]
      exact hcz.2
    · rw [hsub] at ha
      cases hσ : σ k
      · simp [hσ] at ha
      · simp only [Bool.not_true, boolToSemiring_false]
        exact hcz.1

private def addTwoCircuit (K : Type*) : Circuit (arithSignature K) 2 1 where
  size := 1
  program := (Program.empty : Program (arithSignature K) 2 0).gate
    ⟨.add, ![.input 0, .input 1]⟩
  outputs _ := .gate 0

private theorem eval_addTwoCircuit {K : Type*} [CommSemiring K] (a b : K) :
    (addTwoCircuit K).eval (arithInterpretation K) ![a, b] 0 = a + b := by
  have h := Program.eval_gate_last (Program.empty : Program (arithSignature K) 2 0)
    ⟨.add, ![.input 0, .input 1]⟩ (arithInterpretation K) ![a, b]
  have h0 : (.gate (0 : Fin 1) : Wire 2 1) = .gate (Fin.last 0) := rfl
  dsimp only [Circuit.eval, addTwoCircuit]
  rw [Function.comp_apply, h0]
  change (Program.empty.gate _).eval (arithInterpretation K) ![a, b] (Fin.last 0) = a + b
  rw [h]
  rfl

private def constZeroCircuit (K : Type*) [Zero K] (n : ℕ) : Circuit (arithSignature K) n 1 where
  size := 1
  program := (Program.empty : Program (arithSignature K) n 0).gate ⟨.const 0, Fin.elim0⟩
  outputs _ := .gate 0

private theorem eval_constZeroCircuit {K : Type*} [CommSemiring K] {n : ℕ} (x : Fin n → K) :
    (constZeroCircuit K n).eval (arithInterpretation K) x 0 = 0 := by
  have h := Program.eval_gate_last (Program.empty : Program (arithSignature K) n 0)
    ⟨.const 0, Fin.elim0⟩ (arithInterpretation K) x
  have h0 : (.gate (0 : Fin 1) : Wire n 1) = .gate (Fin.last 0) := rfl
  dsimp only [Circuit.eval, constZeroCircuit]
  rw [Function.comp_apply, h0]
  change (Program.empty.gate _).eval (arithInterpretation K) x (Fin.last 0) = 0
  rw [h]
  rfl

private def sumCircuitList {K : Type*} [Zero K] {n : ℕ} :
    List (Circuit (arithSignature K) n 1) → Circuit (arithSignature K) n 1
  | [] => constZeroCircuit K n
  | c :: cs => (addTwoCircuit K).comp (c.append (sumCircuitList cs))

private theorem size_sumCircuitList {K : Type*} [Zero K] {n : ℕ}
    (cs : List (Circuit (arithSignature K) n 1)) :
    (sumCircuitList cs).size ≤ (cs.map Circuit.size).sum + cs.length + 1 := by
  induction cs with
  | nil => simp [sumCircuitList, constZeroCircuit]
  | cons c cs ih =>
    simp only [sumCircuitList, Circuit.size_comp, Circuit.size_append, addTwoCircuit,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem eval_sumCircuitList {K : Type*} [CommSemiring K] {n : ℕ}
    (cs : List (Circuit (arithSignature K) n 1)) (x : Fin n → K) :
    (sumCircuitList cs).eval (arithInterpretation K) x 0 =
      (cs.map fun c => c.eval (arithInterpretation K) x 0).sum := by
  induction cs with
  | nil => simp [sumCircuitList, eval_constZeroCircuit]
  | cons c cs ih =>
    simp only [sumCircuitList, Circuit.eval_comp, Circuit.eval_append, List.map_cons, List.sum_cons]
    have hvec : Fin.append (c.eval (arithInterpretation K) x)
        ((sumCircuitList cs).eval (arithInterpretation K) x) =
        ![c.eval (arithInterpretation K) x 0,
          (sumCircuitList cs).eval (arithInterpretation K) x 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec, eval_addTwoCircuit, ih]

/-- Given any circuit `c` computing `g` functionally, build a circuit of size at most
`2 ^ r * (c.size + 3) + 1` functionally computing `hypercubeFunSum q r hr g` over any
`MinTropical R`. -/
theorem exists_circuit_of_hypercubeFunSum {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {n q r : ℕ} (hr : r ≤ q) (g : MvPolynomial (Fin (n + q + r)) (MinTropical R))
    (c : Circuit (arithSignature (MinTropical R)) (n + q + r) 1) (hc : ComputesPolyFun c g) :
    ∃ c' : Circuit (arithSignature (MinTropical R)) n 1,
      c'.size ≤ 2 ^ r * (c.size + 3) + 1 ∧
      ∀ x : Fin n → MinTropical R,
        c'.eval (arithInterpretation (MinTropical R)) x 0 = hypercubeFunSum q r hr g x := by
  let assigns : List (Fin r → Bool) := (Finset.univ : Finset (Fin r → Bool)).toList
  let cs : List (Circuit (arithSignature (MinTropical R)) n 1) :=
    assigns.map fun σ => c.comp (feedHypercubeCircuit (MinTropical R) (q := q) σ)
  refine ⟨sumCircuitList cs, ?_, fun x => ?_⟩
  · have hlen : assigns.length = 2 ^ r := by
      simp [assigns, Finset.length_toList]
    have hsum_sz : (cs.map Circuit.size).sum = 2 ^ r * (2 + c.size) := by
      have hmap : cs.map Circuit.size = List.replicate (2 ^ r) (2 + c.size) := by
        apply List.ext_getElem
        · simp [cs, hlen]
        · intro i hi1 hi2
          simp [cs, Circuit.size_comp, feedHypercubeCircuit]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hcs_len : cs.length = 2 ^ r := by simp [cs, hlen]
    have hbd := size_sumCircuitList cs
    rw [hsum_sz, hcs_len] at hbd
    calc (sumCircuitList cs).size
        ≤ 2 ^ r * (2 + c.size) + 2 ^ r + 1 := hbd
      _ = 2 ^ r * (c.size + 3) + 1 := by ring
  · rw [eval_sumCircuitList, hypercubeFunSum_eq_sum_complemented]
    have hmap : (cs.map fun cᵢ => cᵢ.eval (arithInterpretation (MinTropical R)) x 0) =
        assigns.map fun σ =>
          MvPolynomial.eval (hypercubeInput r hr x (paddedHypercubeAssign σ)) g := by
      simp only [cs, List.map_map]
      refine List.map_congr_left fun σ _ => ?_
      rw [Function.comp_apply, Circuit.eval_comp, eval_feedHypercubeCircuit]
      exact hc _
    rw [hmap]
    dsimp only [assigns]
    have hsum_list : ∀ (s : Finset (Fin r → Bool)) (f : (Fin r → Bool) → MinTropical R),
        (s.toList.map f).sum = ∑ σ ∈ s, f σ := fun s f => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    exact hsum_list _ _

/-- When `r = 0` (no complemented hypercube variables), `VNPComp (MinTropical R) (fun _ => 0)`
collapses to `VPFun (MinTropical R)` (`§3`). -/
theorem vnpComp_zero_eq_vpFun {R : Type*} [LinearOrderedAddCommMonoidWithTop R] :
    VNPComp (MinTropical R) (fun _ => 0) = VPFun (MinTropical R) := by
  apply Set.Subset.antisymm
  · rintro f ⟨hpf, q, r', hr'q, hr'0, g, ⟨_, c, hcsz, hceval⟩, hfg⟩
    choose c' hsz' hev' using fun n =>
      exists_circuit_of_hypercubeFunSum (hr'q n) (g n) (c n) (hceval n)
    refine ⟨hpf, c', ?_, fun n x => ?_⟩
    · refine ((hcsz.add (PolynomiallyBounded.const 3)).add
        (PolynomiallyBounded.const 1)).mono_of_le fun n => ?_
      have h0 : r' n = 0 := Nat.eq_zero_of_le_zero (hr'0 n)
      have hpow0 : 2 ^ r' n = 1 := by rw [h0, pow_zero]
      have hbd := hsz' n
      rw [hpow0, one_mul] at hbd
      exact hbd
    · rw [hev' n x, hfg n x]
  · exact VPFun_subset_VNPComp _

/-- When `r n ≤ A * Nat.log 2 (n + 1) + B` (`r(n) = O(log n)`), `VNPComp S r = VPFun S` over any
`MinTropical R` (`Theorem 1` upper bound, `§3`). -/
theorem vnpComp_eq_vpFun_of_log_bound {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {r : ℕ → ℕ} {A B : ℕ} (hr : ∀ n, r n ≤ A * Nat.log 2 (n + 1) + B) :
    VNPComp (MinTropical R) r = VPFun (MinTropical R) := by
  apply Set.Subset.antisymm
  · rintro f ⟨hpf, q, r', hr'q, hr'le, g, ⟨_, c, hcsz, hceval⟩, hfg⟩
    choose c' hsz' hev' using fun n =>
      exists_circuit_of_hypercubeFunSum (hr'q n) (g n) (c n) (hceval n)
    refine ⟨hpf, c', ?_, fun n x => (hev' n x).trans (hfg n x).symm⟩
    have hpow : PolynomiallyBounded (fun n => 2 ^ r' n) := by
      refine PolynomiallyBounded.mono_of_le
        ((PolynomiallyBounded.const (2 ^ B)).mul
          ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow A)) fun n => ?_
      calc 2 ^ r' n
          ≤ 2 ^ (A * Nat.log 2 (n + 1) + B) :=
            Nat.pow_le_pow_right (by omega) ((hr'le n).trans (hr n))
        _ = 2 ^ B * (2 ^ Nat.log 2 (n + 1)) ^ A := by
            rw [pow_add, pow_mul', mul_comm (2 ^ B)]
        _ ≤ 2 ^ B * (n + 1) ^ A :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
              (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) A)
    exact ((hpow.mul (hcsz.add (PolynomiallyBounded.const 3))).add
      (PolynomiallyBounded.const 1)).mono_of_le hsz'
  · exact VPFun_subset_VNPComp r

/-- For any complement budget `r : ℕ → ℕ`, every family in `VNPComp (MinTropical R) r` admits
circuits of size `≤ 2 ^ (r' n) * (s n + 3) + 1` with `r' ≤ r` and `s` polynomially bounded
(`Remark 7` upper bound, `§3`). -/
theorem vnpComp_subexp_upper_bound {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {r : ℕ → ℕ} {f : PolynomialFamily (MinTropical R)}
    (hf : f ∈ VNPComp (MinTropical R) r) :
    ∃ (r' s : ℕ → ℕ), (∀ n, r' n ≤ r n) ∧ PolynomiallyBounded s ∧
      ∀ n, ∃ c : Circuit (arithSignature (MinTropical R)) (f.vars n) 1,
        c.size ≤ 2 ^ r' n * (s n + 3) + 1 ∧ ComputesPolyFun c (f.poly n) := by
  rcases hf with ⟨_, q, r', hr'q, hr'le, g, ⟨_, c, hcsz, hceval⟩, hfg⟩
  choose c' hsz' hev' using fun n =>
    exists_circuit_of_hypercubeFunSum (hr'q n) (g n) (c n) (hceval n)
  exact ⟨r', fun n => (c n).size, hr'le, hcsz, fun n =>
    ⟨c' n, hsz' n, fun x => (hev' n x).trans (hfg n x).symm⟩⟩

end HypercubeUpper

/-! ### Part 2: Rectangle-Cover Circuit Lower Bound (`§3`) -/

section RectLowerBound

/-- Indicator `0-1` exponent vector for a subset `m : Finset (Fin N)`. -/
@[expose] noncomputable def indicatorMonomial {N : ℕ} (m : Finset (Fin N)) : Fin N →₀ ℕ :=
  ∑ i ∈ m, Finsupp.single i 1

private theorem finsupp_finset_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin N →₀ ℕ)) (i : Fin N) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => simp [ha]

theorem indicatorMonomial_apply {N : ℕ} (m : Finset (Fin N)) (i : Fin N) :
    indicatorMonomial m i = if i ∈ m then 1 else 0 := by
  classical
  simp only [indicatorMonomial, finsupp_finset_sum_apply]
  by_cases hi : i ∈ m
  · rw [ite_eq_left_iff.mpr fun h => absurd hi h, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro h
      exact absurd hi h
  · rw [ite_eq_right_iff.mpr fun h => absurd h hi]
    exact Finset.sum_eq_zero fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [hne]

@[simp] theorem support_indicatorMonomial {N : ℕ} (m : Finset (Fin N)) :
    (indicatorMonomial m).support = m := by
  ext i
  simp [Finsupp.mem_support_iff, indicatorMonomial_apply]

/-- The multilinear polynomial `F_M(X) = ∑_{m ∈ M} ∏_{i ∈ m} X_i` associated to a collection
`M : Finset (Finset (Fin N))` of subsets of `Fin N`. -/
@[expose] noncomputable def subsetPoly (K : Type*) [CommSemiring K] {N : ℕ}
    (M : Finset (Finset (Fin N))) : MvPolynomial (Fin N) K :=
  ∑ m ∈ M, ∏ i ∈ m, X i

theorem subsetPoly_eq (K : Type*) [CommSemiring K] {N : ℕ}
    (M : Finset (Finset (Fin N))) :
    subsetPoly K M = ∑ m ∈ M, ∏ i ∈ m, X i := rfl

private theorem subsetPoly_eval_bool {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {N : ℕ} (M : Finset (Finset (Fin N))) (S : Finset (Fin N)) :
    let x : Fin N → MinTropical R := fun i => if i ∈ S then 1 else 0
    MvPolynomial.eval x (subsetPoly (MinTropical R) M) =
      if ∃ m ∈ M, m ⊆ S then 1 else 0 := by
  classical
  intro x
  simp only [subsetPoly, map_sum, map_prod, eval_X]
  by_cases h : ∃ m ∈ M, m ⊆ S
  · rcases h with ⟨m₀, hm₀, hm₀S⟩
    rw [ite_eq_left_iff.mpr fun hn => absurd ⟨m₀, hm₀, hm₀S⟩ hn]
    apply le_antisymm
    · refine le_trans (minTropical_sum_le_of_mem M _ hm₀) ?_
      rw [Finset.prod_eq_one fun i hi => by simp [x, hm₀S hi]]
    · rw [minTropical_le_sum_iff]
      intro m _
      by_cases hmS : m ⊆ S
      · rw [Finset.prod_eq_one fun i hi => by simp [x, hmS hi]]
      · obtain ⟨i, him, hiS⟩ := Finset.not_subset.mp hmS
        rw [Finset.prod_eq_zero him (by simp [x, hiS])]
        exact MinTropical.le_zero 1
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
    exact Finset.sum_eq_zero fun m hm => by
      have hmS : ¬ (m ⊆ S) := fun hs => h ⟨m, hm, hs⟩
      obtain ⟨i, him, hiS⟩ := Finset.not_subset.mp hmS
      exact Finset.prod_eq_zero him (by simp [x, hiS])

private theorem subsetPoly_eval_uniform_scaled {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {N D : ℕ} (M : Finset (Finset (Fin N))) (hunif : ∀ m ∈ M, m.card = D)
    {m : Finset (Fin N)} (hm : m ∈ M) (s : MinTropical R) :
    let y : Fin N → MinTropical R := fun i => if i ∈ m then s else 0
    MvPolynomial.eval y (subsetPoly (MinTropical R) M) = s ^ D := by
  classical
  intro y
  simp only [subsetPoly, map_sum, map_prod, eval_X]
  rw [Finset.sum_eq_single m]
  · have hprod : (∏ i ∈ m, y i) = ∏ _i ∈ m, s :=
      Finset.prod_congr rfl fun i hi => by simp [y, hi]
    rw [hprod, Finset.prod_const, hunif m hm]
  · intro m' hm' hne
    have hnot : ¬ (m' ⊆ m) := fun hsub => by
      have hcard := Finset.eq_of_subset_of_card_le hsub (by rw [hunif m' hm', hunif m hm])
      exact hne hcard
    obtain ⟨i, him', him⟩ := Finset.not_subset.mp hnot
    exact Finset.prod_eq_zero him' (by simp [y, him])
  · intro habs; exact absurd hm habs

private theorem mvPolynomial_eval_le_term {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {σ : Type*} (P : MvPolynomial σ (MinTropical R)) (x : σ → MinTropical R)
    {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    MvPolynomial.eval x P ≤ P.coeff d * d.prod fun i e => x i ^ e := by
  classical
  rw [P.as_sum, map_sum]
  refine le_trans (minTropical_sum_le_of_mem P.support _ hd) ?_
  simp [eval_monomial]

private theorem circuit_support_sound {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {N : ℕ} (M : Finset (Finset (Fin N)))
    (C : Circuit (arithSignature (MinTropical R)) N 1)
    (hC : ComputesPolyFun C (subsetPoly (MinTropical R) M)) :
    ∀ d ∈ (C.polynomial 0).support, ∃ m ∈ M, m ⊆ d.support := by
  classical
  intro d hd
  let x : Fin N → MinTropical R := fun i => if i ∈ d.support then 1 else 0
  have hev : MvPolynomial.eval x (C.polynomial 0) = MvPolynomial.eval x (subsetPoly _ M) := by
    rw [Circuit.eval_polynomial, hC x]
  rw [subsetPoly_eval_bool] at hev
  have hle := mvPolynomial_eval_le_term (C.polynomial 0) x hd
  have hprod : (d.prod fun i e => x i ^ e) = 1 := by
    rw [Finsupp.prod]
    apply Finset.prod_eq_one
    intro i hi
    have hxi : x i = 1 := by
      dsimp only [x]
      exact ite_eq_left_iff.mpr fun h => absurd hi h
    rw [hxi, one_pow]
  rw [hprod, mul_one, hev] at hle
  by_contra hnone
  rw [ite_eq_right_iff.mpr fun hp => absurd hp hnone] at hle
  have hzero : (C.polynomial 0).coeff d = 0 := le_antisymm (MinTropical.le_zero _) hle
  exact absurd hzero (mem_support_iff.mp hd)

private theorem minTropical_pow_untrop_lt_top {R : Type*}
    [AddCommMonoid R] [LinearOrder R]
    {s : MinTropical (WithTop R)} (hs : s ≠ 0) (D : ℕ) : (s ^ D).untrop < ⊤ := by
  induction D with
  | zero =>
    rw [pow_zero]
    change (0 : WithTop R) < ⊤
    exact WithTop.coe_lt_top 0
  | succ k ih =>
    rw [pow_succ']
    change s.untrop + (s ^ k).untrop < ⊤
    have hs_lt : s.untrop < ⊤ := WithTop.lt_top_iff_ne_top.mpr fun h =>
      hs (MinTropical.untrop_injective h)
    exact WithTop.add_lt_top.mpr ⟨hs_lt, ih⟩

private theorem minTropical_one_le_pow {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {s : MinTropical (WithTop R)} (hs1 : 1 ≤ s) (m : ℕ) : 1 ≤ s ^ m := by
  induction m with
  | zero => rw [pow_zero]
  | succ k ih =>
    rw [pow_succ']
    have hmul : (1 : MinTropical (WithTop R)) * 1 ≤ s * s ^ k := mul_le_mul' hs1 ih
    simpa only [one_mul] using hmul

private theorem lt_pow_succ_of_le {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {a s : MinTropical (WithTop R)} (hs : s ≠ 0) (hs1 : 1 < s) (has : 1 < a * s) (D m : ℕ) :
    s ^ D < a * s ^ (D + 1 + m) := by
  have hsD_lt_top : (s ^ D).untrop < ⊤ := minTropical_pow_untrop_lt_top hs D
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hsD_lt_top.ne
  have hm1 : 1 ≤ s ^ m := minTropical_one_le_pow hs1.le m
  have hpow : s ^ (D + 1 + m) = (s * s ^ D) * s ^ m := by
    rw [add_assoc, pow_add, pow_add, pow_one]
    ac_rfl
  rw [hpow, ← mul_assoc]
  have hlt1 : s ^ D < (a * s) * s ^ D := by
    change (s ^ D).untrop < (a * s).untrop + (s ^ D).untrop
    rcases eq_top_or_lt_top (a * s).untrop with ha | ha
    · rw [ha, WithTop.top_add]
      exact hsD_lt_top
    · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp ha.ne
      have hc_pos : 0 < c := by
        have h0 : (0 : WithTop R) < (a * s).untrop := has
        rw [← hc] at h0
        exact WithTop.coe_lt_coe.mp h0
      rw [← hc, ← hd, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact lt_add_of_pos_left d hc_pos
  have hle2 : (a * s) * s ^ D ≤ ((a * s) * s ^ D) * s ^ m := by
    have hmul := mul_le_mul_right hm1 ((a * s) * s ^ D)
    simpa only [mul_one] using hmul
  exact lt_of_lt_of_le hlt1 (by simpa only [mul_assoc] using hle2)

private theorem circuit_multilinear_complete {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hscale : ∀ S : Finset (MinTropical (WithTop R)), (∀ a ∈ S, a ≠ 0) →
      ∃ s : MinTropical (WithTop R), s ≠ 0 ∧ 1 < s ∧ ∀ a ∈ S, 1 < a * s)
    {N D : ℕ} (M : Finset (Finset (Fin N))) (hunif : ∀ m ∈ M, m.card = D)
    (C : Circuit (arithSignature (MinTropical (WithTop R))) N 1)
    (hC : ComputesPolyFun C (subsetPoly (MinTropical (WithTop R)) M)) :
    ∀ m ∈ M, indicatorMonomial m ∈ (C.polynomial 0).support := by
  classical
  let P := C.polynomial 0
  let S : Finset (MinTropical (WithTop R)) := P.support.image fun d => P.coeff d
  have hS : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    dsimp only [S] at ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨d, hd, rfl⟩
    exact mem_support_iff.mp hd
  obtain ⟨s, hs0, hs1, hS_lt⟩ := hscale S hS
  intro m hm
  let y : Fin N → MinTropical (WithTop R) := fun i => if i ∈ m then s else 0
  have hev : MvPolynomial.eval y P = s ^ D := by
    rw [show P = C.polynomial 0 from rfl, Circuit.eval_polynomial, hC y]
    exact subsetPoly_eval_uniform_scaled M hunif hm s
  have hmin : ∃ d ∈ P.support, P.coeff d * (d.prod fun i e => y i ^ e) ≤ s ^ D := by
    by_contra hnone
    push Not at hnone
    have hlt : s ^ D < MvPolynomial.eval y P := by
      rw [P.as_sum, map_sum]
      change (s ^ D).untrop <
        MinTropical.untrop (∑ d ∈ P.support, MvPolynomial.eval y (monomial d (P.coeff d)))
      rw [minTropical_untrop_sum, Finset.lt_inf_iff]
      · intro d hd
        change (s ^ D).untrop < (MvPolynomial.eval y (monomial d (P.coeff d))).untrop
        have hlt_mon : s ^ D < MvPolynomial.eval y (monomial d (P.coeff d)) := by
          rw [eval_monomial]
          exact hnone d hd
        exact hlt_mon
      · exact minTropical_pow_untrop_lt_top hs0 D
    rw [hev] at hlt
    exact lt_irrefl _ hlt
  rcases hmin with ⟨d, hd, hdle⟩
  have hsupp_sub : d.support ⊆ m := by
    intro i hi
    by_contra him
    have hzi : y i ^ d i = 0 := by
      have hy0 : y i = 0 := by
        dsimp only [y]
        exact ite_eq_right_iff.mpr fun h => absurd h him
      rw [hy0]
      exact @zero_pow (MinTropical (WithTop R)) _ _ (Finsupp.mem_support_iff.mp hi)
    have hprod0 : (d.prod fun j e => y j ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hi hzi
    rw [hprod0, mul_zero] at hdle
    have hsD_top : (s ^ D).untrop = ⊤ := top_unique hdle
    exact (minTropical_pow_untrop_lt_top hs0 D).ne hsD_top
  obtain ⟨m', hm', hm'_sub⟩ := circuit_support_sound M C hC d hd
  have hm'_eq : m' = m := Finset.eq_of_subset_of_card_le (hm'_sub.trans hsupp_sub)
    (by rw [hunif m' hm', hunif m hm])
  subst hm'_eq
  have hd_supp : d.support = m' := Finset.Subset.antisymm hsupp_sub hm'_sub
  have hsum_eq : (∑ i ∈ m', d i) = D := by
    by_contra hne
    have hge_all : ∀ i ∈ m', 1 ≤ d i := fun i hi =>
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hd_supp ▸ hi))
    have hsum_ge : D ≤ ∑ i ∈ m', d i := by
      calc D = m'.card := (hunif m' hm').symm
        _ = ∑ _i ∈ m', 1 := by simp
        _ ≤ ∑ i ∈ m', d i := Finset.sum_le_sum hge_all
    have hgt : D + 1 ≤ ∑ i ∈ m', d i := by omega
    have hprod_eq : (d.prod fun i e => y i ^ e) = s ^ (∑ i ∈ m', d i) := by
      rw [Finsupp.prod, hd_supp]
      calc (∏ i ∈ m', y i ^ d i) = ∏ i ∈ m', s ^ d i :=
            Finset.prod_congr rfl fun i hi => by simp [y, hi]
        _ = s ^ ∑ i ∈ m', d i := by rw [Finset.prod_pow_eq_pow_sum]
    have ha : P.coeff d ∈ S := Finset.mem_image_of_mem _ hd
    have hlt := lt_pow_succ_of_le hs0 hs1 (hS_lt _ ha) D ((∑ i ∈ m', d i) - (D + 1))
    have hexp : D + 1 + ((∑ i ∈ m', d i) - (D + 1)) = ∑ i ∈ m', d i := by omega
    rw [hexp, ← hprod_eq] at hlt
    exact (lt_of_lt_of_le hlt hdle).false
  have hd_eq : d = indicatorMonomial m' := by
    ext i
    rw [indicatorMonomial_apply]
    by_cases hi : i ∈ m'
    · rw [ite_eq_left_iff.mpr fun h => absurd hi h]
      have hge_all : ∀ j ∈ m', 1 ≤ d j := fun j hj =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hd_supp ▸ hj))
      by_contra hne1
      have h2 : 2 ≤ d i := by have := hge_all i hi; omega
      have hsum_gt : D + 1 ≤ ∑ j ∈ m', d j := by
        rw [← Finset.add_sum_erase m' d hi]
        have hrest : m'.card - 1 ≤ ∑ j ∈ m'.erase i, d j := by
          calc m'.card - 1 = (m'.erase i).card := (Finset.card_erase_of_mem hi).symm
            _ = ∑ _j ∈ m'.erase i, 1 := by simp
            _ ≤ ∑ j ∈ m'.erase i, d j := Finset.sum_le_sum fun j hj =>
                hge_all j (Finset.mem_of_mem_erase hj)
        have hmcard := hunif m' hm'
        omega
      omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hi]
      by_contra hne0
      exact hi (hd_supp ▸ Finsupp.mem_support_iff.mpr hne0)
  rwa [← hd_eq]

private noncomputable def wirePoly {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {N G : ℕ}
    (p : Program (arithSignature (MinTropical R)) N G) (w : Wire N G) :
    MvPolynomial (Fin N) (MinTropical R) :=
  p.trace (arithInterpretationWith (MinTropical R) MvPolynomial.C) MvPolynomial.X w

private theorem minTropical_eq_zero_iff_untrop {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    (a : MinTropical R) : a = 0 ↔ a.untrop = ⊤ :=
  ⟨fun h => h ▸ rfl, fun h => MinTropical.untrop_injective h⟩

private theorem minTropical_add_eq_zero_iff {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    (a b : MinTropical R) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [minTropical_eq_zero_iff_untrop (a + b), minTropical_eq_zero_iff_untrop a,
    minTropical_eq_zero_iff_untrop b]
  change a.untrop ⊓ b.untrop = ⊤ ↔ a.untrop = ⊤ ∧ b.untrop = ⊤
  exact inf_eq_top_iff

private theorem minTropical_mul_eq_zero_iff {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : MinTropical (WithTop R)) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  rw [minTropical_eq_zero_iff_untrop (a * b), minTropical_eq_zero_iff_untrop a,
    minTropical_eq_zero_iff_untrop b]
  change a.untrop + b.untrop = ⊤ ↔ a.untrop = ⊤ ∨ b.untrop = ⊤
  exact WithTop.add_eq_top

private theorem minTropical_sum_eq_zero_iff {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {ι : Type*} (s : Finset ι) (f : ι → MinTropical R) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  rw [minTropical_eq_zero_iff_untrop, minTropical_untrop_sum, Finset.inf_eq_top_iff]
  simp only [← minTropical_eq_zero_iff_untrop]

private theorem support_add_minTropical {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {σ : Type*} (p q : MvPolynomial σ (MinTropical R)) {d : σ →₀ ℕ} :
    d ∈ (p + q).support ↔ d ∈ p.support ∨ d ∈ q.support := by
  have hcoeff : (p + q).coeff d = p.coeff d + q.coeff d := rfl
  simp only [mem_support_iff, hcoeff, ne_eq, minTropical_add_eq_zero_iff]
  constructor
  · intro h
    by_contra hboth
    push Not at hboth
    exact h hboth
  · rintro (hp | hq) ⟨hp0, hq0⟩
    · exact hp hp0
    · exact hq hq0

private theorem support_mul_minTropical {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {σ : Type*} (p q : MvPolynomial σ (MinTropical (WithTop R))) {d : σ →₀ ℕ} :
    d ∈ (p * q).support ↔ ∃ d₁ ∈ p.support, ∃ d₂ ∈ q.support, d₁ + d₂ = d := by
  classical
  rw [mem_support_iff, MvPolynomial.coeff_mul, ne_eq, minTropical_sum_eq_zero_iff]
  push Not
  simp only [Finset.mem_antidiagonal, minTropical_mul_eq_zero_iff, not_or, mem_support_iff, ne_eq]
  constructor
  · rintro ⟨⟨d₁, d₂⟩, hd, hp, hq⟩
    exact ⟨d₁, hp, d₂, hq, hd⟩
  · rintro ⟨d₁, hp, d₂, hq, hd⟩
    exact ⟨(d₁, d₂), hd, hp, hq⟩

private theorem program_rectangle_walk {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {N D : ℕ} (M : Finset (Finset (Fin N))) (hD : 3 ≤ D)
    {P_out : MvPolynomial (Fin N) (MinTropical (WithTop R))} :
    ∀ {G : ℕ} (p : Program (arithSignature (MinTropical (WithTop R))) N G)
      (w : Wire N G) (d_cur d_ctx : Fin N →₀ ℕ) (m : Finset (Fin N)),
      m ∈ M →
      d_cur ∈ (wirePoly p w).support →
      d_cur + d_ctx = indicatorMonomial m →
      D / 3 < d_cur.support.card →
      (∀ d' ∈ (wirePoly p w).support, d' + d_ctx ∈ P_out.support) →
      ∃ (g : Fin G) (d₁ d₂ : Fin N →₀ ℕ),
        d₁ ∈ (wirePoly p (.gate g)).support ∧
        d₁ + d₂ = indicatorMonomial m ∧
        D / 3 < d₁.support.card ∧
        d₁.support.card ≤ 2 * (D / 3) ∧
        (∀ d' ∈ (wirePoly p (.gate g)).support, d' + d₂ ∈ P_out.support) := by
  intro G p
  induction p with
  | empty =>
    intro w d_cur d_ctx m _ hd hsum hlt _
    cases w with
    | input i =>
      let _inst : Nontrivial (MinTropical (WithTop R)) := ⟨⟨1, 0, fun h =>
        WithTop.zero_ne_top (congrArg MinTropical.untrop h)⟩⟩
      have hpoly : wirePoly (.empty : Program (arithSignature (MinTropical (WithTop R))) N 0)
          (.input i) = MvPolynomial.X i := rfl
      rw [hpoly, support_X, Finset.mem_singleton] at hd
      subst hd
      have hcard : (Finsupp.single i 1 : Fin N →₀ ℕ).support.card = 1 := by
        simp [Finsupp.support_single]
      rw [hcard] at hlt
      omega
    | gate g => exact Fin.elim0 g
  | @gate G q line ih =>
    intro w d_cur d_ctx m hm hd hsum hlt hsound
    induction w using Wire.lastCases with
    | castSucc w' =>
      have hwire : wirePoly (q.gate line) w'.castSucc = wirePoly q w' :=
        Program.trace_gate_castSucc q line
          (arithInterpretationWith (MinTropical (WithTop R)) MvPolynomial.C) MvPolynomial.X w'
      rw [hwire] at hd hsound
      obtain ⟨g, d₁, d₂, hg₁, hgsum, hglt, hgle, hgsound⟩ :=
        ih w' d_cur d_ctx m hm hd hsum hlt hsound
      refine ⟨g.castSucc, d₁, d₂, ?_, hgsum, hglt, hgle, ?_⟩
      · have htr : wirePoly (q.gate line) (.gate g.castSucc) = wirePoly q (.gate g) :=
          Program.trace_gate_castSucc q line _ _ (.gate g)
        rwa [htr]
      · intro d' hd'
        have htr : wirePoly (q.gate line) (.gate g.castSucc) = wirePoly q (.gate g) :=
          Program.trace_gate_castSucc q line _ _ (.gate g)
        rw [htr] at hd'
        exact hgsound d' hd'
    | last =>
      have hlast : wirePoly (q.gate line) (.gate (Fin.last G)) =
          arithInterpretationWith (MinTropical (WithTop R)) MvPolynomial.C line.op
            (wirePoly q ∘ line.wires) := by
        change (q.gate line).eval (arithInterpretationWith (MinTropical (WithTop R)) MvPolynomial.C)
            MvPolynomial.X (Fin.last G) = _
        rw [Program.eval_gate_last]
        rfl
      rw [hlast] at hd hsound
      rcases line with ⟨op, wires⟩
      dsimp only at hd hsound hlast ⊢
      cases op with
      | const c =>
        simp only [arithInterpretationWith, mem_support_iff, MvPolynomial.coeff_C, ne_eq] at hd
        have hzero : d_cur = 0 := by
          by_contra hne
          have hne' : ¬ (0 = d_cur) := fun h => hne h.symm
          exact hd (ite_eq_right_iff.mpr fun h => absurd h hne')
        rw [hzero, Finsupp.support_zero, Finset.card_empty] at hlt
        omega
      | add =>
        simp only [arithInterpretationWith, Function.comp_apply] at hd hsound
        rw [support_add_minTropical] at hd
        rcases hd with hd0 | hd1
        · obtain ⟨g, d₁, d₂, hg₁, hgsum, hglt, hgle, hgsound⟩ :=
            ih (wires 0) d_cur d_ctx m hm hd0 hsum hlt
              (fun d' hd' => hsound d' ((support_add_minTropical _ _).mpr (Or.inl hd')))
          refine ⟨g.castSucc, d₁, d₂, ?_, hgsum, hglt, hgle, ?_⟩
          · have htr : wirePoly (q.gate ⟨.add, wires⟩) (.gate g.castSucc) = wirePoly q (.gate g) :=
              Program.trace_gate_castSucc q ⟨.add, wires⟩ _ _ (.gate g)
            rwa [htr]
          · intro d' hd'
            have htr : wirePoly (q.gate ⟨.add, wires⟩) (.gate g.castSucc) = wirePoly q (.gate g) :=
              Program.trace_gate_castSucc q ⟨.add, wires⟩ _ _ (.gate g)
            rw [htr] at hd'
            exact hgsound d' hd'
        · obtain ⟨g, d₁, d₂, hg₁, hgsum, hglt, hgle, hgsound⟩ :=
            ih (wires 1) d_cur d_ctx m hm hd1 hsum hlt
              (fun d' hd' => hsound d' ((support_add_minTropical _ _).mpr (Or.inr hd')))
          refine ⟨g.castSucc, d₁, d₂, ?_, hgsum, hglt, hgle, ?_⟩
          · have htr : wirePoly (q.gate ⟨.add, wires⟩) (.gate g.castSucc) = wirePoly q (.gate g) :=
              Program.trace_gate_castSucc q ⟨.add, wires⟩ _ _ (.gate g)
            rwa [htr]
          · intro d' hd'
            have htr : wirePoly (q.gate ⟨.add, wires⟩) (.gate g.castSucc) = wirePoly q (.gate g) :=
              Program.trace_gate_castSucc q ⟨.add, wires⟩ _ _ (.gate g)
            rw [htr] at hd'
            exact hgsound d' hd'
      | mul =>
        simp only [arithInterpretationWith, Function.comp_apply] at hd hsound
        rw [support_mul_minTropical] at hd
        rcases hd with ⟨d₀, hd₀, d₁, hd₁, hd_eq⟩
        by_cases h0 : D / 3 < d₀.support.card
        · have hsum0 : d₀ + (d₁ + d_ctx) = indicatorMonomial m := by
            rw [← add_assoc, hd_eq, hsum]
          have hsound0 : ∀ d' ∈ (wirePoly q (wires 0)).support,
              d' + (d₁ + d_ctx) ∈ P_out.support := by
            intro d' hd'
            rw [← add_assoc]
            exact hsound (d' + d₁) ((support_mul_minTropical _ _).mpr ⟨d', hd', d₁, hd₁, rfl⟩)
          obtain ⟨g, u₁, u₂, hg₁, hgsum, hglt, hgle, hgsound⟩ :=
            ih (wires 0) d₀ (d₁ + d_ctx) m hm hd₀ hsum0 h0 hsound0
          refine ⟨g.castSucc, u₁, u₂, ?_, hgsum, hglt, hgle, ?_⟩
          · have htr : wirePoly (q.gate ⟨.mul, wires⟩) (.gate g.castSucc) = wirePoly q (.gate g) :=
              Program.trace_gate_castSucc q ⟨.mul, wires⟩ _ _ (.gate g)
            rwa [htr]
          · intro d' hd'
            have htr : wirePoly (q.gate ⟨.mul, wires⟩) (.gate g.castSucc) = wirePoly q (.gate g) :=
              Program.trace_gate_castSucc q ⟨.mul, wires⟩ _ _ (.gate g)
            rw [htr] at hd'
            exact hgsound d' hd'
        · by_cases h1 : D / 3 < d₁.support.card
          · have hsum1 : d₁ + (d₀ + d_ctx) = indicatorMonomial m := by
              rw [← add_assoc, add_comm d₁ d₀, hd_eq, hsum]
            have hsound1 : ∀ d' ∈ (wirePoly q (wires 1)).support,
                d' + (d₀ + d_ctx) ∈ P_out.support := by
              intro d' hd'
              rw [← add_assoc, add_comm d' d₀]
              exact hsound (d₀ + d') ((support_mul_minTropical _ _).mpr ⟨d₀, hd₀, d', hd', rfl⟩)
            obtain ⟨g, u₁, u₂, hg₁, hgsum, hglt, hgle, hgsound⟩ :=
              ih (wires 1) d₁ (d₀ + d_ctx) m hm hd₁ hsum1 h1 hsound1
            refine ⟨g.castSucc, u₁, u₂, ?_, hgsum, hglt, hgle, ?_⟩
            · have htr : wirePoly (q.gate ⟨.mul, wires⟩) (.gate g.castSucc) =
                  wirePoly q (.gate g) :=
                Program.trace_gate_castSucc q ⟨.mul, wires⟩ _ _ (.gate g)
              rwa [htr]
            · intro d' hd'
              have htr : wirePoly (q.gate ⟨.mul, wires⟩) (.gate g.castSucc) =
                  wirePoly q (.gate g) :=
                Program.trace_gate_castSucc q ⟨.mul, wires⟩ _ _ (.gate g)
              rw [htr] at hd'
              exact hgsound d' hd'
          · have hcard_le : d_cur.support.card ≤ d₀.support.card + d₁.support.card := by
              calc d_cur.support.card
                  = (d₀ + d₁).support.card := by rw [hd_eq]
                _ ≤ (d₀.support ∪ d₁.support).card := Finset.card_le_card Finsupp.support_add
                _ ≤ d₀.support.card + d₁.support.card := Finset.card_union_le _ _
            have hle_2t : d_cur.support.card ≤ 2 * (D / 3) := by omega
            refine ⟨Fin.last G, d_cur, d_ctx, ?_, hsum, hlt, hle_2t, ?_⟩
            · rw [hlast]
              simp only [arithInterpretationWith, Function.comp_apply, support_mul_minTropical]
              exact ⟨d₀, hd₀, d₁, hd₁, hd_eq⟩
            · intro d' hd'
              rw [hlast] at hd'
              exact hsound d' hd'

private theorem nat_finsupp_sum_indicator {N : ℕ} {d₁ d₂ : Fin N →₀ ℕ} {m : Finset (Fin N)}
    (hsum : d₁ + d₂ = indicatorMonomial m) :
    d₁.support ∩ d₂.support = ∅ ∧ d₁.support ∪ d₂.support = m := by
  constructor
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [Finset.mem_inter, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hi
    have hval := congrArg (fun f : Fin N →₀ ℕ => f i) hsum
    simp only [Finsupp.coe_add, Pi.add_apply, indicatorMonomial_apply] at hval
    by_cases him : i ∈ m <;> simp [him] at hval <;> omega
  · ext i
    simp only [Finset.mem_union, Finsupp.mem_support_iff, ne_eq]
    have hval := congrArg (fun f : Fin N →₀ ℕ => f i) hsum
    simp only [Finsupp.coe_add, Pi.add_apply, indicatorMonomial_apply] at hval
    by_cases him : i ∈ m <;> simp [him] at hval ⊢ <;> omega

private theorem finsupp_add_support_eq_union {σ : Type*} [DecidableEq σ] (d₁ d₂ : σ →₀ ℕ) :
    (d₁ + d₂).support = d₁.support ∪ d₂.support := by
  ext i
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, ne_eq]
  omega

/-- Generic rectangle-cover lower-bound lemma over `MinTropical (WithTop R)` satisfying tropical
scaling: every circuit functionally computing the `D`-uniform subset polynomial `subsetPoly M`
(`3 ≤ D`) assigns to each `m ∈ M` a gate `g(m) < C.size` and a balanced partition `(A(m), B(m))`
of `m` with `D / 3 < |A(m)| ≤ 2 * (D / 3)` such that colliding gates imply rectangle soundness:
`g(m₁) = g(m₂) → ∃ m' ∈ M, m' ⊆ A(m₁) ∪ B(m₂)`. -/
theorem circuit_rectangle_cover {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (hscale : ∀ S : Finset (MinTropical (WithTop R)), (∀ a ∈ S, a ≠ 0) →
      ∃ s : MinTropical (WithTop R), s ≠ 0 ∧ 1 < s ∧ ∀ a ∈ S, 1 < a * s)
    {N D : ℕ} (M : Finset (Finset (Fin N))) (hunif : ∀ m ∈ M, m.card = D) (hD : 3 ≤ D)
    (C : Circuit (arithSignature (MinTropical (WithTop R))) N 1)
    (hC : ComputesPolyFun C (subsetPoly (MinTropical (WithTop R)) M)) :
    ∃ (g : Finset (Fin N) → Fin C.size) (A B : Finset (Fin N) → Finset (Fin N)),
      ∀ m ∈ M, A m ∩ B m = ∅ ∧ A m ∪ B m = m ∧ D / 3 < (A m).card ∧ (A m).card ≤ 2 * (D / 3) ∧
        ∀ m₂ ∈ M, g m = g m₂ → ∃ m' ∈ M, m' ⊆ A m ∪ B m₂ := by
  classical
  have hcomplete := circuit_multilinear_complete hscale M hunif C hC
  have hsound_out : ∀ d ∈ (C.polynomial 0).support, ∃ m ∈ M, m ⊆ d.support :=
    circuit_support_sound M C hC
  have hwalk : ∀ m ∈ M,
      ∃ (gm : Fin C.size) (d₁ d₂ : Fin N →₀ ℕ),
        d₁ ∈ (wirePoly C.program (.gate gm)).support ∧
        d₁ + d₂ = indicatorMonomial m ∧
        D / 3 < d₁.support.card ∧
        d₁.support.card ≤ 2 * (D / 3) ∧
        (∀ d' ∈ (wirePoly C.program (.gate gm)).support, d' + d₂ ∈ (C.polynomial 0).support) := by
    intro m hm
    have hpoly_eq : wirePoly C.program (C.outputs 0) = C.polynomial 0 := rfl
    have hmem : indicatorMonomial m ∈ (wirePoly C.program (C.outputs 0)).support := by
      rw [hpoly_eq]
      exact hcomplete m hm
    have hcard_lt : D / 3 < (indicatorMonomial m).support.card := by
      rw [support_indicatorMonomial, hunif m hm]
      omega
    exact program_rectangle_walk M hD C.program (C.outputs 0) (indicatorMonomial m) 0 m hm
      hmem (add_zero _) hcard_lt fun d' hd' => by simpa [hpoly_eq] using hd'
  have hCpos : 0 < C.size := by
    by_contra hz
    have hz0 : C.size = 0 := Nat.eq_zero_of_not_pos hz
    rcases Finset.eq_empty_or_nonempty M with hMe | ⟨m₀, hm₀⟩
    · have hzero_poly : subsetPoly (MinTropical (WithTop R)) M = 0 := by simp [subsetPoly, hMe]
      have hout : ∃ i : Fin N, C.outputs 0 = .input i := by
        cases hw : C.outputs 0 with
        | input i => exact ⟨i, rfl⟩
        | gate g =>
          have hlt : g.val < 0 := by have := g.isLt; omega
          exact absurd hlt (Nat.not_lt_zero _)
      obtain ⟨i, hi⟩ := hout
      have hev1 : C.eval (arithInterpretation (MinTropical (WithTop R))) (fun _ => 1) 0 = 1 := by
        simp [Circuit.eval, hi]
      have hev0 : C.eval (arithInterpretation (MinTropical (WithTop R))) (fun _ => 1) 0 = 0 := by
        rw [hC _, hzero_poly, map_zero]
      exact WithTop.zero_ne_top (congrArg MinTropical.untrop (hev1.symm.trans hev0))
    · obtain ⟨gm₀, _⟩ := hwalk m₀ hm₀
      have hlt : gm₀.val < 0 := by have := gm₀.isLt; omega
      exact absurd hlt (Nat.not_lt_zero _)
  choose gm d₁ d₂ hmem₁ hsum hlt₁ hle₁ hgsound using hwalk
  refine ⟨fun m => if hm : m ∈ M then gm m hm else ⟨0, hCpos⟩,
    fun m => if hm : m ∈ M then (d₁ m hm).support else ∅,
    fun m => if hm : m ∈ M then (d₂ m hm).support else ∅,
    fun m hm => ?_⟩
  simp only [hm, ↓reduceDIte]
  have ⟨hdij, hun⟩ := nat_finsupp_sum_indicator (hsum m hm)
  refine ⟨hdij, hun, hlt₁ m hm, hle₁ m hm, fun m₂ hm₂ hg => ?_⟩
  simp only [hm₂, ↓reduceDIte] at hg ⊢
  have hmem₁₂ : d₁ m hm ∈ (wirePoly C.program (.gate (gm m₂ hm₂))).support := by
    rw [← hg]
    exact hmem₁ m hm
  have hsum_supp : d₁ m hm + d₂ m₂ hm₂ ∈ (C.polynomial 0).support :=
    hgsound m₂ hm₂ (d₁ m hm) hmem₁₂
  obtain ⟨m', hm', hm'sub⟩ := hsound_out _ hsum_supp
  rw [finsupp_add_support_eq_union] at hm'sub
  exact ⟨m', hm', hm'sub⟩

/-- Scaling lemma for `MinPlusReal`: every finite set of non-`0` (`< ⊤`) tropical elements can be
strictly shifted past `1` (`trop 0`). -/
theorem minPlusReal_exists_scale (S : Finset MinPlusReal) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ s : MinPlusReal, s ≠ 0 ∧ 1 < s ∧ ∀ a ∈ S, 1 < a * s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨MinTropical.trop (1 : ℝ), ?_, ?_, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · intro h
      have := congrArg MinTropical.untrop h
      simp at this
    · change (0 : WithTop ℝ) < (1 : ℝ)
      exact WithTop.coe_lt_coe.mpr one_pos
  | @insert x S' hx ih =>
    have hx0 : x ≠ 0 := hS x (Finset.mem_insert_self x S')
    have hS' : ∀ a ∈ S', a ≠ 0 := fun a ha => hS a (Finset.mem_insert_of_mem ha)
    obtain ⟨s', hs'0, hs'1, hS'lt⟩ := ih hS'
    have hx_lt_top : x.untrop < ⊤ := WithTop.lt_top_iff_ne_top.mpr fun h =>
      hx0 (MinTropical.untrop_injective h)
    have hs'_lt_top : s'.untrop < ⊤ := WithTop.lt_top_iff_ne_top.mpr fun h =>
      hs'0 (MinTropical.untrop_injective h)
    obtain ⟨rx, hrx⟩ := WithTop.ne_top_iff_exists.mp hx_lt_top.ne
    obtain ⟨rs', hrs'⟩ := WithTop.ne_top_iff_exists.mp hs'_lt_top.ne
    let rs : ℝ := max rs' (1 - rx)
    let s : MinPlusReal := MinTropical.trop (rs : WithTop ℝ)
    have hrs_pos : 0 < rs := by
      have hrs'pos : (0 : ℝ) < rs' := by
        have : (0 : WithTop ℝ) < s'.untrop := hs'1
        rw [← hrs'] at this
        exact WithTop.coe_lt_coe.mp this
      exact lt_of_lt_of_le hrs'pos (le_max_left _ _)
    have hs_ge_s' : s' ≤ s := by
      change s'.untrop ≤ s.untrop
      rw [← hrs']
      exact WithTop.coe_le_coe.mpr (le_max_left _ _)
    refine ⟨s, fun h => by have := congrArg MinTropical.untrop h; simp [s] at this,
      WithTop.coe_lt_coe.mpr hrs_pos, fun a ha => ?_⟩
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | haS'
    · change (0 : WithTop ℝ) < a.untrop + s.untrop
      rw [← hrx]
      change ((0 : ℝ) : WithTop ℝ) < ((rx + rs : ℝ) : WithTop ℝ)
      rw [WithTop.coe_lt_coe]
      have h1 : 1 - rx ≤ rs := le_max_right _ _
      linarith
    · have hmul_le : a * s' ≤ a * s := by
        change a.untrop + s'.untrop ≤ a.untrop + s.untrop
        exact add_le_add_right (show s'.untrop ≤ s.untrop from hs_ge_s') a.untrop
      exact lt_of_lt_of_le (hS'lt a haS') hmul_le

/-- Rectangle-cover lower-bound lemma over `MinPlusReal` (`§3`). -/
theorem circuit_rectangle_cover_real {N D : ℕ} (M : Finset (Finset (Fin N)))
    (hunif : ∀ m ∈ M, m.card = D) (hD : 3 ≤ D)
    (C : Circuit (arithSignature MinPlusReal) N 1)
    (hC : ComputesPolyFun C (subsetPoly MinPlusReal M)) :
    ∃ (g : Finset (Fin N) → Fin C.size) (A B : Finset (Fin N) → Finset (Fin N)),
      ∀ m ∈ M, A m ∩ B m = ∅ ∧ A m ∪ B m = m ∧ D / 3 < (A m).card ∧ (A m).card ≤ 2 * (D / 3) ∧
        ∀ m₂ ∈ M, g m = g m₂ → ∃ m' ∈ M, m' ⊆ A m ∪ B m₂ :=
  circuit_rectangle_cover minPlusReal_exists_scale M hunif hD C hC

/-- Rectangle-cover lower-bound lemma over `MinPlusNNReal` (`§3`). -/
theorem circuit_rectangle_cover_nnreal {N D : ℕ} (M : Finset (Finset (Fin N)))
    (hunif : ∀ m ∈ M, m.card = D) (hD : 3 ≤ D)
    (C : Circuit (arithSignature MinPlusNNReal) N 1)
    (hC : ComputesPolyFun C (subsetPoly MinPlusNNReal M)) :
    ∃ (g : Finset (Fin N) → Fin C.size) (A B : Finset (Fin N) → Finset (Fin N)),
      ∀ m ∈ M, A m ∩ B m = ∅ ∧ A m ∪ B m = m ∧ D / 3 < (A m).card ∧ (A m).card ≤ 2 * (D / 3) ∧
        ∀ m₂ ∈ M, g m = g m₂ → ∃ m' ∈ M, m' ⊆ A m ∪ B m₂ := by
  refine circuit_rectangle_cover (fun S _ => ?_) M hunif hD C hC
  let s : MinPlusNNReal := MinTropical.trop ((1 : NNReal) : WithTop NNReal)
  refine ⟨s, fun h => by have := congrArg MinTropical.untrop h; simp [s] at this, ?_, fun a _ => ?_⟩
  · change (0 : WithTop NNReal) < ((1 : NNReal) : WithTop NNReal)
    exact WithTop.coe_lt_coe.mpr zero_lt_one
  · have h1le : (1 : MinPlusNNReal) ≤ a := one_le_of_nnreal a
    have hlt : 1 < s := by
      change (0 : WithTop NNReal) < ((1 : NNReal) : WithTop NNReal)
      exact WithTop.coe_lt_coe.mpr zero_lt_one
    have hmul_le : s ≤ a * s := by
      change s.untrop ≤ a.untrop + s.untrop
      have h0le : (0 : WithTop NNReal) ≤ a.untrop := h1le
      simpa only [zero_add] using add_le_add_left h0le s.untrop
    exact lt_of_lt_of_le hlt hmul_le

end RectLowerBound

end Papers.lipics_icalp_2026_132
