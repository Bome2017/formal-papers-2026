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

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import Papers.lipics_icalp_2026_132.Basic
public import Papers.lipics_icalp_2026_132.PermUpperLower

import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Arithmetic.VP
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.TSP
import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Cycle in `VNPFull` and Non-Projection to Permanent over `R⁺` (`§3.5`)

This module formalizes Section `3.5` of `lipics-icalp-2026-132`:

1. **`hcFamily` in `VNPFull` over every commutative semiring**:
   Using `n * (Nat.log 2 (n + 1) + 1)` complemented hypercube bits to encode a cyclic vertex
   ordering starting at `0`, `hcFamily K ∈ VNPComp K permHypercubeVars ⊆ VNPFull K` over any
   commutative semiring `K` (`hcFamily_mem_vnpComp`, `hcFamily_mem_vnpFull`).
2. **Grochow's non-projection theorem over `R⁺ = MinPlusNNReal`**:
   * `not_isFunPProjection_hcFamily_permFamily_nnreal`: there is no functional `p`-projection
     from `hcFamily MinPlusNNReal` to `permFamily MinPlusNNReal`. Any such projection would induce
     a polynomial-size Birkhoff extended formulation for the symmetric TSP polytope, contradicting
     the exponential extension-complexity lower bound `2^{Ω(√n)}` of Fiorini–Massar–Pokutta–
     Tiwary–de Wolf and Kaibel–Weltge.
   * `permFamily_not_isVNPFunHard_nnreal`: consequently, `permFamily MinPlusNNReal` is not
     `VNP`-hard under functional `p`-projections over `R⁺`.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Matrix MvPolynomial

/-! ### Part 1: `hcFamily K` belongs to `VNPFull K` over any commutative semiring (`§3.5`) -/

section HCVNP

private theorem hc_lt_two_pow (n : ℕ) (u : Fin n) : u.val < 2 ^ permBitsLen n :=
  lt_trans u.isLt (lt_trans (Nat.lt_succ_self n)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)))

private theorem hc_testBit_eq_false {x k : ℕ} (hx : x < 2 ^ k) : Nat.testBit x k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]; rfl

private theorem hc_testBit_eq {b x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (hbit : ∀ k < b, Nat.testBit x k = Nat.testBit y k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  rcases lt_or_ge k b with hk | hk
  · exact hbit k hk
  · rw [hc_testBit_eq_false (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk)),
      hc_testBit_eq_false (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hk))]

private noncomputable def hcBitIdx (n : ℕ) (i : Fin n) (k : Fin (permBitsLen n)) :
    Fin (n * n + permHypercubeVars n + permHypercubeVars n) :=
  Fin.castAdd (permHypercubeVars n) (Fin.natAdd (n * n) (finProdFinEquiv (i, k)))

private noncomputable def hcBitCompIdx (n : ℕ) (i : Fin n) (k : Fin (permBitsLen n)) :
    Fin (n * n + permHypercubeVars n + permHypercubeVars n) :=
  Fin.natAdd (n * n + permHypercubeVars n) (finProdFinEquiv (i, k))

private noncomputable def hcEntryIdx (n : ℕ) (u v : Fin n) :
    Fin (n * n + permHypercubeVars n + permHypercubeVars n) :=
  Fin.castAdd (permHypercubeVars n) (Fin.castAdd (permHypercubeVars n)
    (finProdFinEquiv (u, v)))

private noncomputable def hcEqTest (K : Type*) [CommSemiring K] (n : ℕ) (i u : Fin n) :
    MvPolynomial (Fin (n * n + permHypercubeVars n + permHypercubeVars n)) K :=
  ∏ k : Fin (permBitsLen n),
    if Nat.testBit u.val k.val then X (hcBitIdx n i k) else X (hcBitCompIdx n i k)

/-- Complemented binary-encoding witness polynomial for `HC_n` over any commutative semiring
`K` (`§3.5`). -/
noncomputable def hcWitness (K : Type*) [CommSemiring K] :
    (n : ℕ) → MvPolynomial (Fin (n * n + permHypercubeVars n + permHypercubeVars n)) K
  | 0 => 1
  | m + 1 =>
    hcEqTest K (m + 1) 0 0 *
      (∏ j : Fin (m + 1), ∑ i : Fin (m + 1), hcEqTest K (m + 1) i j) *
      ∏ i : Fin (m + 1), ∑ p : Fin (m + 1) × Fin (m + 1),
        hcEqTest K (m + 1) i p.1 * hcEqTest K (m + 1) (finRotate (m + 1) i) p.2 *
          X (hcEntryIdx (m + 1) p.1 p.2)

private theorem permBitsLen_le' (n : ℕ) : permBitsLen n ≤ n + 1 := by
  have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (by omega : n + 1 ≠ 0)
  change Nat.log 2 (n + 1) + 1 ≤ n + 1
  omega

private theorem totalDegree_hcWitness_le (K : Type*) [CommSemiring K] (n : ℕ) :
    (hcWitness K n).totalDegree ≤ 4 * (n + 1) ^ 2 := by
  cases n with
  | zero => simp [hcWitness]
  | succ m =>
    have heq (i u : Fin (m + 1)) :
        (hcEqTest K (m + 1) i u).totalDegree ≤ permBitsLen (m + 1) := by
      rw [hcEqTest]
      exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun k _ => by
        split_ifs <;> exact totalDegree_X_le _).trans_eq (by simp))
    have h1 : (∏ j : Fin (m + 1), ∑ i : Fin (m + 1), hcEqTest K (m + 1) i j).totalDegree ≤
        (m + 1) * permBitsLen (m + 1) :=
      (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
        totalDegree_finsetSum_le fun i _ => heq i j).trans_eq (by simp))
    have h2 : (∏ i : Fin (m + 1), ∑ p : Fin (m + 1) × Fin (m + 1),
        hcEqTest K (m + 1) i p.1 * hcEqTest K (m + 1) (finRotate (m + 1) i) p.2 *
          X (hcEntryIdx (m + 1) p.1 p.2)).totalDegree ≤
        (m + 1) * (2 * permBitsLen (m + 1) + 1) := by
      have ht (i : Fin (m + 1)) (p : Fin (m + 1) × Fin (m + 1)) :
          (hcEqTest K (m + 1) i p.1 * hcEqTest K (m + 1) (finRotate (m + 1) i) p.2 *
            X (hcEntryIdx (m + 1) p.1 p.2)).totalDegree ≤ 2 * permBitsLen (m + 1) + 1 :=
        (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
          (Nat.add_le_add (heq i p.1) (heq _ p.2))) (totalDegree_X_le _) |>.trans (by omega))
      exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
        totalDegree_finsetSum_le fun p _ => ht i p).trans_eq (by simp))
    have hb1 : permBitsLen (m + 1) ≤ m + 2 := permBitsLen_le' (m + 1)
    rw [hcWitness]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (heq 0 0) h1)) h2 |>.trans ?_)
    nlinarith

private theorem exists_circuit_hcWitness (K : Type*) [CommSemiring K] (n : ℕ) :
    ∃ c : Circuit (arithSignature K) (n * n + permHypercubeVars n + permHypercubeVars n) 1,
      c.size ≤ 20 * (n + 1) ^ 4 + 5 ∧ ComputesPolyFun c (hcWitness K n) := by
  let N := n * n + permHypercubeVars n + permHypercubeVars n
  let s₀ : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K) :=
    inputs N ∪ ({fun _ => (0 : MvPolynomial (Fin N) K)} ∪ {fun _ => 1})
  have hx (v : Fin N) : (fun x => x v) ∈ s₀ := Or.inl ⟨v, rfl⟩
  have h0 : (fun _ => (0 : MvPolynomial (Fin N) K)) ∈ s₀ := Or.inr (Or.inl rfl)
  have h1 : (fun _ => (1 : MvPolynomial (Fin N) K)) ∈ s₀ := Or.inr (Or.inr rfl)
  have hc0 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
      {fun _ => (0 : MvPolynomial (Fin N) K)} 1 := by
    simpa only [map_zero] using Synthesis.arith_const (constant := MvPolynomial.C) (0 : K)
  have hc1 : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs N)
      {fun _ => (1 : MvPolynomial (Fin N) K)} 1 := by
    simpa only [map_one] using Synthesis.arith_const (constant := MvPolynomial.C) (1 : K)
  cases n with
  | zero =>
    obtain ⟨c, hpoly, hsz⟩ := hc1.exists_circuit_polynomial
    exact ⟨c, hsz.trans (by omega), fun x => by
      rw [← Circuit.eval_polynomial, hpoly]; simp [hcWitness]⟩
  | succ m =>
    let eqFn (i u : Fin (m + 1)) (x : Fin N → MvPolynomial (Fin N) K) :=
      ∏ k : Fin (permBitsLen (m + 1)),
        if Nat.testBit u.val k.val
        then x (hcBitIdx (m + 1) i k) else x (hcBitCompIdx (m + 1) i k)
    have heq (i u : Fin (m + 1)) :
        Synthesis (arithInterpretationWith K MvPolynomial.C) s₀ {eqFn i u}
          (permBitsLen (m + 1)) :=
      (synth_poly_prod Finset.univ
        (fun k x => if Nat.testBit u.val k.val
          then x (hcBitIdx (m + 1) i k) else x (hcBitCompIdx (m + 1) i k))
        (fun _ => 0) h1 fun k _ => by split_ifs <;> exact Synthesis.of_mem (hx _)).mono
        Set.Subset.rfl Set.Subset.rfl (by simp)
    have hleft := synth_poly_prod (Finset.univ : Finset (Fin (m + 1)))
      (fun j x => ∑ i : Fin (m + 1), eqFn i j x)
      (fun _ => (m + 1) * (permBitsLen (m + 1) + 1)) h1 fun j _ =>
        (Synthesis.arith_sum (constant := MvPolynomial.C) (Finset.univ : Finset (Fin (m + 1)))
          (fun i => eqFn i j) (fun _ => permBitsLen (m + 1)) h0 fun i _ => heq i j).mono
          Set.Subset.rfl Set.Subset.rfl (by simp)
    have hright := synth_poly_prod (Finset.univ : Finset (Fin (m + 1)))
      (fun i x => ∑ p : Fin (m + 1) × Fin (m + 1),
        eqFn i p.1 x * eqFn (finRotate (m + 1) i) p.2 x * x (hcEntryIdx (m + 1) p.1 p.2))
      (fun _ => (m + 1) * (m + 1) * (2 * permBitsLen (m + 1) + 3)) h1 fun i _ =>
        (Synthesis.arith_sum (constant := MvPolynomial.C)
          (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))
          (fun p x =>
            eqFn i p.1 x * eqFn (finRotate (m + 1) i) p.2 x * x (hcEntryIdx (m + 1) p.1 p.2))
          (fun _ => 2 * permBitsLen (m + 1) + 2) h0 fun p _ =>
            (((heq i p.1).combine (heq (finRotate (m + 1) i) p.2)
              (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).combine
              (Synthesis.of_mem (hx (hcEntryIdx (m + 1) p.1 p.2)))
              (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono
              Set.Subset.rfl Set.Subset.rfl (by omega)).mono
          Set.Subset.rfl Set.Subset.rfl (by simp [Fintype.card_prod])
    have hpre := (heq 0 0).combine hleft
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    have hsynth := (hc0.union hc1).trans (hpre.combine hright
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)))
    obtain ⟨c, hpoly, hsz⟩ := hsynth.exists_circuit_polynomial
    have hpolyeq : c.polynomial 0 = hcWitness K (m + 1) := by
      rw [hpoly]; simp [hcWitness, hcEqTest, eqFn]
    have hlog : permBitsLen (m + 1) ≤ m + 2 := permBitsLen_le' (m + 1)
    have hbd : c.size ≤ 20 * (m + 1 + 1) ^ 4 + 5 := by
      refine hsz.trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hf : 1 ≤ (m + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      nlinarith
    exact ⟨c, hbd, fun x => by rw [← Circuit.eval_polynomial, hpolyeq]⟩

private theorem eval_hcEqTest {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin (n * n) → K) (e : Fin (permHypercubeVars n) → Bool) (i u : Fin n) :
    MvPolynomial.eval (hypercubeInput (permHypercubeVars n) le_rfl x e) (hcEqTest K n i u) =
      if ∀ k : Fin (permBitsLen n), e (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val
      then 1 else 0 := by
  classical
  simp only [hcEqTest, map_prod]
  by_cases h : ∀ k : Fin (permBitsLen n), e (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val
  · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
    refine Finset.prod_eq_one fun k _ => ?_
    have hk := h k
    by_cases hbit : Nat.testBit u.val k.val = true
    · rw [ite_eq_left_iff.mpr fun hne => absurd hbit hne]
      simp only [hcBitIdx, eval_X, hypercubeInput_eq, Fin.append_left, Fin.append_right]
      rw [hk, hbit]; rfl
    · have hbf : Nat.testBit u.val k.val = false := Bool.eq_false_iff.mpr hbit
      rw [ite_eq_right_iff.mpr fun hne => absurd hne hbit]
      simp only [hcBitCompIdx, eval_X, hypercubeInput_eq, Fin.append_right]
      rw [hk, hbf]; rfl
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
    push Not at h
    rcases h with ⟨k, hk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_cases hbit : Nat.testBit u.val k.val = true
    · rw [ite_eq_left_iff.mpr fun hne => absurd hbit hne]
      simp only [hcBitIdx, eval_X, hypercubeInput_eq, Fin.append_left, Fin.append_right]
      have hef : e (finProdFinEquiv (i, k)) = false := by
        cases hv : e (finProdFinEquiv (i, k)) with
        | false => rfl
        | true => exact absurd (hv.trans hbit.symm) hk
      rw [hef]; rfl
    · have hbf : Nat.testBit u.val k.val = false := Bool.eq_false_iff.mpr hbit
      rw [ite_eq_right_iff.mpr fun hne => absurd hne hbit]
      simp only [hcBitCompIdx, eval_X, hypercubeInput_eq, Fin.append_right]
      have het : e (finProdFinEquiv (i, k)) = true := by
        cases hv : e (finProdFinEquiv (i, k)) with
        | false => exact absurd (hv.trans hbf.symm) hk
        | true => rfl
      rw [het]; rfl

private def hcCode {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (permHypercubeVars n) → Bool :=
  fun q => let ik := finProdFinEquiv.symm q; Nat.testBit (π ik.1).val ik.2.val

private theorem hcCode_injective (n : ℕ) : Function.Injective (hcCode (n := n)) := by
  intro π₁ π₂ h
  ext i
  exact hc_testBit_eq (hc_lt_two_pow n (π₁ i)) (hc_lt_two_pow n (π₂ i)) fun k hk => by
    have hq := congrFun h (finProdFinEquiv (i, ⟨k, hk⟩))
    simpa [hcCode] using hq

private theorem hcCode_match_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i u : Fin n) :
    (∀ k : Fin (permBitsLen n),
      hcCode π (finProdFinEquiv (i, k)) = Nat.testBit u.val k.val) ↔ π i = u := by
  constructor
  · intro h
    refine Fin.ext (hc_testBit_eq (hc_lt_two_pow n (π i)) (hc_lt_two_pow n u) fun k hk => ?_)
    simpa [hcCode] using h ⟨k, hk⟩
  · intro h k; subst h; simp [hcCode]

private theorem eval_hcWitness_code {K : Type*} [CommSemiring K] {m : ℕ}
    (x : Fin ((m + 1) * (m + 1)) → K) (π : Equiv.Perm (Fin (m + 1))) :
    MvPolynomial.eval (hypercubeInput (permHypercubeVars (m + 1)) le_rfl x (hcCode π))
        (hcWitness K (m + 1)) =
      (if π 0 = 0 then (1 : K) else 0) *
        ∏ i : Fin (m + 1), x (finProdFinEquiv (π i, π (finRotate (m + 1) i))) := by
  classical
  simp only [hcWitness, map_mul, map_prod, map_sum, eval_hcEqTest]
  have h0 : (if ∀ k : Fin (permBitsLen (m + 1)),
      hcCode π (finProdFinEquiv (0, k)) = Nat.testBit (0 : Fin (m + 1)).val k.val
      then (1 : K) else 0) = if π 0 = 0 then 1 else 0 :=
    if_congr (hcCode_match_iff π 0 0) rfl rfl
  have hbij : (∏ j : Fin (m + 1), ∑ i : Fin (m + 1),
      if ∀ k : Fin (permBitsLen (m + 1)),
        hcCode π (finProdFinEquiv (i, k)) = Nat.testBit j.val k.val
      then (1 : K) else 0) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finset.sum_eq_single (π.symm j)]
    · exact ite_eq_left_iff.mpr fun hn => absurd ((hcCode_match_iff π (π.symm j) j).mpr
        (π.apply_symm_apply j)) hn
    · intro i _ hne
      exact ite_eq_right_iff.mpr fun hp => absurd (π.eq_symm_apply.mpr
        ((hcCode_match_iff π i j).mp hp)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hedges : (∏ i : Fin (m + 1), ∑ p : Fin (m + 1) × Fin (m + 1),
      (if ∀ k : Fin (permBitsLen (m + 1)),
        hcCode π (finProdFinEquiv (i, k)) = Nat.testBit p.1.val k.val
      then (1 : K) else 0) *
      (if ∀ k : Fin (permBitsLen (m + 1)),
        hcCode π (finProdFinEquiv (finRotate (m + 1) i, k)) = Nat.testBit p.2.val k.val
      then (1 : K) else 0) *
      MvPolynomial.eval (hypercubeInput (permHypercubeVars (m + 1)) le_rfl x (hcCode π))
        (X (hcEntryIdx (m + 1) p.1 p.2))) =
      ∏ i : Fin (m + 1), x (finProdFinEquiv (π i, π (finRotate (m + 1) i))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (π i, π (finRotate (m + 1) i))]
    · rw [ite_eq_left_iff.mpr fun hn => absurd ((hcCode_match_iff π i (π i)).mpr rfl) hn,
        ite_eq_left_iff.mpr fun hn =>
          absurd ((hcCode_match_iff π (finRotate (m + 1) i) _).mpr rfl) hn,
        one_mul, one_mul]
      simp [hcEntryIdx, hypercubeInput_eq]
    · intro p _ hne
      by_cases h1 : ∀ k : Fin (permBitsLen (m + 1)),
          hcCode π (finProdFinEquiv (i, k)) = Nat.testBit p.1.val k.val
      · have hp1 : π i = p.1 := (hcCode_match_iff π i p.1).mp h1
        have hnc2 : ¬ ∀ k : Fin (permBitsLen (m + 1)),
            hcCode π (finProdFinEquiv (finRotate (m + 1) i, k)) = Nat.testBit p.2.val k.val := by
          intro h2
          exact hne (Prod.ext hp1.symm ((hcCode_match_iff π _ p.2).mp h2).symm)
        rw [ite_eq_right_iff.mpr fun hp => absurd hp hnc2, mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp h1, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, hbij, mul_one, hedges]

private theorem eval_hcWitness_eq_zero_of_not_code {K : Type*} [CommSemiring K] {m : ℕ}
    (x : Fin ((m + 1) * (m + 1)) → K) (e : Fin (permHypercubeVars (m + 1)) → Bool)
    (hne : ∀ π : Equiv.Perm (Fin (m + 1)), hcCode π ≠ e) :
    MvPolynomial.eval (hypercubeInput (permHypercubeVars (m + 1)) le_rfl x e)
      (hcWitness K (m + 1)) = 0 := by
  classical
  simp only [hcWitness, map_mul, map_prod, map_sum, eval_hcEqTest]
  by_cases hsurj : ∀ j : Fin (m + 1), ∃ i : Fin (m + 1),
      ∀ k : Fin (permBitsLen (m + 1)), e (finProdFinEquiv (i, k)) = Nat.testBit j.val k.val
  · have hrow : ∃ i₀ : Fin (m + 1), ∀ u : Fin (m + 1), ¬ ∀ k : Fin (permBitsLen (m + 1)),
        e (finProdFinEquiv (i₀, k)) = Nat.testBit u.val k.val := by
      by_contra hnone
      push Not at hnone
      choose f hf using hnone
      have hf_surj : Function.Surjective f := fun j => by
        obtain ⟨i, hi⟩ := hsurj j
        refine ⟨i, Fin.ext (hc_testBit_eq (hc_lt_two_pow (m + 1) (f i))
          (hc_lt_two_pow (m + 1) j) fun k hk => ?_)⟩
        exact (hf i ⟨k, hk⟩).symm.trans (hi ⟨k, hk⟩)
      let π : Equiv.Perm (Fin (m + 1)) :=
        Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)
      refine hne π (funext fun q => ?_)
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [hcCode, Equiv.symm_apply_apply, Equiv.ofBijective_apply, π]
      exact (hf i k).symm
    rcases hrow with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin (m + 1), ∑ p : Fin (m + 1) × Fin (m + 1),
        (if ∀ k : Fin (permBitsLen (m + 1)),
          e (finProdFinEquiv (i, k)) = Nat.testBit p.1.val k.val
        then (1 : K) else 0) *
        (if ∀ k : Fin (permBitsLen (m + 1)),
          e (finProdFinEquiv (finRotate (m + 1) i, k)) = Nat.testBit p.2.val k.val
        then (1 : K) else 0) *
        MvPolynomial.eval (hypercubeInput (permHypercubeVars (m + 1)) le_rfl x e)
          (X (hcEntryIdx (m + 1) p.1 p.2))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) (Finset.sum_eq_zero fun p _ => ?_)
      rw [ite_eq_right_iff.mpr fun hp => absurd hp (hi₀ p.1), zero_mul, zero_mul]
    rw [hprod0, mul_zero]
  · push Not at hsurj
    rcases hsurj with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin (m + 1), ∑ i : Fin (m + 1),
        if ∀ k : Fin (permBitsLen (m + 1)),
          e (finProdFinEquiv (i, k)) = Nat.testBit j.val k.val
        then (1 : K) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) (Finset.sum_eq_zero fun i _ => ?_)
      exact ite_eq_right_iff.mpr fun hp => absurd hp (not_forall.mpr (hj₀ i))
    rw [hprod0, mul_zero, zero_mul]

private theorem eval_hc_eq_hypercubeFunSum (K : Type*) [CommSemiring K] (n : ℕ)
    (x : Fin (n * n) → K) :
    MvPolynomial.eval x ((hcFamily K).poly n) =
      hypercubeFunSum (permHypercubeVars n) (permHypercubeVars n) (le_refl _)
        (hcWitness K n) x := by
  classical
  cases n with
  | zero =>
    have hperm0 : permHypercubeVars 0 = 0 := permHypercubeVars_zero
    rw [hypercubeFunSum_eq, Finset.sum_eq_single (fun _ => false)]
    · simp only [hcWitness, map_one, hcFamily, hamiltonianCycleSum]
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Set.bijOn_univ.2 (Equiv.bijective _), fun i => i.elim0⟩)
        fun σ _ hne => absurd (Subsingleton.elim _ _) hne]
      simp
    · intro e _ hne
      exact absurd (funext fun q => absurd (lt_of_lt_of_eq q.isLt hperm0) (Nat.not_lt_zero _)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m =>
    rw [hypercubeFunSum_eq]
    have hsub : (Finset.univ.image (hcCode (n := m + 1)) :
        Finset (Fin (permHypercubeVars (m + 1)) → Bool)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub, Finset.sum_image (fun a _ b _ h => hcCode_injective (m + 1) h)]
    · simp_rw [eval_hcWitness_code]
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      dsimp only [hcFamily]
      rw [hamiltonianCycleSum_eq_sum_orders, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [genericMatrix]
    · intro e _ he
      rw [Finset.mem_image] at he
      push Not at he
      exact eval_hcWitness_eq_zero_of_not_code x e fun π h => he π (Finset.mem_univ π) h

/-- `hcFamily K ∈ VNPComp K permHypercubeVars` over every commutative semiring `K` (`§3.5`). -/
theorem hcFamily_mem_vnpComp (K : Type*) [CommSemiring K] :
    hcFamily K ∈ VNPComp K permHypercubeVars := by
  refine ⟨isPFamily_hcFamily, permHypercubeVars, permHypercubeVars, fun _ => le_rfl,
    fun _ => le_rfl, hcWitness K, ?_, fun n x => eval_hc_eq_hypercubeFunSum K n x⟩
  have hvars : PolynomiallyBounded fun n =>
      (hcFamily K).vars n + permHypercubeVars n + permHypercubeVars n :=
    PolynomiallyBounded.of_forall_le 3 2 fun n => by
      dsimp only [hcFamily]
      have hbit := permBitsLen_le' n
      have hn1 : n ≤ n + 1 := Nat.le_add_right n 1
      have h1 := Nat.mul_le_mul hn1 hbit
      have h2 := Nat.mul_le_mul hn1 hn1
      nlinarith
  have hdeg : PolynomiallyBounded fun n => (hcWitness K n).totalDegree :=
    PolynomiallyBounded.of_forall_le 4 2 (totalDegree_hcWitness_le K)
  choose c hsz hev using fun n => exists_circuit_hcWitness K n
  have hszb : PolynomiallyBounded fun n => (c n).size :=
    PolynomiallyBounded.of_forall_le 25 4 fun n => by
      have h1 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 _ (Nat.succ_pos n)
      have := hsz n
      omega
  exact ⟨⟨hvars, hdeg⟩, c, hszb, hev⟩

/-- `hcFamily K ∈ VNPFull K` over every commutative semiring `K` (`§3.5`). -/
theorem hcFamily_mem_vnpFull (K : Type*) [CommSemiring K] : hcFamily K ∈ VNPFull K :=
  VNPComp_subset_VNPFull permHypercubeVars (hcFamily_mem_vnpComp K)

end HCVNP

/-! ### Part 2: Grochow's Non-Projection Theorem over `R⁺` (`§3.5`) -/

section Grochow

private abbrev Edge (n : ℕ) := ↥(⊤ : SimpleGraph (Fin n)).edgeSet

private theorem finset_prod_ofNNReal {ι : Type*} (s : Finset ι) (g : ι → NNReal) :
    (∏ i ∈ s, ofNNReal (g i)) = ofNNReal (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    apply MinTropical.untrop_injective
    simp only [MinTropical.untrop_mul, ofNNReal_eq, MinTropical.untrop_trop, ← WithTop.coe_add]

private theorem untrop_sum_le {ι : Type*} (s : Finset ι) (f : ι → MinPlusNNReal)
    {a : ι} (ha : a ∈ s) : (∑ i ∈ s, f i).untrop ≤ (f a).untrop := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, MinTropical.untrop_add]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih has)

private theorem exists_eq_untrop_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → MinPlusNNReal) : ∃ i ∈ s, (∑ j ∈ s, f j).untrop = (f i).untrop := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, MinTropical.untrop_add]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, Finset.mem_insert_self a _, ?_⟩
      simp [MinTropical.untrop_zero]
    · obtain ⟨b, hbs, hb⟩ := ih hne
      rcases le_total (f a).untrop (∑ j ∈ s, f j).untrop with hle | hle
      · exact ⟨a, Finset.mem_insert_self a _, min_eq_left hle⟩
      · exact ⟨b, Finset.mem_insert_of_mem hbs, (min_eq_right hle).trans hb⟩

private noncomputable def graphInput {n : ℕ} (w : Edge n → NNReal) :
    Fin (n * n) → MinPlusNNReal :=
  fun q =>
    let uv := finProdFinEquiv.symm q
    if h : uv.1 = uv.2 then 0
    else ofNNReal (w ⟨s(uv.1, uv.2), by simp [h]⟩)

private def permToTourEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Fin (Fintype.card (Fin n)) ≃ Fin n :=
  (finCongr (Fintype.card_fin n)).trans π

private theorem finCongr_card_add {m : ℕ} (a b : Fin (Fintype.card (Fin (m + 1)))) :
    finCongr (Fintype.card_fin (m + 1)) (a + b) =
      finCongr (Fintype.card_fin (m + 1)) a + finCongr (Fintype.card_fin (m + 1)) b :=
  Fin.ext (by simp [Fin.val_add])

private theorem finRotate_succ_ne_self {m : ℕ} (hm : 3 ≤ m + 1) (i : Fin (m + 1)) :
    finRotate (m + 1) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_apply] at hv
  have h1 : (1 : Fin (m + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  rw [Fin.val_add, h1] at hv
  rcases Nat.lt_or_ge (i.val + 1) (m + 1) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hi := i.isLt
    rw [show i.val + 1 = m + 1 by omega, Nat.mod_self] at hv; omega

private theorem finRotate_twice_ne_self {m : ℕ} (hm : 3 ≤ m + 1) (j : Fin (m + 1)) :
    finRotate (m + 1) (finRotate (m + 1) j) ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_apply, finRotate_apply] at hv
  have h1 : (1 : Fin (m + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  have hadd : ∀ k : Fin (m + 1), (k + 1).val = (k.val + 1) % (m + 1) := fun k => by
    rw [Fin.val_add, h1]
  rw [hadd (j + 1), hadd j, Nat.mod_add_mod, Nat.add_assoc] at hv
  have hj := j.isLt
  rcases Nat.lt_or_ge (j.val + 2) (m + 1) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hlt2 : j.val + 2 - (m + 1) < m + 1 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hv; omega

private theorem tour_edge_inj {m : ℕ} (hm : 3 ≤ m + 1) (π : Equiv.Perm (Fin (m + 1))) :
    Function.Injective fun i : Fin (m + 1) =>
      (⟨s(π i, π (finRotate (m + 1) i)), by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, ne_eq, π.apply_eq_iff_eq]
        exact (finRotate_succ_ne_self hm i).symm⟩ : Edge (m + 1)) := by
  intro i j hij
  have heq := congrArg Subtype.val hij
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact π.injective h1
  · exact absurd (by rw [← π.injective h1, π.injective h2]) (finRotate_twice_ne_self hm j)

private theorem tourEdgeSet_perm {m : ℕ} (hm : 3 ≤ m + 1) (π : Equiv.Perm (Fin (m + 1))) :
    (Finset.univ.image fun i : Fin (m + 1) =>
      (⟨s(π i, π (finRotate (m + 1) i)), by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, ne_eq, π.apply_eq_iff_eq]
        exact (finRotate_succ_ne_self hm i).symm⟩ : Edge (m + 1))) =
      tourEdgeSet (permToTourEquiv π) (by rw [Fintype.card_fin]; exact hm) := by
  have h1 : ∀ x : Fin (Fintype.card (Fin (m + 1))),
      finCongr (Fintype.card_fin (m + 1)) (x + ⟨1, by rw [Fintype.card_fin]; omega⟩) =
        finRotate (m + 1) (finCongr (Fintype.card_fin (m + 1)) x) := fun x =>
    Fin.ext (by simp [finRotate_apply, Fin.val_add])
  have h2 : ∀ i : Fin (m + 1),
      finCongr (Fintype.card_fin (m + 1))
          ((finCongr (Fintype.card_fin (m + 1))).symm i + ⟨1, by rw [Fintype.card_fin]; omega⟩) =
        finRotate (m + 1) i := fun i =>
    Fin.ext (by simp [finRotate_apply, Fin.val_add])
  ext e
  simp only [tourEdgeSet, permToTourEquiv, Finset.mem_image, Finset.mem_univ, true_and,
    Equiv.trans_apply]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(finCongr (Fintype.card_fin (m + 1))).symm i, Subtype.ext ?_⟩
    have hhi := congrArg Subtype.val hi
    dsimp only at hhi ⊢
    rw [← hhi, Equiv.apply_symm_apply, h2]
  · rintro ⟨i, hi⟩
    refine ⟨finCongr (Fintype.card_fin (m + 1)) i, Subtype.ext ?_⟩
    have hhi := congrArg Subtype.val hi
    dsimp only at hhi ⊢
    rw [← hhi, h1]

private theorem card_tourEdgeSet {m : ℕ} {F : Finset (Edge (m + 1))} (hF : IsTourEdgeSet F) :
    F.card = m + 1 := by
  rcases hF with ⟨hV, σ, rfl⟩
  have hm : 3 ≤ m + 1 := by simpa using hV
  let τ : Equiv.Perm (Fin (m + 1)) := (finCongr (Fintype.card_fin (m + 1)).symm).trans σ
  have hperm : tourEdgeSet σ hV =
      tourEdgeSet (permToTourEquiv τ) (by rw [Fintype.card_fin]; exact hm) := by
    congr 1
  rw [hperm, ← tourEdgeSet_perm hm τ,
    Finset.card_image_of_injective Finset.univ (tour_edge_inj hm τ)]
  simp

private theorem isTourEdgeSet_shift {m : ℕ} (hm : 3 ≤ m + 1)
    (σ : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1)) :
    ∃ π : Equiv.Perm (Fin (m + 1)), π 0 = 0 ∧
      tourEdgeSet (permToTourEquiv π) (by rw [Fintype.card_fin]; exact hm) =
        tourEdgeSet σ (by rw [Fintype.card_fin]; exact hm) := by
  let fc := finCongr (Fintype.card_fin (m + 1))
  let τ : Equiv.Perm (Fin (m + 1)) := fc.symm.trans σ
  let j₀ : Fin (m + 1) := τ.symm 0
  let π : Equiv.Perm (Fin (m + 1)) :=
    ⟨fun i => τ (i + j₀), fun v => τ.symm v - j₀, fun i => by simp, fun v => by simp⟩
  refine ⟨π, by simp [π, j₀], ?_⟩
  ext e
  simp only [tourEdgeSet, permToTourEquiv, Finset.mem_image, Finset.mem_univ, true_and,
    Equiv.trans_apply, Equiv.coe_fn_mk, π, τ]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨fc.symm (fc i + j₀), Subtype.ext ?_⟩
    have hhi := congrArg Subtype.val hi
    dsimp only at hhi ⊢
    rw [← hhi]
    refine congrArg₂ (fun a b => s(σ a, σ b)) rfl ?_
    apply fc.injective
    rw [finCongr_card_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, finCongr_card_add,
      add_right_comm]
  · rintro ⟨i, hi⟩
    refine ⟨fc.symm (fc i - j₀), Subtype.ext ?_⟩
    have hhi := congrArg Subtype.val hi
    dsimp only at hhi ⊢
    rw [← hhi]
    refine congrArg₂ (fun a b => s(σ a, σ b)) ?_ ?_
    · apply fc.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, sub_add_cancel]
    · apply fc.injective
      rw [Equiv.apply_symm_apply, finCongr_card_add, finCongr_card_add,
        Equiv.apply_symm_apply, sub_add_eq_add_sub, sub_add_cancel]

private theorem eval_hc_perm_prod {m : ℕ} (hm : 3 ≤ m + 1) (w : Edge (m + 1) → NNReal)
    (π : Equiv.Perm (Fin (m + 1))) :
    (∏ i : Fin (m + 1), MvPolynomial.eval (graphInput w)
      (genericMatrix MinPlusNNReal (m + 1) (π i) (π (finRotate (m + 1) i)))) =
      ofNNReal (∑ e ∈ tourEdgeSet (permToTourEquiv π) (by simpa using hm), w e) := by
  have hfac : ∀ i : Fin (m + 1), MvPolynomial.eval (graphInput w)
      (genericMatrix MinPlusNNReal (m + 1) (π i) (π (finRotate (m + 1) i))) =
      ofNNReal (w ⟨s(π i, π (finRotate (m + 1) i)), by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, ne_eq, π.apply_eq_iff_eq]
        exact (finRotate_succ_ne_self hm i).symm⟩) := fun i => by
    simp only [genericMatrix, Matrix.of_apply, eval_X, graphInput, Equiv.symm_apply_apply]
    split_ifs with heq
    · exact absurd (π.injective heq) (finRotate_succ_ne_self hm i).symm
    · rfl
  simp_rw [hfac, finset_prod_ofNNReal]
  rw [← tourEdgeSet_perm hm π, Finset.sum_image (fun i _ j _ hij => tour_edge_inj hm π hij)]

private theorem hc_eval_graphInput_le {m : ℕ} (hm : 3 ≤ m + 1) (w : Edge (m + 1) → NNReal)
    {F : Finset (Edge (m + 1))} (hF : IsTourEdgeSet F) :
    (MvPolynomial.eval (graphInput w) ((hcFamily MinPlusNNReal).poly (m + 1))).untrop ≤
      ((∑ e ∈ F, w e : NNReal) : WithTop NNReal) := by
  classical
  rcases hF with ⟨hV, σ, rfl⟩
  obtain ⟨π, hπ0, hπeq⟩ := isTourEdgeSet_shift hm σ
  rw [← hπeq]
  dsimp only [hcFamily]
  rw [hamiltonianCycleSum_eq_sum_orders, map_sum]
  have hmem : π ∈ Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) => τ 0 = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ0⟩
  have hle := untrop_sum_le _ (fun τ : Equiv.Perm (Fin (m + 1)) =>
    MvPolynomial.eval (graphInput w) (∏ i : Fin (m + 1),
      genericMatrix MinPlusNNReal (m + 1) (τ i) (τ (finRotate (m + 1) i)))) hmem
  refine hle.trans_eq ?_
  rw [map_prod, eval_hc_perm_prod hm w π]
  rfl

private theorem exists_tour_hc_eval_eq {m : ℕ} (hm : 3 ≤ m + 1) (w : Edge (m + 1) → NNReal) :
    ∃ F : Finset (Edge (m + 1)), IsTourEdgeSet F ∧
      (MvPolynomial.eval (graphInput w) ((hcFamily MinPlusNNReal).poly (m + 1))).untrop =
        ((∑ e ∈ F, w e : NNReal) : WithTop NNReal) := by
  classical
  have hne : (Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) => τ 0 = 0).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  dsimp only [hcFamily]
  rw [hamiltonianCycleSum_eq_sum_orders, map_sum]
  obtain ⟨π, _, hπeq⟩ := exists_eq_untrop_sum hne fun τ : Equiv.Perm (Fin (m + 1)) =>
    MvPolynomial.eval (graphInput w) (∏ i : Fin (m + 1),
      genericMatrix MinPlusNNReal (m + 1) (τ i) (τ (finRotate (m + 1) i)))
  refine ⟨tourEdgeSet (permToTourEquiv π) (by simpa using hm),
    ⟨by simpa using hm, permToTourEquiv π, rfl⟩, hπeq.trans ?_⟩
  rw [map_prod, eval_hc_perm_prod hm w π]
  rfl

private noncomputable def projInf {n : ℕ} : Fin (n * n) ⊕ MinPlusNNReal → Bool
  | Sum.inl idx => decide ((finProdFinEquiv.symm idx).1 = (finProdFinEquiv.symm idx).2)
  | Sum.inr c => decide (c = 0)

private noncomputable def projConst {n : ℕ} : Fin (n * n) ⊕ MinPlusNNReal → NNReal
  | Sum.inl _ => 0
  | Sum.inr c =>
    match c.untrop with
    | ⊤ => 0
    | (r : NNReal) => r

private noncomputable def projEdge {n : ℕ} : Fin (n * n) ⊕ MinPlusNNReal → Option (Edge n)
  | Sum.inl idx =>
    let uv := finProdFinEquiv.symm idx
    if h : uv.1 = uv.2 then none
    else some ⟨s(uv.1, uv.2), by simp [h]⟩
  | Sum.inr _ => none

private theorem eval_proj_entry {n : ℕ} (w : Edge n → NNReal) (z : Fin (n * n) ⊕ MinPlusNNReal) :
    MvPolynomial.eval (graphInput w) (Sum.elim X C z) =
      if projInf z then 0
      else ofNNReal (projConst z + match projEdge z with | none => 0 | some e => w e) := by
  classical
  cases z with
  | inl idx =>
    by_cases h1 : idx.divNat = idx.modNat
    · simp [Sum.elim_inl, projInf, graphInput, h1]
    · simp [Sum.elim_inl, projInf, projConst, projEdge, graphInput, h1]
  | inr c =>
    simp only [Sum.elim_inr, eval_C, projInf, projConst, projEdge]
    by_cases hc : c = 0
    · simp [hc]
    · cases hcu : c.untrop with
      | top => exact absurd (MinTropical.untrop_injective hcu) hc
      | coe r =>
        simp only [decide_eq_true_eq, add_zero]
        have heq : ofNNReal r = c := MinTropical.untrop_injective hcu.symm
        rw [ite_eq_right_iff.mpr fun h => absurd h hc, heq]

private theorem permanent_eq_sum_rows {K : Type*} [CommSemiring K] (r : ℕ)
    (M : Matrix (Fin r) (Fin r) K) :
    M.permanent = ∑ σ : Equiv.Perm (Fin r), ∏ a : Fin r, M a (σ a) := by
  rw [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin r))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun a => ?_
  simp

private abbrev ActivePerm {n r : ℕ} (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal)
    (σ : Equiv.Perm (Fin r)) : Prop :=
  ∀ a : Fin r, projInf (ρ (finProdFinEquiv (a, σ a))) = false

private noncomputable def permConst {n r : ℕ} (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal)
    (σ : Equiv.Perm (Fin r)) : ℝ :=
  ∑ a : Fin r, (projConst (ρ (finProdFinEquiv (a, σ a))) : ℝ)

private noncomputable def permVec {n r : ℕ} (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal)
    (σ : Equiv.Perm (Fin r)) : Edge n → ℝ :=
  fun e => ∑ a : Fin r, if projEdge (ρ (finProdFinEquiv (a, σ a))) = some e then 1 else 0

private theorem permConst_nonneg {n r : ℕ} (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal)
    (σ : Equiv.Perm (Fin r)) : 0 ≤ permConst ρ σ :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

private theorem permVec_nonneg {n r : ℕ} (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal)
    (σ : Equiv.Perm (Fin r)) : 0 ≤ permVec ρ σ := fun _ =>
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private theorem permVec_dotProduct_w {n r : ℕ} (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal)
    (σ : Equiv.Perm (Fin r)) (w : Edge n → NNReal) :
    permVec ρ σ ⬝ᵥ (fun e => (w e : ℝ)) =
      ∑ a : Fin r, ((match projEdge (ρ (finProdFinEquiv (a, σ a))) with
        | none => 0 | some e => w e : NNReal) : ℝ) := by
  classical
  simp only [dotProduct, permVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : projEdge (ρ (finProdFinEquiv (a, σ a))) with
  | none => simp
  | some e =>
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [hne.symm]
    · intro hem; exact absurd (Finset.mem_univ e) hem

private theorem eval_permProj_factor {n r : ℕ}
    (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal)
    (σ : Equiv.Perm (Fin r)) (w : Edge n → NNReal) :
    let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (n * n)) MinPlusNNReal) :=
      Matrix.of fun a b => Sum.elim X C (ρ (finProdFinEquiv (a, b)))
    (∏ a : Fin r, MvPolynomial.eval (graphInput w) (M a (σ a))) =
      if ActivePerm ρ σ then
        ofNNReal (∑ a : Fin r, (projConst (ρ (finProdFinEquiv (a, σ a))) +
          match projEdge (ρ (finProdFinEquiv (a, σ a))) with | none => 0 | some e => w e))
      else 0 := by
  intro M
  by_cases hact : ActivePerm ρ σ
  · rw [ite_eq_left_iff.mpr fun hn => absurd hact hn]
    have hfac : ∀ a : Fin r, MvPolynomial.eval (graphInput w) (M a (σ a)) =
        ofNNReal (projConst (ρ (finProdFinEquiv (a, σ a))) +
          match projEdge (ρ (finProdFinEquiv (a, σ a))) with | none => 0 | some e => w e) := by
      intro a
      simp only [M, Matrix.of_apply]
      rw [eval_proj_entry, hact a]
      rfl
    simp_rw [hfac, finset_prod_ofNNReal]
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hact]
    simp only [ActivePerm, not_forall, Bool.not_eq_false] at hact
    rcases hact with ⟨a, ha⟩
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp only [M, Matrix.of_apply]
    rw [eval_proj_entry, ha]
    rfl

private theorem projection_perm_eq_eval {r n : ℕ}
    (ρ : Fin (r * r) → Fin (n * n) ⊕ MinPlusNNReal) (w : Edge n → NNReal) :
    MvPolynomial.eval (graphInput w)
        (projection ρ (genericMatrix MinPlusNNReal r).permanent) =
      ∑ σ : Equiv.Perm (Fin r) with ActivePerm ρ σ,
        ofNNReal (∑ a : Fin r, (projConst (ρ (finProdFinEquiv (a, σ a))) +
          match projEdge (ρ (finProdFinEquiv (a, σ a))) with | none => 0 | some e => w e)) := by
  rw [permanent_eq_sum_rows]
  simp only [map_sum, map_prod, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hM : ∀ a : Fin r, projection ρ (genericMatrix MinPlusNNReal r a (σ a)) =
      Sum.elim X C (ρ (finProdFinEquiv (a, σ a))) := fun a => by
    simp [genericMatrix, projection_X]
  simp_rw [hM]
  exact eval_permProj_factor ρ σ w

private theorem active_nonempty_of_proj {m r : ℕ} (hm : 3 ≤ m + 1)
    {ρ : Fin (r * r) → Fin ((m + 1) * (m + 1)) ⊕ MinPlusNNReal}
    (hEq : PolyFunEq (projection ρ (genericMatrix MinPlusNNReal r).permanent)
      ((hcFamily MinPlusNNReal).poly (m + 1))) :
    ∃ σ : Equiv.Perm (Fin r), ActivePerm ρ σ := by
  have hw := hEq (graphInput (fun _ => 0))
  rw [projection_perm_eq_eval] at hw
  obtain ⟨F, _, hF⟩ := exists_tour_hc_eval_eq hm (fun _ => 0)
  by_contra hnone
  push Not at hnone
  have hzero : (Finset.univ.filter fun σ : Equiv.Perm (Fin r) => ActivePerm ρ σ) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun σ _ => hnone σ
  rw [hzero, Finset.sum_empty] at hw
  dsimp only [hcFamily] at hw hF
  rw [← hw] at hF
  exact WithTop.top_ne_coe hF

private theorem hc_proj_real_ineqs {m r : ℕ} (hm : 3 ≤ m + 1)
    {ρ : Fin (r * r) → Fin ((m + 1) * (m + 1)) ⊕ MinPlusNNReal}
    (hEq : PolyFunEq (projection ρ (genericMatrix MinPlusNNReal r).permanent)
      ((hcFamily MinPlusNNReal).poly (m + 1))) (w : Edge (m + 1) → NNReal) :
    (∀ σ : Equiv.Perm (Fin r), ActivePerm ρ σ →
      ∃ F : Finset (Edge (m + 1)), IsTourEdgeSet F ∧
        (fun e => (w e : ℝ)) ⬝ᵥ tspVertex ℝ F ≤
          permConst ρ σ + permVec ρ σ ⬝ᵥ (fun e => (w e : ℝ))) ∧
    ∃ σ : Equiv.Perm (Fin r), ActivePerm ρ σ ∧
      ∀ F : Finset (Edge (m + 1)), IsTourEdgeSet F →
        permConst ρ σ + permVec ρ σ ⬝ᵥ (fun e => (w e : ℝ)) ≤
          (fun e => (w e : ℝ)) ⬝ᵥ tspVertex ℝ F := by
  have heval := (hEq (graphInput w)).symm
  rw [projection_perm_eq_eval] at heval
  let S : Finset (Equiv.Perm (Fin r)) := Finset.univ.filter fun τ => ActivePerm ρ τ
  have heval' : MvPolynomial.eval (graphInput w) ((hcFamily MinPlusNNReal).poly (m + 1)) =
      ∑ τ ∈ S, ofNNReal (∑ a : Fin r, (projConst (ρ (finProdFinEquiv (a, τ a))) +
        match projEdge (ρ (finProdFinEquiv (a, τ a))) with | none => 0 | some e => w e)) := by
    rw [heval]; refine Finset.sum_congr ?_ fun _ _ => by convert rfl; cases projEdge _ <;> rfl
    ext τ; simp [S]
  have hact_ne : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := active_nonempty_of_proj hm hEq
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
  have dot_vertex (F : Finset (Edge (m + 1))) :
      (fun e => (w e : ℝ)) ⬝ᵥ tspVertex ℝ F = ((∑ e ∈ F, w e : NNReal) : ℝ) := by
    simp only [dotProduct, tspVertex, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, NNReal.coe_sum]
  have perm_val (σ : Equiv.Perm (Fin r)) :
      ((∑ a : Fin r, (projConst (ρ (finProdFinEquiv (a, σ a))) +
        match projEdge (ρ (finProdFinEquiv (a, σ a))) with | none => 0 | some e => w e) :
        NNReal) : ℝ) = permConst ρ σ + permVec ρ σ ⬝ᵥ (fun e => (w e : ℝ)) := by
    rw [permVec_dotProduct_w, permConst, NNReal.coe_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases projEdge (ρ (finProdFinEquiv (a, σ a))) <;> simp
  constructor
  · intro σ hσ
    obtain ⟨F, hF, hFeq⟩ := exists_tour_hc_eval_eq hm w
    have hmem : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩
    have hle := untrop_sum_le S (fun τ => ofNNReal (∑ a : Fin r,
      (projConst (ρ (finProdFinEquiv (a, τ a))) +
        match projEdge (ρ (finProdFinEquiv (a, τ a))) with | none => 0 | some e => w e))) hmem
    rw [← heval', hFeq] at hle
    simp only [ofNNReal_eq, MinTropical.untrop_trop, WithTop.coe_le_coe] at hle
    refine ⟨F, hF, ?_⟩
    rw [dot_vertex, ← perm_val σ]
    exact NNReal.coe_le_coe.mpr hle
  · obtain ⟨σ, hσmem, hσeq⟩ := exists_eq_untrop_sum hact_ne fun τ : Equiv.Perm (Fin r) =>
      ofNNReal (∑ a : Fin r, (projConst (ρ (finProdFinEquiv (a, τ a))) +
        match projEdge (ρ (finProdFinEquiv (a, τ a))) with | none => 0 | some e => w e))
    have hσ : ActivePerm ρ σ := (Finset.mem_filter.mp hσmem).2
    refine ⟨σ, hσ, fun F hF => ?_⟩
    have hle := hc_eval_graphInput_le hm w hF
    rw [heval', hσeq] at hle
    simp only [ofNNReal_eq, MinTropical.untrop_trop, WithTop.coe_le_coe] at hle
    rw [dot_vertex, ← perm_val σ]
    exact NNReal.coe_le_coe.mpr hle

private theorem zeroConst_sum_ge {m r : ℕ} (hm : 3 ≤ m + 1)
    {ρ : Fin (r * r) → Fin ((m + 1) * (m + 1)) ⊕ MinPlusNNReal}
    (hEq : PolyFunEq (projection ρ (genericMatrix MinPlusNNReal r).permanent)
      ((hcFamily MinPlusNNReal).poly (m + 1)))
    {σ : Equiv.Perm (Fin r)} (hσ : ActivePerm ρ σ) (hc0 : permConst ρ σ = 0) :
    ((m + 1 : ℕ) : ℝ) ≤ ∑ e : Edge (m + 1), permVec ρ σ e := by
  obtain ⟨F, hF, hle⟩ := (hc_proj_real_ineqs hm hEq (fun _ => 1)).1 σ hσ
  have h1 : (fun _ : Edge (m + 1) => (1 : ℝ)) ⬝ᵥ tspVertex ℝ F = ((m + 1 : ℕ) : ℝ) := by
    simp only [dotProduct, tspVertex, one_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, card_tourEdgeSet hF]
  have h2 : permConst ρ σ + permVec ρ σ ⬝ᵥ (fun _ => (1 : ℝ)) =
      ∑ e : Edge (m + 1), permVec ρ σ e := by
    rw [hc0, zero_add]; simp [dotProduct]
  simpa [h1, h2] using hle

private theorem exists_perm_eq_tspVertex {m r : ℕ} (hm : 3 ≤ m + 1)
    {ρ : Fin (r * r) → Fin ((m + 1) * (m + 1)) ⊕ MinPlusNNReal}
    (hEq : PolyFunEq (projection ρ (genericMatrix MinPlusNNReal r).permanent)
      ((hcFamily MinPlusNNReal).poly (m + 1)))
    {F : Finset (Edge (m + 1))} (hF : IsTourEdgeSet F) :
    ∃ σ : Equiv.Perm (Fin r), ActivePerm ρ σ ∧ permConst ρ σ = 0 ∧
      (∑ e : Edge (m + 1), permVec ρ σ e = ((m + 1 : ℕ) : ℝ)) ∧
      permVec ρ σ = tspVertex ℝ F := by
  classical
  let posConsts := (Finset.univ.filter fun σ : Equiv.Perm (Fin r) =>
    ActivePerm ρ σ ∧ 0 < permConst ρ σ).image (permConst ρ)
  have hpos_le : ∃ cpos : ℝ, 0 < cpos ∧ ∀ σ, ActivePerm ρ σ → 0 < permConst ρ σ →
      cpos ≤ permConst ρ σ := by
    rcases posConsts.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun σ hσ hc => ?_⟩
      have hm' : permConst ρ σ ∈ posConsts :=
        Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ, hc⟩, rfl⟩
      rw [hemp] at hm'; exact absurd hm' (Finset.notMem_empty _)
    · refine ⟨posConsts.min' hne, ?_, fun σ hσ hc => ?_⟩
      · obtain ⟨σ, hσm, hσe⟩ := Finset.mem_image.mp (posConsts.min'_mem hne)
        exact hσe ▸ (Finset.mem_filter.mp hσm).2.2
      · exact Finset.min'_le _ _ (Finset.mem_image.mpr
          ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ, hc⟩, rfl⟩)
  obtain ⟨cpos, hcpos, hcpos_le⟩ := hpos_le
  let n : ℕ := m + 1
  let δnn : NNReal := ⟨cpos / (2 * (n : ℝ)), by positivity⟩
  have hδpos : (0 : ℝ) < (δnn : ℝ) := div_pos hcpos (by positivity)
  let Mnn : NNReal := ⟨((n + 1 : ℕ) : ℝ) * δnn, by positivity⟩
  let w : Edge n → NNReal := fun e => if e ∈ F then δnn else Mnn
  obtain ⟨σ, hσ, hleF⟩ := (hc_proj_real_ineqs hm hEq w).2
  have hleF' := hleF F hF
  have hwF : (fun e => (w e : ℝ)) ⬝ᵥ tspVertex ℝ F = (n : ℝ) * (δnn : ℝ) := by
    have hterm : ∀ e, (w e : ℝ) * tspVertex ℝ F e = if e ∈ F then (δnn : ℝ) else 0 := fun e => by
      by_cases he : e ∈ F <;> simp [w, tspVertex, he]
    simp only [dotProduct, hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, card_tourEdgeSet hF]
    rfl
  rw [hwF] at hleF'
  have hc0 : permConst ρ σ = 0 := by
    by_contra hne
    have hpos : 0 < permConst ρ σ := lt_of_le_of_ne (permConst_nonneg ρ σ) (Ne.symm hne)
    have h1 := hcpos_le σ hσ hpos
    have h2 : 0 ≤ permVec ρ σ ⬝ᵥ (fun e => (w e : ℝ)) :=
      Finset.sum_nonneg fun e _ => mul_nonneg (permVec_nonneg ρ σ e) (NNReal.coe_nonneg _)
    have h4 : (n : ℝ) * (δnn : ℝ) = cpos / 2 := by
      change (n : ℝ) * (cpos / (2 * (n : ℝ))) = cpos / 2
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hwF_div : (∑ e : Edge n, permVec ρ σ e * (if e ∈ F then (1 : ℝ) else (n + 1 : ℝ))) ≤ n := by
    have hmul : (δnn : ℝ) * (∑ e : Edge n, permVec ρ σ e * (if e ∈ F then (1 : ℝ) else n + 1)) ≤
        (δnn : ℝ) * n := by
      have hlhs : (δnn : ℝ) * (∑ e : Edge n, permVec ρ σ e * (if e ∈ F then (1 : ℝ) else n + 1)) =
          permVec ρ σ ⬝ᵥ (fun e => (w e : ℝ)) := by
        rw [Finset.mul_sum, dotProduct]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e ∈ F
        · simp only [w, he, ↓reduceIte]; ring
        · have hMnn : (Mnn : ℝ) = ((n + 1 : ℕ) : ℝ) * (δnn : ℝ) := rfl
          simp only [w, he, ↓reduceIte, hMnn]; push_cast; ring
      rw [hlhs]; linarith
    exact le_of_mul_le_mul_left hmul hδpos
  have hint : ∀ e : Edge n, ∃ k : ℕ, permVec ρ σ e = k := fun e =>
    ⟨∑ a : Fin r, if projEdge (ρ (finProdFinEquiv (a, σ a))) = some e then 1 else 0, by
      rw [permVec]; push_cast; rfl⟩
  have hout : ∀ e ∉ F, permVec ρ σ e = 0 := fun e he => by
    obtain ⟨k, hk⟩ := hint e
    by_contra hne
    have hk1 : 1 ≤ k := by rcases k with _ | k' <;> [exact absurd (by simpa using hk) hne; omega]
    have hterm : (n + 1 : ℝ) ≤ permVec ρ σ e * (if e ∈ F then (1 : ℝ) else n + 1) := by
      simp only [he, ↓reduceIte, hk]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hsingle := Finset.single_le_sum (f := fun e' =>
        permVec ρ σ e' * (if e' ∈ F then (1 : ℝ) else n + 1))
      (fun e' _ => mul_nonneg (permVec_nonneg ρ σ e') (by split_ifs <;> positivity))
      (Finset.mem_univ e)
    linarith
  have hsum_eq : ∑ e : Edge n, permVec ρ σ e = (n : ℝ) := by
    have hge := zeroConst_sum_ge hm hEq hσ hc0
    have hle : ∑ e : Edge n, permVec ρ σ e ≤ (n : ℝ) := by
      refine le_trans (Finset.sum_le_sum fun e _ => ?_) hwF_div
      by_cases he : e ∈ F <;> simp [he, hout e]
    exact le_antisymm hle hge
  have hle_one : ∀ e : Edge n, permVec ρ σ e ≤ 1 := fun e => by
    let w₀ : Edge n → NNReal := fun e' => if e' = e then 0 else 1
    obtain ⟨F₀, hF₀, hle₀⟩ := (hc_proj_real_ineqs hm hEq w₀).1 σ hσ
    have h0_L : (n : ℝ) - 1 ≤ (fun e' => (w₀ e' : ℝ)) ⬝ᵥ tspVertex ℝ F₀ := by
      have hterm : ∀ e', (w₀ e' : ℝ) * tspVertex ℝ F₀ e' =
          (if e' ∈ F₀ then (1 : ℝ) else 0) - if e' = e ∧ e' ∈ F₀ then 1 else 0 := fun e' => by
        by_cases he' : e' = e <;> by_cases hf' : e' ∈ F₀ <;> simp [w₀, tspVertex, he', hf']
      have h1 : (∑ e', if e' ∈ F₀ then (1 : ℝ) else 0) = (F₀.card : ℝ) := by simp
      have h2 : (∑ e', if e' = e ∧ e' ∈ F₀ then (1 : ℝ) else 0) = if e ∈ F₀ then 1 else 0 := by
        by_cases heF : e ∈ F₀
        · rw [ite_eq_left_iff.mpr fun h => absurd heF h, Finset.sum_eq_single e]
          · simp [heF]
          · intro e' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr fun h => absurd h heF, Finset.sum_eq_zero]
          intro e' _; by_cases he' : e' = e <;> simp [he', heF]
      have hsub : (fun e' => (w₀ e' : ℝ)) ⬝ᵥ tspVertex ℝ F₀ =
          (F₀.card : ℝ) - if e ∈ F₀ then 1 else 0 := by
        rw [dotProduct]; simp_rw [hterm]; rw [Finset.sum_sub_distrib, h1, h2]
      rw [hsub, card_tourEdgeSet hF₀]; split_ifs <;> linarith
    have h0_R : permConst ρ σ + permVec ρ σ ⬝ᵥ (fun e' => (w₀ e' : ℝ)) =
        (n : ℝ) - permVec ρ σ e := by
      rw [hc0, zero_add, dotProduct]
      have hterm : ∀ e', permVec ρ σ e' * (w₀ e' : ℝ) =
          permVec ρ σ e' - if e' = e then permVec ρ σ e else 0 := fun e' => by
        by_cases he' : e' = e <;> simp [w₀, he']
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsum_eq]
    linarith
  refine ⟨σ, hσ, hc0, hsum_eq, funext fun e => ?_⟩
  by_cases he : e ∈ F
  · simp only [tspVertex, ite_eq_left_iff.mpr fun h => absurd he h]
    by_contra hne
    have hlt : permVec ρ σ e < 1 := lt_of_le_of_ne (hle_one e) hne
    have hsum_lt : ∑ e' ∈ F, permVec ρ σ e' < (n : ℝ) := by
      have h1 : ∑ e' ∈ F.erase e, permVec ρ σ e' ≤ ((F.erase e).card : ℝ) := by
        simpa using Finset.sum_le_sum fun e' _ => hle_one e'
      rw [← Finset.add_sum_erase F _ he]
      have hcard : ((F.erase e).card : ℝ) + 1 = (n : ℝ) := by
        rw [Finset.card_erase_of_mem he, card_tourEdgeSet hF]
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
      linarith
    have hsum_F : ∑ e' ∈ F, permVec ρ σ e' = (n : ℝ) := by
      rw [← hsum_eq, ← Finset.sum_subset (Finset.subset_univ F)]
      exact fun e' _ he' => hout e' he'
    linarith
  · simp [tspVertex, he, hout e he]

private theorem permVec_mem_tspPolytope {m r : ℕ} (hm : 3 ≤ m + 1)
    {ρ : Fin (r * r) → Fin ((m + 1) * (m + 1)) ⊕ MinPlusNNReal}
    (hEq : PolyFunEq (projection ρ (genericMatrix MinPlusNNReal r).permanent)
      ((hcFamily MinPlusNNReal).poly (m + 1)))
    {σ : Equiv.Perm (Fin r)} (hσ : ActivePerm ρ σ) (hc0 : permConst ρ σ = 0)
    (hsum : ∑ e : Edge (m + 1), permVec ρ σ e = ((m + 1 : ℕ) : ℝ)) :
    permVec ρ σ ∈ tspPolytope ℝ (Fin (m + 1)) := by
  classical
  let Tours := {F : Finset (Edge (m + 1)) // IsTourEdgeSet F}
  let A : Matrix (Option (Edge (m + 1))) Tours ℝ := Matrix.of fun i F =>
    match i with
    | none => 1
    | some e => tspVertex ℝ F.1 e
  let b : Option (Edge (m + 1)) → ℝ := fun i =>
    match i with
    | none => 1
    | some e => permVec ρ σ e
  have hfarkas : ∃ lam : Tours → ℝ, 0 ≤ lam ∧ A *ᵥ lam = b := by
    rw [Matrix.exists_nonneg_mulVec_eq_iff]
    intro y hy
    let α : ℝ := y none
    let u : Edge (m + 1) → ℝ := fun e => y (some e)
    let M : ℝ := ∑ e : Edge (m + 1), |u e|
    have hM_ge : ∀ e, 0 ≤ M + u e := fun e => by
      have h1 : |u e| ≤ M := Finset.single_le_sum (fun x _ => abs_nonneg (u x)) (Finset.mem_univ e)
      linarith [neg_abs_le (u e)]
    let w : Edge (m + 1) → NNReal := fun e => ⟨M + u e, hM_ge e⟩
    obtain ⟨F, hF, hle⟩ := (hc_proj_real_ineqs hm hEq w).1 σ hσ
    have hA_F : 0 ≤ α + ∑ e : Edge (m + 1), u e * tspVertex ℝ F e := by
      simpa [vecMul, dotProduct, A, α, u, Fintype.sum_option] using hy ⟨F, hF⟩
    have hsum_F : ∑ e : Edge (m + 1), tspVertex ℝ F e = ((m + 1 : ℕ) : ℝ) := by
      simp [tspVertex, card_tourEdgeSet hF]
    have hwF : (fun e => (w e : ℝ)) ⬝ᵥ tspVertex ℝ F =
        M * ((m + 1 : ℕ) : ℝ) + ∑ e : Edge (m + 1), u e * tspVertex ℝ F e := by
      have ht : ∀ e, (w e : ℝ) * tspVertex ℝ F e = M * tspVertex ℝ F e + u e * tspVertex ℝ F e :=
        fun e => by change (M + u e) * tspVertex ℝ F e = _; ring
      rw [dotProduct]; simp_rw [ht]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_F]
    have hwσ : permVec ρ σ ⬝ᵥ (fun e => (w e : ℝ)) =
        M * ((m + 1 : ℕ) : ℝ) + ∑ e : Edge (m + 1), u e * permVec ρ σ e := by
      have ht : ∀ e, permVec ρ σ e * (w e : ℝ) = permVec ρ σ e * M + u e * permVec ρ σ e :=
        fun e => by change permVec ρ σ e * (M + u e) = _; ring
      rw [dotProduct]; simp_rw [ht]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]; ring
    have hyb : y ⬝ᵥ b = α + ∑ e : Edge (m + 1), u e * permVec ρ σ e := by
      simp [dotProduct, b, α, u, Fintype.sum_option]
    rw [hc0, zero_add, hwF, hwσ] at hle
    linarith
  obtain ⟨lam, hlam0, hlamEq⟩ := hfarkas
  rw [tspPolytope]
  refine mem_convexHull_of_exists_fintype lam (fun F : Tours => tspVertex ℝ F.1)
    hlam0 ?_ (fun _ => Set.mem_range_self _) ?_
  · simpa [A, b, mulVec, dotProduct] using congrFun hlamEq none
  · ext e
    simpa [A, b, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (lam _)] using congrFun hlamEq (some e)

private theorem permMatrix_entry {r : ℕ} (σ : Equiv.Perm (Fin r)) (a b : Fin r) :
    σ.permMatrix ℝ a b = if b = σ a then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

private theorem permMatrix_nonneg {r : ℕ} (σ : Equiv.Perm (Fin r)) (a b : Fin r) :
    0 ≤ σ.permMatrix ℝ a b := by
  rw [permMatrix_entry]; split_ifs <;> norm_num

private theorem sum_permMatrix_mul {r : ℕ} (σ : Equiv.Perm (Fin r)) (f : Fin r → Fin r → ℝ) :
    (∑ a : Fin r, ∑ b : Fin r, f a b * σ.permMatrix ℝ a b) = ∑ a : Fin r, f a (σ a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (σ a)]
  · simp
  · intro b _ hne
    rw [permMatrix_entry, ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem tspPolytope_ef_of_proj {m r : ℕ} (hm : 3 ≤ m + 1)
    {ρ : Fin (r * r) → Fin ((m + 1) * (m + 1)) ⊕ MinPlusNNReal}
    (hEq : PolyFunEq (projection ρ (genericMatrix MinPlusNNReal r).permanent)
      ((hcFamily MinPlusNNReal).poly (m + 1))) :
    HasExtendedFormulation (tspPolytope ℝ (Fin (m + 1))) (r * r) := by
  classical
  let forbid : Fin r × Fin r → Bool := fun ab =>
    decide (projInf (ρ (finProdFinEquiv ab)) = true ∨
      0 < projConst (ρ (finProdFinEquiv ab)))
  let deg : Fin r × Fin r → ℝ := fun ab =>
    match projEdge (ρ (finProdFinEquiv ab)) with | none => 0 | some _ => 1
  let ι := Edge (m + 1)
  let σIdx := Fin r × Fin r
  let κIdx := Fin r × Fin r
  let τIdx := Fin r ⊕ Fin r ⊕ (Fin r × Fin r) ⊕ Unit ⊕ Edge (m + 1)
  let E : Matrix σIdx ι ℝ := 0
  let F : Matrix σIdx κIdx ℝ := -1
  let g : σIdx → ℝ := 0
  let E' : Matrix τIdx ι ℝ := Matrix.of fun t e =>
    match t with
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr e'))) => if e' = e then 1 else 0
    | _ => 0
  let F' : Matrix τIdx κIdx ℝ := Matrix.of fun t ab =>
    match t with
    | Sum.inl i => if ab.1 = i then 1 else 0
    | Sum.inr (Sum.inl j) => if ab.2 = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl ab')) => if ab' = ab ∧ forbid ab = true then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => deg ab
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr e'))) =>
      if projEdge (ρ (finProdFinEquiv ab)) = some e' then -1 else 0
  let g' : τIdx → ℝ := fun t =>
    match t with
    | Sum.inl _ | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => ((m + 1 : ℕ) : ℝ)
    | _ => 0
  have hdeg_eq : ∀ σ : Equiv.Perm (Fin r),
      (∑ a : Fin r, deg (a, σ a)) = ∑ e : Edge (m + 1), permVec ρ σ e := fun σ => by
    have ht : ∀ a : Fin r, deg (a, σ a) =
        ∑ e : Edge (m + 1), if projEdge (ρ (finProdFinEquiv (a, σ a))) = some e then 1 else 0 :=
      fun a => by
        simp only [deg]
        cases projEdge (ρ (finProdFinEquiv (a, σ a))) with
        | none => simp
        | some e => simp
    simp_rw [ht, permVec]; exact Finset.sum_comm
  have hEF : IsExtendedFormulation (tspPolytope ℝ (Fin (m + 1))) E F g E' F' g' := by
    intro x
    constructor
    · intro hx
      rw [tspPolytope, mem_convexHull_iff_exists_fintype] at hx
      obtain ⟨γ, _, lam, z, hlam0, hlam1, hz, rfl⟩ := hx
      choose tours htours using (hz : ∀ k : γ, ∃ T : {T // IsTourEdgeSet T}, tspVertex ℝ T.1 = z k)
      have hperm : ∀ k : γ, ∃ σ : Equiv.Perm (Fin r), ActivePerm ρ σ ∧ permConst ρ σ = 0 ∧
          (∑ e : Edge (m + 1), permVec ρ σ e = ((m + 1 : ℕ) : ℝ)) ∧
          permVec ρ σ = z k := fun k => by
        obtain ⟨σ, hσa, hσc, hσs, hσv⟩ := exists_perm_eq_tspVertex hm hEq (tours k).2
        exact ⟨σ, hσa, hσc, hσs, hσv.trans (htours k)⟩
      choose σ hσa hσc hσs hσz using hperm
      let y : κIdx → ℝ := fun ab => ∑ k : γ, lam k * (σ k).permMatrix ℝ ab.1 ab.2
      refine ⟨y, fun ab => ?_, funext fun t => ?_⟩
      · have hy0 : 0 ≤ y ab :=
          Finset.sum_nonneg fun k _ => mul_nonneg (hlam0 k) (permMatrix_nonneg _ _ _)
        simpa [E, F, g, neg_mulVec, one_mulVec] using hy0
      · rcases t with i | j | ab' | ⟨⟩ | e'
        · simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add, κIdx, Fintype.sum_prod_type]
          calc ∑ a : Fin r, ∑ b : Fin r, (if a = i then (1 : ℝ) else 0) * y (a, b)
              = ∑ b : Fin r, y (i, b) := by simp
            _ = ∑ k : γ, lam k * ∑ b : Fin r, (σ k).permMatrix ℝ i b := by
                simp only [y, Finset.mul_sum]; exact Finset.sum_comm
            _ = 1 := by simp [hlam1]
        · simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add, κIdx, Fintype.sum_prod_type]
          have hcol : ∀ k : γ, ∑ a : Fin r, (σ k).permMatrix ℝ a j = 1 := fun k => by
            rw [Finset.sum_eq_single ((σ k).symm j)]
            · simp
            · intro a _ hne
              rw [permMatrix_entry, ite_eq_right fun h => hne ((σ k).eq_symm_apply.mpr h.symm)]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          calc ∑ a : Fin r, ∑ b : Fin r, (if b = j then (1 : ℝ) else 0) * y (a, b)
              = ∑ a : Fin r, y (a, j) := Finset.sum_congr rfl fun _ _ => by simp
            _ = ∑ k : γ, lam k * ∑ a : Fin r, (σ k).permMatrix ℝ a j := by
                simp only [y, Finset.mul_sum]; exact Finset.sum_comm
            _ = 1 := by simp only [hcol, mul_one, hlam1]
        · simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add]
          by_cases hfb : forbid ab' = true
          · have hyz : y ab' = 0 := Finset.sum_eq_zero fun k _ => by
              by_cases hσab : ab'.2 = σ k ab'.1
              · exfalso
                have h1 := hσa k ab'.1
                have h2 : (projConst (ρ (finProdFinEquiv (ab'.1, ab'.2))) : ℝ) = 0 := by
                  have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun a _ => NNReal.coe_nonneg _)
                    |>.mp (hσc k) ab'.1 (Finset.mem_univ _)
                  rwa [hσab]
                have h2n : projConst (ρ (finProdFinEquiv ab')) = 0 := NNReal.coe_eq_zero.mp h2
                rw [← hσab] at h1
                simp only [forbid, decide_eq_true_eq, h1, h2n, lt_self_iff_false,
                  or_self, Bool.false_eq_true] at hfb
              · rw [permMatrix_entry, ite_eq_right hσab, mul_zero]
            rw [Finset.sum_eq_single ab']
            · simp [hfb, hyz]
            · intro ab _ hne; simp [hne.symm]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          · refine Finset.sum_eq_zero fun ab _ => ?_
            by_cases heq : ab' = ab
            · subst heq; simp [hfb]
            · simp [heq]
        · simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add]
          calc ∑ ab : Fin r × Fin r, deg ab * y ab
              = ∑ ab : Fin r × Fin r, ∑ k : γ, lam k * (deg ab * (σ k).permMatrix ℝ ab.1 ab.2) :=
                Finset.sum_congr rfl fun ab _ => by
                  simp only [y, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k : γ, lam k * ∑ ab : Fin r × Fin r,
                  deg ab * (σ k).permMatrix ℝ ab.1 ab.2 := by
                rw [Finset.sum_comm]; simp only [Finset.mul_sum]
            _ = ∑ k : γ, lam k * ∑ e : Edge (m + 1), permVec ρ (σ k) e := by
                refine Finset.sum_congr rfl fun k _ => congrArg (lam k * ·) ?_
                rw [Fintype.sum_prod_type, sum_permMatrix_mul (σ k) (fun a b => deg (a, b))]
                exact hdeg_eq (σ k)
            _ = ((m + 1 : ℕ) : ℝ) := by simp_rw [hσs, ← Finset.sum_mul, hlam1, one_mul]
        · simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, ite_mul,
            one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hR : (∑ ab : Fin r × Fin r,
              if projEdge (ρ (finProdFinEquiv ab)) = some e' then -y ab else 0) =
                - ∑ k : γ, lam k * permVec ρ (σ k) e' := by
            have hneg : ∀ ab : Fin r × Fin r,
                (if projEdge (ρ (finProdFinEquiv ab)) = some e' then -y ab else 0) =
                  - ∑ k : γ, (if projEdge (ρ (finProdFinEquiv ab)) = some e' then lam k else 0) *
                      (σ k).permMatrix ℝ ab.1 ab.2 := fun ab => by
              by_cases hc : projEdge (ρ (finProdFinEquiv ab)) = some e'
              · simp [hc, y]
              · simp [hc]
            simp_rw [hneg, Finset.sum_neg_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Fintype.sum_prod_type, sum_permMatrix_mul (σ k) fun a b =>
              if projEdge (ρ (finProdFinEquiv (a, b))) = some e' then lam k else 0,
              permVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          rw [hR]; simp_rw [hσz]; linarith
    · rintro ⟨y, hy_le, hy_eq⟩
      let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b => y (a, b)
      have hM_ds : M ∈ doublyStochastic ℝ (Fin r) := by
        refine ⟨fun a b => ?_, funext fun a => ?_, funext fun b => ?_⟩
        · simpa [E, F, g, M, neg_mulVec, one_mulVec] using hy_le (a, b)
        · have heq := congrFun hy_eq (Sum.inl a)
          simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add] at heq
          rw [Fintype.sum_prod_type] at heq
          simpa [M, mulVec, dotProduct] using heq
        · have heq := congrFun hy_eq (Sum.inr (Sum.inl b))
          simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add] at heq
          rw [Fintype.sum_prod_type, Finset.sum_comm] at heq
          simpa [M, vecMul, dotProduct] using heq
      obtain ⟨w, hw0, hw1, hMw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM_ds
      have hforb_zero : ∀ σ : Equiv.Perm (Fin r), 0 < w σ → ∀ a : Fin r,
          forbid (a, σ a) = true → False := fun σ hwσ a hforb => by
        have heq := congrFun hy_eq (Sum.inr (Sum.inr (Sum.inl (a, σ a))))
        simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
          Finset.sum_const_zero, zero_add] at heq
        have hzero : M a (σ a) = 0 := by
          rw [Finset.sum_eq_single (a, σ a)] at heq
          · simpa [M, hforb] using heq
          · intro ab _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hleM : w σ ≤ M a (σ a) := by
          have hmab : M a (σ a) = ∑ τ : Equiv.Perm (Fin r), w τ * τ.permMatrix ℝ a (σ a) := by
            rw [← hMw]; simp [Matrix.sum_apply, Matrix.smul_apply]
          rw [hmab, show w σ = w σ * σ.permMatrix ℝ a (σ a) by simp]
          exact Finset.single_le_sum
            (f := fun τ : Equiv.Perm (Fin r) => w τ * τ.permMatrix ℝ a (σ a))
            (fun τ _ => mul_nonneg (hw0 τ) (permMatrix_nonneg _ _ _)) (Finset.mem_univ σ)
        linarith
      have h_pos_perm : ∀ σ : Equiv.Perm (Fin r), 0 < w σ →
          ActivePerm ρ σ ∧ permConst ρ σ = 0 := fun σ hwσ =>
        ⟨fun a => by
          by_contra hnf
          exact hforb_zero σ hwσ a (decide_eq_true (Or.inl (Bool.eq_true_of_not_eq_false hnf))),
        Finset.sum_eq_zero fun a _ => by
          by_contra hne
          exact hforb_zero σ hwσ a (decide_eq_true (Or.inr (NNReal.coe_pos.mp
            (lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hne)))))⟩
      have hge_all : ∀ σ : Equiv.Perm (Fin r), 0 < w σ →
          ((m + 1 : ℕ) : ℝ) ≤ ∑ a : Fin r, deg (a, σ a) := fun σ hwσ => by
        obtain ⟨hσa, hσc⟩ := h_pos_perm σ hwσ
        rw [hdeg_eq σ]; exact zeroConst_sum_ge hm hEq hσa hσc
      have htot_deg : (∑ σ : Equiv.Perm (Fin r), w σ * ∑ a : Fin r, deg (a, σ a)) =
          ((m + 1 : ℕ) : ℝ) := by
        have hdeg_M : ∑ ab : Fin r × Fin r, deg ab * M ab.1 ab.2 = ((m + 1 : ℕ) : ℝ) := by
          have heq := congrFun hy_eq (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
          simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, zero_mul,
            Finset.sum_const_zero, zero_add] at heq
          simpa [M] using heq
        have hM_expand : ∀ a b, M a b = ∑ σ : Equiv.Perm (Fin r), w σ * σ.permMatrix ℝ a b := by
          intro a b; rw [← hMw]; simp [Matrix.sum_apply, Matrix.smul_apply]
        rw [← hdeg_M, Fintype.sum_prod_type]
        symm
        calc ∑ a, ∑ b, deg (a, b) * M a b
            = ∑ a, ∑ b, ∑ σ : Equiv.Perm (Fin r),
                (deg (a, b) * w σ) * σ.permMatrix ℝ a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                  rw [hM_expand a b, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun σ _ => by ring
          _ = ∑ σ : Equiv.Perm (Fin r), ∑ a, ∑ b,
                (deg (a, b) * w σ) * σ.permMatrix ℝ a b := by
                calc ∑ a, ∑ b, ∑ σ : Equiv.Perm (Fin r),
                        (deg (a, b) * w σ) * σ.permMatrix ℝ a b
                    = ∑ a, ∑ σ : Equiv.Perm (Fin r), ∑ b,
                        (deg (a, b) * w σ) * σ.permMatrix ℝ a b :=
                        Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = ∑ σ : Equiv.Perm (Fin r), ∑ a, ∑ b,
                        (deg (a, b) * w σ) * σ.permMatrix ℝ a b := Finset.sum_comm
          _ = ∑ σ : Equiv.Perm (Fin r), w σ * ∑ a, deg (a, σ a) := by
                refine Finset.sum_congr rfl fun σ _ => ?_
                rw [sum_permMatrix_mul σ (fun a b => deg (a, b) * w σ), Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      have hw_good : ∀ π : Equiv.Perm (Fin r), 0 < w π →
          ActivePerm ρ π ∧ permConst ρ π = 0 ∧
            (∑ e : Edge (m + 1), permVec ρ π e = ((m + 1 : ℕ) : ℝ)) := fun π hwπ => by
        refine ⟨(h_pos_perm π hwπ).1, (h_pos_perm π hwπ).2, ?_⟩
        have hsum_deg_pi : ∑ a : Fin r, deg (a, π a) = ((m + 1 : ℕ) : ℝ) := by
          by_contra hne
          have hgt := lt_of_le_of_ne (hge_all π hwπ) (Ne.symm hne)
          have hsub : ∀ σ, w σ * ((m + 1 : ℕ) : ℝ) ≤ w σ * ∑ a : Fin r, deg (a, σ a) := fun σ => by
            rcases eq_or_lt_of_le (hw0 σ) with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hge_all σ hpos) (le_of_lt hpos)
          have hlt := Finset.sum_lt_sum (fun σ _ => hsub σ)
            ⟨π, Finset.mem_univ _, mul_lt_mul_of_pos_left hgt hwπ⟩
          rw [← Finset.sum_mul, hw1, one_mul] at hlt; linarith
        linarith [hdeg_eq π]
      have hx_eq : x = ∑ π : Equiv.Perm (Fin r), w π • permVec ρ π := by
        ext e
        have hxe : x e = ∑ ab : Fin r × Fin r,
            (if projEdge (ρ (finProdFinEquiv ab)) = some e then 1 else 0) * M ab.1 ab.2 := by
          have heq := congrFun hy_eq (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))
          simp only [Pi.add_apply, E', F', g', mulVec, dotProduct, Matrix.of_apply, ite_mul,
            one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at heq
          have : ∑ ab : Fin r × Fin r,
              (if projEdge (ρ (finProdFinEquiv ab)) = some e then -y ab else 0) =
              - ∑ ab : Fin r × Fin r,
                  (if projEdge (ρ (finProdFinEquiv ab)) = some e then 1 else 0) * M ab.1 ab.2 := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun ab _ => by split_ifs <;> simp [M]
          linarith
        have hM_expand : ∀ a b, M a b = ∑ π : Equiv.Perm (Fin r), w π * π.permMatrix ℝ a b := by
          intro a b; rw [← hMw]; simp [Matrix.sum_apply, Matrix.smul_apply]
        calc x e
            = ∑ a, ∑ b, (if projEdge (ρ (finProdFinEquiv (a, b))) = some e then (1 : ℝ) else 0) *
                M a b := by rw [hxe, Fintype.sum_prod_type]
          _ = ∑ a, ∑ b, ∑ π : Equiv.Perm (Fin r),
                (if projEdge (ρ (finProdFinEquiv (a, b))) = some e then w π else 0) *
                  π.permMatrix ℝ a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                  rw [hM_expand a b, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun π _ => by split_ifs <;> ring
          _ = ∑ a, ∑ π : Equiv.Perm (Fin r), ∑ b,
                (if projEdge (ρ (finProdFinEquiv (a, b))) = some e then w π else 0) *
                  π.permMatrix ℝ a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ π : Equiv.Perm (Fin r), ∑ a, ∑ b,
                (if projEdge (ρ (finProdFinEquiv (a, b))) = some e then w π else 0) *
                  π.permMatrix ℝ a b := Finset.sum_comm
          _ = ∑ π : Equiv.Perm (Fin r), w π * permVec ρ π e := by
                refine Finset.sum_congr rfl fun π _ => ?_
                rw [sum_permMatrix_mul π fun a b =>
                  if projEdge (ρ (finProdFinEquiv (a, b))) = some e then w π else 0,
                  permVec, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
          _ = (∑ π : Equiv.Perm (Fin r), w π • permVec ρ π) e := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      let S : Finset (Equiv.Perm (Fin r)) := Finset.univ.filter fun π => 0 < w π
      have hSw1 : ∑ π ∈ S, w π = 1 :=
        hw1.symm ▸ Finset.sum_filter_of_ne fun π _ hne => lt_of_le_of_ne (hw0 π) (Ne.symm hne)
      have hx_S : x = ∑ π ∈ S, w π • permVec ρ π := by
        rw [hx_eq]; symm
        exact Finset.sum_filter_of_ne fun π _ hne =>
          lt_of_le_of_ne (hw0 π) fun h => hne (by rw [← h, zero_smul])
      rw [hx_S, tspPolytope]
      exact (convex_convexHull ℝ _).sum_mem (fun π _ => hw0 π) hSw1 fun π hπS => by
        obtain ⟨hact, hconst0, hsum⟩ := hw_good π (Finset.mem_filter.mp hπS).2
        exact permVec_mem_tspPolytope hm hEq hact hconst0 hsum
  simpa [σIdx] using hEF.hasExtendedFormulation

private theorem half_pow_lower_bound (d C : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((C : ℝ) ^ 2 * (69 * (k : ℝ) ^ 2 + 1) ^ (2 * d)) < (3 / 2 : ℝ) ^ k := by
  let m : ℕ := 4 * d + 1
  let A : ℝ := ((C : ℝ) ^ 2 * (70 : ℝ) ^ (2 * d) + 1) * (m.factorial : ℝ) * (4 : ℝ) ^ m
  obtain ⟨K, hK⟩ := exists_nat_gt A
  let k : ℕ := K + 2 * m + 1
  have hk1 : 1 ≤ k := by omega
  have hkm : m < k + 1 := by omega
  have hkA : A < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ k))
  have hchoose_prod : ((m.factorial : ℝ) * ((k.choose m : ℕ) : ℝ)) =
      ∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose k m
    rw [Nat.descFactorial_eq_prod_range] at hnat
    exact_mod_cast hnat.symm
  have hprod_ge : ((k : ℝ) / 2) ^ m ≤ ∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ) := by
    have hconst : ((k : ℝ) / 2) ^ m = ∏ _i ∈ Finset.range m, ((k : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ k)]
    have hi2 : (i : ℝ) ≤ (k : ℝ) / 2 := by
      have h2i : ((2 * i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ k)
      push_cast at h2i; linarith
    linarith
  have hbin : ((k.choose m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ k := by
    have h32 : (3 / 2 : ℝ) ^ k = ((1 / 2 : ℝ) + 1) ^ k := by norm_num
    rw [h32, add_pow]
    have hs := Finset.single_le_sum (f := fun j =>
      (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * ((k.choose j : ℕ) : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr hkm)
    simpa [mul_comm, mul_assoc] using hs
  have hkpow : (k : ℝ) ^ m / ((m.factorial : ℝ) * (4 : ℝ) ^ m) ≤ (3 / 2 : ℝ) ^ k := by
    have hchoose_ge : (k : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ m) ≤ (k.choose m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc (k : ℝ) ^ m = (2 : ℝ) ^ m * ((k : ℝ) / 2) ^ m := by
            rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
        _ ≤ (2 : ℝ) ^ m * ∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ = (k.choose m : ℝ) * (m.factorial * (2 : ℝ) ^ m) := by rw [← hchoose_prod]; ring
    calc (k : ℝ) ^ m / ((m.factorial : ℝ) * (4 : ℝ) ^ m)
        = ((k : ℝ) ^ m / ((m.factorial : ℝ) * (2 : ℝ) ^ m)) * (1 / 2 : ℝ) ^ m := by
          have : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
          rw [this, one_div, inv_pow]; field_simp
      _ ≤ (k.choose m : ℝ) * (1 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hchoose_ge (by positivity)
      _ ≤ (3 / 2 : ℝ) ^ k := hbin
  have h69 : 69 * (k : ℝ) ^ 2 + 1 ≤ 70 * (k : ℝ) ^ 2 := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 k hk1
    linarith
  have hpoly_le : (C : ℝ) ^ 2 * (69 * (k : ℝ) ^ 2 + 1) ^ (2 * d) ≤
      ((C : ℝ) ^ 2 * (70 : ℝ) ^ (2 * d) + 1) * (k : ℝ) ^ (4 * d) := by
    have h1 := pow_le_pow_left₀ (by positivity) h69 (2 * d)
    have h2 : (70 * (k : ℝ) ^ 2) ^ (2 * d) = (70 : ℝ) ^ (2 * d) * (k : ℝ) ^ (4 * d) := by
      rw [mul_pow, ← pow_mul, show 2 * (2 * d) = 4 * d by ring]
    calc (C : ℝ) ^ 2 * (69 * (k : ℝ) ^ 2 + 1) ^ (2 * d)
        ≤ (C : ℝ) ^ 2 * ((70 : ℝ) ^ (2 * d) * (k : ℝ) ^ (4 * d)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
      _ = ((C : ℝ) ^ 2 * (70 : ℝ) ^ (2 * d)) * (k : ℝ) ^ (4 * d) := by ring
      _ ≤ ((C : ℝ) ^ 2 * (70 : ℝ) ^ (2 * d) + 1) * (k : ℝ) ^ (4 * d) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlt : ((C : ℝ) ^ 2 * (70 : ℝ) ^ (2 * d) + 1) * (k : ℝ) ^ (4 * d) <
      (k : ℝ) ^ m / ((m.factorial : ℝ) * (4 : ℝ) ^ m) := by
    rw [lt_div_iff₀ (by positivity), show (k : ℝ) ^ m = (k : ℝ) * (k : ℝ) ^ (4 * d) by
      simp [m, pow_succ']]
    calc ((C : ℝ) ^ 2 * (70 : ℝ) ^ (2 * d) + 1) * (k : ℝ) ^ (4 * d) *
          ((m.factorial : ℝ) * (4 : ℝ) ^ m)
        = A * (k : ℝ) ^ (4 * d) := by simp [A]; ring
      _ < (k : ℝ) * (k : ℝ) ^ (4 * d) :=
          mul_lt_mul_of_pos_right hkA (pow_pos (by exact_mod_cast hk1) _)
  exact ⟨k, hk1, hpoly_le.trans_lt (hlt.trans_le hkpow)⟩

/-- **Grochow's Non-Projection Theorem over `R⁺` (`§3.5`)**:
There is no functional `p`-projection from `hcFamily R⁺` to `permFamily R⁺`. -/
theorem not_isFunPProjection_hcFamily_permFamily_nnreal :
    ¬ IsFunPProjection (hcFamily MinPlusNNReal) (permFamily MinPlusNNReal) := by
  rintro ⟨t, ht, hproj⟩
  obtain ⟨C, d, ht_bd⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨k, hk1, hlt⟩ := half_pow_lower_bound d C
  let n : ℕ := 69 * k ^ 2
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk1
  have hn69 : 69 ≤ n := by change 69 ≤ 69 * k ^ 2; nlinarith
  let m : ℕ := n - 1
  have hm_eq : m + 1 = n := by omega
  have hm3 : 3 ≤ m + 1 := by omega
  have hsqrt : Nat.sqrt (n / 69) = k := by
    have : n / 69 = k ^ 2 := by simp [n]
    rw [this, sq, Nat.sqrt_eq]
  obtain ⟨ρ, hEq⟩ := hproj (m + 1)
  have hef := tspPolytope_ef_of_proj hm3 hEq
  rw [hm_eq] at hef
  have hlb : (3 / 2 : ℝ) ^ Nat.sqrt (n / 69) ≤ ((t n * t n : ℕ) : ℝ) :=
    HasExtendedFormulation.three_div_two_pow_le_of_tspPolytope_fin (K := ℝ) hn69 hef
  rw [hsqrt] at hlb
  have hub : ((t n * t n : ℕ) : ℝ) ≤ (C : ℝ) ^ 2 * (69 * (k : ℝ) ^ 2 + 1) ^ (2 * d) := by
    have htn : (t n : ℝ) ≤ (C : ℝ) * ((n : ℝ) + 1) ^ d := by exact_mod_cast ht_bd n
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) htn 2
    have hnorm : ((C : ℝ) * ((n : ℝ) + 1) ^ d) ^ 2 =
        (C : ℝ) ^ 2 * (69 * (k : ℝ) ^ 2 + 1) ^ (2 * d) := by
      have hnR : (n : ℝ) = 69 * (k : ℝ) ^ 2 := by exact_mod_cast (rfl : n = 69 * k ^ 2)
      rw [hnR, mul_pow, ← pow_mul]; ring
    calc ((t n * t n : ℕ) : ℝ) = (t n : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (C : ℝ) ^ 2 * (69 * (k : ℝ) ^ 2 + 1) ^ (2 * d) := hsq.trans_eq hnorm
  linarith

/-- **`permFamily` is not `VNP`-hard under functional `p`-projections over `R⁺` (`§3.5`)**. -/
theorem permFamily_not_isVNPFunHard_nnreal : ¬ IsVNPFunHard (permFamily MinPlusNNReal) := fun h =>
  not_isFunPProjection_hcFamily_permFamily_nnreal (h _ (hcFamily_mem_vnpFull MinPlusNNReal))

end Grochow

end Papers.lipics_icalp_2026_132
