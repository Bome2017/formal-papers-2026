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

public import Papers.arxiv_2602_11975.FourCliqueEntropyR3
import Papers.arxiv_2602_11975.LogBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coppersmith–Winograd `k`-Tensors, `τ(K_4) < 0.772318`, and Theorem 1.1

This module completes Appendix C and Theorem 1.1 of arXiv:2602.11975:
- Definition C.1 (`def:CWk`): the small and big Coppersmith–Winograd `k`-tensors `smallCW` and
  `bigCW`, together with the 3-block partition `cwBlk` and outer support `bigCW_outerSupport`.
- Lemma C.2 (`lem:brank-bigCW`): `HasBorderRankLe (bigCW F k q) (q + 2)` over every commutative
  ring `F` and `k ≥ 2`.
- `blockSubtensor_bigCW4_isEquiv_graphTensor`: every block subtensor of `(bigCW F 4 q)^{\otimes n}`
  indexed by `u : Fin n → cwOuterSupport 4` is isomorphic to a `Fin 4` multigraph tensor whose
  edge count equals the number of `1+1`-type positions in `u`.
- Proposition C.9 (`prop:tauK4-bound-gamma`): for every field `F`, `q ≥ 2`, and rational
  `0 ≤ γ < 1/4`, `τ(K_4) ≤ (1 / (1 - 4γ)) * log_q((q + 2) / 2^{H(1/2 + γ, 1/2 - 2γ, γ)})`.
- Theorem 3.12 / Appendix C (`thm:tauK4-improved`): `cliqueEdgeExponent F 4 < 0.772318` over
  every field `F` (evaluated at `q = 7`, `γ = 3 / 2500`).
- Theorem 1.1 (`thm:asymptotic-submultiplicativity`): for every field `F`, `d ≥ 4`, `n ≥ 1`, and
  `T : UniformTensor F d n`, `asympRank T ≤ n^{0.772318 * (d - 1)}` and (for `n ≥ 2`)
  `rankExponent T ≤ 0.772318 * (d - 1)`.
-/

namespace Papers.arxiv_2602_11975

open Polynomial

public section

/-! ### Section 1: Small and big Coppersmith–Winograd `k`-tensors (`def:CWk`) -/

/-- Block partition `B = {0, 1, 2}` of `Fin (q + 2)` for `bigCW F k q`:
`0 ↦ 0`, `{1, …, q} ↦ 1`, and `q + 1 ↦ 2`. -/
@[expose] def cwBlk (q : ℕ) (x : Fin (q + 2)) : Fin 3 :=
  if x.1 = 0 then 0 else if x.1 ≤ q then 1 else 2

theorem cwBlk_apply (q : ℕ) (x : Fin (q + 2)) :
    cwBlk q x = if x.1 = 0 then 0 else if x.1 ≤ q then 1 else 2 := rfl

private theorem cwBlk_succ {q : ℕ} (a : Fin q) : cwBlk q ⟨a.1 + 1, by omega⟩ = 1 := by
  dsimp only [cwBlk]
  simp [a.2]

/-- Small Coppersmith–Winograd `k`-tensor `cw_q^k ∈ (F^{q+1})^{\otimes k}` (`def:CWk`):
sum over all `1 ≤ i ≤ q` and `1 ≤ u < v ≤ k` of `x_i^{(u)} x_i^{(v)} ∏_{w ∉ {u, v}} x_0^{(w)}`. -/
@[expose] def smallCW (F : Type*) [CommSemiring F] (k q : ℕ) : UniformTensor F k (q + 1) :=
  fun idx =>
    if ∃ u v : Fin k, u < v ∧ (idx u).1 ≠ 0 ∧ idx u = idx v ∧
        ∀ w : Fin k, w ≠ u → w ≠ v → (idx w).1 = 0 then
      1
    else 0

/-- Big Coppersmith–Winograd `k`-tensor `CW_q^k ∈ (F^{q+2})^{\otimes k}` (`def:CWk`):
`smallCW` embedded in `{0, …, q}` plus `∑_u x_{q+1}^{(u)} ∏_{w ≠ u} x_0^{(w)}`. -/
@[expose] def bigCW (F : Type*) [CommSemiring F] (k q : ℕ) : UniformTensor F k (q + 2) :=
  fun idx =>
    if (∃ u : Fin k, (idx u).1 = q + 1 ∧ ∀ w : Fin k, w ≠ u → (idx w).1 = 0) ∨
       (∃ u v : Fin k, u < v ∧ 1 ≤ (idx u).1 ∧ (idx u).1 ≤ q ∧ idx u = idx v ∧
          ∀ w : Fin k, w ≠ u → w ≠ v → (idx w).1 = 0) then
      1
    else 0

theorem bigCW_apply (F : Type*) [CommSemiring F] (k q : ℕ) (idx : Fin k → Fin (q + 2)) :
    bigCW F k q idx =
      if (∃ u : Fin k, (idx u).1 = q + 1 ∧ ∀ w : Fin k, w ≠ u → (idx w).1 = 0) ∨
         (∃ u v : Fin k, u < v ∧ 1 ≤ (idx u).1 ∧ (idx u).1 ≤ q ∧ idx u = idx v ∧
            ∀ w : Fin k, w ≠ u → w ≠ v → (idx w).1 = 0) then
        1
      else 0 := rfl

theorem bigCW_outerSupport {F : Type*} [CommSemiring F] {k q : ℕ}
    (idx : Fin k → Fin (q + 2)) (h : bigCW F k q idx ≠ 0) :
    (fun j => cwBlk q (idx j)) ∈ cwOuterSupport k := by
  have hcond : (∃ u : Fin k, (idx u).1 = q + 1 ∧ ∀ w : Fin k, w ≠ u → (idx w).1 = 0) ∨
      (∃ u v : Fin k, u < v ∧ 1 ≤ (idx u).1 ∧ (idx u).1 ≤ q ∧ idx u = idx v ∧
        ∀ w : Fin k, w ≠ u → w ≠ v → (idx w).1 = 0) := by
    by_contra hnot
    exact h (by dsimp only [bigCW]; exact ite_eq_right_iff.mpr fun hc => absurd hc hnot)
  rw [mem_cwOuterSupport]
  rcases hcond with ⟨u, hu, h0⟩ | ⟨u, v, huv, hu1, huq, heq, h0⟩
  · rw [Finset.sum_eq_single u]
    · simp only [cwBlk, hu, show q + 1 ≠ 0 by omega, ↓reduceIte,
        show ¬ (q + 1 ≤ q) by omega]; rfl
    · intro w _ hwu
      simp only [cwBlk, h0 w hwu, ↓reduceIte]; rfl
    · intro hu'; exact absurd (Finset.mem_univ u) hu'
  · have hne : u ≠ v := ne_of_lt huv
    have hv1 : 1 ≤ (idx v).1 := heq ▸ hu1
    have hvq : (idx v).1 ≤ q := heq ▸ huq
    have hsplit : ∑ j : Fin k, (cwBlk q (idx j)).1 =
        (cwBlk q (idx u)).1 + (cwBlk q (idx v)).1 +
          ∑ j ∈ (Finset.univ.erase u).erase v, (cwBlk q (idx j)).1 := by
      have hu_mem : u ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ u
      have hv_mem : v ∈ (Finset.univ : Finset (Fin k)).erase u :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem, add_assoc]
    rw [hsplit]
    have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, (cwBlk q (idx j)).1 = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      simp only [cwBlk, h0 w hwu hwv, ↓reduceIte]; rfl
    have hbu : (cwBlk q (idx u)).1 = 1 := by
      simp only [cwBlk, show (idx u).1 ≠ 0 by omega, ↓reduceIte, huq]; rfl
    have hbv : (cwBlk q (idx v)).1 = 1 := by
      simp only [cwBlk, show (idx v).1 ≠ 0 by omega, ↓reduceIte, hvq]; rfl
    rw [hbu, hbv, hrest]

/-! ### Section 2: Lemma C.2 (`lem:brank-bigCW`) -/

private lemma prod_ite_pow {F : Type*} [CommRing F] {k : ℕ}
    (P : Fin k → Prop) [DecidablePred P] (d : ℕ) :
    (∏ j : Fin k, if P j then (X : Polynomial F) ^ d else 1) =
      (X : Polynomial F) ^ (d * (Finset.univ.filter P).card) := by
  have h1 : ∀ j : Fin k, (if P j then (X : Polynomial F) ^ d else 1) =
      (X : Polynomial F) ^ (if P j then d else 0) := fun j => by
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]

/-- **Lemma C.2** (`lem:brank-bigCW`): the border rank of `bigCW F k q` is at most `q + 2`
over any commutative ring `F` and `k ≥ 2`. -/
theorem lem_brank_bigCW (F : Type*) [CommRing F] {k q : ℕ} :
    HasBorderRankLe (bigCW F k q) (q + 2) := by
  let c : Fin (q + 2) → Polynomial F := fun r =>
    if r.1 < q then X
    else if r.1 = q then -1
    else 1 - (q : Polynomial F) * X
  let v : Fin (q + 2) → (∀ _ : Fin k, Fin (q + 2) → Polynomial F) := fun r _ x =>
    if r.1 < q then
      if x.1 = 0 then 1 else if x.1 = r.1 + 1 then X ^ 2 else 0
    else if r.1 = q then
      if x.1 = 0 then 1 else if 1 ≤ x.1 ∧ x.1 ≤ q then X ^ 3 else 0
    else
      if x.1 = 0 then 1 else if x.1 = q + 1 then X ^ 5 else 0
  -- Split the sum `∑ r : Fin (q + 2)` into `i < q`, `r = q`, and `r = q + 1`.
  have hsum_split : ∀ (f : Fin (q + 2) → Polynomial F),
      (∑ r : Fin (q + 2), f r) =
        (∑ i : Fin q, f ⟨i.1, by omega⟩) + f ⟨q, by omega⟩ + f ⟨q + 1, by omega⟩ := fun f => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  -- Evaluate each of the three pieces for a fixed `idx`.
  have hpiece : ∀ (idx : Fin k → Fin (q + 2)),
      (∑ r : Fin (q + 2), c r * ∏ j : Fin k, v r j (idx j)) =
        (∑ i : Fin q,
          if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
            (X : Polynomial F) ^ (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
          else 0) +
        (if ∀ j : Fin k, (idx j).1 ≤ q then
          -((X : Polynomial F) ^
            (3 * (Finset.univ.filter fun j => 1 ≤ (idx j).1 ∧ (idx j).1 ≤ q).card))
        else 0) +
        (if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1 then
          (1 - (q : Polynomial F) * X) *
            (X : Polynomial F) ^ (5 * (Finset.univ.filter fun j => (idx j).1 = q + 1).card)
        else 0) := fun idx => by
    rw [hsum_split]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.1 < q := i.2
        simp only [c, v, hi, ↓reduceIte]
        by_cases hall : ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1
        · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
          have hfac : ∀ j : Fin k,
              (if (idx j).1 = 0 then (1 : Polynomial F)
                else if (idx j).1 = i.1 + 1 then X ^ 2 else 0) =
              if (idx j).1 = i.1 + 1 then X ^ 2 else 1 := fun j => by
            rcases hall j with h0 | h1
            · simp [h0]
            · simp [h1]
          simp_rw [hfac]
          rw [prod_ite_pow (fun j => (idx j).1 = i.1 + 1) 2, pow_succ']
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
          push Not at hall
          obtain ⟨j, hj0, hj1⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0, hj1]), mul_zero]
      · simp only [c, v, lt_irrefl, ↓reduceIte]
        by_cases hall : ∀ j : Fin k, (idx j).1 ≤ q
        · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
          have hfac : ∀ j : Fin k,
              (if (idx j).1 = 0 then (1 : Polynomial F)
                else if 1 ≤ (idx j).1 ∧ (idx j).1 ≤ q then X ^ 3 else 0) =
              if 1 ≤ (idx j).1 ∧ (idx j).1 ≤ q then X ^ 3 else 1 := fun j => by
            have hj := hall j
            by_cases h0 : (idx j).1 = 0
            · simp [h0]
            · have h1 : 1 ≤ (idx j).1 ∧ (idx j).1 ≤ q := ⟨by omega, hj⟩
              simp [h0, h1]
          simp_rw [hfac]
          rw [prod_ite_pow (fun j => 1 ≤ (idx j).1 ∧ (idx j).1 ≤ q) 3, neg_one_mul]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
          push Not at hall
          obtain ⟨j, hj⟩ := hall
          have hj0 : (idx j).1 ≠ 0 := by omega
          have hj1 : ¬ (1 ≤ (idx j).1 ∧ (idx j).1 ≤ q) := by omega
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0, hj1]), mul_zero]
    · simp only [c, v, show ¬ (q + 1 < q) by omega, show q + 1 ≠ q by omega, ↓reduceIte]
      by_cases hall : ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
        have hfac : ∀ j : Fin k,
            (if (idx j).1 = 0 then (1 : Polynomial F)
              else if (idx j).1 = q + 1 then X ^ 5 else 0) =
            if (idx j).1 = q + 1 then X ^ 5 else 1 := fun j => by
          rcases hall j with h0 | h1
          · simp [h0]
          · simp [h1]
        simp_rw [hfac]
        rw [prod_ite_pow (fun j => (idx j).1 = q + 1) 5]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
        push Not at hall
        obtain ⟨j, hj0, hj1⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0, hj1]), mul_zero]
  -- Now prove both coefficient conditions uniformly for every `idx` and `m ≤ 5`.
  have hcoeff_all : ∀ (idx : Fin k → Fin (q + 2)) (m : ℕ), m ≤ 5 →
      (∑ r : Fin (q + 2), c r * ∏ j : Fin k, v r j (idx j)).coeff m =
        if m = 5 then bigCW F k q idx else 0 := by
    intro idx m hm5
    rw [hpiece idx]
    let S1 : Finset (Fin k) := Finset.univ.filter fun j => 1 ≤ (idx j).1 ∧ (idx j).1 ≤ q
    let S2 : Finset (Fin k) := Finset.univ.filter fun j => (idx j).1 = q + 1
    have hS1_empty_iff : S1.card = 0 ↔ ∀ j : Fin k, ¬ (1 ≤ (idx j).1 ∧ (idx j).1 ≤ q) := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp
    have hS2_empty_iff : S2.card = 0 ↔ ∀ j : Fin k, (idx j).1 ≠ q + 1 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp
    by_cases h2 : S2.card = 0
    · have hno2 : ∀ j : Fin k, (idx j).1 ≤ q := fun j => by
        have hne := hS2_empty_iff.mp h2 j
        have hlt := (idx j).2
        omega
      by_cases h10 : S1.card = 0
      · -- Case `c_2 = 0, c_1 = 0`: every `idx j = 0`, polynomial is identically `0`!
        have hall0 : ∀ j : Fin k, (idx j).1 = 0 := fun j => by
          have hle := hno2 j
          have hnot := hS1_empty_iff.mp h10 j
          omega
        have hsum_i : (∑ i : Fin q,
            if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
              (X : Polynomial F) ^ (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
            else 0) = (q : Polynomial F) * X := by
          have hterm : ∀ i : Fin q,
              (if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
                (X : Polynomial F) ^
                  (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
              else 0) = X := fun i => by
            rw [ite_eq_left_iff.mpr fun h => absurd (fun j => Or.inl (hall0 j)) h]
            have hf : (Finset.univ.filter fun j : Fin k => (idx j).1 = i.1 + 1) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro j _; rw [hall0 j]; omega
            rw [hf, Finset.card_empty]; simp
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpoly0 :
            (∑ i : Fin q,
              if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
                (X : Polynomial F) ^
                  (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
              else 0) +
            (if ∀ j : Fin k, (idx j).1 ≤ q then
              -((X : Polynomial F) ^ (3 * S1.card)) else 0) +
            (if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1 then
              (1 - (q : Polynomial F) * X) * (X : Polynomial F) ^ (5 * S2.card) else 0) = 0 := by
          rw [hsum_i, ite_eq_left_iff.mpr (fun h => absurd hno2 h),
            ite_eq_left_iff.mpr (fun h => absurd (fun j => Or.inl (hall0 j)) h), h10, h2]
          simp only [mul_zero, pow_zero, mul_one]
          ring
        rw [hpoly0, coeff_zero]
        have hcw0 : bigCW F k q idx = 0 := by
          dsimp only [bigCW]
          refine ite_eq_right_iff.mpr fun hc => ?_
          rcases hc with ⟨u, hu, _⟩ | ⟨u, _, _, hu1, _, _, _⟩
          · have := hall0 u; omega
          · have := hall0 u; omega
        simp [hcw0]
      · by_cases h11 : S1.card = 1
        · -- Case `c_2 = 0, c_1 = 1`: unique `u` has `1 ≤ idx u ≤ q`, polynomial is `X^3 - X^3 = 0`!
          obtain ⟨u, huS1⟩ := Finset.card_eq_one.mp h11
          have hu_mem : u ∈ S1 := huS1 ▸ Finset.mem_singleton_self u
          have hu_bd : 1 ≤ (idx u).1 ∧ (idx u).1 ≤ q := (Finset.mem_filter.mp hu_mem).2
          have hother0 : ∀ w : Fin k, w ≠ u → (idx w).1 = 0 := fun w hwu => by
            have hle := hno2 w
            have hnot : w ∉ S1 := by rw [huS1, Finset.mem_singleton]; exact hwu
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            omega
          let i₀ : Fin q := ⟨(idx u).1 - 1, by omega⟩
          have hsum_i : (∑ i : Fin q,
              if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
                (X : Polynomial F) ^
                  (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
              else 0) = (X : Polynomial F) ^ 3 := by
            rw [Finset.sum_eq_single i₀]
            · have hall_i₀ : ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i₀.1 + 1 := fun j => by
                by_cases hju : j = u
                · right; subst hju; dsimp only [i₀]; omega
                · left; exact hother0 j hju
              rw [ite_eq_left_iff.mpr (fun h => absurd hall_i₀ h)]
              have hf : (Finset.univ.filter fun j : Fin k => (idx j).1 = i₀.1 + 1) = {u} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                constructor
                · intro hj; by_contra hju; have := hother0 j hju; omega
                · rintro rfl; dsimp only [i₀]; omega
              rw [hf, Finset.card_singleton]
            · intro i _ hne
              refine ite_eq_right_iff.mpr fun hall => ?_
              rcases hall u with h0 | h1
              · omega
              · exfalso; exact hne (Fin.ext (by dsimp only [i₀]; omega))
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have hnot_last : ¬ ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1 := fun hall => by
            rcases hall u with h0 | h1 <;> omega
          have hpoly0 :
              (∑ i : Fin q,
                if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
                  (X : Polynomial F) ^
                    (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
                else 0) +
              (if ∀ j : Fin k, (idx j).1 ≤ q then
                -((X : Polynomial F) ^ (3 * S1.card)) else 0) +
              (if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1 then
                (1 - (q : Polynomial F) * X) * (X : Polynomial F) ^ (5 * S2.card) else 0) = 0 := by
            rw [hsum_i, ite_eq_left_iff.mpr (fun h => absurd hno2 h),
              ite_eq_right_iff.mpr (fun h => absurd h hnot_last), h11]
            ring
          rw [hpoly0, coeff_zero]
          have hcw0 : bigCW F k q idx = 0 := by
            dsimp only [bigCW]
            refine ite_eq_right_iff.mpr fun hc => ?_
            rcases hc with ⟨w, hw, _⟩ | ⟨a, b, hab, ha1, haq, heq, _⟩
            · have := hno2 w; omega
            · have haS1 : a ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, haq⟩
              have hbS1 : b ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ ha1, heq ▸ haq⟩
              rw [huS1, Finset.mem_singleton] at haS1 hbS1
              exfalso; exact ne_of_lt hab (haS1.trans hbS1.symm)
          simp [hcw0]
        · -- Case `c_2 = 0, c_1 ≥ 2`: term `q` has degree `3 c_1 ≥ 6 > 5`, term `q + 1` is `0`.
          have h1_ge2 : 2 ≤ S1.card := by omega
          have h1_ge2' : 2 ≤ (Finset.univ.filter fun j : Fin k =>
              1 ≤ (idx j).1 ∧ (idx j).1 ≤ q).card := h1_ge2
          have hnot_last : ¬ ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1 := fun hall => by
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
            have hu' := (Finset.mem_filter.mp hu).2
            rcases hall u with h0 | h1 <;> omega
          have hcoeff_sum : ∀ (s : Finset (Fin q)) (f : Fin q → Polynomial F),
              (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := fun s f =>
            Finset.induction_on s (by simp) fun a s ha ih => by
              rw [Finset.sum_insert ha, coeff_add, Finset.sum_insert ha, ih]
          rw [ite_eq_left_iff.mpr (fun h => absurd hno2 h),
            ite_eq_right_iff.mpr (fun h => absurd h hnot_last), add_zero, coeff_add, coeff_neg,
            coeff_X_pow, ite_eq_right_iff.mpr (fun h => by omega), neg_zero, add_zero,
            hcoeff_sum]
          by_cases h12 : S1.card = 2
          · -- Exactly two indices `u < v` in `S1`!
            obtain ⟨u, v, huv_ne, hS1_pair⟩ := Finset.card_eq_two.mp h12
            wlog huv : u < v generalizing u v
            · exact this v u huv_ne.symm (by rw [hS1_pair, Finset.pair_comm])
                (lt_of_le_of_ne (not_lt.mp huv) huv_ne.symm)
            have hu_mem : u ∈ S1 := by rw [hS1_pair]; exact Finset.mem_insert_self u {v}
            have hv_mem : v ∈ S1 := by
              rw [hS1_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
            have hu_bd : 1 ≤ (idx u).1 ∧ (idx u).1 ≤ q := (Finset.mem_filter.mp hu_mem).2
            have hv_bd : 1 ≤ (idx v).1 ∧ (idx v).1 ≤ q := (Finset.mem_filter.mp hv_mem).2
            have hother0 : ∀ w : Fin k, w ≠ u → w ≠ v → (idx w).1 = 0 := fun w hwu hwv => by
              have hle := hno2 w
              have hnot : w ∉ S1 := by
                rw [hS1_pair, Finset.mem_insert, Finset.mem_singleton]; tauto
              simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              omega
            by_cases heq_uv : idx u = idx v
            · let i₀ : Fin q := ⟨(idx u).1 - 1, by omega⟩
              have hsum_val : (∑ i : Fin q,
                  (if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
                    (X : Polynomial F) ^
                      (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
                  else 0).coeff m) = if m = 5 then 1 else 0 := by
                rw [Finset.sum_eq_single i₀]
                · have hall_i₀ : ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i₀.1 + 1 := fun j => by
                    by_cases hju : j = u
                    · right; subst hju; dsimp only [i₀]; omega
                    · by_cases hjv : j = v
                      · right; subst hjv; rw [← heq_uv]; dsimp only [i₀]; omega
                      · left; exact hother0 j hju hjv
                  rw [ite_eq_left_iff.mpr (fun h => absurd hall_i₀ h)]
                  have hf : (Finset.univ.filter fun j : Fin k => (idx j).1 = i₀.1 + 1) = S1 := by
                    ext j; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · intro hj; dsimp only [i₀] at hj; omega
                    · intro hj
                      have hj' : j = u ∨ j = v := by
                        have hjS1 : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
                        rw [hS1_pair, Finset.mem_insert, Finset.mem_singleton] at hjS1
                        exact hjS1
                      rcases hj' with rfl | rfl
                      · dsimp only [i₀]; omega
                      · rw [← heq_uv]; dsimp only [i₀]; omega
                  rw [hf, h12, coeff_X_pow]
                · intro i _ hne
                  rw [ite_eq_right_iff.mpr (fun hall => by
                    rcases hall u with h0 | h1
                    · omega
                    · exfalso; exact hne (Fin.ext (by dsimp only [i₀]; omega))), coeff_zero]
                · intro h; exact absurd (Finset.mem_univ i₀) h
              rw [hsum_val]
              have hcw1 : bigCW F k q idx = 1 := by
                dsimp only [bigCW]
                refine ite_eq_left_iff.mpr fun hnot =>
                  absurd (Or.inr ⟨u, v, huv, hu_bd.1, hu_bd.2, heq_uv, hother0⟩) hnot
              rw [hcw1]
            · -- `idx u ≠ idx v`: no `i` matches both `u` and `v`!
              have hsum0 : (∑ i : Fin q,
                  (if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
                    (X : Polynomial F) ^
                      (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
                  else 0).coeff m) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                rw [ite_eq_right_iff.mpr (fun hall => by
                  rcases hall u with hu0 | hu1
                  · omega
                  · rcases hall v with hv0 | hv1
                    · omega
                    · exfalso; exact heq_uv (Fin.ext (by omega))), coeff_zero]
              rw [hsum0]
              have hcw0 : bigCW F k q idx = 0 := by
                dsimp only [bigCW]
                refine ite_eq_right_iff.mpr fun hc => ?_
                rcases hc with ⟨w, hw, _⟩ | ⟨a, b, hab, ha1, haq, hab_eq, _⟩
                · have := hno2 w; omega
                · have haS1 : a ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, haq⟩
                  have hbS1 : b ∈ S1 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_eq ▸ ha1, hab_eq ▸ haq⟩
                  rw [hS1_pair, Finset.mem_insert, Finset.mem_singleton] at haS1 hbS1
                  rcases haS1 with rfl | rfl <;> rcases hbS1 with rfl | rfl
                  · exfalso; exact ne_of_lt hab rfl
                  · exfalso; exact heq_uv hab_eq
                  · exfalso; exact heq_uv hab_eq.symm
                  · exfalso; exact ne_of_lt hab rfl
              simp [hcw0]
          · -- Case `c_2 = 0, c_1 ≥ 3`: every `i` term has degree `≥ 7 > 5` or is `0`!
            have h1_ge3 : 3 ≤ S1.card := by omega
            have hsum0 : (∑ i : Fin q,
                (if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
                  (X : Polynomial F) ^
                    (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
                else 0).coeff m) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              by_cases hall : ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1
              · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), coeff_X_pow]
                have hsub : S1 ⊆ Finset.univ.filter fun j : Fin k => (idx j).1 = i.1 + 1 := by
                  intro j hj
                  have hj' := (Finset.mem_filter.mp hj).2
                  rcases hall j with h0 | h1
                  · omega
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
                have hge3 : 3 ≤ (Finset.univ.filter fun j : Fin k => (idx j).1 = i.1 + 1).card :=
                  h1_ge3.trans (Finset.card_le_card hsub)
                exact ite_eq_right_iff.mpr fun h => by omega
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hall), coeff_zero]
            rw [hsum0]
            have hcw0 : bigCW F k q idx = 0 := by
              dsimp only [bigCW]
              refine ite_eq_right_iff.mpr fun hc => ?_
              rcases hc with ⟨w, hw, _⟩ | ⟨a, b, _, _, _, _, h0⟩
              · have := hno2 w; omega
              · have hsub : S1 ⊆ {a, b} := by
                  intro w hw
                  have hw' := (Finset.mem_filter.mp hw).2
                  rw [Finset.mem_insert, Finset.mem_singleton]
                  by_contra hnot; push Not at hnot
                  have := h0 w hnot.1 hnot.2; omega
                have hle2 : S1.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
                omega
            simp [hcw0]
    · -- Case `c_2 ≥ 1`: every `i < q` term and term `q` vanish!
      have h2_ge1 : 1 ≤ S2.card := Nat.one_le_iff_ne_zero.mpr h2
      obtain ⟨u, huS2⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
      have hu2 : (idx u).1 = q + 1 := (Finset.mem_filter.mp huS2).2
      have hsum_i0 : (∑ i : Fin q,
          if ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = i.1 + 1 then
            (X : Polynomial F) ^ (2 * (Finset.univ.filter fun j => (idx j).1 = i.1 + 1).card + 1)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun hall => ?_
        rcases hall u with h0 | h1 <;> have := i.2 <;> omega
      have hmid0 : (if ∀ j : Fin k, (idx j).1 ≤ q then
          -((X : Polynomial F) ^ (3 * S1.card)) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hall => by have := hall u; omega
      rw [hsum_i0, hmid0, zero_add, zero_add]
      by_cases h10 : S1.card = 0
      · have hall02 : ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1 := fun j => by
          have hnot := hS1_empty_iff.mp h10 j
          have hlt := (idx j).2
          omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hall02 h), sub_mul, one_mul, mul_assoc,
          ← pow_succ', coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X_pow]
        by_cases h21 : S2.card = 1
        · rw [h21]
          have h6 : ¬ (m = 5 * 1 + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h h6), mul_zero, sub_zero]
          obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h21
          have hu₀_mem : u₀ ∈ S2 := by rw [hu₀]; exact Finset.mem_singleton_self u₀
          have hu₀2 : (idx u₀).1 = q + 1 := (Finset.mem_filter.mp hu₀_mem).2
          have hother0 : ∀ w : Fin k, w ≠ u₀ → (idx w).1 = 0 := fun w hwu => by
            have hnot : w ∉ S2 := by rw [hu₀, Finset.mem_singleton]; exact hwu
            have hne : (idx w).1 ≠ q + 1 := by
              simpa [S2] using hnot
            rcases hall02 w with h0 | h1
            · exact h0
            · exact absurd h1 hne
          have hcw1 : bigCW F k q idx = 1 := by
            dsimp only [bigCW]
            exact ite_eq_left_iff.mpr fun h => absurd (Or.inl ⟨u₀, hu₀2, hother0⟩) h
          rw [hcw1]
        · have h2_ge2 : 2 ≤ S2.card := by omega
          have h2_ge2' : 2 ≤ (Finset.univ.filter fun j : Fin k => (idx j).1 = q + 1).card := h2_ge2
          rw [ite_eq_right_iff.mpr (fun h => by omega),
            ite_eq_right_iff.mpr (fun h => by omega), mul_zero, sub_zero]
          have hcw0 : bigCW F k q idx = 0 := by
            dsimp only [bigCW]
            refine ite_eq_right_iff.mpr fun hc => ?_
            rcases hc with ⟨w, _, h0⟩ | ⟨a, _, _, ha1, haq, _, _⟩
            · have hsub : S2 ⊆ {w} := by
                intro j hj
                have hj2 : (idx j).1 = q + 1 := (Finset.mem_filter.mp hj).2
                rw [Finset.mem_singleton]; by_contra hne
                have := h0 j hne; omega
              have hle1 : S2.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
              omega
            · exfalso; exact hS1_empty_iff.mp h10 a ⟨ha1, haq⟩
          simp [hcw0]
      · -- `c_2 ≥ 1` and `c_1 ≥ 1`: last term also vanishes!
        have hnot_last : ¬ ∀ j : Fin k, (idx j).1 = 0 ∨ (idx j).1 = q + 1 := fun hall => by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h10)
          have hw' := (Finset.mem_filter.mp hw).2
          rcases hall w with h0 | h1 <;> omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_last), coeff_zero]
        have hcw0 : bigCW F k q idx = 0 := by
          dsimp only [bigCW]
          refine ite_eq_right_iff.mpr fun hc => ?_
          rcases hc with ⟨w, hw2, h0⟩ | ⟨a, b, _, _, haq, heq, h0⟩
          · obtain ⟨w', hw'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h10)
            have hw1 := (Finset.mem_filter.mp hw').2
            by_cases heq' : w' = w
            · subst heq'; omega
            · have := h0 w' heq'; omega
          · by_cases hau : u = a
            · subst hau; omega
            · by_cases hbu : u = b
              · subst hbu
                have : (idx a).1 = (idx u).1 := congrArg Fin.val heq; omega
              · have := h0 u hau hbu; omega
        simp [hcw0]
  refine ⟨5, c, v, fun idx m hm => ?_, fun idx => ?_⟩
  · have h := hcoeff_all idx m (by omega)
    simpa [show m ≠ 5 by omega] using h
  · simpa using hcoeff_all idx 5 le_rfl

/-! ### Section 3: Block subtensors of `(CW_q^4)^{\otimes n}` as `Fin 4` multigraph tensors -/

/-- The finite set of `1+1`-type positions of a word `u : Fin n → cwOuterSupport 4`. -/
@[expose] def edgePosFinset {n : ℕ} (u : Fin n → cwOuterSupport 4) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n => ¬ ∃ i : Fin 4, (u t).1 i = 2

/-- For each `1+1`-type element `x : cwOuterSupport 4`, extract the unique pair `a < b` of
coordinates with `x a = x b = 1`. -/
private noncomputable def cw4EdgeEndpoints (x : cwOuterSupport 4)
    (hx : ¬ ∃ i : Fin 4, x.1 i = 2) :
    {p : Fin 4 × Fin 4 // p.1 < p.2 ∧ x.1 p.1 = 1 ∧ x.1 p.2 = 1 ∧
      ∀ w : Fin 4, w ≠ p.1 → w ≠ p.2 → x.1 w = 0} := by
  have hex : ∃ p : Fin 4 × Fin 4, p.1 < p.2 ∧ x.1 p.1 = 1 ∧ x.1 p.2 = 1 ∧
      ∀ w : Fin 4, w ≠ p.1 → w ≠ p.2 → x.1 w = 0 := by
    rcases cw4_point_cases x with ⟨u, hu, _⟩ | ⟨a, b, hab, ha, hb, h0⟩
    · exact absurd ⟨u, hu⟩ hx
    · exact ⟨(a, b), hab, ha, hb, h0⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- The `Fin 4` multigraph associated to a word `u : Fin n → cwOuterSupport 4` having `m`
`1+1`-type positions (indexed via any bijection `eEdge : Fin m ≃ edgePosFinset u`). -/
noncomputable def wordMultigraph {n m : ℕ} (u : Fin n → cwOuterSupport 4)
    (eEdge : Fin m ≃ edgePosFinset u) : FinMultigraph (Fin 4) (Fin m) where
  u e := (cw4EdgeEndpoints (u (eEdge e).1) (Finset.mem_filter.mp (eEdge e).2).2).1.1
  v e := (cw4EdgeEndpoints (u (eEdge e).1) (Finset.mem_filter.mp (eEdge e).2).2).1.2
  loopless e := ne_of_lt (cw4EdgeEndpoints (u (eEdge e).1) (Finset.mem_filter.mp (eEdge e).2).2).2.1

/-- Mode-preserving equivalence between a block subtensor of `(bigCW F 4 q)^{\otimes n}` and the
graph tensor `T_{G_u, q}` of `wordMultigraph u eEdge`. -/
private theorem blockSubtensor_bigCW4_sameMode_graphTensor {F : Type*} [CommSemiring F] {n m q : ℕ}
    (u : Fin n → cwOuterSupport 4) (eEdge : Fin m ≃ edgePosFinset u) :
    ∃ (f : ∀ j : Fin 4,
        {g : Fin n → Fin (q + 2) // ∀ t, cwBlk q (g t) = (u t).1 j} ≃
          ((wordMultigraph u eEdge).Incident j → Fin q)),
      ∀ idx : (∀ j : Fin 4, {g : Fin n → Fin (q + 2) // ∀ t, cwBlk q (g t) = (u t).1 j}),
        blockSubtensor (bigCW F 4 q) (fun _ => cwBlk q) u idx =
          graphTensor F (wordMultigraph u eEdge) q (fun j => f j (idx j)) := by
  classical
  let G := wordMultigraph u eEdge
  -- Incidence equivalence: `(u t).1 j = 1` iff `t ∈ edgePosFinset u` and `eEdge.symm t` hits `j`.
  have hinc_iff : ∀ (j : Fin 4) (e : Fin m),
      (G.u e = j ∨ G.v e = j) ↔ (u (eEdge e).1).1 j = 1 := fun j e => by
    have hspec := (cw4EdgeEndpoints (u (eEdge e).1) (Finset.mem_filter.mp (eEdge e).2).2).2
    constructor
    · rintro (rfl | rfl)
      · exact hspec.2.1
      · exact hspec.2.2.1
    · intro hj1
      by_contra hnot; push Not at hnot
      have h0 := hspec.2.2.2 j (Ne.symm hnot.1) (Ne.symm hnot.2)
      rw [h0] at hj1; exact absurd hj1 (by decide)
  have hone_mem : ∀ (j : Fin 4) (t : Fin n),
      (u t).1 j = 1 → t ∈ edgePosFinset u := fun j t hj1 => by
    rw [edgePosFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun ⟨i, hi2⟩ => ?_⟩
    have hsum : ∑ w : Fin 4, ((u t).1 w).1 = 2 := (Finset.mem_filter.mp (u t).2).2
    have hne : j ≠ i := fun h => by subst h; rw [hi2] at hj1; exact absurd hj1 (by decide)
    have hle : ((u t).1 j).1 + ((u t).1 i).1 ≤ ∑ w : Fin 4, ((u t).1 w).1 := by
      have := Finset.sum_le_sum_of_subset (f := fun w : Fin 4 => ((u t).1 w).1)
        (Finset.subset_univ ({j, i} : Finset (Fin 4)))
      simpa [Finset.sum_pair hne] using this
    rw [hj1, hi2] at hle
    change 1 + 2 ≤ ∑ w : Fin 4, ((u t).1 w).1 at hle
    omega
  -- Mode-by-mode bijection between `{f : Fin n → Fin (q+2) // cwBlk (f t) = (u t).1 j}`
  -- and `G.Incident j → Fin q`.
  let eX : ∀ j : Fin 4,
      {f : Fin n → Fin (q + 2) // ∀ t : Fin n, cwBlk q (f t) = (u t).1 j} ≃
        (G.Incident j → Fin q) := fun j =>
    { toFun := fun f inc =>
        let t := (eEdge inc.1).1
        have h1 : cwBlk q (f.1 t) = 1 := (f.2 t).trans ((hinc_iff j inc.1).mp inc.2)
        have hbd : 1 ≤ (f.1 t).1 ∧ (f.1 t).1 ≤ q := by
          dsimp only [cwBlk] at h1
          by_cases h0 : (f.1 t).1 = 0
          · simp [h0] at h1
          · by_cases hq : (f.1 t).1 ≤ q
            · exact ⟨by omega, hq⟩
            · simp [h0, hq] at h1
        ⟨(f.1 t).1 - 1, by omega⟩
      invFun := fun g =>
        ⟨fun t =>
          if h0 : (u t).1 j = 0 then ⟨0, by omega⟩
          else if h1 : (u t).1 j = 1 then
            let t' : edgePosFinset u := ⟨t, hone_mem j t h1⟩
            let e : Fin m := eEdge.symm t'
            let inc : G.Incident j := ⟨e, (hinc_iff j e).mpr (by simpa [e, t'] using h1)⟩
            ⟨(g inc).1 + 1, by have := (g inc).2; omega⟩
          else ⟨q + 1, by omega⟩,
          fun t => by
            dsimp only
            split_ifs with h0 h1
            · rw [show cwBlk q ⟨0, by omega⟩ = 0 from rfl]; exact h0.symm
            · rw [cwBlk_succ]; exact h1.symm
            · have h2 : (u t).1 j = 2 := by
                have hlt := ((u t).1 j).2
                have hn0 : ((u t).1 j).1 ≠ 0 := fun h => h0 (Fin.ext h)
                have hn1 : ((u t).1 j).1 ≠ 1 := fun h => h1 (Fin.ext h)
                exact Fin.ext (by omega)
              simp only [cwBlk, show q + 1 ≠ 0 by omega, show ¬ (q + 1 ≤ q) by omega, ↓reduceIte]
              exact h2.symm⟩
      left_inv := fun f => by
        apply Subtype.ext; funext t
        have hft := f.2 t
        dsimp only
        split_ifs with h0 h1
        · rw [h0] at hft; dsimp only [cwBlk] at hft
          by_cases hf0 : (f.1 t).1 = 0
          · exact Fin.ext hf0.symm
          · by_cases hfq : (f.1 t).1 ≤ q <;> simp [hf0, hfq] at hft
        · set t' : edgePosFinset u := ⟨t, hone_mem j t h1⟩
          set e : Fin m := eEdge.symm t'
          have hte : (eEdge e).1 = t := by simp [e, t']
          have hbd : 1 ≤ (f.1 t).1 ∧ (f.1 t).1 ≤ q := by
            rw [h1] at hft; dsimp only [cwBlk] at hft
            by_cases hf0 : (f.1 t).1 = 0
            · simp [hf0] at hft
            · by_cases hfq : (f.1 t).1 ≤ q
              · exact ⟨by omega, hfq⟩
              · simp [hf0, hfq] at hft
          apply Fin.ext
          dsimp only
          rw [hte]; omega
        · have h2 : (u t).1 j = 2 := by
            have hlt := ((u t).1 j).2
            have hn0 : ((u t).1 j).1 ≠ 0 := fun h => h0 (Fin.ext h)
            have hn1 : ((u t).1 j).1 ≠ 1 := fun h => h1 (Fin.ext h)
            exact Fin.ext (by omega)
          rw [h2] at hft; dsimp only [cwBlk] at hft
          by_cases hf0 : (f.1 t).1 = 0
          · simp [hf0] at hft
          · by_cases hfq : (f.1 t).1 ≤ q
            · simp [hf0, hfq] at hft
            · have hlt := (f.1 t).2
              exact Fin.ext (by dsimp only; omega)
      right_inv := fun g => by
        funext inc
        have h1 : (u (eEdge inc.1).1).1 j = 1 := (hinc_iff j inc.1).mp inc.2
        have h0 : (u (eEdge inc.1).1).1 j ≠ 0 := by rw [h1]; decide
        apply Fin.ext
        dsimp only
        simp only [↓reduceDIte, h1]
        have hinc_eq :
            (⟨eEdge.symm ⟨(eEdge inc.1).1, hone_mem j (eEdge inc.1).1 h1⟩,
              (hinc_iff j _).mpr (by simpa using h1)⟩ : G.Incident j) = inc := by
          apply Subtype.ext
          have hsub : (⟨(eEdge inc.1).1, hone_mem j (eEdge inc.1).1 h1⟩ : edgePosFinset u) =
              eEdge inc.1 := Subtype.ext rfl
          change eEdge.symm ⟨(eEdge inc.1).1, hone_mem j (eEdge inc.1).1 h1⟩ = inc.1
          rw [hsub, Equiv.symm_apply_apply]
        have hg_eq :
            (g ⟨eEdge.symm ⟨(eEdge inc.1).1, hone_mem j (eEdge inc.1).1 h1⟩,
              (hinc_iff j _).mpr (by simpa using h1)⟩).1 = (g inc).1 :=
          congrArg (fun x : G.Incident j => (g x).1) hinc_eq
        change (g ⟨eEdge.symm ⟨(eEdge inc.1).1, hone_mem j (eEdge inc.1).1 h1⟩,
          (hinc_iff j _).mpr (by simpa using h1)⟩).1 + 1 - 1 = (g inc).1
        rw [hg_eq]; omega }
  refine ⟨eX, fun idx => ?_⟩
  simp only [blockSubtensor_apply, Tensor.kronPow_apply, graphTensor_apply]
  -- Evaluate each factor `bigCW F 4 q (fun j => (idx j).1 t)`:
  have hfac : ∀ t : Fin n,
      bigCW F 4 q (fun j => (idx j).1 t) =
        if ht : t ∈ edgePosFinset u then
          let e := eEdge.symm ⟨t, ht⟩
          if eX (G.u e) (idx (G.u e)) (G.incU e) = eX (G.v e) (idx (G.v e)) (G.incV e) then
            1
          else 0
        else 1 := fun t => by
    by_cases ht : t ∈ edgePosFinset u
    · simp only [ht, ↓reduceDIte]
      let e := eEdge.symm ⟨t, ht⟩
      have hte : (eEdge e).1 = t := by simp [e]
      have hspec := (cw4EdgeEndpoints (u (eEdge e).1) (Finset.mem_filter.mp (eEdge e).2).2).2
      have hlt : G.u e < G.v e := hspec.1
      have hu1 : (u t).1 (G.u e) = 1 := by simpa [G, wordMultigraph, hte] using hspec.2.1
      have hv1 : (u t).1 (G.v e) = 1 := by simpa [G, wordMultigraph, hte] using hspec.2.2.1
      have h0 : ∀ w : Fin 4, w ≠ G.u e → w ≠ G.v e → (u t).1 w = 0 := by
        simpa [G, wordMultigraph, hte] using hspec.2.2.2
      have hblk_u : cwBlk q ((idx (G.u e)).1 t) = 1 := ((idx (G.u e)).2 t).trans hu1
      have hblk_v : cwBlk q ((idx (G.v e)).1 t) = 1 := ((idx (G.v e)).2 t).trans hv1
      have hbu : 1 ≤ ((idx (G.u e)).1 t).1 ∧ ((idx (G.u e)).1 t).1 ≤ q := by
        dsimp only [cwBlk] at hblk_u
        by_cases h0' : ((idx (G.u e)).1 t).1 = 0
        · simp [h0'] at hblk_u
        · by_cases hq' : ((idx (G.u e)).1 t).1 ≤ q
          · exact ⟨by omega, hq'⟩
          · simp [h0', hq'] at hblk_u
      have hbv : 1 ≤ ((idx (G.v e)).1 t).1 ∧ ((idx (G.v e)).1 t).1 ≤ q := by
        dsimp only [cwBlk] at hblk_v
        by_cases h0' : ((idx (G.v e)).1 t).1 = 0
        · simp [h0'] at hblk_v
        · by_cases hq' : ((idx (G.v e)).1 t).1 ≤ q
          · exact ⟨by omega, hq'⟩
          · simp [h0', hq'] at hblk_v
      have hother : ∀ w : Fin 4, w ≠ G.u e → w ≠ G.v e → ((idx w).1 t).1 = 0 := fun w hwu hwv => by
        have hbw : cwBlk q ((idx w).1 t) = 0 := ((idx w).2 t).trans (h0 w hwu hwv)
        dsimp only [cwBlk] at hbw
        by_cases h0' : ((idx w).1 t).1 = 0
        · exact h0'
        · by_cases hq' : ((idx w).1 t).1 ≤ q <;> simp [h0', hq'] at hbw
      have heq_iff : (eX (G.u e) (idx (G.u e)) (G.incU e) =
          eX (G.v e) (idx (G.v e)) (G.incV e)) ↔
          (idx (G.u e)).1 t = (idx (G.v e)).1 t := by
        have h1 : (eX (G.u e) (idx (G.u e)) (G.incU e)).1 = ((idx (G.u e)).1 t).1 - 1 := by
          change ((idx (G.u e)).1 (eEdge e).1).1 - 1 = _
          rw [hte]
        have h2 : (eX (G.v e) (idx (G.v e)) (G.incV e)).1 = ((idx (G.v e)).1 t).1 - 1 := by
          change ((idx (G.v e)).1 (eEdge e).1).1 - 1 = _
          rw [hte]
        rw [Fin.ext_iff, Fin.ext_iff, h1, h2]
        omega
      dsimp only [bigCW]
      split_ifs with hc1 hc2 hc2
      · rfl
      · exfalso; apply hc2; rw [heq_iff]
        rcases hc1 with ⟨w, hw2, _⟩ | ⟨a, b, hab, ha1, _, hab_eq, ha0⟩
        · have hbw : cwBlk q ((idx w).1 t) = 2 := by
            simp only [cwBlk, hw2, show q + 1 ≠ 0 by omega, show ¬ (q + 1 ≤ q) by omega, ↓reduceIte]
          have h2 : (u t).1 w = 2 := ((idx w).2 t).symm.trans hbw
          exact absurd ⟨w, h2⟩ (Finset.mem_filter.mp ht).2
        · have ha_mem : a = G.u e ∨ a = G.v e := by
            by_contra hnot; push Not at hnot; have := hother a hnot.1 hnot.2; omega
          have hb_mem : b = G.u e ∨ b = G.v e := by
            by_contra hnot; push Not at hnot
            have : ((idx b).1 t).1 = 0 := hother b hnot.1 hnot.2
            have : ((idx a).1 t).1 = ((idx b).1 t).1 := congrArg Fin.val hab_eq
            omega
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact absurd rfl (ne_of_lt hab)
          · exact hab_eq
          · exact absurd (lt_trans hlt hab) (lt_irrefl _)
          · exact absurd rfl (ne_of_lt hab)
      · exfalso; apply hc1
        exact Or.inr ⟨G.u e, G.v e, hlt, hbu.1, hbu.2, heq_iff.mp hc2, hother⟩
      · rfl
    · -- `t ∉ edgePosFinset u`: `u t` is a `2`-type tuple, so `bigCW = 1` unconditionally!
      simp only [ht, ↓reduceDIte]
      have hex2 : ∃ i : Fin 4, (u t).1 i = 2 := by
        by_contra hnot; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      obtain ⟨i, hi2⟩ := hex2
      have hother0 : ∀ w : Fin 4, w ≠ i → (u t).1 w = 0 := by
        rcases cw4_point_cases (u t) with ⟨u', hu', h0⟩ | ⟨a, b, _, ha, hb, h0⟩
        · have heq : u' = i := by
            by_contra hne
            have := h0 i (Ne.symm hne); rw [hi2] at this; exact absurd this (by decide)
          subst heq; exact h0
        · by_cases hia : i = a
          · subst hia; rw [ha] at hi2; exact absurd hi2 (by decide)
          · by_cases hib : i = b
            · subst hib; rw [hb] at hi2; exact absurd hi2 (by decide)
            · have := h0 i hia hib; rw [this] at hi2; exact absurd hi2 (by decide)
      have hidx_i : ((idx i).1 t).1 = q + 1 := by
        have hbi : cwBlk q ((idx i).1 t) = 2 := ((idx i).2 t).trans hi2
        dsimp only [cwBlk] at hbi
        by_cases h0' : ((idx i).1 t).1 = 0
        · simp [h0'] at hbi
        · by_cases hq' : ((idx i).1 t).1 ≤ q
          · simp [h0', hq'] at hbi
          · have hlt := ((idx i).1 t).2; omega
      have hidx_0 : ∀ w : Fin 4, w ≠ i → ((idx w).1 t).1 = 0 := fun w hwi => by
        have hbw : cwBlk q ((idx w).1 t) = 0 := ((idx w).2 t).trans (hother0 w hwi)
        dsimp only [cwBlk] at hbw
        by_cases h0' : ((idx w).1 t).1 = 0
        · exact h0'
        · by_cases hq' : ((idx w).1 t).1 ≤ q <;> simp [h0', hq'] at hbw
      dsimp only [bigCW]
      exact ite_eq_left_iff.mpr fun hnot => absurd (Or.inl ⟨i, hidx_i, hidx_0⟩) hnot
  simp_rw [hfac]
  split_ifs with hall
  · refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht hEq
    · rfl
    · exact absurd (hall (eEdge.symm ⟨t, ht⟩)) hEq
    · rfl
  · push Not at hall
    obtain ⟨e, he⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ (eEdge e).1) ?_
    simp only [(eEdge e).2, ↓reduceDIte]
    have hsym : eEdge.symm ⟨(eEdge e).1, (eEdge e).2⟩ = e := by
      have : (⟨(eEdge e).1, (eEdge e).2⟩ : edgePosFinset u) = eEdge e := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [hsym]
    exact ite_eq_right_iff.mpr fun h => absurd h he

/-- Every block subtensor of `(bigCW F 4 q)^{\otimes n}` at word `u : Fin n → cwOuterSupport 4`
is isomorphic to `graphTensor F (wordMultigraph u eEdge) q`. -/
theorem blockSubtensor_bigCW4_isEquiv_graphTensor {F : Type*} [CommSemiring F] {n m q : ℕ}
    (u : Fin n → cwOuterSupport 4) (eEdge : Fin m ≃ edgePosFinset u) :
    IsEquiv (blockSubtensor (bigCW F 4 q) (fun _ => cwBlk q) u)
      (graphTensor F (wordMultigraph u eEdge) q) := by
  obtain ⟨f, hf⟩ := blockSubtensor_bigCW4_sameMode_graphTensor (F := F) u eEdge
  exact ⟨Equiv.refl (Fin 4), fun j => (f j).symm, fun idx => hf idx⟩

/-- Reindexing and mode-preserving equivalence of dependent direct sums `Tensor.dsumSigma`. -/
private theorem dsumSigma_isEquiv_of_sameMode {F : Type*} [Zero F] {ι κ₁ κ₂ : Type*} [Nonempty ι]
    {X₁ : κ₁ → ι → Type*} {X₂ : κ₂ → ι → Type*}
    {T₁ : ∀ j : κ₁, Tensor F (X₁ j)} {T₂ : ∀ u : κ₂, Tensor F (X₂ u)}
    (eκ : κ₁ ≃ κ₂) (f : ∀ (j : κ₁) (i : ι), X₂ (eκ j) i ≃ X₁ j i)
    (hEq : ∀ (j : κ₁) (idx : ∀ i, X₂ (eκ j) i), T₂ (eκ j) idx = T₁ j (fun i => f j i (idx i))) :
    IsEquiv (Tensor.dsumSigma T₁) (Tensor.dsumSigma T₂) := by
  let g : ∀ i : ι, (Σ u : κ₂, X₂ u i) ≃ (Σ j : κ₁, X₁ j i) := fun i =>
    { toFun := fun ⟨u, x⟩ =>
        ⟨eκ.symm u, f (eκ.symm u) i
          (cast (congrArg (fun v => X₂ v i) (eκ.apply_symm_apply u).symm) x)⟩
      invFun := fun ⟨j, y⟩ => ⟨eκ j, (f j i).symm y⟩
      left_inv := fun ⟨u, x⟩ => by
        refine Sigma.ext (eκ.apply_symm_apply u) ?_
        dsimp only
        have h1 : (f (eκ.symm u) i).symm
            (f (eκ.symm u) i (cast (congrArg (fun v => X₂ v i) (eκ.apply_symm_apply u).symm) x)) =
            cast (congrArg (fun v => X₂ v i) (eκ.apply_symm_apply u).symm) x :=
          (f (eκ.symm u) i).symm_apply_apply _
        rw [h1]
        exact cast_heq _ x
      right_inv := fun ⟨j, y⟩ => by
        refine Sigma.ext (eκ.symm_apply_apply j) ?_
        have h : ∀ (j' : κ₁) (hj : j' = j) (h2 : eκ j = eκ j'),
            HEq (f j' i (cast (congrArg (fun v => X₂ v i) h2) ((f j i).symm y))) y := by
          rintro _ rfl _; simp
        exact h (eκ.symm (eκ j)) (eκ.symm_apply_apply j) (eκ.apply_symm_apply (eκ j)).symm }
  refine ⟨Equiv.refl ι, g, fun idx => ?_⟩
  change Tensor.dsumSigma T₁ idx = Tensor.dsumSigma T₂ (fun i => (g i).symm (idx i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  by_cases hsame : ∀ i : ι, (idx i).1 = (idx i₀).1
  · have hidx1 : idx = fun i =>
        ⟨(idx i₀).1, cast (congrArg (fun j => X₁ j i) (hsame i)) (idx i).2⟩ := by
      funext i
      exact Sigma.ext (hsame i) (cast_heq _ (idx i).2).symm
    have hidx2 : (fun i : ι => (g i).symm (idx i)) =
        fun i => ⟨eκ (idx i₀).1,
          (f (idx i₀).1 i).symm (cast (congrArg (fun j => X₁ j i) (hsame i)) (idx i).2)⟩ := by
      funext i
      have haux : ∀ (j : κ₁) (y : X₁ j i) (hj : j = (idx i₀).1),
          (⟨eκ j, (f j i).symm y⟩ : Σ u : κ₂, X₂ u i) =
            ⟨eκ (idx i₀).1, (f (idx i₀).1 i).symm (cast (congrArg (fun k => X₁ k i) hj) y)⟩ := by
        rintro _ y rfl; rfl
      exact haux (idx i).1 (idx i).2 (hsame i)
    conv_lhs => rw [hidx1]
    rw [Tensor.dsumSigma_apply_same, hidx2, Tensor.dsumSigma_apply_same, hEq]
    congr 1; funext i; exact ((f (idx i₀).1 i).apply_symm_apply _).symm
  · push Not at hsame
    obtain ⟨i, hi⟩ := hsame
    rw [Tensor.dsumSigma_apply_ne T₁ idx (i₁ := i) (i₂ := i₀) hi,
      Tensor.dsumSigma_apply_ne T₂ (fun k => (g k).symm (idx k)) (i₁ := i) (i₂ := i₀)
        (fun h => hi (eκ.injective h))]

/-! ### Section 4: Prop. C.9 (`prop:tauK4-bound-gamma`) & Thm. 3.12 (`thm:tauK4-improved`) -/

/-- **Proposition C.9 (`prop:tauK4-bound-gamma`)**: for every field `F`, integer `q ≥ 2`, and
rational `0 ≤ γ < 1/4`,
`τ(K_4) ≤ (1 / (1 - 4γ)) * log_q((q + 2) / 2^{H(1/2 + γ, 1/2 - 2γ, γ)})`. -/
theorem prop_tauK4_bound_gamma (F : Type*) [Field F] {q : ℕ} (hq : 2 ≤ q)
    {γ : ℚ} (hγ0 : (0 : ℝ) ≤ (γ : ℝ)) (hγ1 : (γ : ℝ) < 1 / 4) :
    cliqueEdgeExponent F 4 ≤
      (1 / (1 - 4 * (γ : ℝ))) *
        Real.logb (q : ℝ) ((q + 2 : ℝ) / (2 : ℝ) ^ shannonEntropy (cw4MargDist (γ : ℝ))) := by
  classical
  have hγ_num_nn : 0 ≤ γ.num := by
    have : (0 : ℚ) ≤ γ := by exact_mod_cast hγ0
    exact Rat.num_nonneg.mpr this
  let a : ℕ := γ.num.toNat
  let b : ℕ := γ.den
  have hb_pos : 0 < b := γ.den_pos
  have ha_eq : (a : ℤ) = γ.num := Int.toNat_of_nonneg hγ_num_nn
  have hγ_eq : (γ : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ← ha_eq]; push_cast; rfl
  have h4a_lt_b : 4 * a < b := by
    have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have h1 : (4 * a : ℝ) < (b : ℝ) := by
      rw [hγ_eq] at hγ1
      have hmul := (div_lt_iff₀ hb_rpos).mp (show (a : ℝ) / (b : ℝ) < 1 / 4 from hγ1)
      linarith
    exact_mod_cast h1
  let D : ℕ := 6 * b
  have hD_pos : 0 < D := by omega
  let d₀ : cwOuterSupport 4 → ℕ := fun x =>
    if ∃ u : Fin 4, x.1 u = 2 then 6 * a else b - 4 * a
  have hd₀_eval :
      d₀ p2000 = 6 * a ∧ d₀ p0200 = 6 * a ∧ d₀ p0020 = 6 * a ∧ d₀ p0002 = 6 * a ∧
      d₀ p1100 = b - 4 * a ∧ d₀ p1010 = b - 4 * a ∧ d₀ p1001 = b - 4 * a ∧
      d₀ p0110 = b - 4 * a ∧ d₀ p0101 = b - 4 * a ∧ d₀ p0011 = b - 4 * a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ite_eq_left_iff.mpr fun h => absurd ⟨0, rfl⟩ h
    · exact ite_eq_left_iff.mpr fun h => absurd ⟨1, rfl⟩ h
    · exact ite_eq_left_iff.mpr fun h => absurd ⟨2, rfl⟩ h
    · exact ite_eq_left_iff.mpr fun h => absurd ⟨3, rfl⟩ h
    all_goals
      exact ite_eq_right_iff.mpr fun ⟨u, hu⟩ => by
        match u with
        | 0 | 1 | 2 | 3 => exact absurd hu (by decide)
  have hd₀_sum : ∑ x : cwOuterSupport 4, d₀ x = D := by
    rw [sum_cwOuterSupport4]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hd₀_eval
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    dsimp only [D]; omega
  have hP₀_eq : (fun x : cwOuterSupport 4 => (d₀ x : ℝ) / (D : ℝ)) = cw4MaxEntDist (γ : ℝ) := by
    funext x
    simp only [d₀, D, cw4MaxEntDist_apply]
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    split_ifs
    · rw [hγ_eq]; push_cast; field_simp [hb_ne]
    · rw [hγ_eq, Nat.cast_sub (by omega : 4 * a ≤ b)]
      push_cast; field_simp [hb_ne]; ring
  have hmarg_d₀ : ∀ (j : Fin 4) (c : Fin 3),
      ((∑ x : cwOuterSupport 4 with x.1 j = c, d₀ x : ℕ) : ℝ) / (D : ℝ) =
        cw4MargDist (γ : ℝ) c := fun j c => by
    have hEq : ((∑ x : cwOuterSupport 4 with x.1 j = c, d₀ x : ℕ) : ℝ) / (D : ℝ) =
        ∑ x : cwOuterSupport 4 with x.1 j = c, cw4MaxEntDist (γ : ℝ) x := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => congrFun hP₀_eq x
    rw [hEq, Finset.sum_filter, sum_cwOuterSupport4]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := cw4MaxEntDist_eval (γ : ℝ)
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    fin_cases j <;> fin_cases c <;>
      simp [cw4MargDist_eq] <;> ring
  let rate : ℝ :=
    (shannonEntropy (cw4MaxEntDist (γ : ℝ)) - shannonEntropy (cw4MargDist (γ : ℝ))) / 2
  have hrate0 : 0 ≤ rate := by
    have hmap := shannonEntropy_map_le (cw4MaxEntDist_isProbDist hγ0 (le_of_lt hγ1))
      (fun x : cwOuterSupport 4 => x.1 0)
    have hfeq : (fun c : Fin 3 => ∑ x : cwOuterSupport 4 with x.1 0 = c, cw4MaxEntDist (γ : ℝ) x) =
        cw4MargDist (γ : ℝ) := by
      funext c
      rw [← hmarg_d₀ 0 c, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => (congrFun hP₀_eq x).symm
    rw [hfeq] at hmap
    dsimp only [rate]; linarith
  have h1m4γ_pos : 0 < 1 - 4 * (γ : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Show `(1 - 4γ) * log q * τ(K_4) ≤ log (q + 2) - H(P_1) * log 2` by `ε → 0`.
  suffices hmain : (1 - 4 * (γ : ℝ)) * Real.log (q : ℝ) * cliqueEdgeExponent F 4 ≤
      Real.log (q + 2 : ℝ) - shannonEntropy (cw4MargDist (γ : ℝ)) * Real.log 2 by
    have hlogb_eq : Real.logb (q : ℝ)
          ((q + 2 : ℝ) / (2 : ℝ) ^ shannonEntropy (cw4MargDist (γ : ℝ))) =
        (Real.log (q + 2 : ℝ) - shannonEntropy (cw4MargDist (γ : ℝ)) * Real.log 2) /
          Real.log (q : ℝ) := by
      rw [Real.logb, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [hlogb_eq, one_div, inv_mul_eq_div, div_div, le_div_iff₀ (mul_pos hlogq_pos h1m4γ_pos)]
    linarith
  -- Prove for every `ε > 0`: LHS ≤ RHS + ε * log 2.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := δ / (2 * Real.log 2)
  have hε : 0 < ε := by positivity
  have hΦne : (cwOuterSupport 4).Nonempty := ⟨p2000.1, p2000.2⟩
  obtain ⟨m₀, hm₀⟩ := exists_zeroOut_diag_of_tight_type (k := 4) (D := D) (by decide) hD_pos
    hΦne (cwOuterSupport_isTight (by decide)) d₀ hd₀_sum hrate0
    (fun R hR Q hQ hQsupp hm1 hm2 => by
      simp_rw [hmarg_d₀] at hm1 hm2
      rw [hP₀_eq]
      exact cor_mu_equals_marginal hγ0 (le_of_lt hγ1) R hR Q hQ hQsupp hm1 hm2)
    hε
  -- For sufficiently large `m ≥ max m₀ 1`, `6 * log(m * D + 1) / (m * D) ≤ δ / 2`.
  have htend_log :
      Filter.Tendsto (fun m : ℕ => 6 * Real.log ((m * D + 1 : ℕ) : ℝ) / ((m * D : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 (by norm_num)
    have h0' : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using h0
    have hcomp :
        Filter.Tendsto (fun m : ℕ => Real.log ((m * D + 1 : ℕ) : ℝ) / ((m * D + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      refine h0'.comp ?_
      have hcast :
          Filter.Tendsto (fun m : ℕ => ((m * D + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine tendsto_natCast_atTop_atTop.comp ?_
        exact Filter.tendsto_atTop_mono (fun m => Nat.le_add_right _ 1)
          (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hD_pos) Filter.tendsto_id)
      exact hcast
    have hratio : Filter.Tendsto (fun m : ℕ => ((m * D + 1 : ℕ) : ℝ) / ((m * D : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun m : ℕ => 1 + (1 : ℝ) / ((m * D : ℕ) : ℝ))
          Filter.atTop (nhds (1 + 0)) := by
        refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hD_pos) Filter.tendsto_id)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hne : ((m * D : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (by omega : 0 < m) hD_pos).ne'
      push_cast; field_simp [hne]
    have hmul := (hcomp.mul hratio).const_mul 6
    rw [zero_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hne : ((m * D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp
    (htend_log.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)))
  let m : ℕ := max 1 (max m₀ m₁)
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hm_ge_m₀ : m₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_ge_m₁ : m₁ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  let n : ℕ := m * D
  have hn_pos : 0 < n := Nat.mul_pos (by omega) hD_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  obtain ⟨U, hU_sub, hU_inj, hU_closed, hU_card⟩ := hm₀ m hm_ge_m₀
  -- Simplify the exponent in `hU_card`: `H(P^*) - 2 * rate = H(P_1)`.
  have hexp_eq : shannonEntropy (fun x : cwOuterSupport 4 => (d₀ x : ℝ) / (D : ℝ)) -
        ((4 - 2 : ℕ) : ℝ) * rate - ε =
      shannonEntropy (cw4MargDist (γ : ℝ)) - ε := by
    rw [hP₀_eq]; dsimp only [rate]; norm_num; ring
  rw [hexp_eq] at hU_card
  have hU_ge1 : 1 ≤ U.card := by
    by_contra h0
    have hcard0 : U.card = 0 := by omega
    rw [hcard0, Nat.cast_zero] at hU_card
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy (cw4MargDist (γ : ℝ)) - ε)) := by
      positivity
    linarith
  -- Every `u ∈ U` has exact edge count `m_edges = 6 * m * (b - 4 * a)`.
  let m_edges : ℕ := 6 * m * (b - 4 * a)
  have hm_edges_pos : 1 ≤ m_edges := by
    have : 1 ≤ b - 4 * a := by omega
    dsimp only [m_edges]; nlinarith
  have hm_edges_le_n : m_edges ≤ n := by
    dsimp only [m_edges, n, D]
    have : 6 * m * (b - 4 * a) ≤ 6 * m * b := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    linarith
  have hm_edges_real : (m_edges : ℝ) = (n : ℝ) * (1 - 4 * (γ : ℝ)) := by
    dsimp only [m_edges, n, D]
    rw [hγ_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 4 * a ≤ b)]
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hb_ne]
  have hedge_card : ∀ u : U, (edgePosFinset u.1).card = m_edges := fun u => by
    have hu_tc := mem_typeClass.mp (hU_sub u.2)
    have hpart : edgePosFinset u.1 =
        (Finset.univ.filter fun t => u.1 t = p1100) ∪
        (Finset.univ.filter fun t => u.1 t = p1010) ∪
        (Finset.univ.filter fun t => u.1 t = p1001) ∪
        (Finset.univ.filter fun t => u.1 t = p0110) ∪
        (Finset.univ.filter fun t => u.1 t = p0101) ∪
        (Finset.univ.filter fun t => u.1 t = p0011) := by
      ext t
      simp only [edgePosFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hno2
        rcases cw4_point_cases (u.1 t) with ⟨i, hi, _⟩ | ⟨i, j, hij, hi, hj, h0⟩
        · exact absurd ⟨i, hi⟩ hno2
        · match i, j with
          | 0, 1 =>
              left; left; left; left; left
              exact Subtype.ext (funext fun w => match w with
                | 0 => hi | 1 => hj | 2 => h0 2 (by decide) (by decide)
                | 3 => h0 3 (by decide) (by decide))
          | 0, 2 =>
              left; left; left; left; right
              exact Subtype.ext (funext fun w => match w with
                | 0 => hi | 1 => h0 1 (by decide) (by decide) | 2 => hj
                | 3 => h0 3 (by decide) (by decide))
          | 0, 3 =>
              left; left; left; right
              exact Subtype.ext (funext fun w => match w with
                | 0 => hi | 1 => h0 1 (by decide) (by decide)
                | 2 => h0 2 (by decide) (by decide) | 3 => hj)
          | 1, 2 =>
              left; left; right
              exact Subtype.ext (funext fun w => match w with
                | 0 => h0 0 (by decide) (by decide) | 1 => hi | 2 => hj
                | 3 => h0 3 (by decide) (by decide))
          | 1, 3 =>
              left; right
              exact Subtype.ext (funext fun w => match w with
                | 0 => h0 0 (by decide) (by decide) | 1 => hi
                | 2 => h0 2 (by decide) (by decide) | 3 => hj)
          | 2, 3 =>
              right
              exact Subtype.ext (funext fun w => match w with
                | 0 => h0 0 (by decide) (by decide) | 1 => h0 1 (by decide) (by decide)
                | 2 => hi | 3 => hj)
          | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
              exact absurd hij (by decide)
      · rintro (((((h | h) | h) | h) | h) | h) <;>
          (rw [h]; rintro ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 => exact absurd hi (by decide))
    rw [hpart]
    have hdisj : ∀ (p q : cwOuterSupport 4), p ≠ q →
        Disjoint (Finset.univ.filter fun t : Fin n => u.1 t = p)
          (Finset.univ.filter fun t : Fin n => u.1 t = q) := fun p q hpq =>
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hpq (h1.symm.trans h2)
    have hd1 : Disjoint (Finset.univ.filter fun t : Fin n => u.1 t = p1100)
        (Finset.univ.filter fun t : Fin n => u.1 t = p1010) := hdisj _ _ (by decide)
    have hd2 : Disjoint ((Finset.univ.filter fun t : Fin n => u.1 t = p1100) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p1010))
        (Finset.univ.filter fun t : Fin n => u.1 t = p1001) := by
      simp only [Finset.disjoint_union_left]; exact ⟨hdisj _ _ (by decide), hdisj _ _ (by decide)⟩
    have hd3 : Disjoint (((Finset.univ.filter fun t : Fin n => u.1 t = p1100) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p1010)) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p1001))
        (Finset.univ.filter fun t : Fin n => u.1 t = p0110) := by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨hdisj _ _ (by decide), hdisj _ _ (by decide)⟩, hdisj _ _ (by decide)⟩
    have hd4 : Disjoint ((((Finset.univ.filter fun t : Fin n => u.1 t = p1100) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p1010)) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p1001)) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p0110))
        (Finset.univ.filter fun t : Fin n => u.1 t = p0101) := by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨hdisj _ _ (by decide), hdisj _ _ (by decide)⟩, hdisj _ _ (by decide)⟩,
        hdisj _ _ (by decide)⟩
    have hd5 : Disjoint (((((Finset.univ.filter fun t : Fin n => u.1 t = p1100) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p1010)) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p1001)) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p0110)) ∪
          (Finset.univ.filter fun t : Fin n => u.1 t = p0101))
        (Finset.univ.filter fun t : Fin n => u.1 t = p0011) := by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨hdisj _ _ (by decide), hdisj _ _ (by decide)⟩, hdisj _ _ (by decide)⟩,
        hdisj _ _ (by decide)⟩, hdisj _ _ (by decide)⟩
    rw [Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
    have hc : ∀ x : cwOuterSupport 4,
        (Finset.univ.filter fun t : Fin n => u.1 t = x).card = m * d₀ x := fun x =>
      congrFun hu_tc x
    rw [hc p1100, hc p1010, hc p1001, hc p0110, hc p0101, hc p0011]
    obtain ⟨_, _, _, _, e5, e6, e7, e8, e9, e10⟩ := hd₀_eval
    rw [e5, e6, e7, e8, e9, e10]
    dsimp only [m_edges]; ring
  -- Assemble the border-rank bound on `⨁_{j : Fin U.card} graphTensor F (G j) q`.
  let eU' : Fin U.card ≃ U := ((Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))).symm
  let eEdge' : ∀ j : Fin U.card, Fin m_edges ≃ edgePosFinset (eU' j).1 := fun j =>
    ((Fintype.equivFin (edgePosFinset (eU' j).1)).trans
      (finCongr ((Fintype.card_coe _).trans (hedge_card (eU' j))))).symm
  let G : Fin U.card → FinMultigraph (Fin 4) (Fin m_edges) :=
    fun j => wordMultigraph (eU' j).1 (eEdge' j)
  have hbr_pow : HasBorderRankLe ((bigCW F 4 q).kronPow n) ((q + 2) ^ n) := by
    have h := HasBorderRankLe.kronPi (α := Fin n)
      (fun _ => lem_brank_bigCW F (k := 4) (q := q))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hres : IsRestriction
      (Tensor.dsumSigma fun u : U => blockSubtensor (bigCW F 4 q) (fun _ => cwBlk q) u.1)
      ((bigCW F 4 q).kronPow n) :=
    blockZeroOut_isRestriction (by decide : 1 ≤ 4) (bigCW F 4 q) (fun _ => cwBlk q)
      bigCW_outerSupport U hU_inj hU_closed
  have hbr_U : HasBorderRankLe
      (Tensor.dsumSigma fun u : U => blockSubtensor (bigCW F 4 q) (fun _ => cwBlk q) u.1)
      ((q + 2) ^ n) :=
    hbr_pow.of_isRestriction hres
  have hEq_reindex : IsEquiv
      (Tensor.dsumSigma fun j : Fin U.card => graphTensor F (G j) q)
      (Tensor.dsumSigma fun u : U => blockSubtensor (bigCW F 4 q) (fun _ => cwBlk q) u.1) := by
    choose fX hfX using fun j : Fin U.card =>
      blockSubtensor_bigCW4_sameMode_graphTensor (F := F) (eU' j).1 (eEdge' j)
    exact dsumSigma_isEquiv_of_sameMode eU' fX hfX
  have hbr_G : HasBorderRankLe
      (Tensor.dsumSigma fun j : Fin U.card => graphTensor F (G j) q) ((q + 2) ^ n) :=
    hbr_U.of_isEquiv hEq_reindex
  have hsum_ineq := asymp_sum_ineq_K4_multigraphs hU_ge1 hq hm_edges_pos G hbr_G
  -- Take `Real.log` of `hsum_ineq` and divide by `n`!
  have hU_rpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_ge1
  have hden_pos : (0 : ℝ) < ((m_edges + 1 : ℝ) ^ 6) := by positivity
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ ((m_edges : ℝ) * cliqueEdgeExponent F 4) := by positivity
  have hlog_ineq := Real.log_le_log (mul_pos (div_pos hU_rpos hden_pos) hqpow_pos) hsum_ineq
  rw [Real.log_mul (div_pos hU_rpos hden_pos).ne' hqpow_pos.ne',
    Real.log_div hU_rpos.ne' hden_pos.ne',
    Real.log_pow, Real.log_rpow (by positivity : (0 : ℝ) < (q : ℝ)),
    Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog_ineq
  have hlogU_ge : (n : ℝ) * (shannonEntropy (cw4MargDist (γ : ℝ)) - ε) * Real.log 2 ≤
      Real.log (U.card : ℝ) := by
    have h := Real.log_le_log (by positivity) hU_card
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hlogm_le : Real.log ((m_edges : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right hm_edges_le_n 1
  have hlog_bd : 6 * Real.log ((m_edges : ℝ) + 1) ≤ (n : ℝ) * (δ / 2) := by
    have h1 : 6 * Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) < δ / 2 := hm₁ m hm_ge_m₁
    have h2 : 6 * Real.log ((n + 1 : ℕ) : ℝ) < (n : ℝ) * (δ / 2) := by
      have := (div_lt_iff₀ hn_rpos).mp h1; linarith
    linarith
  have hcomb : (n : ℝ) * ((1 - 4 * (γ : ℝ)) * Real.log (q : ℝ) * cliqueEdgeExponent F 4) ≤
      (n : ℝ) * (Real.log (q + 2 : ℝ) - shannonEntropy (cw4MargDist (γ : ℝ)) * Real.log 2 + δ) := by
    have hε_eq : (n : ℝ) * ε * Real.log 2 = (n : ℝ) * (δ / 2) := by
      dsimp only [ε]; field_simp [hlog2_pos.ne']
    have hlog_ineq' : Real.log (U.card : ℝ) - 6 * Real.log ((m_edges : ℝ) + 1) +
        (n : ℝ) * (1 - 4 * (γ : ℝ)) * cliqueEdgeExponent F 4 * Real.log (q : ℝ) ≤
        (n : ℝ) * Real.log (q + 2 : ℝ) := by
      have h2cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [h2cast] at hlog_ineq
      have hmul_eq : (m_edges : ℝ) * cliqueEdgeExponent F 4 * Real.log (q : ℝ) =
          (n : ℝ) * (1 - 4 * (γ : ℝ)) * cliqueEdgeExponent F 4 * Real.log (q : ℝ) := by
        rw [hm_edges_real]
      linarith [hlog_ineq, hmul_eq]
    have h1 : (n : ℝ) * shannonEntropy (cw4MargDist (γ : ℝ)) * Real.log 2 - (n : ℝ) * (δ / 2) ≤
        Real.log (U.card : ℝ) := by
      have hsub : (n : ℝ) * (shannonEntropy (cw4MargDist (γ : ℝ)) - ε) * Real.log 2 =
          (n : ℝ) * shannonEntropy (cw4MargDist (γ : ℝ)) * Real.log 2 -
            (n : ℝ) * ε * Real.log 2 := by
        ring
      linarith [hlogU_ge, hsub, hε_eq]
    have h2 : (n : ℝ) * ((1 - 4 * (γ : ℝ)) * Real.log (q : ℝ) * cliqueEdgeExponent F 4) =
        (n : ℝ) * (1 - 4 * (γ : ℝ)) * cliqueEdgeExponent F 4 * Real.log (q : ℝ) := by ring
    have h3 : (n : ℝ) *
          (Real.log (q + 2 : ℝ) - shannonEntropy (cw4MargDist (γ : ℝ)) * Real.log 2 + δ) =
        (n : ℝ) * Real.log (q + 2 : ℝ) -
          (n : ℝ) * shannonEntropy (cw4MargDist (γ : ℝ)) * Real.log 2 + (n : ℝ) * δ := by ring
    linarith [hlog_ineq', h1, hlog_bd, h2, h3]
  exact le_of_mul_le_mul_left hcomb hn_rpos

/-- **Theorem 3.12 / Appendix C (`thm:tauK4-improved`)**: over every field `F`,
`τ(K_4) < 0.772318`. -/
theorem thm_tauK4_improved (F : Type*) [Field F] :
    cliqueEdgeExponent F 4 < (0.772318 : ℝ) := by
  have hγ0 : (0 : ℝ) ≤ ((3 / 2500 : ℚ) : ℝ) := by norm_num
  have hγ1 : ((3 / 2500 : ℚ) : ℝ) < 1 / 4 := by norm_num
  have hprop := prop_tauK4_bound_gamma F (q := 7) (by decide) hγ0 hγ1
  refine lt_of_le_of_lt hprop ?_
  have hq : ((7 : ℕ) : ℝ) = 7 := by norm_num
  have hγ : ((3 / 2500 : ℚ) : ℝ) = 3 / 2500 := by norm_num
  rw [hq, hγ]
  have hlog7_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Express `H * log 2` directly in terms of `Real.log`!
  have hH_mul : shannonEntropy (cw4MargDist (3 / 2500 : ℝ)) * Real.log 2 =
      -((1253 / 2500 : ℝ) * Real.log (1253 / 2500) +
        (311 / 625 : ℝ) * Real.log (311 / 625) +
        (3 / 2500 : ℝ) * Real.log (3 / 2500)) := by
    rw [shannonEntropy_cw4MargDist]
    simp only [Real.logb]
    norm_num
    field_simp [hlog2_pos.ne']
    ring
  -- High-precision rational bounds on the 5 logarithms via `log_ge_of_shift7` / `log_le_of_shift7`:
  have hlog9 : Real.log (9 : ℝ) ≤ (2.19722460 : ℝ) :=
    log_le_of_shift7 3 (by norm_num) (by norm_num) (by norm_num)
  have hloga : Real.log (1253 / 2500 : ℝ) ≤ (-0.69074995 : ℝ) :=
    log_le_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num)
  have hlogb : Real.log (311 / 625 : ℝ) ≤ (-0.69795865 : ℝ) := by
    have hinv : Real.log (311 / 625 : ℝ) = -Real.log (625 / 311 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hge : (0.69795865 : ℝ) ≤ Real.log (625 / 311 : ℝ) :=
      log_ge_of_shift7 1 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hlogg : Real.log (3 / 2500 : ℝ) ≤ (-6.72543370 : ℝ) :=
    log_le_of_shift7 (-10) (by norm_num) (by norm_num) (by norm_num)
  have hlog7 : (1.94591010 : ℝ) ≤ Real.log (7 : ℝ) := by
    have h7eq : Real.log (7 : ℝ) = 3 * Real.log 2 - Real.log (8 / 7 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h87 : Real.log (8 / 7 : ℝ) ≤ (0.13353140 : ℝ) :=
      log_le_of_shift7 0 (by norm_num) (by norm_num) (by norm_num)
    linarith
  rw [Real.logb, Real.log_div (by norm_num) (by positivity),
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), hH_mul]
  have h1m4 : (1 : ℝ) - 4 * (3 / 2500) = 622 / 625 := by norm_num
  rw [h1m4, one_div, inv_mul_eq_div, div_div, div_lt_iff₀ (mul_pos hlog7_pos (by norm_num))]
  have hnum : (7 : ℝ) + 2 = 9 := by norm_num
  rw [hnum]
  linarith

/-- **Theorem 1.1 (`thm:asymptotic-submultiplicativity`)** (asymptotic rank form): for every
field `F`, `d ≥ 4`, `n ≥ 1`, and uniform `d`-mode tensor `T ∈ (F^n)^{\otimes d}`,
`R̃(T) ≤ n^{0.772318 · (d - 1)}`. -/
theorem thm_asymptotic_submultiplicativity_asympRank {F : Type*} [Field F] {d n : ℕ}
    (hd : 4 ≤ d) (hn : 1 ≤ n) (T : UniformTensor F d n) :
    asympRank T ≤ (n : ℝ) ^ ((0.772318 : ℝ) * ((d : ℝ) - 1)) := by
  have hstr := lem_strassen_generalized (by omega : 3 ≤ d) hn T
  have hmono := cliqueEdgeExponent_antitone F (by decide : 3 ≤ 4) hd
  have htau := (hmono.trans_lt (thm_tauK4_improved F)).le
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact hstr.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith))

/-- **Theorem 1.1 (`thm:asymptotic-submultiplicativity`)** (exponent form): for every field `F`,
`d ≥ 4`, `n ≥ 2`, and uniform `d`-mode tensor `T ∈ (F^n)^{\otimes d}`,
`ω(T) ≤ 0.772318 · (d - 1)`. -/
theorem thm_asymptotic_submultiplicativity {F : Type*} [Field F] {d n : ℕ}
    (hd : 4 ≤ d) (hn : 2 ≤ n) (T : UniformTensor F d n) :
    rankExponent T ≤ (0.772318 : ℝ) * ((d : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  by_cases h1 : 1 ≤ asympRank T
  · have hub := thm_asymptotic_submultiplicativity_asympRank hd hn1 T
    rw [asympRank_eq_rpow_rankExponent hn T h1] at hub
    exact (Real.rpow_le_rpow_left_iff hn_gt1).mp hub
  · -- If `asympRank T < 1`, then `tensorRank (T.kronPow k) = 0` for some `k ≥ 1`, so `ω(T) = 0`!
    have hnn : (0 : ℝ) ≤ (0.772318 : ℝ) * ((d : ℝ) - 1) := by
      have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hr0 : rankExponent T ≤ 0 := by
      have hlt : asympRank T < 1 := not_le.mp h1
      obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
        ((tendsto_asympRank T).eventually (gt_mem_nhds hlt))
      let k₁ := max 1 k₀
      have hk₁_pos : 1 ≤ k₁ := le_max_left _ _
      have hkr : (tensorRank (T.kronPow k₁) : ℝ) ^ (k₁ : ℝ)⁻¹ < 1 := hk₀ k₁ (le_max_right _ _)
      have hrank0 : tensorRank (T.kronPow k₁) = 0 := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ (tensorRank (T.kronPow k₁) : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        have : (1 : ℝ) ≤ (tensorRank (T.kronPow k₁) : ℝ) ^ (k₁ : ℝ)⁻¹ :=
          Real.one_le_rpow hge1 (by positivity)
        linarith
      -- `T.kronPow k₁ = 0` implies `T = 0` (over a field, `a ^ k₁ = 0 → a = 0`)!
      have hT0 : ∀ idx, T idx = 0 := fun idx => by
        have hzero : T.kronPow k₁ = 0 := by
          have hr := hasRankLe_tensorRank (T.kronPow k₁)
          rw [hrank0] at hr
          rcases hr with ⟨c, v, hEq⟩
          funext idx'
          rw [hEq]; simp
        have hval := congrFun hzero (fun i _ => idx i)
        simp only [Tensor.kronPow_apply, Pi.zero_apply, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin] at hval
        exact eq_zero_of_pow_eq_zero hval
      refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, 0, fun k hk => ?_⟩
      have hTk0 : tensorRank (T.kronPow k) = 0 := by
        have hzero : T.kronPow k = 0 := by
          funext idx'
          simp only [Tensor.kronPow_apply, Pi.zero_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) (hT0 _)
        exact Nat.eq_zero_of_le_zero (tensorRank_le_of_hasRankLe ⟨Fin.elim0, Fin.elim0, by
          funext idx'; rw [hzero]; simp⟩)
      simp [hTk0]
    exact hr0.trans hnn

end

end Papers.arxiv_2602_11975
