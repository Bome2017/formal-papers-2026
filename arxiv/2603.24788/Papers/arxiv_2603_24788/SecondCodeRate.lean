module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24788.SecondCodeConstruction

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Second Algebraic Expander Code Instantiation: Frobenius Weights and Rate Bound

This module formalizes the Frobenius $h$-base degree weights (Lemma 5.5) and the finite-`p` and
asymptotic global rate lower bounds (Theorem 5.4, item 3) of Section 5.2 in Swastik Kopparty and
Itzhak Tamo, *Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Base-`h` weights of Frobenius powers of `g`** (Lemma 5.5):
  `secondWeight` and `baseDegree_secondH_secondG_pow_prime_pow`.
- **Finite-`p` and asymptotic rate lower bounds** (Theorem 5.4, item 3):
  `finrank_messageSpace_second_ge`, `liminf_rate_second_ge`, and
  `eventually_one_le_finrank_messageSpace_second`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open scoped BigOperators ENNReal
open Polynomial MeasureTheory

/-! ### 3. Base-`h` Weights of Frobenius Powers (Lemma 5.5) -/

section SecondWeights

/-- The weight `W_k = deg_h(g^{p^k})` from Lemma 5.5:
`W_k = p^m` if `k % (m + 1) = 0`, and `W_k = p^(k % (m + 1))` otherwise. -/
@[expose] def secondWeight (p m k : ℕ) : ℕ :=
  if k % (m + 1) = 0 then p ^ m else p ^ (k % (m + 1))

/-- Definitional unfolding of `secondWeight`. -/
theorem secondWeight_def (p m k : ℕ) :
    secondWeight p m k = if k % (m + 1) = 0 then p ^ m else p ^ (k % (m + 1)) := rfl

/-- Evaluation of `secondWeight` when `k % (m + 1) = 0`. -/
@[simp]
theorem secondWeight_of_mod_eq_zero {p m k : ℕ} (hk : k % (m + 1) = 0) :
    secondWeight p m k = p ^ m := by
  simp [secondWeight, hk]

/-- Evaluation of `secondWeight` when `k % (m + 1) ≠ 0`. -/
@[simp]
theorem secondWeight_of_mod_ne_zero {p m k : ℕ} (hk : k % (m + 1) ≠ 0) :
    secondWeight p m k = p ^ (k % (m + 1)) := by
  simp [secondWeight, hk]

/-- Upper bound `secondWeight p m k ≤ p ^ m` for `1 ≤ p`. -/
theorem secondWeight_le_pow {p : ℕ} (hp : 1 ≤ p) (m k : ℕ) :
    secondWeight p m k ≤ p ^ m := by
  by_cases hk : k % (m + 1) = 0
  · simp [hk]
  · rw [secondWeight_of_mod_ne_zero hk]
    exact Nat.pow_le_pow_right hp (Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos m)))

/-- Subdominant bound `secondWeight p m k ≤ p ^ (m - 1)` when `k % (m + 1) ∉ {0, m}`. -/
theorem secondWeight_le_pow_pred {p m k : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk0 : k % (m + 1) ≠ 0) (hkm : k % (m + 1) ≠ m) :
    secondWeight p m k ≤ p ^ (m - 1) := by
  rw [secondWeight_of_mod_ne_zero hk0]
  have hlt : k % (m + 1) < m + 1 := Nat.mod_lt k (Nat.succ_pos m)
  exact Nat.pow_le_pow_right hp (by omega)

private lemma exists_X_pow_prime_pow_eq_mul_pow {F : Type*} [CommSemiring F] {p m Hcard q : ℕ}
    (hq : p ^ (m + 1) = Hcard * q + 1) (a t : ℕ) :
    ∃ M : ℕ, (X : F[X]) ^ (p ^ (a * (m + 1) + t)) = X ^ (p ^ t) * (X ^ Hcard) ^ M := by
  induction a with
  | zero => refine ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨q * p ^ t + M * p ^ (m + 1), ?_⟩
    have hexp : (a + 1) * (m + 1) + t = (a * (m + 1) + t) + (m + 1) := by ring
    have hstep : (X : F[X]) ^ (p ^ (m + 1)) = X * (X ^ Hcard) ^ q := by
      rw [hq, pow_add, pow_one, mul_comm, pow_mul]
    have hpowM : ((X ^ Hcard : F[X]) ^ M) ^ (p ^ (m + 1)) =
        (X ^ Hcard) ^ (M * p ^ (m + 1)) := (pow_mul _ _ _).symm
    calc (X : F[X]) ^ (p ^ ((a + 1) * (m + 1) + t))
        = ((X : F[X]) ^ (p ^ (a * (m + 1) + t))) ^ (p ^ (m + 1)) := by rw [hexp, pow_add, pow_mul]
      _ = (X ^ (p ^ t) * (X ^ Hcard) ^ M) ^ (p ^ (m + 1)) := by rw [hM]
      _ = (X ^ (p ^ t)) ^ (p ^ (m + 1)) * ((X ^ Hcard) ^ M) ^ (p ^ (m + 1)) := mul_pow _ _ _
      _ = ((X : F[X]) ^ (p ^ (m + 1))) ^ (p ^ t) * (X ^ Hcard) ^ (M * p ^ (m + 1)) := by
          rw [hpowM, ← pow_mul, mul_comm (p ^ t), pow_mul]
      _ = (X * (X ^ Hcard) ^ q) ^ (p ^ t) * (X ^ Hcard) ^ (M * p ^ (m + 1)) := by rw [hstep]
      _ = X ^ (p ^ t) * (X ^ Hcard) ^ (q * p ^ t + M * p ^ (m + 1)) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring

private lemma baseDegree_X_pow_sub_X_pow_mul_pow {F : Type*} [Field F] {Hcard d₁ d₂ : ℕ}
    (hd₁ : d₁ < d₂) (hd₂ : d₂ < Hcard) (M₁ M₂ : ℕ) :
    baseDegree (X ^ Hcard : F[X]) ((X ^ d₁) * (X ^ Hcard) ^ M₁ - (X ^ d₂) * (X ^ Hcard) ^ M₂) =
      (d₂ : WithBot ℕ) := by
  have hu : 0 < (X ^ Hcard : F[X]).natDegree := by rw [Polynomial.natDegree_X_pow]; omega
  by_cases hM : M₁ = M₂
  · subst hM
    rw [← sub_mul, baseDegree_mul_u_pow hu]
    have hdeg_eq : ((X ^ d₁ - X ^ d₂ : F[X])).degree = (d₂ : WithBot ℕ) := by
      rw [← neg_sub (X ^ d₂), Polynomial.degree_neg,
        Polynomial.degree_sub_eq_left_of_degree_lt (by
          rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hd₁),
        Polynomial.degree_X_pow]
    rw [baseDegree_eq_degree_of_degree_lt hu, hdeg_eq]
    rw [hdeg_eq, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hd₂
  · let s : Finset ℕ := insert M₁ {M₂}
    let c : ℕ → F[X] := fun i ↦ if i = M₁ then X ^ d₁ else -(X ^ d₂)
    have hM₂_ne : M₂ ≠ M₁ := Ne.symm hM
    have hexp : (X ^ d₁ : F[X]) * (X ^ Hcard) ^ M₁ - (X ^ d₂) * (X ^ Hcard) ^ M₂ =
        ∑ i ∈ s, c i * (X ^ Hcard) ^ i := by
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr hM), Finset.sum_singleton]
      simp [c, hM₂_ne, sub_eq_add_neg]
    have hc_deg : ∀ i ∈ s, (c i).degree < (X ^ Hcard : F[X]).degree := by
      intro i hi; rw [Polynomial.degree_X_pow]
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [c, lt_trans hd₁ hd₂]
      · simp [c, hM₂_ne, hd₂]
    rw [baseDegree_of_expansion hu hc_deg hexp]
    dsimp only [s]
    rw [Finset.sup_insert, Finset.sup_singleton]
    simp only [c, ↓reduceIte, hM₂_ne, Polynomial.degree_neg, Polynomial.degree_X_pow]
    exact max_eq_right (WithBot.coe_le_coe.mpr hd₁.le)

/-- Lemma 5.5: over a field `F` of prime characteristic `p`, with `2 ≤ m`,
`p ^ m < Hcard`, and `Hcard ∣ p ^ (m + 1) - 1`, letting `g := X ^ (p ^ m) - X` and
`h := X ^ Hcard`, we have `baseDegree h (g ^ (p ^ k)) = (secondWeight p m k : WithBot ℕ)`. -/
theorem baseDegree_secondH_secondG_pow_prime_pow {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : p.Prime) {m Hcard : ℕ} (hm : 2 ≤ m) (hH_gt : p ^ m < Hcard)
    (hH_dvd : Hcard ∣ p ^ (m + 1) - 1) (k : ℕ) :
    baseDegree (X ^ Hcard : F[X]) ((X ^ (p ^ m) - X) ^ (p ^ k)) =
      (secondWeight p m k : WithBot ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : ((X ^ (p ^ m) - X : F[X])) ^ (p ^ k) = X ^ (p ^ (m + k)) - X ^ (p ^ k) := by
    rw [sub_pow_char_pow, ← pow_mul, ← pow_add, add_comm]
  rw [hsub]
  let q := (p ^ (m + 1) - 1) / Hcard
  have hq : p ^ (m + 1) = Hcard * q + 1 := by
    have hmul : Hcard * q = p ^ (m + 1) - 1 := Nat.mul_div_cancel' hH_dvd
    have h1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp.pos
    omega
  let a := k / (m + 1)
  let t := k % (m + 1)
  have hkt : a * (m + 1) + t = k := by rw [mul_comm]; exact Nat.div_add_mod k (m + 1)
  have ht_lt : t < m + 1 := Nat.mod_lt k (Nat.succ_pos m)
  obtain ⟨M₂, hM₂⟩ := exists_X_pow_prime_pow_eq_mul_pow (F := F) hq a t
  rw [hkt] at hM₂
  by_cases ht0 : t = 0
  · rw [secondWeight_of_mod_eq_zero ht0]
    have hmk : m + k = a * (m + 1) + m := by omega
    obtain ⟨M₁, hM₁⟩ := exists_X_pow_prime_pow_eq_mul_pow (F := F) hq a m
    rw [← hmk] at hM₁; rw [ht0, pow_zero] at hM₂; rw [hM₁, hM₂]
    have hm1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
    have hu_pos : 0 < (X ^ Hcard : F[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]; omega
    have hneg : (X ^ (p ^ m) * (X ^ Hcard) ^ M₁ - X ^ 1 * (X ^ Hcard) ^ M₂ : F[X]) =
        Polynomial.C (-1) * (X ^ 1 * (X ^ Hcard) ^ M₂ - X ^ (p ^ m) * (X ^ Hcard) ^ M₁) := by
      rw [map_neg, map_one]; ring
    rw [hneg, baseDegree_C_mul_of_ne_zero hu_pos (neg_ne_zero.mpr one_ne_zero)]
    exact baseDegree_X_pow_sub_X_pow_mul_pow (F := F) hm1 hH_gt M₂ M₁
  · rw [secondWeight_of_mod_ne_zero ht0]
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have hmul_a : a * (m + 1) + (m + 1) = (a + 1) * (m + 1) := by ring
    have hmk : m + k = (a + 1) * (m + 1) + (t - 1) := by omega
    obtain ⟨M₁, hM₁⟩ := exists_X_pow_prime_pow_eq_mul_pow (F := F) hq (a + 1) (t - 1)
    rw [← hmk] at hM₁; rw [hM₁, hM₂]
    have hd₁ : p ^ (t - 1) < p ^ t := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hd₂ : p ^ t < Hcard := lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega)) hH_gt
    exact baseDegree_X_pow_sub_X_pow_mul_pow (F := F) hd₁ hd₂ M₁ M₂

end SecondWeights

/-! ### 4. Finite-`p` and Asymptotic Rate Lower Bounds (Theorem 5.4, item 3) -/

section SecondRateBound

private noncomputable def secondGridCard (m p : ℕ) (r' ρ' γ : ℝ) : ℕ :=
  (@Finset.filter _ (fun k : (Fin (m ^ 2 - m) → Fin p) ×
      (Fin (2 * m + 1) → Fin p) × Fin (p ^ m) ↦
    ((fun idx ↦ (k.2.1 idx : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
      secondPolytope m r' ρ' γ)
    (fun _ ↦ Classical.propDecidable _) Finset.univ).card

private lemma secondGridCard_eq (m p : ℕ) (r' ρ' γ : ℝ) :
    secondGridCard m p r' ρ' γ =
      (@Finset.filter _ (fun k : (Fin (m ^ 2 - m) → Fin p) ×
          (Fin (2 * m + 1) → Fin p) × Fin (p ^ m) ↦
        ((fun idx ↦ (k.2.1 idx : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
          secondPolytope m r' ρ' γ)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := rfl

private lemma baseDegree_pow_le_coe {F : Type*} [Field F] {u f : F[X]} (hu : 0 < u.natDegree)
    {d : ℕ} (hf : baseDegree u f ≤ (d : WithBot ℕ)) (n : ℕ) :
    baseDegree u (f ^ n) ≤ ((n * d : ℕ) : WithBot ℕ) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, Nat.cast_zero,
      baseDegree_eq_degree_of_degree_lt hu (by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (by intro h; simp [h] at hu)]
        exact WithBot.coe_lt_coe.mpr hu), Polynomial.degree_one]
  | succ n ih =>
    rw [pow_succ]
    refine le_trans (baseDegree_mul_le hu _ _) (le_trans (add_le_add ih hf) ?_)
    rw [← Nat.cast_add, Nat.succ_mul]

private lemma baseDegree_X_pow_le {F : Type*} [Field F] {u : F[X]} (hu : 0 < u.natDegree)
    (j : ℕ) : baseDegree u (X ^ j) ≤ (j : WithBot ℕ) := by
  by_cases hj : j < u.natDegree
  · rw [baseDegree_eq_degree_of_degree_lt hu (by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree (by intro h; simp [h] at hu)]
      exact WithBot.coe_lt_coe.mpr hj), Polynomial.degree_X_pow]
  · refine le_of_lt (lt_of_lt_of_le (baseDegree_lt_degree hu _) ?_)
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hu)]
    exact WithBot.coe_le_coe.mpr (Nat.not_lt.mp hj)

private lemma div_mod_unique_of_lt {q₁ q₂ r₁ r₂ d : ℕ} (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (h : q₁ * d + r₁ = q₂ * d + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le r₁) hr₁
  have hq : q₁ = q₂ := by
    have hdiv := congrArg (· / d) h
    rw [mul_comm q₁ d, mul_comm q₂ d, Nat.mul_add_div hd, Nat.mul_add_div hd,
      Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at hdiv
    omega
  subst hq; exact ⟨rfl, by omega⟩

private lemma secondDomIndex_bound (m : ℕ) (j : Fin (2 * m)) :
    (j.1 / 2) * (m + 1) + (if j.1 % 2 = 0 then 0 else m) < m ^ 2 + m + 1 := by
  have hq : j.1 / 2 ≤ m - 1 := by omega
  have hmul : (j.1 / 2) * (m + 1) ≤ (m - 1) * (m + 1) := Nat.mul_le_mul_right _ hq
  have hr : (if j.1 % 2 = 0 then 0 else m) ≤ m := by split_ifs <;> omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  · have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm; nlinarith

private def secondDomIndex (m : ℕ) : Fin (2 * m + 1) → Fin (m ^ 2 + m + 1) :=
  Fin.lastCases ⟨m * (m + 1), by nlinarith⟩ fun j ↦
    ⟨(j.1 / 2) * (m + 1) + (if j.1 % 2 = 0 then 0 else m), secondDomIndex_bound m j⟩

private lemma secondDomIndex_last (m : ℕ) :
    secondDomIndex m (Fin.last (2 * m)) = ⟨m * (m + 1), by nlinarith⟩ := by simp [secondDomIndex]

private lemma secondDomIndex_castSucc (m : ℕ) (j : Fin (2 * m)) :
    secondDomIndex m j.castSucc =
      ⟨(j.1 / 2) * (m + 1) + (if j.1 % 2 = 0 then 0 else m), secondDomIndex_bound m j⟩ := by
  simp [secondDomIndex]

private lemma secondDomIndex_injective (m : ℕ) (hm : 1 ≤ m) :
    Function.Injective (secondDomIndex m) := by
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  refine Fin.lastCases ?_ ?_
  · refine Fin.lastCases (fun _ ↦ rfl) fun j h ↦ ?_
    have hv := congrArg Fin.val h; rw [secondDomIndex_last, secondDomIndex_castSucc] at hv
    have hmul : (j.1 / 2) * (m + 1) ≤ (m - 1) * (m + 1) :=
      Nat.mul_le_mul_right _ (by omega : j.1 / 2 ≤ m - 1)
    split_ifs at hv <;> nlinarith
  · intro i; refine Fin.lastCases (fun h ↦ ?_) (fun j h ↦ ?_)
    · have hv := congrArg Fin.val h; rw [secondDomIndex_last, secondDomIndex_castSucc] at hv
      have hmul : (i.1 / 2) * (m + 1) ≤ (m - 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega : i.1 / 2 ≤ m - 1)
      split_ifs at hv <;> nlinarith
    · have hv := congrArg Fin.val h; rw [secondDomIndex_castSucc, secondDomIndex_castSucc] at hv
      have hr1 : (if i.1 % 2 = 0 then 0 else m) < m + 1 := by split_ifs <;> omega
      have hr2 : (if j.1 % 2 = 0 then 0 else m) < m + 1 := by split_ifs <;> omega
      obtain ⟨hq, hr⟩ := div_mod_unique_of_lt hr1 hr2 hv
      congr 1; ext
      by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;> simp_all <;> omega

private lemma secondDomIndex_mod (m : ℕ) (idx : Fin (2 * m + 1)) :
    (secondDomIndex m idx).1 % (m + 1) = 0 ∨ (secondDomIndex m idx).1 % (m + 1) = m := by
  refine Fin.lastCases ?_ ?_ idx
  · rw [secondDomIndex_last]; exact Or.inl (Nat.mul_mod_left m (m + 1))
  · intro j; rw [secondDomIndex_castSucc]
    by_cases hj : j.1 % 2 = 0
    · simp [hj, Nat.mul_mod_left]
    · simp only [hj, ↓reduceIte]; right
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]

private lemma mem_range_secondDomIndex_iff (m : ℕ) (hm : 1 ≤ m) (l : Fin (m ^ 2 + m + 1)) :
    l ∈ Set.range (secondDomIndex m) ↔ l.1 % (m + 1) = 0 ∨ l.1 % (m + 1) = m := by
  refine ⟨by rintro ⟨idx, rfl⟩; exact secondDomIndex_mod m idx, fun hmod ↦ ?_⟩
  by_cases htop : l.1 = m * (m + 1)
  · exact ⟨Fin.last (2 * m), Fin.ext (by rw [secondDomIndex_last]; exact htop.symm)⟩
  · have hl2 : l.1 < m * (m + 1) + 1 := by convert l.2 using 1; ring
    have hl_lt : l.1 < m * (m + 1) := by omega
    let q := l.1 / (m + 1)
    have hq_lt : q < m := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr hl_lt
    have hdiv_mod : q * (m + 1) + l.1 % (m + 1) = l.1 := by
      rw [mul_comm]; exact Nat.div_add_mod l.1 (m + 1)
    let rBit := if l.1 % (m + 1) = 0 then 0 else 1
    have hrBit_lt : rBit < 2 := by dsimp only [rBit]; split_ifs <;> omega
    let j : Fin (2 * m) := ⟨2 * q + rBit, by omega⟩
    refine ⟨j.castSucc, Fin.ext ?_⟩; rw [secondDomIndex_castSucc]
    have hj_div : j.1 / 2 = q := by dsimp only [j]; omega
    have hj_mod : j.1 % 2 = rBit := by dsimp only [j]; omega
    simp only [hj_div, hj_mod]
    rcases hmod with h0 | hm_mod
    · have hr0 : rBit = 0 := by simp [rBit, h0]
      rw [hr0]; simp only [↓reduceIte, add_zero]; omega
    · have hr1 : rBit = 1 := by simp only [rBit]; split_ifs <;> omega
      rw [hr1]; simp only [one_ne_zero, ↓reduceIte]; omega

private lemma card_compl_range_secondDomIndex (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card { l : Fin (m ^ 2 + m + 1) // l ∉ Set.range (secondDomIndex m) } = m ^ 2 - m := by
  classical
  have hcard_range : (Finset.univ.image (secondDomIndex m)).card = 2 * m + 1 := by
    rw [Finset.card_image_of_injective _ (secondDomIndex_injective m hm), Finset.card_univ,
      Fintype.card_fin]
  have hcompl :
      Fintype.card { l : Fin (m ^ 2 + m + 1) // l ∉ Set.range (secondDomIndex m) } =
        (Finset.univ \ Finset.univ.image (secondDomIndex m)).card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hcard_range]
  have hmm : m ≤ m ^ 2 := by nlinarith
  omega

private noncomputable def secondDigitIndexEquiv (m : ℕ) (hm : 1 ≤ m) :
    Fin (2 * m + 1) ⊕ Fin (m ^ 2 - m) ≃ Fin (m ^ 2 + m + 1) := by
  classical
  let eDom := Equiv.ofInjective (secondDomIndex m) (secondDomIndex_injective m hm)
  let eCompl : Fin (m ^ 2 - m) ≃ { l : Fin (m ^ 2 + m + 1) // l ∉ Set.range (secondDomIndex m) } :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_compl_range_secondDomIndex m hm])
  exact (eDom.sumCongr eCompl).trans (Equiv.sumCompl (· ∈ Set.range (secondDomIndex m)))

private lemma secondDigitIndexEquiv_inl (m : ℕ) (hm : 1 ≤ m) (idx : Fin (2 * m + 1)) :
    secondDigitIndexEquiv m hm (Sum.inl idx) = secondDomIndex m idx := rfl

private lemma baseP_digits_injective {p : ℕ} (hp : 1 ≤ p) :
    ∀ (N : ℕ) {a b : Fin N → ℕ}, (∀ l, a l < p) → (∀ l, b l < p) →
      (∑ l : Fin N, a l * p ^ l.1) = (∑ l : Fin N, b l * p ^ l.1) → a = b
  | 0, _, _, _, _, _ => funext fun l ↦ Fin.elim0 l
  | N + 1, a, b, ha, hb, hsum => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have htail_eq : ∀ f : Fin (N + 1) → ℕ,
        (∑ i : Fin N, f i.succ * (p * p ^ i.1)) = (∑ i : Fin N, f i.succ * p ^ i.1) * p :=
      fun f ↦ by simp_rw [mul_left_comm (f _), ← Finset.mul_sum]; ring
    rw [htail_eq a, htail_eq b] at hsum
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (· % p) hsum
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ha 0),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hb 0)] at hmod; exact hmod
    have htail : (∑ i : Fin N, a i.succ * p ^ i.1) = ∑ i : Fin N, b i.succ * p ^ i.1 :=
      Nat.eq_of_mul_eq_mul_right hp (by omega)
    have hsucc := baseP_digits_injective hp N (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) htail
    funext l; exact Fin.cases h0 (fun i ↦ congrFun hsucc i) l

private lemma sum_digits_lt_pow {p : ℕ} (hp : 1 ≤ p) :
    ∀ (N : ℕ) {a : Fin N → ℕ}, (∀ l, a l < p) →
      (∑ l : Fin N, a l * p ^ l.1) < p ^ N
  | 0, _, _ => by simp
  | N + 1, a, ha => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have htail_eq :
        (∑ i : Fin N, a i.succ * (p * p ^ i.1)) = (∑ i : Fin N, a i.succ * p ^ i.1) * p := by
      simp_rw [mul_left_comm (a _), ← Finset.mul_sum]; ring
    rw [htail_eq]
    have ih := sum_digits_lt_pow hp N (fun i ↦ ha i.succ)
    have ha0 : a 0 ≤ p - 1 := Nat.le_pred_of_lt (ha 0)
    have hih : (∑ i : Fin N, a i.succ * p ^ i.1) ≤ p ^ N - 1 := Nat.le_pred_of_lt ih
    calc a 0 + (∑ i : Fin N, a i.succ * p ^ i.1) * p
        ≤ (p - 1) + (p ^ N - 1) * p := Nat.add_le_add ha0 (Nat.mul_le_mul_right p hih)
      _ < p * p ^ N := by have hpN : 1 ≤ p ^ N := Nat.one_le_pow N p hp; zify [hp, hpN]; nlinarith

private lemma linearIndependent_of_distinct_natDegree {F ι : Type*} [Field F]
    {f : ι → F[X]} (hne : ∀ i, f i ≠ 0)
    (hinj : Function.Injective fun i ↦ (f i).natDegree) :
    LinearIndependent F f := by
  classical
  rw [linearIndependent_iff']; intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hsum i hi
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun j ↦ (f j).natDegree) ⟨i, hi⟩
    have hcoeff0 : Polynomial.lcoeff F (f i₀).natDegree (∑ j ∈ s, c j • f j) = 0 := by
      rw [hsum, map_zero]
    rw [map_sum, Finset.sum_eq_single i₀] at hcoeff0
    · rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul,
        Polynomial.coeff_natDegree, mul_eq_zero] at hcoeff0
      have hci₀ : c i₀ = 0 :=
        hcoeff0.resolve_right (Polynomial.leadingCoeff_ne_zero.mpr (hne i₀))
      by_cases hii₀ : i = i₀
      · rwa [hii₀]
      · have hsum' : ∑ j ∈ s.erase i₀, c j • f j = 0 := by
          have hs_eq := Finset.add_sum_erase s (fun j ↦ c j • f j) hi₀
          rw [hci₀, zero_smul, zero_add] at hs_eq; exact hs_eq.trans hsum
        exact ih (s.erase i₀) (Finset.erase_ssubset hi₀) c hsum' i
          (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
    · intro j hj hji₀
      rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul]
      have hlt : (f j).natDegree < (f i₀).natDegree :=
        lt_of_le_of_ne (hmax j hj) (fun h ↦ hji₀ (hinj h))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro hnot; exact (hnot hi₀).elim

/-- Finite-`p` lower bound on `Module.finrank F (messageSpace g h r D)` for the second
instantiation (Theorem 5.4, item 3): any shrunk parameters `r', ρ'` satisfying the
finite-`p` margin inequalities give at least as many linearly independent polynomials
`g^i * X^j ∈ messageSpace g h r D` as lattice points in `secondPolytope m r' ρ' (1 / a)`. -/
theorem finrank_messageSpace_second_ge {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : p.Prime) {m a Hcard D : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    (hH_gt : p ^ m < Hcard) (hH_dvd : Hcard ∣ p ^ (m + 1) - 1)
    {r r' ρ' : ℝ} (hr' : r' ≤ r)
    (hGlobal : ρ' / (a : ℝ) + 1 / (p : ℝ) ≤ (D : ℝ) / (p : ℝ) ^ (m ^ 2 + 2 * m + 1))
    (hLocal : r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ) ≤
      r * ((Hcard : ℝ) / (p : ℝ) ^ (m + 1))) :
    ((@Finset.filter _ (fun k : (Fin (m ^ 2 - m) → Fin p) ×
        (Fin (2 * m + 1) → Fin p) × Fin (p ^ m) ↦
      ((fun idx ↦ (k.2.1 idx : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
        secondPolytope m r' ρ' ((1 : ℝ) / (a : ℝ)))
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card) ≤
      Module.finrank F
        (messageSpace (X ^ (p ^ m) - X : F[X]) (X ^ Hcard : F[X]) r D) := by
  classical
  let g : F[X] := X ^ (p ^ m) - X
  let h : F[X] := X ^ Hcard
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hpm_real_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  have hpm_gt1 : 1 < p ^ m :=
    Nat.one_lt_pow (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_two hm)) hp.one_lt
  have hg_monic : g.Monic := by
    dsimp only [g]; refine (Polynomial.monic_X_pow (p ^ m)).sub_of_left ?_
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hpm_gt1
  have hg_deg : g.natDegree = p ^ m := by
    dsimp only [g]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hpm_gt1),
      Polynomial.natDegree_X_pow]
  have hg_pos : 0 < g.natDegree := by rw [hg_deg]; exact hpm_pos
  have hh_pos : 0 < h.natDegree := by
    dsimp only [h]; rw [Polynomial.natDegree_X_pow]; exact lt_trans hpm_pos hH_gt
  let eIdx := secondDigitIndexEquiv m (by omega)
  let GridIdx := (Fin (m ^ 2 - m) → Fin p) × (Fin (2 * m + 1) → Fin p) × Fin (p ^ m)
  let Grid := @Finset.filter _ (fun k : GridIdx ↦
    ((fun idx ↦ (k.2.1 idx : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
      secondPolytope m r' ρ' ((1 : ℝ) / (a : ℝ)))
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  let digitOf : GridIdx → Fin (m ^ 2 + m + 1) → ℕ := fun k l ↦
    match eIdx.symm l with
    | Sum.inl idx => (k.2.1 idx).1
    | Sum.inr u => (k.1 u).1
  let expI : GridIdx → ℕ := fun k ↦ ∑ l : Fin (m ^ 2 + m + 1), digitOf k l * p ^ l.1
  let polyOf : GridIdx → F[X] := fun k ↦ g ^ expI k * X ^ (k.2.2.1)
  have hpoly_deg : ∀ k, (polyOf k).natDegree = expI k * p ^ m + k.2.2.1 := fun k ↦ by
    dsimp only [polyOf]
    rw [Polynomial.natDegree_mul (hg_monic.pow _).ne_zero (Polynomial.monic_X_pow _).ne_zero,
      Polynomial.natDegree_pow, hg_deg, Polynomial.natDegree_X_pow]
  have hdeg_inj : Function.Injective (fun k ↦ (polyOf k).natDegree) := by
    intro k₁ k₂ hd; dsimp only at hd; rw [hpoly_deg k₁, hpoly_deg k₂] at hd
    have hm1 : (expI k₁ * p ^ m + k₁.2.2.1) % p ^ m = k₁.2.2.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k₁.2.2.2]
    have hm2 : (expI k₂ * p ^ m + k₂.2.2.1) % p ^ m = k₂.2.2.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k₂.2.2.2]
    have hj_eq : k₁.2.2.1 = k₂.2.2.1 := by have hmod := congrArg (· % p ^ m) hd; omega
    have hi_eq : expI k₁ = expI k₂ := Nat.eq_of_mul_eq_mul_right hpm_pos (by omega)
    have hdigit_lt : ∀ k l, digitOf k l < p := fun k l ↦ by
      dsimp only [digitOf]; cases eIdx.symm l with
      | inl idx => exact (k.2.1 idx).2
      | inr u => exact (k.1 u).2
    have hdig_eq := baseP_digits_injective hp.pos _ (hdigit_lt k₁) (hdigit_lt k₂) hi_eq
    refine Prod.ext (funext fun u ↦ Fin.ext ?_)
      (Prod.ext (funext fun idx ↦ Fin.ext ?_) (Fin.ext hj_eq))
    · simpa [digitOf] using congrFun hdig_eq (eIdx (Sum.inr u))
    · simpa [digitOf] using congrFun hdig_eq (eIdx (Sum.inl idx))
  have hpoly_mem : ∀ k ∈ Grid, polyOf k ∈ messageSpace g h r D := by
    intro k hk; rw [Finset.mem_filter] at hk; obtain ⟨_, hP⟩ := hk
    rw [mem_secondPolytope_iff] at hP; obtain ⟨_, _, hj_lt, hsum_lt, hlast_lt⟩ := hP
    rw [mem_messageSpace]; refine ⟨?_, ?_, ?_⟩
    · have hpoly_ne : polyOf k ≠ 0 :=
        mul_ne_zero (hg_monic.pow _).ne_zero (Polynomial.monic_X_pow _).ne_zero
      rw [Polynomial.degree_eq_natDegree hpoly_ne, Nat.cast_lt, hpoly_deg]
      let lTop : Fin (m ^ 2 + m + 1) := ⟨m * (m + 1), by nlinarith⟩
      have htop_val : digitOf k lTop = (k.2.1 (Fin.last (2 * m))).1 := by
        have hidx : eIdx (Sum.inl (Fin.last (2 * m))) = lTop := secondDomIndex_last m
        rw [← hidx]; simp [digitOf]
      have hrem_lt : (∑ l ∈ Finset.univ.erase lTop, digitOf k l * p ^ l.1) < p ^ (m * (m + 1)) := by
        let eTop : Fin (m * (m + 1)) ≃ { l : Fin (m ^ 2 + m + 1) // l ≠ lTop } :=
          { toFun := fun s ↦ ⟨⟨s.1, by nlinarith [s.2]⟩, fun h ↦ by
              have := congrArg Fin.val h; dsimp only [lTop] at this; omega⟩
            invFun := fun l ↦ ⟨l.1.1, by
              have hne : l.1.1 ≠ m * (m + 1) := fun h ↦ l.2 (Fin.ext h)
              have hle : l.1.1 ≤ m * (m + 1) := by nlinarith [l.1.2]
              omega⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl }
        have hsub_eq : (∑ l ∈ Finset.univ.erase lTop, digitOf k l * p ^ l.1) =
            ∑ l : { l : Fin (m ^ 2 + m + 1) // l ≠ lTop }, digitOf k l.1 * p ^ l.1.1 :=
          Finset.sum_subtype (Finset.univ.erase lTop)
            (fun x ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ x)))
            (fun l ↦ digitOf k l * p ^ l.1)
        rw [hsub_eq, ← Fintype.sum_equiv eTop _ _ (fun _ ↦ rfl)]
        refine sum_digits_lt_pow hp.pos (m * (m + 1)) fun s ↦ ?_
        dsimp only [digitOf]; cases eIdx.symm (eTop s).1 with
        | inl idx => exact (k.2.1 idx).2
        | inr u => exact (k.1 u).2
      have hi_lt : expI k < (digitOf k lTop + 1) * p ^ (m * (m + 1)) := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun l : Fin (m ^ 2 + m + 1) ↦ digitOf k l * p ^ l.1) (Finset.mem_univ lTop)
        dsimp only [expI]; rw [← hsplit]
        calc digitOf k lTop * p ^ lTop.1 + ∑ l ∈ Finset.univ.erase lTop, digitOf k l * p ^ l.1
            < digitOf k lTop * p ^ (m * (m + 1)) + p ^ (m * (m + 1)) :=
              Nat.add_lt_add_left hrem_lt _
          _ = (digitOf k lTop + 1) * p ^ (m * (m + 1)) := by ring
      have hdeg_nat_lt : expI k * p ^ m + k.2.2.1 <
          ((k.2.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩).1 + 1) * p ^ (m ^ 2 + 2 * m) := by
        have hexp_eq : p ^ (m * (m + 1)) * p ^ m = p ^ (m ^ 2 + 2 * m) := by
          rw [← pow_add]; congr 1; ring
        have hlast_eq : (k.2.1 (Fin.last (2 * m))).1 =
            (k.2.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩).1 := rfl
        rw [htop_val, hlast_eq] at hi_lt
        calc expI k * p ^ m + k.2.2.1
            < (expI k + 1) * p ^ m := by linarith [k.2.2.2]
          _ ≤ (((k.2.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩).1 + 1) * p ^ (m * (m + 1))) * p ^ m :=
              Nat.mul_le_mul_right _ hi_lt
          _ = ((k.2.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩).1 + 1) * p ^ (m ^ 2 + 2 * m) := by
              rw [mul_assoc, hexp_eq]
      have hdeg_real : ((expI k * p ^ m + k.2.2.1 : ℕ) : ℝ) < (D : ℝ) := by
        have h1 : ((expI k * p ^ m + k.2.2.1 : ℕ) : ℝ) <
            (((k.2.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩).1 : ℝ) + 1) *
              (p : ℝ) ^ (m ^ 2 + 2 * m) := by exact_mod_cast hdeg_nat_lt
        have h2 : ((k.2.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩).1 : ℝ) <
            ρ' * ((1 : ℝ) / (a : ℝ)) * (p : ℝ) := (div_lt_iff₀ hp_pos).mp hlast_lt
        have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (m ^ 2 + 2 * m + 1) := pow_pos hp_pos _
        have hpow_succ : (p : ℝ) ^ (m ^ 2 + 2 * m + 1) =
            (p : ℝ) ^ (m ^ 2 + 2 * m) * (p : ℝ) := pow_succ _ _
        have h3 : (((k.2.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩).1 : ℝ) + 1) *
            (p : ℝ) ^ (m ^ 2 + 2 * m) <
            (ρ' / (a : ℝ) + 1 / (p : ℝ)) * (p : ℝ) ^ (m ^ 2 + 2 * m + 1) := by
          rw [hpow_succ]
          have hmul_eq : (ρ' / (a : ℝ) + 1 / (p : ℝ)) * ((p : ℝ) ^ (m ^ 2 + 2 * m) * (p : ℝ)) =
              (ρ' * ((1 : ℝ) / (a : ℝ)) * (p : ℝ) + 1) * (p : ℝ) ^ (m ^ 2 + 2 * m) := by
            field_simp [hp_pos.ne']
          rw [hmul_eq]; exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hp_pos _)
        have h4 : (ρ' / (a : ℝ) + 1 / (p : ℝ)) * (p : ℝ) ^ (m ^ 2 + 2 * m + 1) ≤ (D : ℝ) :=
          (le_div_iff₀ hpow_pos).mp hGlobal
        exact lt_of_lt_of_le (lt_trans h1 h3) h4
      exact_mod_cast hdeg_real
    · have hbg : baseDegree g (polyOf k) ≤ (k.2.2.1 : WithBot ℕ) := by
        dsimp only [polyOf]; rw [mul_comm, baseDegree_mul_u_pow hg_pos]
        exact baseDegree_X_pow_le hg_pos k.2.2.1
      refine lt_of_le_of_lt hbg (WithBot.coe_lt_coe.mpr (Nat.lt_ceil.mpr ?_))
      rw [hg_deg, Nat.cast_pow]
      exact lt_of_lt_of_le ((div_lt_iff₀ hpm_real_pos).mp hj_lt)
        (mul_le_mul_of_nonneg_right hr' hpm_real_pos.le)
    · have hgi_prod : g ^ expI k =
          ∏ l : Fin (m ^ 2 + m + 1), (g ^ (p ^ l.1)) ^ (digitOf k l) := by
        dsimp only [expI]; rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun l _ ↦ by rw [mul_comm, pow_mul]
      have hprod_bound : ∀ s : Finset (Fin (m ^ 2 + m + 1)),
          baseDegree h (∏ l ∈ s, (g ^ (p ^ l.1)) ^ (digitOf k l)) ≤
            ((∑ l ∈ s, digitOf k l * secondWeight p m l.1 : ℕ) : WithBot ℕ) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
          exact baseDegree_X_pow_le hh_pos 0
        | @insert l s hl ih =>
          rw [Finset.prod_insert hl, Finset.sum_insert hl]
          have hw := baseDegree_pow_le_coe hh_pos
            (le_of_eq (baseDegree_secondH_secondG_pow_prime_pow hp hm hH_gt hH_dvd l.1))
            (digitOf k l)
          exact le_trans (baseDegree_mul_le hh_pos _ _)
            (le_trans (add_le_add hw ih) (by rw [← Nat.cast_add]))
      have hbh : baseDegree h (polyOf k) ≤
          ((k.2.2.1 + ∑ l : Fin (m ^ 2 + m + 1), digitOf k l * secondWeight p m l.1 : ℕ) :
            WithBot ℕ) := by
        dsimp only [polyOf]; rw [hgi_prod]
        refine le_trans (baseDegree_mul_le hh_pos _ _)
          (le_trans (add_le_add (hprod_bound Finset.univ) (baseDegree_X_pow_le hh_pos _)) ?_)
        rw [← Nat.cast_add, add_comm]
      refine lt_of_le_of_lt hbh (WithBot.coe_lt_coe.mpr (Nat.lt_ceil.mpr ?_))
      rw [Polynomial.natDegree_X_pow]
      have hsum_equiv : (∑ l : Fin (m ^ 2 + m + 1), digitOf k l * secondWeight p m l.1) =
          (∑ idx : Fin (2 * m + 1), (k.2.1 idx).1 * secondWeight p m (eIdx (Sum.inl idx)).1) +
          (∑ u : Fin (m ^ 2 - m), (k.1 u).1 * secondWeight p m (eIdx (Sum.inr u)).1) := by
        rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]; simp [digitOf]
      have hdom_sum :
          (∑ idx : Fin (2 * m + 1), (k.2.1 idx).1 * secondWeight p m (eIdx (Sum.inl idx)).1) =
            (∑ idx : Fin (2 * m + 1), (k.2.1 idx).1) * p ^ m := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [secondDigitIndexEquiv_inl]
        rcases secondDomIndex_mod m idx with h0 | hm_mod
        · rw [secondWeight_of_mod_eq_zero h0]
        · rw [secondWeight_of_mod_ne_zero (by omega), hm_mod]
      have hsub_sum :
          (∑ u : Fin (m ^ 2 - m), (k.1 u).1 * secondWeight p m (eIdx (Sum.inr u)).1) ≤
            (m ^ 2 - m) * p ^ m := by
        calc (∑ u : Fin (m ^ 2 - m), (k.1 u).1 * secondWeight p m (eIdx (Sum.inr u)).1)
            ≤ ∑ _u : Fin (m ^ 2 - m), p * p ^ (m - 1) := by
              refine Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul (k.1 u).2.le ?_
              have hnot : eIdx (Sum.inr u) ∉ Set.range (secondDomIndex m) := by
                rintro ⟨idx, hidx⟩; have h := congrArg eIdx.symm hidx
                rw [eIdx.symm_apply_apply, ← secondDigitIndexEquiv_inl m (by omega) idx,
                  eIdx.symm_apply_apply] at h; cases h
              rw [mem_range_secondDomIndex_iff m (by omega), not_or] at hnot
              exact secondWeight_le_pow_pred hp.pos (by omega) hnot.1 hnot.2
          _ = (m ^ 2 - m) * (p * p ^ (m - 1)) := by simp
          _ = (m ^ 2 - m) * p ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have htot_nat :
          k.2.2.1 + ∑ l : Fin (m ^ 2 + m + 1), digitOf k l * secondWeight p m l.1 ≤
            (m ^ 2 - m + 1) * p ^ m + (∑ idx : Fin (2 * m + 1), (k.2.1 idx).1) * p ^ m := by
        rw [hsum_equiv, hdom_sum]
        have hj_le : k.2.2.1 ≤ p ^ m := k.2.2.2.le
        have hadd1 : (m ^ 2 - m + 1) * p ^ m = (m ^ 2 - m) * p ^ m + p ^ m := Nat.succ_mul _ _
        omega
      have h1 : ((k.2.2.1 + ∑ l : Fin (m ^ 2 + m + 1),
            digitOf k l * secondWeight p m l.1 : ℕ) : ℝ) ≤
          ((m ^ 2 - m + 1 : ℕ) : ℝ) * (p : ℝ) ^ m +
            (∑ idx : Fin (2 * m + 1), ((k.2.1 idx).1 : ℝ)) * (p : ℝ) ^ m := by
        exact_mod_cast htot_nat
      have hsum_dom_real :
          (∑ idx : Fin (2 * m + 1), ((k.2.1 idx).1 : ℝ)) < r' * ((1 : ℝ) / (a : ℝ)) * (p : ℝ) := by
        have hs : (∑ idx : Fin (2 * m + 1), ((k.2.1 idx).1 : ℝ) / (p : ℝ)) <
            r' * ((1 : ℝ) / (a : ℝ)) := hsum_lt
        rw [← Finset.sum_div, div_lt_iff₀ hp_pos] at hs; exact hs
      have hpow_m1_pos : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos hp_pos _
      have hpow_m1_succ : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ m * (p : ℝ) := pow_succ _ _
      have h2 :
          ((m ^ 2 - m + 1 : ℕ) : ℝ) * (p : ℝ) ^ m +
            (∑ idx : Fin (2 * m + 1), ((k.2.1 idx).1 : ℝ)) * (p : ℝ) ^ m <
            (r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) ^ (m + 1) := by
        rw [hpow_m1_succ]
        have hmul_eq :
            (r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ)) * ((p : ℝ) ^ m * (p : ℝ)) =
              ((m ^ 2 - m + 1 : ℕ) : ℝ) * (p : ℝ) ^ m +
                (r' * ((1 : ℝ) / (a : ℝ)) * (p : ℝ)) * (p : ℝ) ^ m := by
          field_simp [hp_pos.ne']; ring
        rw [hmul_eq]; exact add_lt_add_right (mul_lt_mul_of_pos_right hsum_dom_real hpm_real_pos) _
      have h3 : (r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) ^ (m + 1) ≤
          r * (Hcard : ℝ) := by
        have h3' := mul_le_mul_of_nonneg_right hLocal hpow_m1_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hpow_m1_pos.ne'] at h3'
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  let emb : Grid → messageSpace g h r D := fun k ↦ ⟨polyOf k.1, hpoly_mem k.1 k.2⟩
  have hli : LinearIndependent F emb := by
    refine LinearIndependent.of_comp (messageSpace g h r D).subtype ?_
    refine linearIndependent_of_distinct_natDegree ?_ ?_
    · intro k; exact mul_ne_zero (hg_monic.pow _).ne_zero (Polynomial.monic_X_pow _).ne_zero
    · intro k₁ k₂ hdeg_eq; exact Subtype.ext (hdeg_inj hdeg_eq)
  let toCoeffs : messageSpace g h r D →ₗ[F] (Fin D → F) :=
    { toFun := fun f j ↦ f.1.coeff j.1
      map_add' := fun f₁ f₂ ↦ by ext j; simp
      map_smul' := fun c f ↦ by ext j; simp }
  have hinj_coeffs : Function.Injective toCoeffs := by
    rw [injective_iff_map_eq_zero]; intro f hf0; apply Subtype.ext; ext n
    by_cases hn : n < D
    · exact congrFun hf0 ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (mem_messageSpace.mp f.2).1 (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hn)))
  have : Module.Finite F (messageSpace g h r D) := Module.Finite.of_injective toCoeffs hinj_coeffs
  calc Grid.card = Fintype.card Grid := (Fintype.card_coe Grid).symm
    _ ≤ Module.finrank F (messageSpace g h r D) := hli.fintype_card_le_finrank

private lemma tendsto_nat_div_atTop (c : ℝ) :
    Filter.Tendsto (fun p : ℕ ↦ c / (p : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_secondHcard_div_pow {m a : ℕ} (ha : 0 < a) :
    Filter.Tendsto (fun p : ℕ ↦ (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) / (p : ℝ) ^ (m + 1))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1})
      (nhds ((1 : ℝ) / (a : ℝ))) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hpow_atTop : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (m + 1)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (Nat.succ_ne_zero m)).comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ (m + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow_atTop
  have h2 : Filter.Tendsto (fun p : ℕ ↦ ((1 : ℝ) - (1 : ℝ) / (p : ℝ) ^ (m + 1)) / (a : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / (a : ℝ))) := by
    have hsub : Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (p : ℝ) ^ (m + 1))
        Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub h1
    simpa using hsub.div_const (a : ℝ)
  refine (h2.mono_left inf_le_left).congr' ?_
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2)] with p hp _
  obtain ⟨hp_prime, hap⟩ := hp
  have hdvd : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
  have h1_le : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp_prime.pos
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hcast : (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) * (a : ℝ) = (p : ℝ) ^ (m + 1) - 1 := by
    have hm : (((p ^ (m + 1) - 1) / a * a : ℕ) : ℝ) = ((p ^ (m + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one] at hm; exact hm
  rw [eq_div_of_mul_eq ha_pos.ne' hcast]; field_simp [ha_pos.ne', (pow_pos hp_pos _).ne']

private lemma eventually_second_margins {m a : ℕ} (ha : 2 ≤ a)
    {r ρ r' ρ' : ℝ} (hr'r : r' < r) (hρ'ρ : ρ' < ρ) (D : ℕ → ℕ)
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) (nhds ρ)) :
    ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1},
      p.Prime ∧ a ∣ p - 1 ∧
      ρ' / (a : ℝ) + 1 / (p : ℝ) ≤ (D p : ℝ) / (p : ℝ) ^ (m ^ 2 + 2 * m + 1) ∧
      r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ) ≤
        r * ((((p ^ (m + 1) - 1) / a : ℕ) : ℝ) / (p : ℝ) ^ (m + 1)) := by
  let filt := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}
  let γ : ℝ := (1 : ℝ) / (a : ℝ)
  have ha_pos_nat : 0 < a := Nat.lt_of_lt_of_le zero_lt_two ha
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos_nat
  have hH_lim := tendsto_secondHcard_div_pow (m := m) ha_pos_nat
  have hN_lim : Filter.Tendsto (fun p : ℕ ↦
      ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ) / (p : ℝ) ^ (m ^ 2 + 2 * m + 1))
      filt (nhds γ) := by
    refine hH_lim.congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2)] with p hp2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_two hp2)
    rw [Nat.cast_mul, Nat.cast_pow, show m ^ 2 + 2 * m + 1 = m * (m + 1) + (m + 1) by ring, pow_add]
    field_simp [(pow_pos hp_pos _).ne']; ring
  have hD_pow_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / (p : ℝ) ^ (m ^ 2 + 2 * m + 1)) filt (nhds (ρ * γ)) := by
    refine (hD_lim.mul hN_lim).congr' ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
      Filter.mem_inf_of_left (Filter.eventually_ge_atTop (a + 2))] with p hp _
    obtain ⟨hp_prime, hap⟩ := hp
    have hdvd : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
    have hH_pos : 0 < (p ^ (m + 1) - 1) / a := by
      refine Nat.div_pos (Nat.le_of_dvd ?_ hdvd) ha_pos_nat
      have hpm1 : p ≤ p ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) p
      have hp2 : 2 ≤ p := hp_prime.two_le; omega
    have hden_ne : (((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (pow_pos hp_prime.pos _) hH_pos).ne'
    exact div_mul_div_cancel₀ hden_ne
  have hGlobal_ev : ∀ᶠ p : ℕ in filt,
      ρ' / (a : ℝ) + 1 / (p : ℝ) ≤ (D p : ℝ) / (p : ℝ) ^ (m ^ 2 + 2 * m + 1) := by
    have hlim_g : Filter.Tendsto (fun p : ℕ ↦ ρ' / (a : ℝ) + 1 / (p : ℝ))
        filt (nhds (ρ' / (a : ℝ))) := by
      simpa using tendsto_const_nhds.add ((tendsto_nat_div_atTop 1).mono_left inf_le_left)
    have hlt : ρ' / (a : ℝ) < ρ * γ := by
      dsimp only [γ]; rw [mul_one_div]; exact div_lt_div_of_pos_right hρ'ρ ha_pos
    let mid := (ρ' / (a : ℝ) + ρ * γ) / 2
    have hlt1 : ρ' / (a : ℝ) < mid := by dsimp only [mid]; linarith
    have hlt2 : mid < ρ * γ := by dsimp only [mid]; linarith
    exact ((hlim_g.eventually (gt_mem_nhds hlt1)).and
      (hD_pow_lim.eventually (lt_mem_nhds hlt2))).mono fun _ ⟨h1, h2⟩ ↦ le_of_lt (lt_trans h1 h2)
  have hLocal_ev : ∀ᶠ p : ℕ in filt,
      r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ) ≤
        r * ((((p ^ (m + 1) - 1) / a : ℕ) : ℝ) / (p : ℝ) ^ (m + 1)) := by
    have hlim_l : Filter.Tendsto
        (fun p : ℕ ↦ r' / (a : ℝ) + ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ))
        filt (nhds (r' / (a : ℝ))) := by
      have h0 : Filter.Tendsto (fun p : ℕ ↦ ((m ^ 2 - m + 1 : ℕ) : ℝ) / (p : ℝ))
          filt (nhds 0) :=
        (tendsto_nat_div_atTop ((m ^ 2 - m + 1 : ℕ) : ℝ)).mono_left inf_le_left
      convert tendsto_const_nhds.add h0 using 2; ring
    have hlim_r : Filter.Tendsto
        (fun p : ℕ ↦ r * ((((p ^ (m + 1) - 1) / a : ℕ) : ℝ) / (p : ℝ) ^ (m + 1)))
        filt (nhds (r * ((1 : ℝ) / (a : ℝ)))) := tendsto_const_nhds.mul hH_lim
    have hlt : r' / (a : ℝ) < r * ((1 : ℝ) / (a : ℝ)) := by
      rw [mul_one_div]; exact div_lt_div_of_pos_right hr'r ha_pos
    let mid := (r' / (a : ℝ) + r * ((1 : ℝ) / (a : ℝ))) / 2
    have hlt1 : r' / (a : ℝ) < mid := by dsimp only [mid]; linarith
    have hlt2 : mid < r * ((1 : ℝ) / (a : ℝ)) := by dsimp only [mid]; linarith
    exact ((hlim_l.eventually (gt_mem_nhds hlt1)).and
      (hlim_r.eventually (lt_mem_nhds hlt2))).mono fun _ ⟨h1, h2⟩ ↦ le_of_lt (lt_trans h1 h2)
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    hGlobal_ev, hLocal_ev] with p ⟨hp, hap⟩ hG hL
  exact ⟨hp, hap, hG, hL⟩

private lemma liminf_mul_const_le {α : Type*} {f : Filter α} (g : α → ℝ≥0∞)
    {c d : ℝ≥0∞} (hc_top : c ≠ ⊤) (hd0 : d ≠ 0) (hd_top : d ≠ ⊤) (hc : c ≤ Filter.liminf g f) :
    c * d ≤ Filter.liminf (fun x ↦ g x * d) f := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hc0 : c = 0
  · simp [hc0]
  · obtain ⟨δ, hδ0, hδ_lt⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ * d ≤ (ε : ℝ≥0∞) := by
      refine ⟨min ((ε : ℝ≥0∞) / d) 1,
        lt_min (ENNReal.div_pos (by positivity) hd_top) zero_lt_one, ?_⟩
      calc min ((ε : ℝ≥0∞) / d) 1 * d ≤ ((ε : ℝ≥0∞) / d) * d :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le
        _ = (ε : ℝ≥0∞) := ENNReal.div_mul_cancel hd0 hd_top
    have hc_sub : c - δ < Filter.liminf g f :=
      lt_of_lt_of_le (ENNReal.sub_lt_self hc_top hc0 hδ0.ne') hc
    have hev : ∀ᶠ x in f, (c - δ) * d ≤ g x * d :=
      (Filter.eventually_lt_of_lt_liminf hc_sub).mono fun x hx ↦
        mul_le_mul_of_nonneg_right hx.le zero_le
    calc c * d ≤ ((c - δ) + δ) * d := mul_le_mul_of_nonneg_right le_tsub_add zero_le
      _ = (c - δ) * d + δ * d := add_mul _ _ _
      _ ≤ Filter.liminf (fun x ↦ g x * d) f + (ε : ℝ≥0∞) :=
          add_le_add (Filter.le_liminf_of_le (h := hev)) hδ_lt

/-- Asymptotic `liminf` lower bound on the rate of the second instantiation (Theorem 5.4, item 3):
along primes `p ≡ 1 [MOD a]`,
`liminf_{p → ∞} dim(W_{r, D(p)}) / (p^{m(m+1)} * ((p^{m+1} - 1) / a))` is at least
`γ^{2m} * r * (r^{2m+1} - max(0, r - ρ)^{2m+1}) / (2m+1)!` where `γ = 1 / a`. -/
theorem liminf_rate_second_ge {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hρ0 : 0 < ρ)
    (F : ∀ p : ℕ, [Fact p.Prime] → Type*)
    [∀ (p : ℕ) [Fact p.Prime], Field (F p)]
    [∀ (p : ℕ) [Fact p.Prime], CharP (F p) p]
    (D : ℕ → ℕ)
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) (nhds ρ)) :
    ENNReal.ofReal
      (((1 : ℝ) / (a : ℝ)) ^ (2 * m) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) ≤
      Filter.liminf (fun p : ℕ ↦
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          ENNReal.ofReal
            ((Module.finrank (F p) (messageSpace (X ^ (p ^ m) - X : (F p)[X])
              (X ^ ((p ^ (m + 1) - 1) / a) : (F p)[X]) r (D p)) : ℝ) /
              ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
        else 0)
        (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) := by
  classical
  let filt := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}
  let γ : ℝ := (1 : ℝ) / (a : ℝ)
  have hm_pos : 1 ≤ m := Nat.le_of_lt hm
  have ha_pos_nat : 0 < a := Nat.lt_of_lt_of_le zero_lt_two ha
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos_nat
  have hγ_pos : 0 < γ := div_pos zero_lt_one ha_pos
  have hγ_le1 : γ ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_of_lt ha_pos_nat) ha_pos.le
  let rateFn : ℕ → ℝ≥0∞ := fun p ↦
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      ENNReal.ofReal
        ((Module.finrank (F p) (messageSpace (X ^ (p ^ m) - X : (F p)[X])
          (X ^ ((p ^ (m + 1) - 1) / a) : (F p)[X]) r (D p)) : ℝ) /
          ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
    else 0
  have hshrunk : ∀ {r' ρ' : ℝ}, 0 < r' → r' < r → 0 < ρ' → ρ' < ρ →
      ENNReal.ofReal ((volume (secondPolytope m r' ρ' γ)).toReal * (a : ℝ)) ≤
        Filter.liminf rateFn filt := by
    intro r' ρ' hr'0 hr'r hρ'0 hρ'ρ
    have hr'1 : r' ≤ 1 := le_trans hr'r.le hr1
    have hr'γ1 : r' * γ ≤ 1 := by
      calc r' * γ ≤ 1 * 1 := mul_le_mul hr'1 hγ_le1 hγ_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hfin_ev : ∀ᶠ p : ℕ in filt, ENNReal.ofReal
        (((secondGridCard m p r' ρ' γ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))) * (a : ℝ)) ≤
          rateFn p := by
      filter_upwards [eventually_second_margins ha hr'r hρ'ρ D hD_lim]
        with p ⟨hp_prime, hap, hG, hL⟩
      dsimp only [rateFn]; simp only [hp_prime, ↓reduceDIte]
      let _ : Fact p.Prime := ⟨hp_prime⟩
      have hdvd : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
      have hH_gt : p ^ m < (p ^ (m + 1) - 1) / a := by
        have hlt := pow_lt_card_secondSubgroupH p m a hm_pos ha_pos_nat hap
        rwa [card_secondSubgroupH p m a hm_pos hap] at hlt
      have hrank := finrank_messageSpace_second_ge (F := F p) hp_prime hm ha
        hH_gt (Nat.div_dvd_of_dvd hdvd) hr'r.le hG hL
      rw [← secondGridCard_eq] at hrank; refine ENNReal.ofReal_le_ofReal ?_
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
      have hH_pos : 0 < (p ^ (m + 1) - 1) / a := lt_trans (pow_pos hp_prime.pos m) hH_gt
      have hden_pos : (0 : ℝ) < ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (pow_pos hp_prime.pos _) hH_pos
      have hH_le_pow : (((p ^ (m + 1) - 1) / a : ℕ) : ℝ) * (a : ℝ) ≤ (p : ℝ) ^ (m + 1) := by
        have hmul : (((p ^ (m + 1) - 1) / a * a : ℕ) : ℝ) ≤ ((p ^ (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast le_trans (Nat.div_mul_le_self _ a) (Nat.sub_le _ 1)
        simpa [Nat.cast_mul, Nat.cast_pow] using hmul
      have hden_mul_a :
          ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ) * (a : ℝ) ≤
            (p : ℝ) ^ (m ^ 2 + 2 * m + 1) := by
        rw [Nat.cast_mul, Nat.cast_pow,
          show m ^ 2 + 2 * m + 1 = m * (m + 1) + (m + 1) by ring,
          pow_add (p : ℝ) (m * (m + 1)) (m + 1), mul_assoc]
        exact mul_le_mul_of_nonneg_left hH_le_pow (pow_nonneg hp_pos.le _)
      have hgrid_le : (secondGridCard m p r' ρ' γ : ℝ) ≤ (Module.finrank (F p)
          (messageSpace (X ^ (p ^ m) - X : (F p)[X])
            (X ^ ((p ^ (m + 1) - 1) / a) : (F p)[X]) r (D p)) : ℝ) := by exact_mod_cast hrank
      calc ((secondGridCard m p r' ρ' γ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))) * (a : ℝ)
          ≤ ((Module.finrank (F p) _ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))) * (a : ℝ) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hgrid_le (pow_nonneg hp_pos.le _)) ha_pos.le
        _ ≤ (Module.finrank (F p) _ : ℝ) /
              ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hp_pos _) hden_pos]
            calc (Module.finrank (F p) _ : ℝ) * (a : ℝ) *
                  ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ)
                = (Module.finrank (F p) _ : ℝ) *
                    (((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ) * (a : ℝ)) := by
                  ring
              _ ≤ (Module.finrank (F p) _ : ℝ) * (p : ℝ) ^ (m ^ 2 + 2 * m + 1) :=
                  mul_le_mul_of_nonneg_left hden_mul_a (Nat.cast_nonneg _)
    have hgrid_lim : ENNReal.ofReal ((volume (secondPolytope m r' ρ' γ)).toReal) ≤
        Filter.liminf (fun p : ℕ ↦
          ENNReal.ofReal ((secondGridCard m p r' ρ' γ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))))
          Filter.atTop := by
      simp_rw [secondGridCard_eq]
      exact liminf_gridCard_secondPolytope_ge (m := m) hm_pos hr'1 hr'γ1
    have hgrid_filt : ENNReal.ofReal ((volume (secondPolytope m r' ρ' γ)).toReal) ≤
        Filter.liminf (fun p : ℕ ↦
          ENNReal.ofReal ((secondGridCard m p r' ρ' γ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))))
          filt := le_trans hgrid_lim (Filter.liminf_le_liminf_of_le inf_le_left)
    have hgrid_mul_a : ENNReal.ofReal ((volume (secondPolytope m r' ρ' γ)).toReal * (a : ℝ)) ≤
        Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal
          (((secondGridCard m p r' ρ' γ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))) * (a : ℝ)))
          filt := by
      have hmul_eq : (fun p : ℕ ↦ ENNReal.ofReal
          (((secondGridCard m p r' ρ' γ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))) * (a : ℝ))) =
          (fun p : ℕ ↦
            ENNReal.ofReal ((secondGridCard m p r' ρ' γ : ℝ) / ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))) *
              ENNReal.ofReal (a : ℝ)) := by
        funext p
        exact ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg p) _))
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hmul_eq]
      exact liminf_mul_const_le _ ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ha_pos).ne'
        ENNReal.ofReal_ne_top hgrid_filt
    exact le_trans hgrid_mul_a (Filter.liminf_le_liminf hfin_ev)
  let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by
    dsimp only [seq]
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hseq_lt1 : ∀ n : ℕ, seq n < 1 := fun n ↦ by
    dsimp only [seq]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by linarith)
    linarith
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa [seq] using tendsto_const_nhds.sub h0
  let B : ℕ → ℝ := fun n ↦ γ ^ (2 * m + 1) * (r * seq n) *
    ((r * seq n) ^ (2 * m + 1) - (max 0 (r * seq n - ρ * seq n)) ^ (2 * m + 1)) /
      ((2 * m + 1).factorial : ℝ) * (a : ℝ)
  have hB_le : ∀ n : ℕ, ENNReal.ofReal (B n) ≤ Filter.liminf rateFn filt := fun n ↦ by
    have hr'0 : 0 < r * seq n := mul_pos hr0 (hseq_pos n)
    have hr'r : r * seq n < r := mul_lt_of_lt_one_right hr0 (hseq_lt1 n)
    have hρ'0 : 0 < ρ * seq n := mul_pos hρ0 (hseq_pos n)
    have hρ'ρ : ρ * seq n < ρ := mul_lt_of_lt_one_right hρ0 (hseq_lt1 n)
    have hB_eq : B n = (volume (secondPolytope m (r * seq n) (ρ * seq n) γ)).toReal * (a : ℝ) := by
      rw [volume_secondPolytope_toReal m hr'0 hρ'0 hγ_pos]
    rw [hB_eq]; exact hshrunk hr'0 hr'r hρ'0 hρ'ρ
  have hB_lim : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B n)) Filter.atTop
      (nhds (ENNReal.ofReal (γ ^ (2 * m) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hr_lim : Filter.Tendsto (fun n : ℕ ↦ r * seq n) Filter.atTop (nhds r) := by
      simpa using tendsto_const_nhds.mul hseq_lim
    have hρ_lim : Filter.Tendsto (fun n : ℕ ↦ ρ * seq n) Filter.atTop (nhds ρ) := by
      simpa using tendsto_const_nhds.mul hseq_lim
    have hsub_lim : Filter.Tendsto (fun n : ℕ ↦ max 0 (r * seq n - ρ * seq n)) Filter.atTop
        (nhds (max 0 (r - ρ))) :=
      (continuous_const.max continuous_id).continuousAt.tendsto.comp (hr_lim.sub hρ_lim)
    have hnum_lim : Filter.Tendsto B Filter.atTop
        (nhds (γ ^ (2 * m + 1) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
          ((2 * m + 1).factorial : ℝ) * (a : ℝ))) :=
      (((tendsto_const_nhds.mul hr_lim).mul
        ((hr_lim.pow (2 * m + 1)).sub (hsub_lim.pow (2 * m + 1)))).div_const _).mul_const _
    have htarget :
        γ ^ (2 * m + 1) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
          ((2 * m + 1).factorial : ℝ) * (a : ℝ) =
          γ ^ (2 * m) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
            ((2 * m + 1).factorial : ℝ) := by
      dsimp only [γ]; rw [pow_succ]; field_simp [ha_pos.ne']
    rwa [htarget] at hnum_lim
  exact le_of_tendsto' hB_lim hB_le

/-- Eventually along primes `p ≡ 1 [MOD a]`, the message space of the second instantiation is
nonzero (`1 ≤ Module.finrank`). -/
theorem eventually_one_le_finrank_messageSpace_second {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a)
    {r ρ : ℝ} (hr0 : 0 < r) (hρ0 : 0 < ρ)
    (F : ∀ p : ℕ, [Fact p.Prime] → Type*)
    [∀ (p : ℕ) [Fact p.Prime], Field (F p)]
    [∀ (p : ℕ) [Fact p.Prime], CharP (F p) p]
    (D : ℕ → ℕ)
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a) : ℕ) : ℝ))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1}) (nhds ρ)) :
    ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ a ∣ p - 1},
      ∀ [Fact p.Prime], 1 ≤ Module.finrank (F p)
        (messageSpace (X ^ (p ^ m) - X : (F p)[X])
          (X ^ ((p ^ (m + 1) - 1) / a) : (F p)[X]) r (D p)) := by
  classical
  let γ : ℝ := (1 : ℝ) / (a : ℝ)
  have hm_pos : 1 ≤ m := Nat.le_of_lt hm
  have ha_pos_nat : 0 < a := Nat.lt_of_lt_of_le zero_lt_two ha
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos_nat
  have hγ_pos : 0 < γ := div_pos zero_lt_one ha_pos
  let r' := r / 2
  let ρ' := ρ / 2
  have hr'0 : 0 < r' := half_pos hr0
  have hρ'0 : 0 < ρ' := half_pos hρ0
  filter_upwards [eventually_second_margins ha (half_lt_self hr0) (half_lt_self hρ0) D hD_lim]
    with p ⟨hp_prime, hap, hG, hL⟩ _
  have hdvd : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
  have hH_gt : p ^ m < (p ^ (m + 1) - 1) / a := by
    have hlt := pow_lt_card_secondSubgroupH p m a hm_pos ha_pos_nat hap
    rwa [card_secondSubgroupH p m a hm_pos hap] at hlt
  have hrank := finrank_messageSpace_second_ge (F := F p) hp_prime hm ha
    hH_gt (Nat.div_dvd_of_dvd hdvd) (half_lt_self hr0).le hG hL
  have h0_mem :
      ((fun _ : Fin (m ^ 2 - m) ↦ (⟨0, hp_prime.pos⟩ : Fin p)),
       (fun _ : Fin (2 * m + 1) ↦ (⟨0, hp_prime.pos⟩ : Fin p)),
       (⟨0, pow_pos hp_prime.pos m⟩ : Fin (p ^ m))) ∈
        @Finset.filter _ (fun k : (Fin (m ^ 2 - m) → Fin p) ×
            (Fin (2 * m + 1) → Fin p) × Fin (p ^ m) ↦
          ((fun idx ↦ (k.2.1 idx : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
            secondPolytope m r' ρ' γ)
          (fun _ ↦ Classical.propDecidable _) Finset.univ := by
    rw [Finset.mem_filter, mem_secondPolytope_iff]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    refine ⟨Finset.mem_univ _, fun _ ↦ div_nonneg (Nat.cast_nonneg _) hp_pos.le,
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _), ?_, ?_, ?_⟩
    · simpa using hr'0
    · simpa using mul_pos hr'0 hγ_pos
    · simpa using mul_pos hρ'0 hγ_pos
  exact le_trans (Finset.card_pos.mpr ⟨_, h0_mem⟩) hrank

end SecondRateBound

end Papers.arxiv_2603_24788

end
