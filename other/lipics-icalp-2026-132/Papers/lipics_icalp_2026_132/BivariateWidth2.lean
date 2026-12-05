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

public import Papers.lipics_icalp_2026_132.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Width-2 ABPs for `∞-0` Bivariate Polynomials over `R⁺` (`§6`)

This module formalizes **Theorem 6** of `lipics-icalp-2026-132`: every `∞-0` bivariate
polynomial `f(x, y)` over `R⁺ = MinPlusNNReal` (i.e., every monomial in `f.support` has
coefficient `1 = 0_{R⁺}`, and the remaining coefficients are `0 = ∞_{R⁺}`) can be functionally
computed by a weakest width-2 ABP of size `O(degree(f))` (at most `3 * f.totalDegree + 1` layers
and `7 * f.totalDegree + 3` non-`∞` edges).

## Main definitions

* `IsZeroOnePoly`: predicate asserting every nonzero monomial coefficient of `P` is `1`.
* `staircaseABP`: explicit width-2 weakest ABP constructed from Pareto-minimal exponent pairs.

## Main results

* `thm6_bivariate_width2_abp`: **Theorem 6** — any `∞-0` bivariate polynomial `f` over `R⁺` is
  functionally computed by a weakest width-2 ABP with `layers ≤ 3 * f.totalDegree + 1` and
  `edgeCount ≤ 7 * f.totalDegree + 3`.
-/

public section

namespace Papers.lipics_icalp_2026_132

open MvPolynomial Finset

/-- A multivariate polynomial over `K` is `∞-0` (`IsZeroOnePoly`) if every monomial in its support
has coefficient `1` (`0` in min-plus arithmetic). -/
@[expose] def IsZeroOnePoly {σ K : Type*} [CommSemiring K] (P : MvPolynomial σ K) : Prop :=
  ∀ d ∈ P.support, P.coeff d = 1

theorem isZeroOnePoly_iff {σ K : Type*} [CommSemiring K] (P : MvPolynomial σ K) :
    IsZeroOnePoly P ↔ ∀ d : σ →₀ ℕ, P.coeff d = 0 ∨ P.coeff d = 1 := by
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · exact Or.inr (h d hd)
    · exact Or.inl (MvPolynomial.notMem_support_iff.mp hd)
  · intro h d hd
    exact (h d).resolve_left (MvPolynomial.mem_support_iff.mp hd)

private theorem minTropical_sum_le_mem {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {ι : Type*} (s : Finset ι) (f : ι → MinTropical R) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ f i := by
  classical
  have hdisj : ∑ j ∈ s, f j = f i + ∑ j ∈ s.erase i, f j :=
    (Finset.add_sum_erase s f hi).symm
  rw [hdisj]
  exact min_le_left _ _

private theorem minTropical_le_finset_sum {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {ι : Type*} (s : Finset ι) (f : ι → MinTropical R) (c : MinTropical R)
    (hc : ∀ i ∈ s, c ≤ f i) : c ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MinTropical.le_zero c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_min (hc a (Finset.mem_insert_self a s))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

private theorem one_le_pow_nnreal (x : MinPlusNNReal) (k : ℕ) : (1 : MinPlusNNReal) ≤ x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc (1 : MinPlusNNReal) = 1 * 1 := (mul_one 1).symm
      _ ≤ x ^ k * x := mul_le_mul' ih (one_le_of_nnreal x)

private theorem monomial_le_of_le_exps {d d' : Fin 2 →₀ ℕ}
    (h0 : d 0 ≤ d' 0) (h1 : d 1 ≤ d' 1) (x : Fin 2 → MinPlusNNReal) :
    x 0 ^ d 0 * x 1 ^ d 1 ≤ x 0 ^ d' 0 * x 1 ^ d' 1 := by
  have hpow0 : x 0 ^ d 0 ≤ x 0 ^ d' 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h0
    rw [hk, pow_add]
    calc x 0 ^ d 0 = x 0 ^ d 0 * 1 := (mul_one _).symm
      _ ≤ x 0 ^ d 0 * x 0 ^ k := mul_le_mul_right (one_le_pow_nnreal (x 0) k) _
  have hpow1 : x 1 ^ d 1 ≤ x 1 ^ d' 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
    rw [hk, pow_add]
    calc x 1 ^ d 1 = x 1 ^ d 1 * 1 := (mul_one _).symm
      _ ≤ x 1 ^ d 1 * x 1 ^ k := mul_le_mul_right (one_le_pow_nnreal (x 1) k) _
  exact mul_le_mul' hpow0 hpow1

private theorem eval_monomial_one (d : Fin 2 →₀ ℕ) (x : Fin 2 → MinPlusNNReal) :
    MvPolynomial.eval x (monomial d (1 : MinPlusNNReal)) = x 0 ^ d 0 * x 1 ^ d 1 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  rw [Finset.prod_subset (Finset.subset_univ d.support) (fun i _ hi => by
    have : d i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [this, pow_zero])]
  exact Fin.prod_univ_two fun i => x i ^ d i

private def pairRevLe (p q : ℕ × ℕ) : Prop :=
  q.1 < p.1 ∨ (q.1 = p.1 ∧ p.2 ≤ q.2)

private instance : DecidableRel pairRevLe := fun p q => by
  unfold pairRevLe
  infer_instance

private instance : IsTrans (ℕ × ℕ) pairRevLe where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_trans h2 h4⟩

private instance : Std.Antisymm pairRevLe where
  antisymm a b hab hba := by
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · omega
    · omega
    · omega
    · ext <;> dsimp only <;> omega

private instance : Std.Total pairRevLe where
  total a b := by
    rcases lt_trichotomy b.1 a.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total a.2 b.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)

private theorem pareto_extract (P : MvPolynomial (Fin 2) MinPlusNNReal)
    (hP : IsZeroOnePoly P) :
    ∃ L : List (ℕ × ℕ),
      (∀ i j : Fin L.length, i < j → L[j.val].1 < L[i.val].1 ∧ L[i.val].2 < L[j.val].2) ∧
      (∀ p ∈ L, p.1 + p.2 ≤ P.totalDegree) ∧
      (∀ x : Fin 2 → MinPlusNNReal,
        MvPolynomial.eval x P = (L.map fun p => x 0 ^ p.1 * x 1 ^ p.2).sum) := by
  classical
  let pareto : Finset (Fin 2 →₀ ℕ) := P.support.filter fun d =>
    ∀ d' ∈ P.support, d' ≠ d → ¬ (d' 0 ≤ d 0 ∧ d' 1 ≤ d 1)
  have h_min_dom : ∀ d ∈ P.support, ∃ m ∈ pareto, m 0 ≤ d 0 ∧ m 1 ≤ d 1 := by
    intro d hd
    have H : ∀ s : ℕ, ∀ d ∈ P.support, d 0 + d 1 ≤ s →
        ∃ m ∈ P.support, (m 0 ≤ d 0 ∧ m 1 ≤ d 1) ∧
          ∀ m' ∈ P.support, m' ≠ m → ¬ (m' 0 ≤ m 0 ∧ m' 1 ≤ m 1) := by
      intro s
      induction s with
      | zero =>
        intro d hd hs
        refine ⟨d, hd, ⟨le_rfl, le_rfl⟩, fun m' hm' hne ⟨h0, h1⟩ => hne ?_⟩
        ext i
        fin_cases i
        · change m' 0 = d 0; omega
        · change m' 1 = d 1; omega
      | succ s ih =>
        intro d hd hs
        by_cases hmin : ∀ m' ∈ P.support, m' ≠ d → ¬ (m' 0 ≤ d 0 ∧ m' 1 ≤ d 1)
        · exact ⟨d, hd, ⟨le_rfl, le_rfl⟩, hmin⟩
        · push Not at hmin
          obtain ⟨d', hd', hne', h0, h1⟩ := hmin
          have hsum_lt : d' 0 + d' 1 < d 0 + d 1 := by
            have heq_lt : d' 0 < d 0 ∨ d' 1 < d 1 := by
              by_contra! hge
              apply hne'
              ext i
              fin_cases i
              · change d' 0 = d 0; omega
              · change d' 1 = d 1; omega
            omega
          obtain ⟨m, hm, hm_le, hm_min⟩ := ih d' hd' (by omega)
          exact ⟨m, hm, ⟨hm_le.1.trans h0, hm_le.2.trans h1⟩, hm_min⟩
    obtain ⟨m, hm, hm_le, hm_min⟩ := H (d 0 + d 1) d hd le_rfl
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hm_min⟩, hm_le⟩
  let S : Finset (ℕ × ℕ) := pareto.image fun d => (d 0, d 1)
  let L := S.sort pairRevLe
  refine ⟨L, ?_, ?_, ?_⟩
  · have hnodup : L.Nodup := S.sort_nodup pairRevLe
    have hsorted : L.Pairwise pairRevLe := S.pairwise_sort pairRevLe
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hp_in_S : L[i.val] ∈ S := (Finset.mem_sort pairRevLe).mp (List.getElem_mem _)
    have hq_in_S : L[j.val] ∈ S := (Finset.mem_sort pairRevLe).mp (List.getElem_mem _)
    obtain ⟨di, hdi, hdi_eq⟩ := Finset.mem_image.mp hp_in_S
    obtain ⟨dj, hdj, hdj_eq⟩ := Finset.mem_image.mp hq_in_S
    have hne_idx : L[i.val] ≠ L[j.val] := fun h => by
      have := hnodup.getElem_inj_iff.mp h
      omega
    have hne_d : di ≠ dj := fun h => hne_idx (by rw [← hdi_eq, ← hdj_eq, h])
    have hqp_rel : pairRevLe L[i.val] L[j.val] :=
      (List.pairwise_iff_getElem.mp hsorted) i.val j.val i.isLt j.isLt hij_val
    have hqp : L[j.val].1 ≤ L[i.val].1 := by
      rcases hqp_rel with h1 | ⟨h1, _⟩ <;> omega
    have hmin_i := (Finset.mem_filter.mp hdi).2
    have hmin_j := (Finset.mem_filter.mp hdj).2
    have h_not_j_le_i : ¬ (dj 0 ≤ di 0 ∧ dj 1 ≤ di 1) :=
      hmin_i dj (Finset.mem_filter.mp hdj).1 hne_d.symm
    have h_not_i_le_j : ¬ (di 0 ≤ dj 0 ∧ di 1 ≤ dj 1) :=
      hmin_j di (Finset.mem_filter.mp hdi).1 hne_d
    have hle0 : dj 0 ≤ di 0 := by rw [← hdj_eq, ← hdi_eq] at hqp; exact hqp
    have hlt0 : dj 0 < di 0 := by
      by_contra! hge
      exact h_not_i_le_j ⟨by omega, by by_contra! hlt; exact h_not_j_le_i ⟨by omega, by omega⟩⟩
    have hlt1 : di 1 < dj 1 := by omega
    rw [← hdi_eq, ← hdj_eq]
    exact ⟨hlt0, hlt1⟩
  · intro p hp
    have hpS : p ∈ S := (Finset.mem_sort pairRevLe).mp hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hpS
    have hd_supp : d ∈ P.support := (Finset.mem_filter.mp hd).1
    have hdeg := MvPolynomial.le_totalDegree hd_supp
    have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by
      simp only [Finsupp.sum]
      rw [Finset.sum_subset (Finset.subset_univ d.support) (fun i _ hi => by
        simpa [Finsupp.notMem_support_iff] using hi), Fin.sum_univ_two]
    omega
  · intro x
    have hP_eq_sum : MvPolynomial.eval x P =
        ∑ d ∈ P.support, x 0 ^ d 0 * x 1 ^ d 1 := by
      conv_lhs => rw [P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hP d hd, eval_monomial_one]
    rw [hP_eq_sum]
    have hpareto_sum :
        (∑ d ∈ P.support, x 0 ^ d 0 * x 1 ^ d 1) =
          ∑ d ∈ pareto, x 0 ^ d 0 * x 1 ^ d 1 := by
      apply le_antisymm
      · refine minTropical_le_finset_sum pareto _ _ fun m hm => ?_
        exact minTropical_sum_le_mem P.support _ (Finset.filter_subset _ _ hm)
      · refine minTropical_le_finset_sum P.support _ _ fun d hd => ?_
        obtain ⟨m, hm, hm0, hm1⟩ := h_min_dom d hd
        exact (minTropical_sum_le_mem pareto (fun d => x 0 ^ d 0 * x 1 ^ d 1) hm).trans
          (monomial_le_of_le_exps hm0 hm1 x)
    rw [hpareto_sum]
    have hinj : Function.Injective (fun d : Fin 2 →₀ ℕ => (d 0, d 1)) := by
      intro d₁ d₂ h
      ext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have hS_sum :
        (∑ d ∈ pareto, x 0 ^ d 0 * x 1 ^ d 1) = ∑ p ∈ S, x 0 ^ p.1 * x 1 ^ p.2 := by
      symm
      exact Finset.sum_image fun _ _ _ _ h => hinj h
    rw [hS_sum, Finset.sum, ← Finset.sort_eq S pairRevLe]
    rfl

/-! ### Algebraic 2×2 staircase-bridge matrix product -/

private def diagY {K : Type*} [CommSemiring K] : Matrix (Fin 2) (Fin 2) (WeakestLabel K 2) :=
  Matrix.of ![![.var 1, .const 0], ![.const 0, .const 1]]

private def diagX {K : Type*} [CommSemiring K] : Matrix (Fin 2) (Fin 2) (WeakestLabel K 2) :=
  Matrix.of ![![.const 1, .const 0], ![.const 0, .var 0]]

private def bridgeM {K : Type*} [CommSemiring K] : Matrix (Fin 2) (Fin 2) (WeakestLabel K 2) :=
  Matrix.of ![![.const 1, .const 1], ![.const 0, .const 1]]

private def evalMat {K : Type*} (x : Fin 2 → K)
    (M : Matrix (Fin 2) (Fin 2) (WeakestLabel K 2)) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun u v => (M u v).eval x

private theorem evalMat_diagY {K : Type*} [CommSemiring K] (x : Fin 2 → K) :
    evalMat x (diagY (K := K)) = Matrix.of ![![x 1, 0], ![0, 1]] := by
  ext u v; fin_cases u <;> fin_cases v <;> simp [evalMat, diagY]

private theorem evalMat_diagX {K : Type*} [CommSemiring K] (x : Fin 2 → K) :
    evalMat x (diagX (K := K)) = Matrix.of ![![1, 0], ![0, x 0]] := by
  ext u v; fin_cases u <;> fin_cases v <;> simp [evalMat, diagX]

private theorem evalMat_bridgeM {K : Type*} [CommSemiring K] (x : Fin 2 → K) :
    evalMat x (bridgeM (K := K)) = Matrix.of ![![1, 1], ![0, 1]] := by
  ext u v; fin_cases u <;> fin_cases v <;> simp [evalMat, bridgeM]

private theorem row0_mul_evalMat_diagY {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    (M * evalMat x diagY) 0 0 = M 0 0 * x 1 ∧
    (M * evalMat x diagY) 0 1 = M 0 1 := by
  rw [evalMat_diagY]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem row0_mul_evalMat_diagX {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    (M * evalMat x diagX) 0 0 = M 0 0 ∧
    (M * evalMat x diagX) 0 1 = M 0 1 * x 0 := by
  rw [evalMat_diagX]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem row0_mul_evalMat_bridgeM {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    (M * evalMat x bridgeM) 0 0 = M 0 0 ∧
    (M * evalMat x bridgeM) 0 1 = M 0 0 + M 0 1 := by
  rw [evalMat_bridgeM]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem row0_mul_prod_diagY {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) (k : ℕ) :
    (M * ((List.replicate k (diagY (K := K))).map (evalMat x)).prod) 0 0 = M 0 0 * x 1 ^ k ∧
    (M * ((List.replicate k (diagY (K := K))).map (evalMat x)).prod) 0 1 = M 0 1 := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    obtain ⟨h0, h1⟩ := ih (M * evalMat x diagY)
    obtain ⟨hm0, hm1⟩ := row0_mul_evalMat_diagY M x
    rw [hm0] at h0
    rw [hm1] at h1
    refine ⟨?_, h1⟩
    rw [h0, pow_succ', mul_assoc]

private theorem row0_mul_prod_diagX {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) (k : ℕ) :
    (M * ((List.replicate k (diagX (K := K))).map (evalMat x)).prod) 0 0 = M 0 0 ∧
    (M * ((List.replicate k (diagX (K := K))).map (evalMat x)).prod) 0 1 = M 0 1 * x 0 ^ k := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    obtain ⟨h0, h1⟩ := ih (M * evalMat x diagX)
    obtain ⟨hm0, hm1⟩ := row0_mul_evalMat_diagX M x
    rw [hm0] at h0
    rw [hm1] at h1
    refine ⟨h0, ?_⟩
    rw [h1, pow_succ', mul_assoc]

private theorem edgeNonZeroCount_diagY (K : Type*) [CommSemiring K] [DecidableEq K] :
    (∑ u : Fin 2, ∑ v : Fin 2,
      if (diagY (K := K) u v = .const 0) then 0 else 1) ≤ 2 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [diagY, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    reduceCtorEq, ↓reduceIte]
  rcases eq_or_ne (1 : K) 0 with h10 | h10 <;> simp [h10]

private theorem edgeNonZeroCount_diagX (K : Type*) [CommSemiring K] [DecidableEq K] :
    (∑ u : Fin 2, ∑ v : Fin 2,
      if (diagX (K := K) u v = .const 0) then 0 else 1) ≤ 2 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [diagX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    reduceCtorEq, ↓reduceIte]
  rcases eq_or_ne (1 : K) 0 with h10 | h10 <;> simp [h10]

private theorem edgeNonZeroCount_bridgeM (K : Type*) [CommSemiring K] [DecidableEq K] :
    (∑ u : Fin 2, ∑ v : Fin 2,
      if (bridgeM (K := K) u v = .const 0) then 0 else 1) ≤ 3 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [bridgeM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases eq_or_ne (1 : K) 0 with h10 | h10 <;> simp [h10]

private noncomputable def staircaseEdgeCost {K : Type*} [CommSemiring K]
    (L : List (Matrix (Fin 2) (Fin 2) (WeakestLabel K 2))) : ℕ := by
  classical
  exact (L.map fun M => ∑ u : Fin 2, ∑ v : Fin 2, if M u v = .const 0 then 0 else 1).sum

private theorem staircaseEdgeCost_append {K : Type*} [CommSemiring K]
    (L₁ L₂ : List (Matrix (Fin 2) (Fin 2) (WeakestLabel K 2))) :
    staircaseEdgeCost (L₁ ++ L₂) = staircaseEdgeCost L₁ + staircaseEdgeCost L₂ := by
  classical
  simp [staircaseEdgeCost, List.map_append, List.sum_append]

private theorem staircaseEdgeCost_replicate_diagY {K : Type*} [CommSemiring K] (k : ℕ) :
    staircaseEdgeCost (List.replicate k (diagY (K := K))) ≤ 2 * k := by
  classical
  induction k with
  | zero => simp [staircaseEdgeCost]
  | succ k ih =>
    rw [List.replicate_succ, staircaseEdgeCost, List.map_cons, List.sum_cons]
    have h1 := edgeNonZeroCount_diagY K
    change (∑ u : Fin 2, ∑ v : Fin 2, if diagY (K := K) u v = .const 0 then 0 else 1) +
      staircaseEdgeCost (List.replicate k (diagY (K := K))) ≤ 2 * (k + 1)
    omega

private theorem staircaseEdgeCost_replicate_diagX {K : Type*} [CommSemiring K] (k : ℕ) :
    staircaseEdgeCost (List.replicate k (diagX (K := K))) ≤ 2 * k := by
  classical
  induction k with
  | zero => simp [staircaseEdgeCost]
  | succ k ih =>
    rw [List.replicate_succ, staircaseEdgeCost, List.map_cons, List.sum_cons]
    have h1 := edgeNonZeroCount_diagX K
    change (∑ u : Fin 2, ∑ v : Fin 2, if diagX (K := K) u v = .const 0 then 0 else 1) +
      staircaseEdgeCost (List.replicate k (diagX (K := K))) ≤ 2 * (k + 1)
    omega

private theorem staircaseEdgeCost_bridgeM {K : Type*} [CommSemiring K] :
    staircaseEdgeCost [bridgeM (K := K)] ≤ 3 := by
  classical
  simpa [staircaseEdgeCost] using edgeNonZeroCount_bridgeM K

private noncomputable def staircaseLoop {K : Type*} [CommSemiring K] :
    ℕ × ℕ → List (ℕ × ℕ) → List (Matrix (Fin 2) (Fin 2) (WeakestLabel K 2))
  | (_, _), [] => []
  | (aprev, bprev), (a, b) :: rest =>
      List.replicate (b - bprev) diagY ++ List.replicate (aprev - a) diagX ++ [bridgeM] ++
        staircaseLoop (a, b) rest

private noncomputable def staircaseMatrices {K : Type*} [CommSemiring K] :
    List (ℕ × ℕ) → List (Matrix (Fin 2) (Fin 2) (WeakestLabel K 2))
  | [] => []
  | (a₀, b₀) :: rest =>
      let alast := match rest.getLast? with | none => a₀ | some q => q.1
      List.replicate b₀ diagY ++ [bridgeM] ++ staircaseLoop (a₀, b₀) rest ++
        List.replicate alast diagX

private theorem staircaseLoop_spec {K : Type*} [CommSemiring K]
    (rest : List (ℕ × ℕ)) (aprev bprev : ℕ)
    (hchain : List.IsChain (fun p q : ℕ × ℕ => q.1 < p.1 ∧ p.2 < q.2) ((aprev, bprev) :: rest)) :
    let alast := match rest.getLast? with | none => aprev | some q => q.1
    let blast := match rest.getLast? with | none => bprev | some q => q.2
    alast ≤ aprev ∧
    bprev ≤ blast ∧
    (staircaseLoop (K := K) (aprev, bprev) rest).length =
      (aprev - alast) + (blast - bprev) + rest.length ∧
    staircaseEdgeCost (staircaseLoop (K := K) (aprev, bprev) rest) ≤
      2 * (aprev - alast) + 2 * (blast - bprev) + 3 * rest.length ∧
    ∀ (x : Fin 2 → K) (M : Matrix (Fin 2) (Fin 2) K)
      (S : List (ℕ × ℕ)) (_hS_le : ∀ p ∈ S, aprev ≤ p.1),
      M 0 0 = x 1 ^ bprev →
      M 0 1 = (S.map fun p => x 0 ^ (p.1 - aprev) * x 1 ^ p.2).sum →
      let M' := M * ((staircaseLoop (K := K) (aprev, bprev) rest).map (evalMat x)).prod
      M' 0 0 = x 1 ^ blast ∧
      M' 0 1 = ((S ++ rest).map fun p => x 0 ^ (p.1 - alast) * x 1 ^ p.2).sum := by
  induction rest generalizing aprev bprev with
  | nil =>
    refine ⟨le_rfl, le_rfl, by simp [staircaseLoop], by simp [staircaseLoop, staircaseEdgeCost],
      fun x M S _ h00 h01 => by simpa [staircaseLoop] using And.intro h00 h01⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hp : a < aprev ∧ bprev < b := (List.isChain_cons_cons.mp hchain).1
    have hchain_tail :
        List.IsChain (fun p q : ℕ × ℕ => q.1 < p.1 ∧ p.2 < q.2) ((a, b) :: rest) :=
      (List.isChain_cons_cons.mp hchain).2
    obtain ⟨ih_ale, ih_ble, ih_len, ih_cost, ih_eval⟩ := ih a b hchain_tail
    have hlast_eq : (match ((a, b) :: rest).getLast? with | none => aprev | some q => q.1) =
        (match rest.getLast? with | none => a | some q => q.1) := by
      cases rest <;> simp [List.getLast?_cons]
    have hlast_eq2 : (match ((a, b) :: rest).getLast? with | none => bprev | some q => q.2) =
        (match rest.getLast? with | none => b | some q => q.2) := by
      cases rest <;> simp [List.getLast?_cons]
    dsimp only at ih_ale ih_ble ih_len ih_cost ih_eval
    rw [hlast_eq, hlast_eq2]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · simp only [staircaseLoop, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
    · rw [staircaseLoop, staircaseEdgeCost_append, staircaseEdgeCost_append,
        staircaseEdgeCost_append]
      have hcy := staircaseEdgeCost_replicate_diagY (K := K) (b - bprev)
      have hcx := staircaseEdgeCost_replicate_diagX (K := K) (aprev - a)
      have hcb := staircaseEdgeCost_bridgeM (K := K)
      simp only [List.length_cons]
      omega
    · intro x M S hS_le h00 h01
      let stepList : List (Matrix (Fin 2) (Fin 2) (WeakestLabel K 2)) :=
        List.replicate (b - bprev) diagY ++ List.replicate (aprev - a) diagX ++ [bridgeM]
      have hloop_eq : staircaseLoop (K := K) (aprev, bprev) ((a, b) :: rest) =
          stepList ++ staircaseLoop (a, b) rest := by
        simp [staircaseLoop, stepList]
      rw [hloop_eq, List.map_append, List.prod_append, ← Matrix.mul_assoc]
      let M₁ := M * ((List.replicate (b - bprev) (diagY (K := K))).map (evalMat x)).prod
      let M₂ := M₁ * ((List.replicate (aprev - a) (diagX (K := K))).map (evalMat x)).prod
      let M₃ := M₂ * evalMat x bridgeM
      have hM_step : M * (stepList.map (evalMat x)).prod = M₃ := by
        simp [stepList, M₁, M₂, M₃, List.map_append, List.prod_append, Matrix.mul_assoc]
      rw [hM_step]
      obtain ⟨h1_00, h1_01⟩ := row0_mul_prod_diagY M x (b - bprev)
      obtain ⟨h2_00, h2_01⟩ := row0_mul_prod_diagX M₁ x (aprev - a)
      obtain ⟨h3_00, h3_01⟩ := row0_mul_evalMat_bridgeM M₂ x
      have hM1_00 : M₁ 0 0 = x 1 ^ b := by
        dsimp only [M₁]
        rw [h1_00, h00, ← pow_add]
        congr 1
        omega
      have hM1_01 : M₁ 0 1 = M 0 1 := h1_01
      have hM2_00 : M₂ 0 0 = x 1 ^ b := h2_00.trans hM1_00
      have hM2_01 : M₂ 0 1 = (S.map fun q => x 0 ^ (q.1 - a) * x 1 ^ q.2).sum := by
        dsimp only [M₂]
        have hsum_mul : ∀ (xs : List K) (c : K), xs.sum * c = (xs.map (· * c)).sum := by
          intro xs c
          induction xs with
          | nil => simp
          | cons y ys ih => simp [add_mul, ih]
        rw [h2_01, hM1_01, h01, hsum_mul]
        congr 1
        rw [List.map_map]
        refine List.map_congr_left fun q hq => ?_
        dsimp only [Function.comp_apply]
        have hqa := hS_le q hq
        rw [mul_right_comm, ← pow_add]
        congr 2
        omega
      have hM3_00 : M₃ 0 0 = x 1 ^ b := h3_00.trans hM2_00
      have hM3_01 : M₃ 0 1 = ((S ++ [(a, b)]).map fun q => x 0 ^ (q.1 - a) * x 1 ^ q.2).sum := by
        dsimp only [M₃]
        rw [h3_01, hM2_00, hM2_01]
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Nat.sub_self, pow_zero, one_mul, add_comm]
      have hS'_le : ∀ q ∈ S ++ [(a, b)], a ≤ q.1 := by
        intro q hq
        rcases List.mem_append.mp hq with hqS | hqa
        · exact le_trans (le_of_lt hp.1) (hS_le q hqS)
        · simp only [List.mem_singleton] at hqa
          subst hqa
          exact le_rfl
      have hres := ih_eval x M₃ (S ++ [(a, b)]) hS'_le hM3_00 hM3_01
      simpa [List.append_assoc] using hres

private theorem chain_of_idx {α : Type*} (R : α → α → Prop) :
    ∀ L : List α, (∀ i j : Fin L.length, i < j → R L[i.val] L[j.val]) → List.IsChain R L
  | [], _ => List.IsChain.nil
  | [a], _ => List.IsChain.singleton a
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons]
    constructor
    · exact h ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr (by omega))
    · apply chain_of_idx R (b :: rest)
      intro i j hij
      have h' := h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        (Fin.mk_lt_mk.mpr (by omega))
      simpa using h'

private theorem staircaseMatrices_spec {K : Type*} [CommSemiring K]
    (L : List (ℕ × ℕ)) (hLne : L ≠ [])
    (hstrict : ∀ i j : Fin L.length, i < j → L[j.val].1 < L[i.val].1 ∧ L[i.val].2 < L[j.val].2) :
    ∃ Γ : WeakestABP K 2 2,
      Γ.layers ≤ 3 * (L.map fun p => p.1 + p.2).foldl max 0 + 1 ∧
      Γ.edgeCount ≤ 7 * (L.map fun p => p.1 + p.2).foldl max 0 + 3 ∧
      ∀ x : Fin 2 → K,
        Γ.eval x = (L.map fun p => x 0 ^ p.1 * x 1 ^ p.2).sum := by
  classical
  cases L with
  | nil => exact absurd rfl hLne
  | cons p₀ rest =>
    rcases p₀ with ⟨a₀, b₀⟩
    have hchain :
        List.IsChain (fun p q : ℕ × ℕ => q.1 < p.1 ∧ p.2 < q.2) ((a₀, b₀) :: rest) :=
      chain_of_idx (fun p q : ℕ × ℕ => q.1 < p.1 ∧ p.2 < q.2) ((a₀, b₀) :: rest) hstrict
    obtain ⟨hale, hble, hlen_loop, hcost_loop, heval_loop⟩ :=
      staircaseLoop_spec (K := K) rest a₀ b₀ hchain
    let alast := match rest.getLast? with | none => a₀ | some q => q.1
    let blast := match rest.getLast? with | none => b₀ | some q => q.2
    let mats := staircaseMatrices (K := K) ((a₀, b₀) :: rest)
    let Γ : WeakestABP K 2 2 :=
      ⟨mats.length, fun k => mats[k.val], 0, 1⟩
    let Dmax := (((a₀, b₀) :: rest).map fun p => p.1 + p.2).foldl max 0
    have hmem_le_Dmax : ∀ p ∈ (a₀, b₀) :: rest, p.1 + p.2 ≤ Dmax := by
      let g : ℕ → List ℕ → ℕ := fun acc xs => xs.foldl max acc
      have hg : ∀ acc xs, acc ≤ g acc xs ∧ ∀ z ∈ xs, z ≤ g acc xs := by
        intro acc xs
        induction xs generalizing acc with
        | nil => simp [g]
        | cons a xs ih =>
          obtain ⟨ih1, ih2⟩ := ih (max acc a)
          refine ⟨le_trans (le_max_left _ _) ih1, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_trans (le_max_right _ _) ih1
          · exact ih2 z hz
      intro p hp
      exact (hg 0 (((a₀, b₀) :: rest).map fun p => p.1 + p.2)).2 _ (List.mem_map_of_mem hp)
    have ha₀_le : a₀ ≤ Dmax := by
      have := hmem_le_Dmax (a₀, b₀) (by simp)
      omega
    have hblast_mem : (alast, blast) ∈ (a₀, b₀) :: rest := by
      cases hgl : rest.getLast? with
      | none =>
        have hnil : rest = [] := List.getLast?_eq_none_iff.mp hgl
        subst hnil
        simp [alast, blast]
      | some q =>
        have hq : q ∈ rest := List.mem_of_mem_getLast? hgl
        rcases q with ⟨qa, qb⟩
        simpa [alast, blast, hgl] using List.mem_cons_of_mem (a₀, b₀) hq
    have hblast_le : blast ≤ Dmax := by
      have := hmem_le_Dmax (alast, blast) hblast_mem
      omega
    have hlen_le_a₀ : ((a₀, b₀) :: rest).length ≤ a₀ + 1 := by
      have hinj : Function.Injective (fun i : Fin ((a₀, b₀) :: rest).length =>
          ((a₀, b₀) :: rest)[i.val].1) := by
        intro i j hij
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact absurd hij (Nat.ne_of_gt (hstrict i j h).1)
        · exact absurd hij.symm (Nat.ne_of_gt (hstrict j i h).1)
      have hsub : Finset.univ.image (fun i : Fin ((a₀, b₀) :: rest).length =>
          ((a₀, b₀) :: rest)[i.val].1) ⊆ Finset.range (a₀ + 1) := by
        intro a ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simp [hi0]
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt
            (hstrict ⟨0, by simp⟩ i (Fin.mk_lt_mk.mpr hipos)).1))
      calc ((a₀, b₀) :: rest).length
          = Fintype.card (Fin ((a₀, b₀) :: rest).length) := (Fintype.card_fin _).symm
        _ = (Finset.univ.image (fun i : Fin ((a₀, b₀) :: rest).length =>
              ((a₀, b₀) :: rest)[i.val].1)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ (Finset.range (a₀ + 1)).card := Finset.card_le_card hsub
        _ = a₀ + 1 := Finset.card_range _
    have hmats_len : mats.length = a₀ + blast + ((a₀, b₀) :: rest).length := by
      simp only [mats, staircaseMatrices, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, blast] at hlen_loop hale hble ⊢
      omega
    have hΓ_layers : Γ.layers ≤ 3 * Dmax + 1 := by
      change mats.length ≤ 3 * Dmax + 1
      omega
    have hΓ_edge : Γ.edgeCount ≤ 7 * Dmax + 3 := by
      have hEC : Γ.edgeCount = staircaseEdgeCost mats := by
        rw [WeakestABP.edgeCount_eq, staircaseEdgeCost]
        have hlist : (List.ofFn fun k : Fin mats.length =>
            ∑ u : Fin 2, ∑ v : Fin 2, if mats[k.val] u v = .const 0 then 0 else 1) =
            mats.map fun M => ∑ u : Fin 2, ∑ v : Fin 2, if M u v = .const 0 then 0 else 1 := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          simp
        rw [← List.sum_ofFn]
        exact congrArg List.sum hlist
      rw [hEC]
      dsimp only [mats, staircaseMatrices]
      rw [staircaseEdgeCost_append, staircaseEdgeCost_append, staircaseEdgeCost_append]
      have h1 := staircaseEdgeCost_replicate_diagY (K := K) b₀
      have h2 := staircaseEdgeCost_bridgeM (K := K)
      have h3 := staircaseEdgeCost_replicate_diagX (K := K) alast
      dsimp only [alast] at h3
      have hrest_le : rest.length ≤ a₀ := by
        simp only [List.length_cons] at hlen_le_a₀
        omega
      omega
    refine ⟨Γ, hΓ_layers, hΓ_edge, fun x => ?_⟩
    rw [WeakestABP.eval_eq]
    have hofFn : List.ofFn (Γ.layerEvalMatrix x) = mats.map (evalMat x) := by
      apply List.ext_getElem (by simp [Γ])
      intro i hi1 hi2
      ext u v
      simp [Γ, WeakestABP.layerEvalMatrix_apply, evalMat]
    rw [hofFn]
    have hmats_eq : mats = List.replicate b₀ (diagY (K := K)) ++ [bridgeM] ++
        staircaseLoop (a₀, b₀) rest ++ List.replicate alast diagX := rfl
    rw [hmats_eq, List.map_append, List.map_append, List.map_append,
      List.prod_append, List.prod_append, List.prod_append]
    let M₁ : Matrix (Fin 2) (Fin 2) K :=
      1 * ((List.replicate b₀ (diagY (K := K))).map (evalMat x)).prod
    have hM1_prod : ((List.replicate b₀ (diagY (K := K))).map (evalMat x)).prod = M₁ :=
      (Matrix.one_mul _).symm
    obtain ⟨h1_00, h1_01⟩ := row0_mul_prod_diagY (1 : Matrix (Fin 2) (Fin 2) K) x b₀
    have hM1_00 : M₁ 0 0 = x 1 ^ b₀ := by simpa [M₁] using h1_00
    have hM1_01 : M₁ 0 1 = 0 := by simpa [M₁] using h1_01
    let M₂ := M₁ * ([bridgeM (K := K)].map (evalMat x)).prod
    have hM2_eq : M₁ * ([bridgeM (K := K)].map (evalMat x)).prod =
        M₁ * evalMat x bridgeM := by simp
    obtain ⟨h2_00, h2_01⟩ := row0_mul_evalMat_bridgeM M₁ x
    have hM2_00 : M₂ 0 0 = x 1 ^ b₀ := by dsimp only [M₂]; rw [hM2_eq, h2_00, hM1_00]
    have hM2_01 : M₂ 0 1 = ([(a₀, b₀)].map fun q => x 0 ^ (q.1 - a₀) * x 1 ^ q.2).sum := by
      dsimp only [M₂]
      rw [hM2_eq, h2_01, hM1_00, hM1_01]
      simp
    have hS0 : ∀ p ∈ ([(a₀, b₀)] : List (ℕ × ℕ)), a₀ ≤ p.1 := by simp
    obtain ⟨h3_00, h3_01⟩ := heval_loop x M₂ [(a₀, b₀)] hS0 hM2_00 hM2_01
    let M₃ := M₂ * ((staircaseLoop (K := K) (a₀, b₀) rest).map (evalMat x)).prod
    obtain ⟨h4_00, h4_01⟩ := row0_mul_prod_diagX M₃ x alast
    have hprod_eq : ((((List.replicate b₀ (diagY (K := K))).map (evalMat x)).prod *
          ([bridgeM].map (evalMat x)).prod *
          ((staircaseLoop (a₀, b₀) rest).map (evalMat x)).prod *
          ((List.replicate alast diagX).map (evalMat x)).prod)) 0 1 =
        (M₃ * ((List.replicate alast (diagX (K := K))).map (evalMat x)).prod) 0 1 := by
      simp [M₁, M₂, M₃]
    have hsum_mul : ∀ (xs : List K) (c : K), xs.sum * c = (xs.map (· * c)).sum := by
      intro xs c
      induction xs with
      | nil => simp
      | cons y ys ih => simp [add_mul, ih]
    rw [hprod_eq, h4_01]
    dsimp only [M₃]
    rw [h3_01, hsum_mul, List.map_map]
    simp only [List.singleton_append]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    dsimp only [Function.comp_apply]
    have hq_le : alast ≤ q.1 := by
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hq
        subst hq
        exact le_rfl
      | cons r rs =>
        have hall : ∀ i j : Fin ((a₀, b₀) :: r :: rs).length,
            i ≤ j → ((a₀, b₀) :: r :: rs)[j.val].1 ≤ ((a₀, b₀) :: r :: rs)[i.val].1 := by
          intro i j hij
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact Nat.le_of_lt (hstrict i j hlt).1
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hq
        have hlast_idx : alast = ((a₀, b₀) :: r :: rs)[((a₀, b₀) :: r :: rs).length - 1].1 := by
          have hr_ne : (r :: rs) ≠ [] := by simp
          have hgl : (r :: rs).getLast? = some ((r :: rs).getLast hr_ne) :=
            List.getLast?_eq_some_getLast hr_ne
          simp only [alast, hgl, List.getLast_eq_getElem]
          simp
        rw [hlast_idx, ← hk_eq]
        exact hall ⟨k, hk_lt⟩ ⟨((a₀, b₀) :: r :: rs).length - 1, by omega⟩
          (Fin.mk_le_mk.mpr (by omega))
    change x 0 ^ (q.1 - alast) * x 1 ^ q.2 * x 0 ^ alast = x 0 ^ q.1 * x 1 ^ q.2
    rw [mul_right_comm, ← pow_add]
    congr 2
    omega

/-- **Theorem 6** (`§6`): Any `∞-0` bivariate polynomial `P` over `R⁺` (`MinPlusNNReal`) can be
functionally computed by a weakest width-2 ABP of size `O(degree(P))`: specifically, with
`≤ 3 * P.totalDegree + 1` layers and `≤ 7 * P.totalDegree + 3` edges. -/
theorem thm6_bivariate_width2_abp (P : MvPolynomial (Fin 2) MinPlusNNReal)
    (hP : IsZeroOnePoly P) :
    ∃ Γ : WeakestABP MinPlusNNReal 2 2,
      Γ.layers ≤ 3 * P.totalDegree + 1 ∧
      Γ.edgeCount ≤ 7 * P.totalDegree + 3 ∧
      Γ.ComputesFun P := by
  classical
  obtain ⟨L, hstrict, hdeg, hsum⟩ := pareto_extract P hP
  rcases L with _ | ⟨p₀, rest⟩
  · refine ⟨⟨1, fun _ => Matrix.of fun _ _ => .const 0, 0, 1⟩, ?_, ?_, fun x => ?_⟩
    · change 1 ≤ 3 * P.totalDegree + 1
      omega
    · rw [WeakestABP.edgeCount_eq]
      simp
    · rw [hsum x, WeakestABP.eval_eq_sum_paths]
      simp
  · obtain ⟨Γ, hL, hE, hEv⟩ := staircaseMatrices_spec (K := MinPlusNNReal) (p₀ :: rest)
      (by simp) hstrict
    let Dmax := ((p₀ :: rest).map fun p => p.1 + p.2).foldl max 0
    have hDmax_le : Dmax ≤ P.totalDegree := by
      let g : ℕ → List ℕ → ℕ := fun acc xs => xs.foldl max acc
      have hg : ∀ acc xs, acc ≤ P.totalDegree → (∀ z ∈ xs, z ≤ P.totalDegree) →
          g acc xs ≤ P.totalDegree := by
        intro acc xs hacc hxs
        induction xs generalizing acc with
        | nil => exact hacc
        | cons a xs ih =>
          exact ih (max acc a) (max_le hacc (hxs a (by simp)))
            fun z hz => hxs z (by simp [hz])
      exact hg 0 ((p₀ :: rest).map fun p => p.1 + p.2) (Nat.zero_le _) fun z hz => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        exact hdeg p hp
    refine ⟨Γ, by omega, by omega, fun x => (hEv x).trans (hsum x).symm⟩

end Papers.lipics_icalp_2026_132
