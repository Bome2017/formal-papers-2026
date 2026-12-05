module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Lower Bounds and Separations for Torus Polynomials", lipics-itcs-2026-88, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.88. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.lipics_itcs_2026_88.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Plan for Majority

Formalization of Section 3 of Vaibhav Krishan and Sundar Vishwanathan, *Lower Bounds and
Separations for Torus Polynomials* (ITCS 2026, LIPIcs, doi:10.4230/LIPIcs.ITCS.2026.88),
proved under standard Lean axioms.

## Main definitions

- `theorem12R`: weighted Hamming-layer average $R_{a, a'}$ appearing in Theorem 12.

## Main results

- `lemma_10`: Construction 2 outputs a vector in $\mathrm{nullspace}(M(n, d))$ (Lemma 10).
- `theorem_11_literal_counterexample_maj3`, `theorem_11_literal_counterexample_and`:
  concrete and infinite-family counterexamples to the literal Theorem 11 inequality omitting
  $+ f(a)/2$.
- `theorem_11_isGood`, `theorem_11`, `theorem_11_abs_Z_le`, `theorem_11_maj`:
  sharp repaired Theorem 11 bounding $|Z(a) + f(a)/2|$ and $|Z(a)|$.
- `theorem_12`, `theorem_12_unique_Z`: unique determination of $Z(a)$ for $|a| \ge (d+1)^2$
  (Theorem 12).
- `lemma_13`, `constr3Vec_ne_zero`: Construction 3 produces a nonzero balanced-layer vector in
  $\mathrm{nullspace}(M(n, d))$ (Lemma 13).
-/

public section

namespace Papers.lipics_itcs_2026_88

open PaperLib PaperLib.TorusPolynomial Cslib Cslib.BitString
open scoped BigOperators Matrix

/-! ### Private Combinatorial and Product Helpers -/

private lemma mem_bitStringToSet {n : ℕ} (a : BitString n) (i : Fin n) :
    i ∈ bitStringToSet a ↔ a i = true := by
  rw [← setToBitString_eq_true_iff (bitStringToSet a) i, setToBitString_bitStringToSet]

private lemma evalBool_one {n : ℕ} (a : BitString n) :
    evalBool (1 : MvPolynomial (Fin n) ℝ) a = 1 := by
  rw [← map_one MvPolynomial.C, evalBool_C]

private lemma evalBool_smul {n : ℕ} (c : ℝ) (P : MvPolynomial (Fin n) ℝ) (a : BitString n) :
    evalBool (c • P) a = c * evalBool P a := by
  rw [MvPolynomial.smul_eq_C_mul, evalBool_mul, evalBool_C]

private lemma evalBool_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) ℝ) (a : BitString n) :
    evalBool (∏ i ∈ s, g i) a = ∏ i ∈ s, evalBool (g i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalBool_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, evalBool_mul, ih, Finset.prod_insert hi]

private lemma targetVec_eq {n : ℕ} (f : BooleanFunction n) (Z : BitString n → ℤ)
    (T : Finset (Fin n)) :
    targetVec f Z T = (Z (setToBitString T) : ℝ) + bitVal ℝ (f (setToBitString T)) / 2 := rfl

private lemma constr2Poly_eq (k : ℕ) (I : Finset ℕ) :
    constr2Poly k I =
      ∏ i ∈ (Finset.range (k + 1) \ I), (Polynomial.X - Polynomial.C (i : ℝ)) := rfl

private lemma constr2Vec_eq (n : ℕ) (S₁ S₂ : Finset (Fin n)) (I : Finset ℕ) (T : Finset (Fin n)) :
    constr2Vec n S₁ S₂ I T =
      if S₁ ⊆ T ∧ T ⊆ S₂ then
        (-1 : ℝ) ^ T.card * (constr2Poly (S₂ \ S₁).card I).eval (((T \ S₁).card : ℕ) : ℝ)
      else 0 := rfl

private lemma constr3Vec_eq (n d k : ℕ) (T : Finset (Fin n)) :
    constr3Vec n d k T =
      if T.card = k ∧
          ∀ i ∈ Finset.range (d + 1),
            (T.filter fun x : Fin n ↦ x.val = i ∨ x.val = d + 1 + i).card = 1 then
        (-1 : ℝ) ^ (T.filter fun x : Fin n ↦ x.val < d + 1).card
      else 0 := rfl

private lemma card_sdiff_eq {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (B \ A).card = B.card - A.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma sum_powerset_eq_sum_powersetCard {α : Type*}
    (S : Finset α) (g : Finset α → ℝ) :
    ∑ U ∈ S.powerset, g U =
      ∑ j ∈ Finset.range (S.card + 1), ∑ U ∈ S.powersetCard j, g U := by
  classical
  have hpow : S.powerset = (Finset.range (S.card + 1)).biUnion (S.powersetCard) := by
    ext U
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hU ↦ ⟨U.card, Nat.lt_succ_of_le (Finset.card_le_card hU), hU, rfl⟩,
      fun ⟨_, _, hU, _⟩ ↦ hU⟩
  rw [hpow, Finset.sum_biUnion]
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro U hi hj
  exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

private lemma prod_Icc_one_eq_factorial :
    ∀ m : ℕ, ∏ u ∈ Finset.Icc 1 m, (u : ℝ) = (m.factorial : ℝ)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.prod_Icc_succ_top (by omega), prod_Icc_one_eq_factorial m, Nat.factorial_succ]
      push_cast; ring

private lemma prod_Ico_sub_right_aux :
    ∀ (k a b : ℕ), b - a = k →
      ∏ u ∈ Finset.Ico a b, ((b : ℝ) - (u : ℝ)) = (k.factorial : ℝ)
  | 0, a, b, h => by
      rw [Finset.Ico_eq_empty_of_le (by omega)]; simp
  | k + 1, a, b, h => by
      have hins : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp), prod_Ico_sub_right_aux k (a + 1) b (by omega),
        Nat.factorial_succ]
      have hba : (b : ℝ) - (a : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega : a ≤ b), h]
      rw [hba]; push_cast; ring

private lemma prod_Ico_sub_left (a b : ℕ) :
    ∏ u ∈ Finset.Ico a b, ((u : ℝ) - (b : ℝ)) =
      (-1 : ℝ) ^ (b - a) * ((b - a).factorial : ℝ) := by
  have hneg : ∏ u ∈ Finset.Ico a b, ((u : ℝ) - (b : ℝ)) =
      ∏ u ∈ Finset.Ico a b, ((-1 : ℝ) * ((b : ℝ) - (u : ℝ))) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    prod_Ico_sub_right_aux (b - a) a b rfl]

private lemma prod_Ioc_sub :
    ∀ (b a : ℕ), ∏ u ∈ Finset.Ioc a b, ((u : ℝ) - (a : ℝ)) = ((b - a).factorial : ℝ)
  | 0, a => by simp
  | b + 1, a => by
      by_cases h : a ≤ b
      · have hins : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
          ext u; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hins, Finset.prod_insert (by simp), prod_Ioc_sub b a,
          show b + 1 - a = (b - a) + 1 by omega, Nat.factorial_succ]
        have hba : ((b + 1 : ℕ) : ℝ) - (a : ℝ) = (((b - a) + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sub (by omega : a ≤ b + 1)]; congr 1; omega
        rw [hba]; push_cast; ring
      · rw [Finset.Ioc_eq_empty (by omega), show b + 1 - a = 0 by omega]; simp

private lemma prod_Icc_add_eq_factorial :
    ∀ (m i : ℕ),
      (i.factorial : ℝ) * ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) + (i : ℝ)) = ((m + i).factorial : ℝ)
  | 0, i => by simp
  | m + 1, i => by
      rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, prod_Icc_add_eq_factorial m i,
        show m + 1 + i = (m + i) + 1 by omega, Nat.factorial_succ]
      push_cast; ring

private lemma factorial_mul_prod_Ico_sub (t d : ℕ) (ht : t ≤ d) :
    ∀ k : ℕ, d + 1 ≤ k →
      ((d - t).factorial : ℝ) * ∏ i ∈ Finset.Ico (d + 1) k, ((i : ℝ) - (t : ℝ)) =
        ((k - 1 - t).factorial : ℝ)
  | 0, hk => by omega
  | k + 1, hk => by
      by_cases hkd : k = d
      · subst hkd; simp
      · rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc,
          factorial_mul_prod_Ico_sub t d ht k (by omega),
          show k + 1 - 1 - t = (k - 1 - t) + 1 by omega, Nat.factorial_succ]
        have hkt : (k : ℝ) - (t : ℝ) = (((k - 1 - t) + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sub (by omega : t ≤ k)]; congr 1; omega
        rw [hkt]; push_cast; ring

private lemma factorial_cast_ne_zero (m : ℕ) : (m.factorial : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'

private lemma choose_eq_div_factorial {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
  have h0 : (a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ) = (a.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp [factorial_cast_ne_zero b, factorial_cast_ne_zero (a - b)]; linarith

private lemma prod_Icc_erase_sub {m a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ m) :
    ∏ u ∈ (Finset.Icc 1 m).erase a, ((u : ℝ) - (a : ℝ)) =
      (-1 : ℝ) ^ (a - 1) * ((a - 1).factorial : ℝ) * ((m - a).factorial : ℝ) := by
  have hsp : (Finset.Icc 1 m).erase a = Finset.Ico 1 a ∪ Finset.Ioc a m := by
    ext u; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]; omega
  have hdj : Disjoint (Finset.Ico 1 a) (Finset.Ioc a m) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [hsp, Finset.prod_union hdj, prod_Ico_sub_left 1 a, prod_Ioc_sub m a]

/-! ### Finite Difference Identity -/

private lemma natDegree_comp_X_add_one_sub_lt {p : Polynomial ℝ} (hp : 0 < p.natDegree) :
    (p.comp (Polynomial.X + 1) - p).natDegree < p.natDegree := by
  have hq : (Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 := by simp
  have hlc : (Polynomial.X + (1 : Polynomial ℝ)).leadingCoeff = 1 := by
    simpa [Polynomial.C_1] using Polynomial.leadingCoeff_X_add_C (1 : ℝ)
  have hdeg_comp : (p.comp (Polynomial.X + 1)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, hq, mul_one]
  have hlc_comp : (p.comp (Polynomial.X + 1)).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hq]; norm_num), hlc, one_pow, mul_one]
  have hdeg_le : (p.comp (Polynomial.X + 1) - p).natDegree ≤ p.natDegree :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq hdeg_comp) le_rfl)
  refine lt_of_le_of_ne hdeg_le fun hEq ↦ ?_
  have hcoeff : (p.comp (Polynomial.X + 1) - p).coeff p.natDegree = 0 := by
    rw [Polynomial.coeff_sub, ← hdeg_comp, Polynomial.coeff_natDegree, hlc_comp, hdeg_comp,
      Polynomial.coeff_natDegree, sub_self]
  have hne : p.comp (Polynomial.X + 1) - p ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hEq; omega
  have hnz := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.leadingCoeff, hEq] at hnz
  exact hnz hcoeff

private lemma finite_diff_sum_eq_zero :
    ∀ (m : ℕ) (p : Polynomial ℝ), (p = 0 ∨ p.natDegree < m) → ∀ r : ℝ,
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * p.eval (r + (j : ℝ)) = 0
  | 0, p, hp, _ => by rw [hp.resolve_right (by omega)]; simp
  | m + 1, p, hp, r => by
      let q : Polynomial ℝ := p.comp (Polynomial.X + 1) - p
      have hq : q = 0 ∨ q.natDegree < m := by
        rcases hp with rfl | hdeg
        · left; simp [q]
        · by_cases h0 : p.natDegree = 0
          · left; dsimp only [q]; rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp
          · right
            exact Nat.lt_of_lt_of_le (natDegree_comp_X_add_one_sub_lt (Nat.pos_of_ne_zero h0))
              (Nat.le_of_lt_succ hdeg)
      have h1 :
          ∑ j ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) * p.eval (r + (j : ℝ)) =
          ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (m.choose j : ℝ) * p.eval (r + (j : ℝ)) +
          ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) * p.eval (r + ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ']
        have hch :
            ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) * p.eval (r + ((j + 1 : ℕ) : ℝ)) =
            ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) * p.eval (r + ((j + 1 : ℕ) : ℝ)) +
            ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * p.eval (r + ((j + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ]; push_cast; ring
        have hsh :
            ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * p.eval (r + ((j + 1 : ℕ) : ℝ)) +
            p.eval r =
            ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ j * (m.choose j : ℝ) * p.eval (r + (j : ℝ)) := by
          rw [Finset.sum_range_succ (f := fun j ↦
            (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) * p.eval (r + ((j + 1 : ℕ) : ℝ)))]
          simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero,
            zero_mul, add_zero]
          rw [Finset.sum_range_succ' (f := fun j ↦
            (-1 : ℝ) ^ j * (m.choose j : ℝ) * p.eval (r + (j : ℝ)))]
          simp
        rw [hch]; simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero,
          add_zero]; linarith
      have h2 :
          ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (m.choose j : ℝ) * p.eval (r + (j : ℝ)) +
          ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) * p.eval (r + ((j + 1 : ℕ) : ℝ)) =
          -∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (m.choose j : ℝ) * q.eval (r + (j : ℝ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hqe : q.eval (r + (j : ℝ)) =
            p.eval (r + ((j + 1 : ℕ) : ℝ)) - p.eval (r + (j : ℝ)) := by
          simp only [q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hqe, pow_succ]; ring
      rw [h1, h2, finite_diff_sum_eq_zero m q hq r, neg_zero]

/-! ### Lemma 10: Construction 2 Nullspace Property -/

private lemma natDegree_constr2Poly_le (k : ℕ) (I : Finset ℕ) :
    (constr2Poly k I).natDegree ≤ (Finset.range (k + 1) \ I).card := by
  rw [constr2Poly_eq]
  refine le_trans (Polynomial.natDegree_prod_le _ _) (le_of_eq ?_)
  calc ∑ i ∈ Finset.range (k + 1) \ I, (Polynomial.X - Polynomial.C (i : ℝ)).natDegree
      = ∑ _i ∈ Finset.range (k + 1) \ I, 1 :=
        Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C (i : ℝ)
    _ = (Finset.range (k + 1) \ I).card := by simp

/-- Lemma 10: For any $S_1 \subseteq S_2 \subseteq [n]$ with $|S_2 \setminus S_1| \ge d + 1$ and
$I \subseteq \{0, \dots, |S_2 \setminus S_1|\}$ of size $d + 2$, Construction 2 outputs a vector
in $\mathrm{nullspace}(M(n, d))$. -/
theorem lemma_10 {n d : ℕ} {S₁ S₂ : Finset (Fin n)} {I : Finset ℕ}
    (hS : S₁ ⊆ S₂) (hk : d + 1 ≤ (S₂ \ S₁).card)
    (hI_sub : I ⊆ Finset.range ((S₂ \ S₁).card + 1)) (hI_card : I.card = d + 2) :
    inclusionMatrix n d *ᵥ constr2Vec n S₁ S₂ I = 0 := by
  ext R
  simp only [inclusionMatrix_mulVec_apply, Pi.zero_apply, constr2Vec_eq]
  set k := (S₂ \ S₁).card; set p := constr2Poly k I
  by_cases hR : R.1 ⊆ S₂
  · set R' := R.1 \ S₁; set Umax := (S₂ \ S₁) \ R'; set r := R'.card; set m := Umax.card
    have hR'_sub : R' ⊆ S₂ \ S₁ := Finset.sdiff_subset_sdiff hR (Finset.Subset.refl _)
    have hr_le : r ≤ d := le_trans (Finset.card_le_card Finset.sdiff_subset) R.2
    have hm_eq : m = k - r := card_sdiff_eq hR'_sub
    have hdisj_U : ∀ {U : Finset (Fin n)}, U ⊆ Umax → Disjoint (S₁ ∪ R') U := fun hU ↦ by
      rw [Finset.disjoint_left]; intro y hy hyU
      have hyUmax := hU hyU; simp only [Umax, Finset.mem_sdiff] at hyUmax
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hyUmax.1.2 hy1
      · exact hyUmax.2 hy2
    have hsum_filter :
        ∑ T : Finset (Fin n),
          (if R.1 ⊆ T then (1 : ℝ) else 0) *
            (if S₁ ⊆ T ∧ T ⊆ S₂ then (-1 : ℝ) ^ T.card * p.eval (((T \ S₁).card : ℕ) : ℝ)
              else 0) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ R.1 ⊆ T ∧ S₁ ⊆ T ∧ T ⊆ S₂),
          (-1 : ℝ) ^ T.card * p.eval (((T \ S₁).card : ℕ) : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases h1 : R.1 ⊆ T <;> by_cases h2 : S₁ ⊆ T ∧ T ⊆ S₂ <;> simp [h1, h2]
    rw [hsum_filter]
    have hbij :
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ R.1 ⊆ T ∧ S₁ ⊆ T ∧ T ⊆ S₂),
          (-1 : ℝ) ^ T.card * p.eval (((T \ S₁).card : ℕ) : ℝ) =
        ∑ U ∈ Umax.powerset,
          (-1 : ℝ) ^ (S₁.card + r + U.card) * p.eval ((r + U.card : ℕ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun U _ ↦ S₁ ∪ R' ∪ U) ?_ ?_ ?_ ?_
      · intro U hU; rw [Finset.mem_powerset] at hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun x hx ↦ ?_, Finset.subset_union_left.trans Finset.subset_union_left,
          Finset.union_subset (Finset.union_subset hS (hR'_sub.trans Finset.sdiff_subset))
            (hU.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))⟩
        by_cases hx1 : x ∈ S₁
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩))
      · intro U₁ hU₁ U₂ hU₂ hEq
        have hd₁ := hdisj_U (Finset.mem_powerset.mp hU₁)
        have hd₂ := hdisj_U (Finset.mem_powerset.mp hU₂)
        ext x; constructor <;> intro hx
        · rcases Finset.mem_union.mp (hEq ▸ Finset.mem_union_right _ hx) with h | h
          · exact absurd hx (Finset.disjoint_left.mp hd₁ h)
          · exact h
        · rcases Finset.mem_union.mp (hEq.symm ▸ Finset.mem_union_right _ hx) with h | h
          · exact absurd hx (Finset.disjoint_left.mp hd₂ h)
          · exact h
      · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨(T \ S₁) \ R', Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.sdiff_subset_sdiff hT.2.2 (Finset.Subset.refl _))
            (Finset.Subset.refl _)), ?_⟩
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, R']; constructor
        · rintro ((hx1 | ⟨hxR, _⟩) | ⟨⟨hxT, _⟩, _⟩)
          · exact hT.2.1 hx1
          · exact hT.1 hxR
          · exact hxT
        · intro hxT; by_cases hx1 : x ∈ S₁
          · exact Or.inl (Or.inl hx1)
          · by_cases hxR : x ∈ R.1
            · exact Or.inl (Or.inr ⟨hxR, hx1⟩)
            · exact Or.inr ⟨⟨hxT, hx1⟩, fun h ↦ hxR h.1⟩
      · intro U hU; rw [Finset.mem_powerset] at hU; have hdU := hdisj_U hU
        have hcard1 : (S₁ ∪ R' ∪ U).card = S₁.card + r + U.card := by
          rw [Finset.card_union_of_disjoint hdU,
            Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        have hsdiff : (S₁ ∪ R' ∪ U) \ S₁ = R' ∪ U := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
          · rintro ⟨(h | h) | h, hn⟩
            · exact absurd h hn
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact ⟨Or.inl (Or.inr h), (Finset.mem_sdiff.mp h).2⟩
            · exact ⟨Or.inr h, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hU h)).1).2⟩
        rw [hcard1, hsdiff, Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left Finset.subset_union_right hdU)]
    rw [hbij, sum_powerset_eq_sum_powersetCard]
    have hgroup :
        ∑ j ∈ Finset.range (m + 1), ∑ U ∈ Umax.powersetCard j,
          (-1 : ℝ) ^ (S₁.card + r + U.card) * p.eval ((r + U.card : ℕ) : ℝ) =
        (-1 : ℝ) ^ (S₁.card + r) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (m.choose j : ℝ) * p.eval ((r : ℝ) + (j : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_powersetCard.mp hU).2],
        Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      push_cast; rw [pow_add]; ring
    rw [hgroup]
    have hdeg : p.natDegree < m := by
      have hle : p.natDegree ≤ (Finset.range (k + 1) \ I).card := natDegree_constr2Poly_le k I
      have hcs : (Finset.range (k + 1) \ I).card = k + 1 - (d + 2) := by
        rw [card_sdiff_eq hI_sub, Finset.card_range, hI_card]
      omega
    rw [finite_diff_sum_eq_zero m p (Or.inr hdeg) (r : ℝ), mul_zero]
  · refine Finset.sum_eq_zero fun T _ ↦ ?_
    by_cases h1 : R.1 ⊆ T
    · simp [h1, show ¬ (S₁ ⊆ T ∧ T ⊆ S₂) from fun ⟨_, hTS2⟩ ↦ hR (h1.trans hTS2)]
    · simp [h1]

/-! ### Easy Direction of Duality (Self-Contained Helper) -/

private lemma not_isGood_of_isTorusApproxWith {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    {f : BooleanFunction n} {ε : ℝ} {Z : BitString n → ℤ}
    (hdeg : P.totalDegree ≤ d) (happrox : IsTorusApproxWith P ε f Z) :
    ¬ IsGood d f ε Z := by
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (happrox (fun _ ↦ false))
  obtain ⟨α, hα⟩ := (mem_lowDegree_iff_exists_coeffs d (evalBool P)).mp
    (mem_lowDegree_iff_exists_mvPolynomial.mpr ⟨P, hdeg, rfl⟩)
  change ¬ ∃ γ, inclusionMatrix n d *ᵥ γ = 0 ∧ ε * l1Norm γ < |targetVec f Z ⬝ᵥ γ|
  rw [← not_exists_transpose_mulVec_approx_iff (inclusionMatrix n d) (targetVec f Z) hε, not_not]
  refine ⟨α, fun T ↦ ?_⟩
  rw [transpose_inclusionMatrix_mulVec_apply, ← hα T, targetVec_eq]
  simpa [sub_sub, add_comm] using happrox (setToBitString T)

/-! ### Theorem 11: Case-1 Counterexamples and Sharp Repair -/

/-- Counterexample to the literal Theorem 11 bound $|Z(a)| \le \varepsilon 2^{d+1}\binom{|a|}{d+1}$
(which omits $+ f(a)/2$ inside the absolute value) for $\mathrm{MAJORITY}_3$, $d = 1$,
$\varepsilon = 1/6$: $P(x) = -\frac{1}{6}(x_0 + x_1 + x_2)$ has $|Z(1, 1, 0)| = 1 > \frac{2}{3}$. -/
theorem theorem_11_literal_counterexample_maj3 :
    ∃ (P : MvPolynomial (Fin 3) ℝ) (Z : BitString 3 → ℤ),
      P.totalDegree ≤ 1 ∧
      IsTorusApproxWith P (1 / 6) (Cslib.majority 3) Z ∧
      (∀ a : BitString 3, weight a ≤ 1 → Z a = 0) ∧
      (∃ a : BitString 3,
        (1 / 6 : ℝ) * (2 : ℝ) ^ (1 + 1) * ((weight a).choose (1 + 1) : ℝ) <
          |(Z a : ℝ)|) ∧
      ¬ IsGood 1 (Cslib.majority 3) (1 / 6) Z := by
  let P : MvPolynomial (Fin 3) ℝ :=
    -(1 / 6 : ℝ) • (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
  let Z : BitString 3 → ℤ := fun a ↦ if 2 ≤ weight a then -1 else 0
  have hdeg : P.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_of_eq (MvPolynomial.totalDegree_X 0)) (le_of_eq (MvPolynomial.totalDegree_X 1)))
    · exact le_of_eq (MvPolynomial.totalDegree_X 2)
  have heval : ∀ a : BitString 3,
      evalBool P a = -(1 / 6 : ℝ) * (weight a : ℝ) := fun a ↦ by
    have hhw : (weight a : ℝ) = bitVal ℝ (a 0) + bitVal ℝ (a 1) + bitVal ℝ (a 2) := by
      have hset : bitStringToSet a = Finset.univ.filter (fun i : Fin 3 ↦ a i = true) := by
        ext i; simp [mem_bitStringToSet]
      rw [← card_bitStringToSet, hset, Finset.card_filter, Nat.cast_sum, Fin.sum_univ_three]
      congr 1 <;> [congr 1; skip] <;> (cases a _ <;> simp [bitVal])
    rw [hhw]
    simp only [P, evalBool_smul, evalBool_add, evalBool_X]
  have happrox : IsTorusApproxWith P (1 / 6) (Cslib.majority 3) Z := by
    intro a; rw [heval a]
    have hle : weight a ≤ 3 := weight_le_card a
    have hcases : weight a = 0 ∨ weight a = 1 ∨ weight a = 2 ∨ weight a = 3 := by omega
    rcases hcases with h | h | h | h
    · simp [Z, h, majority_eq_false_of_lt (by omega : 2 * weight a < 3), bitVal]
    · simp [Z, h, majority_eq_false_of_lt (by omega : 2 * weight a < 3), bitVal]
    · simp [Z, h, Cslib.majority, Cslib.threshold, bitVal]; norm_num
    · simp [Z, h, Cslib.majority, Cslib.threshold, bitVal]; norm_num
  have hZ0 : ∀ a : BitString 3, weight a ≤ 1 → Z a = 0 := fun a ha ↦ by
    simp [Z, show ¬ (2 ≤ weight a) by omega]
  refine ⟨P, Z, hdeg, happrox, hZ0, ?_, not_isGood_of_isTorusApproxWith hdeg happrox⟩
  let a₀ : BitString 3 := ![true, true, false]
  have ha₀ : weight a₀ = 2 := by
    rw [← card_bitStringToSet, show bitStringToSet a₀ = {(0 : Fin 3), 1} by
      ext i; fin_cases i <;> simp [a₀, mem_bitStringToSet], Finset.card_pair (by decide)]
  exact ⟨a₀, by simp only [Z, ha₀]; norm_num⟩

private lemma totalDegree_sum_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {d : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (h a (Finset.mem_insert_self _ _))
          (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_and_counterexample_poly {n : ℕ} (hn : 2 ≤ n) :
    (((1 : ℝ) / (2 : ℝ) ^ (n + 1)) •
      ((-1 : ℝ) ^ n • (∏ i : Fin n, (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)) -
        (2 : ℝ) ^ n • ∏ i : Fin n, MvPolynomial.X i)).totalDegree ≤ n - 1 := by
  set Q : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)
  set M : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, MvPolynomial.X i
  set R : MvPolynomial (Fin n) ℝ := (-1 : ℝ) ^ n • Q - (2 : ℝ) ^ n • M
  have hQ_expand : Q = ∑ S : Finset (Fin n),
      MvPolynomial.C ((-2 : ℝ) ^ S.card) * ∏ i ∈ S, MvPolynomial.X i := by
    have h1 : Q = ∏ i : Fin n, (MvPolynomial.C (-2 : ℝ) * MvPolynomial.X i +
        (1 : MvPolynomial (Fin n) ℝ)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [sub_eq_add_neg, add_comm, map_neg, neg_mul]
    rw [h1, Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, map_pow]
  have hR_eq : R = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase Finset.univ,
      ((-1 : ℝ) ^ n * (-2 : ℝ) ^ S.card) • ∏ i ∈ S, MvPolynomial.X i := by
    have hQ2 : (-1 : ℝ) ^ n • Q = ∑ S : Finset (Fin n),
        ((-1 : ℝ) ^ n * (-2 : ℝ) ^ S.card) • ∏ i ∈ S, MvPolynomial.X i := by
      rw [hQ_expand, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← MvPolynomial.smul_eq_C_mul, smul_smul]
    simp only [R, hQ2]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin n)))]
    have htop :
        ((-1 : ℝ) ^ n * (-2 : ℝ) ^ (Finset.univ : Finset (Fin n)).card) •
          ∏ i ∈ (Finset.univ : Finset (Fin n)), MvPolynomial.X i = (2 : ℝ) ^ n • M := by
      simp only [M, Finset.card_univ, Fintype.card_fin]
      congr 1; rw [← mul_pow]; norm_num
    rw [htop]; abel
  have hprod_deg : ∀ S : Finset (Fin n),
      (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ S.card := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_X]; omega
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  rw [hR_eq]
  refine totalDegree_sum_le _ _ fun S hS ↦ ?_
  have hScard : S.card ≤ n - 1 := by
    have hlt : S.card < n := by
      simpa using Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, (Finset.mem_erase.mp hS).1⟩)
    omega
  exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (le_trans (hprod_deg S) hScard)

/-- Infinite family of counterexamples to the literal Theorem 11 bound for $\mathrm{AND}_n$
($n \ge 2$, $d = n - 1$, $\varepsilon = 2^{-(n+1)}$), with $|Z(1, \dots, 1)| = 1 > \frac{1}{2}$. -/
theorem theorem_11_literal_counterexample_and {n : ℕ} (hn : 2 ≤ n) :
    ∃ (P : MvPolynomial (Fin n) ℝ) (Z : BitString n → ℤ),
      P.totalDegree ≤ n - 1 ∧
      IsTorusApproxWith P (1 / (2 : ℝ) ^ (n + 1)) (andBool n) Z ∧
      (∀ a : BitString n, weight a ≤ n - 1 → Z a = 0) ∧
      (∃ a : BitString n,
        (1 / (2 : ℝ) ^ (n + 1)) * (2 : ℝ) ^ ((n - 1) + 1) *
          ((weight a).choose ((n - 1) + 1) : ℝ) < |(Z a : ℝ)|) ∧
      ¬ IsGood (n - 1) (andBool n) (1 / (2 : ℝ) ^ (n + 1)) Z := by
  let P : MvPolynomial (Fin n) ℝ :=
    ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) •
      ((-1 : ℝ) ^ n • (∏ i : Fin n, (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)) -
        (2 : ℝ) ^ n • ∏ i : Fin n, MvPolynomial.X i)
  let Z : BitString n → ℤ := fun a ↦ if ∀ i : Fin n, a i = true then -1 else 0
  have hdeg : P.totalDegree ≤ n - 1 := totalDegree_and_counterexample_poly hn
  have hfull_eq : ∀ a : BitString n, (∀ i, a i = true) → bitStringToSet a = Finset.univ :=
    fun a h ↦ by ext i; simp [mem_bitStringToSet, h i]
  have happrox : IsTorusApproxWith P (1 / (2 : ℝ) ^ (n + 1)) (andBool n) Z := by
    intro a
    have hQeval : evalBool
        (∏ i : Fin n, (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)) a =
        ∏ i : Fin n, (1 - 2 * bitVal ℝ (a i)) := by
      rw [evalBool_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp [evalBool_sub, evalBool_one, evalBool_mul, evalBool_C, evalBool_X]
    have hQabs : |evalBool
        (∏ i : Fin n, (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)) a| = 1 := by
      rw [hQeval, Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ ↦ by cases a i <;> norm_num [bitVal]
    by_cases hall : ∀ i : Fin n, a i = true
    · have hQ1 : evalBool
          (∏ i : Fin n, (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)) a = (-1 : ℝ) ^ n := by
        rw [hQeval]
        simp [fun i ↦ show 1 - 2 * bitVal ℝ (a i) = -1 by rw [hall i]; norm_num [bitVal]]
      have hM1 : evalBool (∏ i : Fin n, MvPolynomial.X i) a = 1 := by
        rw [evalBool_prod]
        exact Finset.prod_eq_one fun i _ ↦ by rw [evalBool_X, hall i]; simp [bitVal]
      have hPeval : evalBool P a = (1 / (2 : ℝ) ^ (n + 1)) * (1 - (2 : ℝ) ^ n) := by
        simp only [P, evalBool_smul, evalBool_sub, hQ1, hM1, mul_one]
        congr 1; rw [← mul_pow]; norm_num
      have hf : andBool n a = true := by
        rw [← setToBitString_bitStringToSet a, hfull_eq a hall, andBool_setToBitString]; simp
      rw [hPeval, hf, show bitVal ℝ true = 1 by simp [bitVal], show Z a = -1 by simp [Z, hall]]
      have hcalc : (1 / (2 : ℝ) ^ (n + 1)) * (1 - (2 : ℝ) ^ n) - 1 / 2 - ((-1 : ℤ) : ℝ) =
          1 / (2 : ℝ) ^ (n + 1) := by push_cast; rw [pow_succ]; field_simp; ring
      rw [hcalc, abs_of_pos (by positivity)]
    · have hM0 : evalBool (∏ i : Fin n, MvPolynomial.X i) a = 0 := by
        rw [evalBool_prod]
        push Not at hall; rcases hall with ⟨i₀, hi₀⟩
        have hfa : a i₀ = false := by cases h : a i₀ <;> simp_all
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [evalBool_X, hfa]; simp [bitVal])
      have hf : andBool n a = false := by
        have hS : bitStringToSet a ≠ Finset.univ := fun hEq ↦ hall fun i ↦
          (mem_bitStringToSet a i).mp (hEq ▸ Finset.mem_univ i)
        rw [← setToBitString_bitStringToSet a, andBool_setToBitString]; simp [hS]
      rw [hf, show bitVal ℝ false = 0 by simp [bitVal], show Z a = 0 by simp [Z, hall]]
      simp only [P, evalBool_smul, evalBool_sub, hM0, mul_zero, sub_zero, zero_div, Int.cast_zero]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hQabs, mul_one,
        abs_of_pos (by positivity)]
  have hZ0 : ∀ a : BitString n, weight a ≤ n - 1 → Z a = 0 := fun a ha ↦ by
    have hnot : ¬ ∀ i : Fin n, a i = true := fun hall ↦ by
      have : weight a = n := by
        rw [← card_bitStringToSet, hfull_eq a hall, Finset.card_univ, Fintype.card_fin]
      omega
    simp [Z, hnot]
  refine ⟨P, Z, hdeg, happrox, hZ0, ?_, not_isGood_of_isTorusApproxWith hdeg happrox⟩
  refine ⟨fun _ ↦ true, ?_⟩
  have hhw : weight (fun _ : Fin n ↦ true) = n := by
    rw [← card_bitStringToSet, hfull_eq _ (fun _ ↦ rfl), Finset.card_univ, Fintype.card_fin]
  rw [hhw, show Z (fun _ : Fin n ↦ true) = -1 by simp [Z],
    Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.choose_self]
  push_cast; rw [abs_neg, abs_one, mul_one, pow_succ]
  have hhalf : (1 : ℝ) / ((2 : ℝ) ^ n * 2) * (2 : ℝ) ^ n = 1 / 2 := by
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  rw [hhalf]; norm_num

/-! ### Sharp Repair of Theorem 11 -/

private lemma theorem_11_ratio_bound (d k : ℕ) (hk : d + 1 ≤ k) :
    (1 : ℝ) + ∑ t ∈ Finset.range (d + 1),
      (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) /
        (((d - t).factorial : ℝ) * ((k - d - 1).factorial : ℝ))) ≤
    (2 : ℝ) ^ (d + 1) * (k.choose (d + 1) : ℝ) := by
  have hterm : ∀ t ∈ Finset.range (d + 1),
      (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) /
        (((d - t).factorial : ℝ) * ((k - d - 1).factorial : ℝ))) ≤
      (k.choose (d + 1) : ℝ) * ((d + 1).choose t : ℝ) := fun t ht ↦ by
    rw [Finset.mem_range] at ht
    have hf1 : ((k - t).factorial : ℝ) = (k - t : ℕ) * ((k - 1 - t).factorial : ℝ) := by
      rw [show k - 1 - t = k - t - 1 by omega]
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k - t ≠ 0)).symm
    have hf2 : ((d + 1 - t).factorial : ℝ) = (d + 1 - t : ℕ) * ((d - t).factorial : ℝ) := by
      rw [show d - t = d + 1 - t - 1 by omega]
      exact_mod_cast (Nat.mul_factorial_pred (by omega : d + 1 - t ≠ 0)).symm
    have hp1 : (0 : ℝ) < (k - t : ℕ) := Nat.cast_pos.mpr (by omega)
    have hp2 : (0 : ℝ) < (d + 1 - t : ℕ) := Nat.cast_pos.mpr (by omega)
    have hident :
        (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) /
          (((d - t).factorial : ℝ) * ((k - d - 1).factorial : ℝ))) * (k - t : ℕ) =
        (k.choose (d + 1) : ℝ) * ((d + 1).choose t : ℝ) * (d + 1 - t : ℕ) := by
      rw [choose_eq_div_factorial (by omega : t ≤ k), choose_eq_div_factorial hk,
        choose_eq_div_factorial (by omega : t ≤ d + 1), hf1, hf2,
        show k - (d + 1) = k - d - 1 by omega]
      field_simp [hp1.ne', hp2.ne', factorial_cast_ne_zero t, factorial_cast_ne_zero (d - t),
        factorial_cast_ne_zero (k - d - 1), factorial_cast_ne_zero (k - 1 - t),
        factorial_cast_ne_zero (d + 1)]
    have hle : ((d + 1 - t : ℕ) : ℝ) ≤ ((k - t : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hnn : 0 ≤ (k.choose (d + 1) : ℝ) * ((d + 1).choose t : ℝ) := by positivity
    nlinarith
  have hsum_le :
      ∑ t ∈ Finset.range (d + 1),
        (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) /
          (((d - t).factorial : ℝ) * ((k - d - 1).factorial : ℝ))) ≤
      (k.choose (d + 1) : ℝ) * ∑ t ∈ Finset.range (d + 1), ((d + 1).choose t : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hsum_choose :
      ∑ t ∈ Finset.range (d + 1), ((d + 1).choose t : ℝ) = (2 : ℝ) ^ (d + 1) - 1 := by
    have hfull : ∑ t ∈ Finset.range (d + 2), ((d + 1).choose t : ℝ) = (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast Nat.sum_range_choose (d + 1)
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hfull; linarith
  have hge1 : (1 : ℝ) ≤ (k.choose (d + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [hsum_choose] at hsum_le; nlinarith

/-- Sharp repaired Theorem 11 (dual form): If $Z(b) = 0$ and $f(b) = 0$ for all $|b| \le d$,
and $|Z(a) + f(a)/2| > \varepsilon 2^{d+1}\binom{|a|}{d+1}$ for some $a \in \{0, 1\}^n$,
then $Z$ is good. -/
theorem theorem_11_isGood {n d : ℕ} {f : BooleanFunction n} {ε : ℝ}
    (hε : 0 ≤ ε) {Z : BitString n → ℤ}
    (hlow : ∀ b : BitString n, weight b ≤ d → Z b = 0 ∧ f b = false)
    {a : BitString n}
    (hgt : ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) <
      |(Z a : ℝ) + bitVal ℝ (f a) / 2|) :
    IsGood d f ε Z := by
  set S : Finset (Fin n) := bitStringToSet a; set k : ℕ := S.card
  have hk_eq : k = weight a := card_bitStringToSet a
  have hk : d + 1 ≤ k := by
    by_contra hlt; rcases hlow a (by omega) with ⟨hZa, hfa⟩
    rw [hZa, hfa, Nat.choose_eq_zero_of_lt (by omega)] at hgt; simp [bitVal] at hgt
  set I : Finset ℕ := Finset.range (d + 1) ∪ {k}
  have hI_sub : I ⊆ Finset.range ((S \ ∅).card + 1) := fun x hx ↦ by
    simp only [Finset.sdiff_empty, I, Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
      at hx ⊢
    rcases hx with hx | rfl <;> omega
  have hI_card : I.card = d + 2 := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_singleton_right.mpr (by rw [Finset.mem_range]; omega))]; simp
  set γ : Finset (Fin n) → ℝ := constr2Vec n ∅ S I
  have hnull : inclusionMatrix n d *ᵥ γ = 0 :=
    lemma_10 (Finset.empty_subset S) (by simpa [k] using hk) hI_sub hI_card
  set q : Polynomial ℝ := constr2Poly k I
  have hsdiff_I : Finset.range (k + 1) \ I = Finset.Ico (d + 1) k := by
    ext x; simp only [I, Finset.mem_sdiff, Finset.mem_range, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_Ico]; omega
  have hq_eval : ∀ x : ℝ, q.eval x = ∏ i ∈ Finset.Ico (d + 1) k, (x - (i : ℝ)) := fun x ↦ by
    simp only [q, constr2Poly_eq, hsdiff_I, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hγS : |γ S| = ((k - d - 1).factorial : ℝ) := by
    simp only [γ, constr2Vec_eq, Finset.empty_subset, Finset.Subset.refl, and_self, ite_true,
      Finset.sdiff_empty, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hq_eval, prod_Ico_sub_right_aux (k - d - 1) (d + 1) k (by omega),
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  have hq_k_pos : 0 < |γ S| := by rw [hγS]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hq_mid : ∀ t : ℕ, d + 1 ≤ t → t < k → q.eval (t : ℝ) = 0 := fun t ht1 ht2 ↦ by
    rw [hq_eval]; exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨ht1, ht2⟩) (sub_self _)
  have hq_low : ∀ t : ℕ, t ≤ d →
      |q.eval (t : ℝ)| = ((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ) := fun t ht ↦ by
    have hpe : ∏ i ∈ Finset.Ico (d + 1) k, |(t : ℝ) - (i : ℝ)| =
        ∏ i ∈ Finset.Ico (d + 1) k, ((i : ℝ) - (t : ℝ)) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))]
    rw [hq_eval, Finset.abs_prod, hpe, eq_div_iff (factorial_cast_ne_zero _), mul_comm]
    exact factorial_mul_prod_Ico_sub t d ht k hk
  have hinner :
      targetVec f Z ⬝ᵥ γ = ((Z a : ℝ) + bitVal ℝ (f a) / 2) * γ S := by
    refine (Finset.sum_eq_single S (fun T _ hTS ↦ ?_) (fun h ↦ absurd (Finset.mem_univ S) h)).trans
      (by simp only [targetVec_eq, S, setToBitString_bitStringToSet])
    by_cases hsub : T ⊆ S
    · have hlt : T.card < k := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS⟩)
      by_cases htd : T.card ≤ d
      · rcases hlow (setToBitString T) (by simpa [weight_setToBitString] using htd) with ⟨hZT, hfT⟩
        simp [targetVec_eq, hZT, hfT, bitVal]
      · simp only [γ, constr2Vec_eq, Finset.empty_subset, true_and, hsub, ite_true,
          Finset.sdiff_empty]
        change targetVec f Z T * ((-1 : ℝ) ^ T.card * q.eval (T.card : ℝ)) = 0
        rw [hq_mid T.card (by omega) hlt, mul_zero, mul_zero]
    · simp [γ, constr2Vec_eq, hsub]
  have hl1 : l1Norm γ / |γ S| ≤ (2 : ℝ) ^ (d + 1) * (k.choose (d + 1) : ℝ) := by
    have hl1_eq : l1Norm γ = ((k - d - 1).factorial : ℝ) + ∑ t ∈ Finset.range (d + 1),
        (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) := by
      change ∑ T : Finset (Fin n), |γ T| = _
      have hpow : ∑ T : Finset (Fin n), |γ T| = ∑ T ∈ S.powerset, |γ T| :=
        (Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ by
          rw [Finset.mem_powerset] at hT; simp [γ, constr2Vec_eq, hT]).symm
      rw [hpow, sum_powerset_eq_sum_powersetCard, Finset.sum_range_succ]
      have hdecomp : Finset.range k = Finset.range (d + 1) ∪ Finset.Ico (d + 1) k := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) k) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hdecomp, Finset.sum_union hdisj, Finset.powersetCard_self, Finset.sum_singleton, hγS]
      have hmid : ∑ t ∈ Finset.Ico (d + 1) k, ∑ T ∈ S.powersetCard t, |γ T| = 0 :=
        Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun T hT ↦ by
          rw [Finset.mem_Ico] at ht; rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
          simp only [γ, constr2Vec_eq, Finset.empty_subset, true_and, hTS, ite_true,
            Finset.sdiff_empty, hTc]
          change |(-1 : ℝ) ^ t * q.eval (t : ℝ)| = 0; rw [hq_mid t ht.1 ht.2, mul_zero, abs_zero]
      have hbot : ∑ t ∈ Finset.range (d + 1), ∑ T ∈ S.powersetCard t, |γ T| =
          ∑ t ∈ Finset.range (d + 1),
            (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        rw [Finset.sum_congr rfl fun T hT ↦ by
          rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
          simp only [γ, constr2Vec_eq, Finset.empty_subset, true_and, hTS, ite_true,
            Finset.sdiff_empty, hTc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hq_low t (by omega), Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [hmid, add_zero, hbot, add_comm]
    rw [hl1_eq, hγS, add_div, div_self (factorial_cast_ne_zero _), Finset.sum_div]
    have hdiv : ∑ t ∈ Finset.range (d + 1),
          (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) /
            ((k - d - 1).factorial : ℝ) =
        ∑ t ∈ Finset.range (d + 1), (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) /
          (((d - t).factorial : ℝ) * ((k - d - 1).factorial : ℝ))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiv]
    exact theorem_11_ratio_bound d k hk
  refine ⟨γ, hnull, ?_⟩
  rw [hinner, abs_mul]
  have h1 : ε * (l1Norm γ / |γ S|) < |(Z a : ℝ) + bitVal ℝ (f a) / 2| := by
    calc ε * (l1Norm γ / |γ S|)
        ≤ ε * ((2 : ℝ) ^ (d + 1) * (k.choose (d + 1) : ℝ)) := mul_le_mul_of_nonneg_left hl1 hε
      _ = ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) := by rw [hk_eq]; ring
      _ < |(Z a : ℝ) + bitVal ℝ (f a) / 2| := hgt
  have h2 := mul_lt_mul_of_pos_right h1 hq_k_pos
  have hcancel : ε * (l1Norm γ / |γ S|) * |γ S| = ε * l1Norm γ := by field_simp [hq_k_pos.ne']
  rwa [hcancel] at h2

/-- Sharp repaired Theorem 11 (polynomial form): If $P$ of degree at most $d$ is a torus
$\varepsilon$-approximation to $f$ with integer part $Z$, and $Z(b) = f(b) = 0$ for all
$|b| \le d$, then $|Z(a) + f(a)/2| \le \varepsilon 2^{d+1}\binom{|a|}{d+1}$ for every
$a \in \{0, 1\}^n$. -/
theorem theorem_11 {n d : ℕ} {f : BooleanFunction n} {ε : ℝ}
    (hε : 0 ≤ ε) {P : MvPolynomial (Fin n) ℝ} (hdeg : P.totalDegree ≤ d)
    {Z : BitString n → ℤ} (happrox : IsTorusApproxWith P ε f Z)
    (hlow : ∀ b : BitString n, weight b ≤ d → Z b = 0 ∧ f b = false)
    (a : BitString n) :
    |(Z a : ℝ) + bitVal ℝ (f a) / 2| ≤
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) := by
  by_contra hlt
  push Not at hlt
  exact not_isGood_of_isTorusApproxWith hdeg happrox (theorem_11_isGood hε hlow hlt)

/-- Corollary of repaired Theorem 11 bounding $|Z(a)|$ directly:
$|Z(a)| \le \varepsilon 2^{d+1}\binom{|a|}{d+1} + \frac{1}{2}$. -/
theorem theorem_11_abs_Z_le {n d : ℕ} {f : BooleanFunction n} {ε : ℝ}
    (hε : 0 ≤ ε) {P : MvPolynomial (Fin n) ℝ} (hdeg : P.totalDegree ≤ d)
    {Z : BitString n → ℤ} (happrox : IsTorusApproxWith P ε f Z)
    (hlow : ∀ b : BitString n, weight b ≤ d → Z b = 0 ∧ f b = false)
    (a : BitString n) :
    |(Z a : ℝ)| ≤ ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) + 1 / 2 := by
  have h1 := theorem_11 hε hdeg happrox hlow a
  have h2 : |bitVal ℝ (f a) / 2| ≤ 1 / 2 := by
    cases f a <;> simp [bitVal]
  have htri : |(Z a : ℝ)| ≤ |(Z a : ℝ) + bitVal ℝ (f a) / 2| + |bitVal ℝ (f a) / 2| := by
    conv_lhs => rw [show (Z a : ℝ) = ((Z a : ℝ) + bitVal ℝ (f a) / 2) - bitVal ℝ (f a) / 2 by ring]
    exact abs_sub _ _
  linarith

/-- Specialization of repaired Theorem 11 to $f = \mathrm{MAJORITY}_n$ with $2d < n$. -/
theorem theorem_11_maj {n d : ℕ} (hd : 2 * d < n) {ε : ℝ} (hε : 0 ≤ ε)
    {P : MvPolynomial (Fin n) ℝ} (hdeg : P.totalDegree ≤ d)
    {Z : BitString n → ℤ} (happrox : IsTorusApproxWith P ε (Cslib.majority n) Z)
    (hZ0 : ∀ b : BitString n, weight b ≤ d → Z b = 0)
    (a : BitString n) :
    |(Z a : ℝ) + bitVal ℝ (Cslib.majority n a) / 2| ≤
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) :=
  theorem_11 hε hdeg happrox (fun b hb ↦ ⟨hZ0 b hb, majority_eq_false_of_lt (by omega)⟩) a

/-! ### Theorem 12: Unique Determination of $Z(a)$ for $|a| \ge (d + 1)^2$ -/

/-- Weighted Hamming-layer average $R_{a, a'}$ appearing in Theorem 12. -/
noncomputable def theorem12R {n : ℕ} (d : ℕ) (f : BooleanFunction n)
    (Z : BitString n → ℤ) (a a' : Finset (Fin n)) : ℝ :=
  2 * ∑ i ∈ Finset.Icc 1 (d + 1),
    (-1 : ℝ) ^ i * (((d + 1).choose i : ℝ) / ((d + i + 1).choose i : ℝ)) *
      ((∑ b ∈ Finset.univ.filter
          (fun b : Finset (Fin n) ↦ a' ⊆ b ∧ b ⊆ a ∧ b.card = a.card - i ^ 2),
          targetVec f Z b) / ((((d + 1) ^ 2).choose (i ^ 2)) : ℝ))

lemma theorem12R_eq_zero_of_forall_zero {n d : ℕ} {f : BooleanFunction n}
    {Z : BitString n → ℤ} {a a' : Finset (Fin n)} (ha : 1 ≤ a.card)
    (h : ∀ b : Finset (Fin n), a' ⊆ b → b ⊆ a → b.card < a.card → targetVec f Z b = 0) :
    theorem12R d f Z a a' = 0 :=
  mul_eq_zero_of_right 2 <| Finset.sum_eq_zero fun i hi ↦ by
    have hi1 : 1 ≤ i ^ 2 := by nlinarith [(Finset.mem_Icc.mp hi).1]
    have hsum : ∑ b ∈ Finset.univ.filter (fun b ↦ a' ⊆ b ∧ b ⊆ a ∧ b.card = a.card - i ^ 2),
        targetVec f Z b = 0 := Finset.sum_eq_zero fun b hb ↦ by
      rcases (Finset.mem_filter.mp hb).2 with ⟨h1, h2, h3⟩; exact h b h1 h2 (by omega)
    simp [hsum]

private lemma neg_one_pow_sq (i : ℕ) : (-1 : ℝ) ^ (i ^ 2) = (-1 : ℝ) ^ i := by
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, (h.pow_of_ne_zero two_ne_zero).neg_one_pow]
  · rw [h.neg_one_pow, h.pow.neg_one_pow]

private lemma theorem_12_poly_eval_pos (d : ℕ) :
    let K := (d + 1) ^ 2
    let I := (Finset.range (d + 2)).image (fun i ↦ K - i ^ 2)
    0 < (constr2Poly K I).eval (K : ℝ) := by
  intro K I; rw [constr2Poly_eq, Polynomial.eval_prod]
  refine Finset.prod_pos fun j hj ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.mem_sdiff, Finset.mem_range] at hj
  have hne : j ≠ K := fun hEq ↦ hj.2 (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
    by simp [hEq]⟩)
  linarith [show (j : ℝ) < (K : ℝ) from Nat.cast_lt.mpr (by omega)]

private lemma theorem_12_key_ratio (d i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ d + 1) :
    let K := (d + 1) ^ 2
    let I := (Finset.range (d + 2)).image (fun j ↦ K - j ^ 2)
    (-1 : ℝ) ^ (i ^ 2) * (K.choose (i ^ 2) : ℝ) *
      ((constr2Poly K I).eval ((K - i ^ 2 : ℕ) : ℝ) / (constr2Poly K I).eval (K : ℝ)) =
    (-1 : ℝ) ^ i * 2 * (((d + 1).choose i : ℝ) / ((d + i + 1).choose i : ℝ)) := by
  intro K I
  set S : Finset ℕ := (Finset.Icc 1 (d + 1)).image (fun j ↦ j ^ 2)
  have hK_ge : i ^ 2 ≤ K := Nat.pow_le_pow_left hi2 2
  have hi2_pos : 1 ≤ i ^ 2 := Nat.one_le_pow 2 i hi1
  have hI_bij : Finset.range (K + 1) \ I = (Finset.Icc 1 K \ S).image (fun u ↦ K - u) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, Finset.mem_Icc, I, S]
    constructor
    · rintro ⟨hx, hnot⟩
      refine ⟨K - x, ⟨⟨?_, by omega⟩, ?_⟩, by omega⟩
      · have : x ≠ K := fun hEq ↦ hnot ⟨0, by omega, by simp [hEq]⟩; omega
      · rintro ⟨j, ⟨_, hj2⟩, hju⟩
        have hjK : j ^ 2 ≤ K := Nat.pow_le_pow_left hj2 2; exact hnot ⟨j, by omega, by omega⟩
    · rintro ⟨u, ⟨⟨hu1, hu2⟩, hnot⟩, rfl⟩
      refine ⟨by omega, ?_⟩; rintro ⟨j, hj, hEq⟩
      by_cases hj0 : j = 0
      · subst hj0; simp at hEq; omega
      · have hjK : j ^ 2 ≤ K := Nat.pow_le_pow_left (by omega : j ≤ d + 1) 2
        exact hnot ⟨j, ⟨by omega, by omega⟩, by omega⟩
  have hq_at : ∀ t : ℝ, (constr2Poly K I).eval ((K : ℝ) - t) =
      ∏ u ∈ Finset.Icc 1 K \ S, ((u : ℝ) - t) := fun t ↦ by
    have hsub_inj : Set.InjOn (fun u ↦ K - u) ↑(Finset.Icc 1 K \ S) := fun u₁ hu₁ u₂ hu₂ hEq ↦ by
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc] at hu₁ hu₂; dsimp only at hEq; omega
    rw [constr2Poly_eq, hI_bij, Polynomial.eval_prod, Finset.prod_image hsub_inj]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_Icc] at hu
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Nat.cast_sub hu.1.2]; ring
  have hqK : (constr2Poly K I).eval (K : ℝ) = ∏ u ∈ Finset.Icc 1 K \ S, (u : ℝ) := by
    simpa using hq_at 0
  have hqKi : (constr2Poly K I).eval ((K - i ^ 2 : ℕ) : ℝ) =
      ∏ u ∈ Finset.Icc 1 K \ S, ((u : ℝ) - ((i ^ 2 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hK_ge]; exact hq_at ((i ^ 2 : ℕ) : ℝ)
  have hS_sub : S ⊆ Finset.Icc 1 K := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩; rw [Finset.mem_Icc] at hj ⊢
    exact ⟨Nat.one_le_pow 2 j hj.1, Nat.pow_le_pow_left hj.2 2⟩
  have hsq_inj : Function.Injective (fun j : ℕ ↦ j ^ 2) :=
    Nat.pow_left_injective (by norm_num : 2 ≠ 0)
  have hprod_S : ∏ u ∈ S, (u : ℝ) = ((d + 1).factorial : ℝ) ^ 2 := by
    rw [Finset.prod_image fun _ _ _ _ h ↦ hsq_inj h]
    trans (∏ j ∈ Finset.Icc 1 (d + 1), (j : ℝ)) ^ 2
    · rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
    · rw [prod_Icc_one_eq_factorial]
  have hqK_eq : (constr2Poly K I).eval (K : ℝ) =
      (K.factorial : ℝ) / ((d + 1).factorial : ℝ) ^ 2 := by
    rw [hqK, eq_div_iff (by positivity : ((d + 1).factorial : ℝ) ^ 2 ≠ 0), ← hprod_S,
      Finset.prod_sdiff hS_sub, prod_Icc_one_eq_factorial]
  have hprod_Ki_full :
      (∏ u ∈ Finset.Icc 1 K \ S, ((u : ℝ) - ((i ^ 2 : ℕ) : ℝ))) *
      (∏ u ∈ S.erase (i ^ 2), ((u : ℝ) - ((i ^ 2 : ℕ) : ℝ))) =
      (-1 : ℝ) ^ (i ^ 2 - 1) * (((i ^ 2 - 1).factorial : ℝ) * ((K - i ^ 2).factorial : ℝ)) := by
    have hdisj : Disjoint (Finset.Icc 1 K \ S) (S.erase (i ^ 2)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_of_mem_erase h2)
    have hi2_mem : i ^ 2 ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
    have hunion : (Finset.Icc 1 K \ S) ∪ S.erase (i ^ 2) = (Finset.Icc 1 K).erase (i ^ 2) := by
      ext u; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨hn, hS⟩)
        · exact ⟨fun h ↦ h2 (h ▸ hi2_mem), h1⟩
        · exact ⟨hn, hS_sub hS⟩
      · rintro ⟨hn, h1⟩
        by_cases hS : u ∈ S
        · exact Or.inr ⟨hn, hS⟩
        · exact Or.inl ⟨h1, hS⟩
    rw [← Finset.prod_union hdisj, hunion, prod_Icc_erase_sub hi2_pos hK_ge]
    ring
  have hprod_S_erase :
      ∏ u ∈ S.erase (i ^ 2), ((u : ℝ) - ((i ^ 2 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ (i - 1) * (((i - 1).factorial : ℝ) * ((d + 1 - i).factorial : ℝ) *
        ((d + i + 1).factorial : ℝ) / ((2 * (i : ℝ)) * (i.factorial : ℝ))) := by
    have hSerase : S.erase (i ^ 2) = ((Finset.Icc 1 (d + 1)).erase i).image (fun j ↦ j ^ 2) := by
      ext u; simp only [S, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hn, ⟨j, hj, rfl⟩⟩; exact ⟨j, ⟨fun h ↦ hn (by subst h; rfl), hj⟩, rfl⟩
      · rintro ⟨j, ⟨hn, hj⟩, rfl⟩; exact ⟨fun h ↦ hn (hsq_inj h), ⟨j, hj, rfl⟩⟩
    rw [hSerase, Finset.prod_image fun _ _ _ _ h ↦ hsq_inj h]
    have hfac :
        ∏ j ∈ (Finset.Icc 1 (d + 1)).erase i, (((j ^ 2 : ℕ) : ℝ) - ((i ^ 2 : ℕ) : ℝ)) =
        (∏ j ∈ (Finset.Icc 1 (d + 1)).erase i, ((j : ℝ) - (i : ℝ))) *
        (∏ j ∈ (Finset.Icc 1 (d + 1)).erase i, ((j : ℝ) + (i : ℝ))) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    have hplus :
        ∏ j ∈ (Finset.Icc 1 (d + 1)).erase i, ((j : ℝ) + (i : ℝ)) =
        ((d + i + 1).factorial : ℝ) / ((2 * (i : ℝ)) * (i.factorial : ℝ)) := by
      have hi_ne : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < i)).ne'
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hi_ne) (factorial_cast_ne_zero i))]
      have hmul := Finset.mul_prod_erase (Finset.Icc 1 (d + 1))
        (fun j ↦ (j : ℝ) + (i : ℝ)) (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
      have hfull := prod_Icc_add_eq_factorial (d + 1) i
      rw [show d + 1 + i = d + i + 1 by omega] at hfull
      calc (∏ j ∈ (Finset.Icc 1 (d + 1)).erase i, ((j : ℝ) + (i : ℝ))) *
              (2 * (i : ℝ) * (i.factorial : ℝ))
          = (i.factorial : ℝ) * (((i : ℝ) + (i : ℝ)) *
              ∏ j ∈ (Finset.Icc 1 (d + 1)).erase i, ((j : ℝ) + (i : ℝ))) := by ring
        _ = (i.factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (d + 1), ((j : ℝ) + (i : ℝ)) := by rw [hmul]
        _ = ((d + i + 1).factorial : ℝ) := hfull
    rw [hfac, prod_Icc_erase_sub hi1 hi2, hplus]; ring
  have hprod_S_erase_ne : ∏ u ∈ S.erase (i ^ 2), ((u : ℝ) - ((i ^ 2 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu ↦
      sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_erase.mp hu).1)
  have hqKi_eq : (constr2Poly K I).eval ((K - i ^ 2 : ℕ) : ℝ) =
      ((-1 : ℝ) ^ (i ^ 2 - 1) * (((i ^ 2 - 1).factorial : ℝ) * ((K - i ^ 2).factorial : ℝ))) /
      ((-1 : ℝ) ^ (i - 1) * (((i - 1).factorial : ℝ) * ((d + 1 - i).factorial : ℝ) *
        ((d + i + 1).factorial : ℝ) / ((2 * (i : ℝ)) * (i.factorial : ℝ)))) := by
    rw [hqKi, ← hprod_S_erase]; exact eq_div_of_mul_eq hprod_S_erase_ne hprod_Ki_full
  have hsign : (-1 : ℝ) ^ (i ^ 2 - 1) = (-1 : ℝ) ^ (i - 1) := by
    have hev : Even (i ^ 2 - 1 + (i - 1)) := by
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨2 * k ^ 2 + k - 1, ?_⟩
        have : 1 ≤ k := by omega
        have hsq : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      · refine ⟨2 * k ^ 2 + 3 * k, ?_⟩
        have hsq : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
        omega
    have hmul : (-1 : ℝ) ^ (i ^ 2 - 1) * (-1 : ℝ) ^ (i - 1) = 1 := by
      rw [← pow_add]; exact hev.neg_one_pow
    have hsq : (-1 : ℝ) ^ (i - 1) * (-1 : ℝ) ^ (i - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℝ) ^ (i - 1) * hmul - (-1 : ℝ) ^ (i ^ 2 - 1) * hsq
  have hfact_i2 : ((i ^ 2).factorial : ℝ) = ((i : ℝ) ^ 2) * ((i ^ 2 - 1).factorial : ℝ) := by
    have h : ((i ^ 2).factorial : ℝ) = ((i ^ 2 : ℕ) : ℝ) * ((i ^ 2 - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : i ^ 2 ≠ 0)).symm
    simpa [Nat.cast_pow] using h
  have hfact_i : (i.factorial : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : i ≠ 0)).symm
  rw [neg_one_pow_sq, hqK_eq, hqKi_eq, hsign, choose_eq_div_factorial hK_ge,
    choose_eq_div_factorial hi2, choose_eq_div_factorial (by omega : i ≤ d + i + 1),
    show d + i + 1 - i = d + 1 by omega, hfact_i2, hfact_i]
  have hi_ne : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < i)).ne'
  have hneg1 : (-1 : ℝ) ^ (i - 1) ≠ 0 := by positivity
  field_simp [factorial_cast_ne_zero K, factorial_cast_ne_zero (d + 1),
    factorial_cast_ne_zero (i - 1), factorial_cast_ne_zero (d + 1 - i),
    factorial_cast_ne_zero (d + i + 1), factorial_cast_ne_zero (i ^ 2 - 1),
    factorial_cast_ne_zero (K - i ^ 2), hi_ne, hneg1]

/-- Theorem 12: For $n \ge 1$ and $d < \sqrt{n} - 1$, if $a' \subseteq a \subseteq [n]$ satisfy
$|a| \ge (d + 1)^2$ and $|a'| = |a| - (d + 1)^2$, and
$|Z(a) + R_{a, a'} + f(a)/2| > 1/\sqrt{n}$, then $Z$ is good with $\varepsilon = 1/(20n)$. -/
theorem theorem_12 {n d : ℕ} (hn : 1 ≤ n) (hd : (d : ℝ) < Real.sqrt (n : ℝ) - 1)
    {f : BooleanFunction n} {Z : BitString n → ℤ}
    {a a' : Finset (Fin n)} (ha : (d + 1) ^ 2 ≤ a.card)
    (haa' : a' ⊆ a) (ha'card : a'.card = a.card - (d + 1) ^ 2)
    (hgt : 1 / Real.sqrt (n : ℝ) <
      |(Z (setToBitString a) : ℝ) + theorem12R d f Z a a' +
        bitVal ℝ (f (setToBitString a)) / 2|) :
    IsGood d f (1 / (20 * (n : ℝ))) Z := by
  set K : ℕ := (d + 1) ^ 2
  have hdiff_card : (a \ a').card = K := by rw [card_sdiff_eq haa', ha'card]; omega
  set I : Finset ℕ := (Finset.range (d + 2)).image (fun i ↦ K - i ^ 2)
  have hI_sub : I ⊆ Finset.range ((a \ a').card + 1) := by
    rw [hdiff_card]; intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢; omega
  have hI_inj : Set.InjOn (fun i : ℕ ↦ K - i ^ 2) (Finset.range (d + 2)) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    dsimp only at hEq
    have h1 : i₁ ^ 2 ≤ K := Nat.pow_le_pow_left (by omega : i₁ ≤ d + 1) 2
    have h2 : i₂ ^ 2 ≤ K := Nat.pow_le_pow_left (by omega : i₂ ≤ d + 1) 2
    have hsq : i₁ ^ 2 = i₂ ^ 2 := by omega
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have hI_card : I.card = d + 2 := by rw [Finset.card_image_of_injOn hI_inj, Finset.card_range]
  have hk : d + 1 ≤ (a \ a').card := by
    rw [hdiff_card]
    exact Nat.le_self_pow (by norm_num : 2 ≠ 0) (d + 1)
  set γ : Finset (Fin n) → ℝ := constr2Vec n a' a I
  have hnull : inclusionMatrix n d *ᵥ γ = 0 := lemma_10 haa' hk hI_sub hI_card
  set q : Polynomial ℝ := constr2Poly K I
  have hqK_pos : 0 < q.eval (K : ℝ) := theorem_12_poly_eval_pos d
  have hq_zero : ∀ t : ℕ, t ≤ K → t ∉ I → q.eval (t : ℝ) = 0 := fun t ht1 ht2 ↦ by
    dsimp only [q]
    rw [constr2Poly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ht2⟩)
      (by simp)
  have hγ_eq : ∀ b : Finset (Fin n),
      γ b = if a' ⊆ b ∧ b ⊆ a then
        (-1 : ℝ) ^ b.card * q.eval (((b \ a').card : ℕ) : ℝ)
      else 0 := fun b ↦ by simp only [γ, constr2Vec_eq, hdiff_card, q]
  let layer : ℕ → Finset (Finset (Fin n)) := fun i ↦
    Finset.univ.filter (fun b : Finset (Fin n) ↦ a' ⊆ b ∧ b ⊆ a ∧ b.card = a.card - i ^ 2)
  have hlayer_card : ∀ i ∈ Finset.range (d + 2), (layer i).card = K.choose (i ^ 2) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hiK : i ^ 2 ≤ K := Nat.pow_le_pow_left (by omega : i ≤ d + 1) 2
    have hbij : (layer i).card = ((a \ a').powersetCard (K - i ^ 2)).card := by
      refine Finset.card_bij (fun b _ ↦ b \ a') ?_ ?_ ?_
      · intro b hb
        simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff hb.2.1 (Finset.Subset.refl _), ?_⟩
        rw [card_sdiff_eq hb.1, hb.2.2, ha'card]; omega
      · intro b₁ hb₁ b₂ hb₂ hEq
        simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        rw [← Finset.union_sdiff_of_subset hb₁.1, ← Finset.union_sdiff_of_subset hb₂.1, hEq]
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        refine ⟨a' ∪ U, ?_, ?_⟩
        · simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdj : Disjoint a' U := Finset.disjoint_of_subset_right hU.1 Finset.disjoint_sdiff
          refine ⟨Finset.subset_union_left,
            Finset.union_subset haa' (hU.1.trans Finset.sdiff_subset), ?_⟩
          rw [Finset.card_union_of_disjoint hdj, hU.2, ha'card]; omega
        · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hn⟩
            · exact absurd h hn
            · exact h
          · exact fun h ↦ ⟨Or.inr h, (Finset.mem_sdiff.mp (hU.1 h)).2⟩
    rw [hbij, Finset.card_powersetCard, hdiff_card, Nat.choose_symm hiK]
  have hsupport : ∀ b : Finset (Fin n), γ b ≠ 0 → ∃ i ∈ Finset.range (d + 2), b ∈ layer i := by
    intro b hb
    rw [hγ_eq] at hb
    by_cases hsub : a' ⊆ b ∧ b ⊆ a
    · simp only [hsub, and_self, ite_true] at hb
      have hle : (b \ a').card ≤ K := by
        rw [← hdiff_card]
        exact Finset.card_le_card (Finset.sdiff_subset_sdiff hsub.2 (Finset.Subset.refl _))
      have hmemI : (b \ a').card ∈ I := by
        by_contra hnot
        exact hb (by rw [hq_zero _ hle hnot, mul_zero])
      rcases Finset.mem_image.mp hmemI with ⟨i, hi, hEq⟩
      refine ⟨i, hi, ?_⟩
      simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard := card_sdiff_eq hsub.1
      have ha'b : a'.card ≤ b.card := Finset.card_le_card hsub.1
      have hiK : i ^ 2 ≤ K := Nat.pow_le_pow_left (by rw [Finset.mem_range] at hi; omega) 2
      exact ⟨hsub.1, hsub.2, by omega⟩
    · simp [hsub] at hb
  have hlayer_disj : Set.PairwiseDisjoint (Finset.range (d + 2) : Set ℕ) layer := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro b hb₁ hb₂
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    have h1 : i₁ ^ 2 ≤ a.card := le_trans (Nat.pow_le_pow_left (by omega : i₁ ≤ d + 1) 2) ha
    have h2 : i₂ ^ 2 ≤ a.card := le_trans (Nat.pow_le_pow_left (by omega : i₂ ≤ d + 1) 2) ha
    have hsq : i₁ ^ 2 = i₂ ^ 2 := by omega
    exact hne (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
  have hsum_layer : ∀ g : Finset (Fin n) → ℝ, (∀ T, γ T = 0 → g T = 0) →
      ∑ T : Finset (Fin n), g T = ∑ i ∈ Finset.range (d + 2), ∑ b ∈ layer i, g b := fun g hg ↦ by
    rw [← Finset.sum_biUnion hlayer_disj]
    exact (Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ hg T (by
      by_contra hne; rcases hsupport T hne with ⟨i, hi, hTi⟩
      exact hT (Finset.mem_biUnion.mpr ⟨i, hi, hTi⟩))).symm
  have hγ_on_layer : ∀ i ∈ Finset.range (d + 2), ∀ b ∈ layer i,
      γ b = (-1 : ℝ) ^ a.card * ((-1 : ℝ) ^ (i ^ 2) * q.eval ((K - i ^ 2 : ℕ) : ℝ)) := by
    intro i hi b hb
    rw [Finset.mem_range] at hi
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [hγ_eq, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hb.1, hb.2.1⟩ hn]
    have hiK : i ^ 2 ≤ K := Nat.pow_le_pow_left (by omega : i ≤ d + 1) 2
    have hbsdiff : (b \ a').card = K - i ^ 2 := by rw [card_sdiff_eq hb.1, hb.2.2, ha'card]; omega
    have hpow : (-1 : ℝ) ^ b.card = (-1 : ℝ) ^ a.card * (-1 : ℝ) ^ (i ^ 2) := by
      have ha_eq : a.card = b.card + i ^ 2 := by omega
      rw [ha_eq, pow_add]
      have hsq : (-1 : ℝ) ^ (i ^ 2) * (-1 : ℝ) ^ (i ^ 2) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination -((-1 : ℝ) ^ b.card) * hsq
    rw [hbsdiff, hpow]; ring
  have hinner_eq :
      (targetVec f Z ⬝ᵥ γ) / ((-1 : ℝ) ^ a.card * q.eval (K : ℝ)) =
      (Z (setToBitString a) : ℝ) + theorem12R d f Z a a' +
        bitVal ℝ (f (setToBitString a)) / 2 := by
    change (∑ T : Finset (Fin n), targetVec f Z T * γ T) / _ = _
    rw [hsum_layer _ fun T h ↦ by rw [h, mul_zero]]
    have hfac :
        ∑ i ∈ Finset.range (d + 2), ∑ b ∈ layer i, targetVec f Z b * γ b =
        (-1 : ℝ) ^ a.card * ∑ i ∈ Finset.range (d + 2),
          (-1 : ℝ) ^ (i ^ 2) * q.eval ((K - i ^ 2 : ℕ) : ℝ) *
            ∑ b ∈ layer i, targetVec f Z b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ by rw [hγ_on_layer i hi b hb]; ring
    rw [hfac, mul_div_mul_left _ _ (by positivity : (-1 : ℝ) ^ a.card ≠ 0),
      Finset.sum_div, Finset.sum_range_succ']
    have hlayer0 : layer 0 = {a} := by
      ext b; simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        zero_pow (by norm_num : 2 ≠ 0), Nat.sub_zero]
      constructor
      · rintro ⟨_, hba, hc⟩; exact Finset.eq_of_subset_of_card_le hba (by omega)
      · rintro rfl; exact ⟨haa', Finset.Subset.refl _, rfl⟩
    have h0term :
        (-1 : ℝ) ^ (0 ^ 2) * q.eval ((K - 0 ^ 2 : ℕ) : ℝ) *
          (∑ b ∈ layer 0, targetVec f Z b) / q.eval (K : ℝ) =
        (Z (setToBitString a) : ℝ) + bitVal ℝ (f (setToBitString a)) / 2 := by
      rw [hlayer0, Finset.sum_singleton]; simp [targetVec_eq, hqK_pos.ne']
    rw [h0term]
    have htail :
        ∑ j ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ ((j + 1) ^ 2) * q.eval ((K - (j + 1) ^ 2 : ℕ) : ℝ) *
            (∑ b ∈ layer (j + 1), targetVec f Z b) / q.eval (K : ℝ) =
        theorem12R d f Z a a' := by
      unfold theorem12R
      have hIcc : Finset.Icc 1 (d + 1) = (Finset.range (d + 1)).image (· + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨j, hj, hEq⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hkey := theorem_12_key_ratio d (j + 1) (by omega) (by omega)
      have hc_pos : (0 : ℝ) < (K.choose ((j + 1) ^ 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.pow_le_pow_left (by omega : j + 1 ≤ d + 1) 2)
      have hstep :
          (-1 : ℝ) ^ ((j + 1) ^ 2) * q.eval ((K - (j + 1) ^ 2 : ℕ) : ℝ) / q.eval (K : ℝ) =
          (-1 : ℝ) ^ (j + 1) * 2 *
            (((d + 1).choose (j + 1) : ℝ) / ((d + (j + 1) + 1).choose (j + 1) : ℝ)) /
            (K.choose ((j + 1) ^ 2) : ℝ) := by
        rw [eq_div_iff hc_pos.ne']
        convert hkey using 1; ring
      calc (-1 : ℝ) ^ ((j + 1) ^ 2) * q.eval ((K - (j + 1) ^ 2 : ℕ) : ℝ) *
              (∑ b ∈ layer (j + 1), targetVec f Z b) / q.eval (K : ℝ)
          = ((-1 : ℝ) ^ ((j + 1) ^ 2) * q.eval ((K - (j + 1) ^ 2 : ℕ) : ℝ) / q.eval (K : ℝ)) *
              (∑ b ∈ layer (j + 1), targetVec f Z b) := by ring
        _ = _ := by rw [hstep]; ring
    rw [htail]; ring
  have hl1_le : l1Norm γ / q.eval (K : ℝ) ≤ 2 * (d : ℝ) + 3 := by
    change (∑ T : Finset (Fin n), |γ T|) / q.eval (K : ℝ) ≤ _
    rw [hsum_layer _ fun T h ↦ by rw [h, abs_zero], Finset.sum_div, Finset.sum_range_succ']
    have h0 : (∑ b ∈ layer 0, |γ b|) / q.eval (K : ℝ) = 1 := by
      have h1 : ∑ b ∈ layer 0, |γ b| = ∑ _b ∈ layer 0, q.eval (K : ℝ) :=
        Finset.sum_congr rfl fun b hb ↦ by
          rw [hγ_on_layer 0 (Finset.mem_range.mpr (by omega)) b hb]; simp [abs_of_pos hqK_pos]
      rw [h1, Finset.sum_const, nsmul_eq_mul, hlayer_card 0 (Finset.mem_range.mpr (by omega))]
      simp [hqK_pos.ne']
    rw [h0]
    have htail_le :
        ∑ j ∈ Finset.range (d + 1), (∑ b ∈ layer (j + 1), |γ b|) / q.eval (K : ℝ) ≤
        ∑ _j ∈ Finset.range (d + 1), (2 : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_mem : j + 1 ∈ Finset.range (d + 2) := Finset.mem_range.mpr (by omega)
      have hc : ∑ b ∈ layer (j + 1), |γ b| =
          (K.choose ((j + 1) ^ 2) : ℝ) * |q.eval ((K - (j + 1) ^ 2 : ℕ) : ℝ)| := by
        rw [Finset.sum_congr rfl fun b hb ↦ by
          rw [hγ_on_layer (j + 1) hj_mem b hb, abs_mul, abs_mul, abs_pow, abs_pow,
            abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul],
          Finset.sum_const, nsmul_eq_mul, hlayer_card (j + 1) hj_mem]
      rw [hc]
      have habs := congr_arg abs (theorem_12_key_ratio d (j + 1) (by omega) (by omega))
      change |(-1 : ℝ) ^ ((j + 1) ^ 2) * (K.choose ((j + 1) ^ 2) : ℝ) *
          (q.eval ((K - (j + 1) ^ 2 : ℕ) : ℝ) / q.eval (K : ℝ))| = _ at habs
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hqK_pos, ← mul_div_assoc,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (show (0 : ℝ) ≤ ((d + 1).choose (j + 1) : ℝ) /
          ((d + (j + 1) + 1).choose (j + 1) : ℝ) by positivity)] at habs
      rw [habs]
      have hden : (0 : ℝ) < ((d + (j + 1) + 1).choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ d + (j + 1) + 1)
      have hle1 : ((d + 1).choose (j + 1) : ℝ) / ((d + (j + 1) + 1).choose (j + 1) : ℝ) ≤ 1 :=
        (div_le_one hden).mpr (by exact_mod_cast Nat.choose_le_choose (j + 1) (by omega))
      linarith
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      at htail_le
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hε_bound : (1 / (20 * (n : ℝ))) * (l1Norm γ / q.eval (K : ℝ)) < 1 / Real.sqrt (n : ℝ) := by
    have hstep1 := mul_lt_mul_of_pos_left (show l1Norm γ / q.eval (K : ℝ) < 20 * Real.sqrt (n : ℝ)
      by linarith) (show (0 : ℝ) < 1 / (20 * (n : ℝ)) by positivity)
    have hstep2 : (1 / (20 * (n : ℝ))) * (20 * Real.sqrt (n : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; linarith
    linarith
  refine ⟨γ, hnull, ?_⟩
  have hstrict : (1 / (20 * (n : ℝ))) * (l1Norm γ / q.eval (K : ℝ)) <
      |targetVec f Z ⬝ᵥ γ| / q.eval (K : ℝ) := by
    have h := lt_trans hε_bound hgt
    rw [← hinner_eq, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hqK_pos] at h
    exact h
  have hmul := mul_lt_mul_of_pos_right hstrict hqK_pos
  have hL : (1 / (20 * (n : ℝ))) * (l1Norm γ / q.eval (K : ℝ)) * q.eval (K : ℝ) =
      1 / (20 * (n : ℝ)) * l1Norm γ := by field_simp [hqK_pos.ne']
  have hR : |targetVec f Z ⬝ᵥ γ| / q.eval (K : ℝ) * q.eval (K : ℝ) =
      |targetVec f Z ⬝ᵥ γ| := by field_simp [hqK_pos.ne']
  rwa [hL, hR] at hmul

/-- Consequence of Theorem 12: For $n \ge 5$ and $d < \sqrt{n} - 1$, if $Z_1, Z_2$ agree on all
strict subsets of $a$ containing $a'$ (where $a' \subseteq a$ and $|a'| = |a| - (d + 1)^2$) and
neither $Z_1$ nor $Z_2$ is good for $\varepsilon = 1/(20n)$, then $Z_1(a) = Z_2(a)$. -/
theorem theorem_12_unique_Z {n d : ℕ} (hn : 5 ≤ n) (hd : (d : ℝ) < Real.sqrt (n : ℝ) - 1)
    {f : BooleanFunction n} {Z₁ Z₂ : BitString n → ℤ}
    (h1 : ¬ IsGood d f (1 / (20 * (n : ℝ))) Z₁)
    (h2 : ¬ IsGood d f (1 / (20 * (n : ℝ))) Z₂)
    {a a' : Finset (Fin n)} (ha : (d + 1) ^ 2 ≤ a.card)
    (haa' : a' ⊆ a) (ha'card : a'.card = a.card - (d + 1) ^ 2)
    (hagree : ∀ b : Finset (Fin n), a' ⊆ b → b ⊂ a →
      Z₁ (setToBitString b) = Z₂ (setToBitString b)) :
    Z₁ (setToBitString a) = Z₂ (setToBitString a) := by
  have hReq : theorem12R d f Z₁ a a' = theorem12R d f Z₂ a a' := by
    unfold theorem12R
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    congr 2; refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hlt : b.card < a.card := by
      have hi1 : 1 ≤ i ^ 2 := Nat.one_le_pow 2 i hi.1
      have hiK : i ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left hi.2 2
      omega
    have hss : b ⊂ a := Finset.ssubset_iff_subset_ne.mpr ⟨hb.2.1, fun hEq ↦ by subst hEq; omega⟩
    simp only [targetVec_eq, hagree b hb.1 hss]
  set c : ℝ := theorem12R d f Z₁ a a' + bitVal ℝ (f (setToBitString a)) / 2
  have hb1 : |(Z₁ (setToBitString a) : ℝ) + c| ≤ 1 / Real.sqrt (n : ℝ) := by
    by_contra hgt; push Not at hgt
    exact h1 (theorem_12 (by omega) hd ha haa' ha'card (by simpa [c, add_assoc] using hgt))
  have hb2 : |(Z₂ (setToBitString a) : ℝ) + c| ≤ 1 / Real.sqrt (n : ℝ) := by
    by_contra hgt; push Not at hgt
    exact h2 (theorem_12 (by omega) hd ha haa' ha'card (by simpa [c, hReq, add_assoc] using hgt))
  have hdiff : |(Z₁ (setToBitString a) : ℝ) - (Z₂ (setToBitString a) : ℝ)| ≤
      2 / Real.sqrt (n : ℝ) := by
    have hsub := abs_sub ((Z₁ (setToBitString a) : ℝ) + c) ((Z₂ (setToBitString a) : ℝ) + c)
    rw [show (Z₁ (setToBitString a) : ℝ) - (Z₂ (setToBitString a) : ℝ) =
      ((Z₁ (setToBitString a) : ℝ) + c) - ((Z₂ (setToBitString a) : ℝ) + c) by ring]
    linarith [show 1 / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) = 2 / Real.sqrt (n : ℝ) by ring]
  have hsqrt_gt2 : (2 : ℝ) < Real.sqrt (n : ℝ) :=
    (Real.lt_sqrt (by norm_num)).mpr (by exact_mod_cast (by omega : 4 < n))
  have hlt1 : 2 / Real.sqrt (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr hsqrt_gt2
  have hltZ : |(Z₁ (setToBitString a) - Z₂ (setToBitString a) : ℤ)| < (1 : ℤ) := by
    exact_mod_cast (show (|(Z₁ (setToBitString a) - Z₂ (setToBitString a) : ℤ)| : ℝ) < 1 by
      push_cast; linarith)
  rcases abs_lt.mp hltZ with ⟨hlo, hhi⟩; omega

/-! ### Lemma 13: Construction 3 Balanced-Layer Nullspace Vector -/

/-- Lemma 13: For any $n, d, k \in \mathbb{N}$ with $2(d + 1) \le n$, Construction 3 produces a
vector in $\mathrm{nullspace}(M(n, d))$. -/
theorem lemma_13 {n d k : ℕ} (hd : 2 * (d + 1) ≤ n) :
    inclusionMatrix n d *ᵥ constr3Vec n d k = 0 := by
  ext S
  simp only [inclusionMatrix_mulVec_apply, Pi.zero_apply]
  have hex : ∃ i₀ ∈ Finset.range (d + 1), ∀ x ∈ S.1, x.val ≠ i₀ ∧ x.val ≠ d + 1 + i₀ := by
    by_contra hall
    push Not at hall
    have hmap : ∀ i ∈ Finset.range (d + 1), ∃ x ∈ S.1, x.val = i ∨ x.val = d + 1 + i :=
      fun i hi ↦ let ⟨x, hx, hEq⟩ := hall i hi; ⟨x, hx, by tauto⟩
    choose f hf_mem hf_eq using hmap
    have hinj : Function.Injective (fun i : {x // x ∈ Finset.range (d + 1)} ↦ f i.1 i.2) := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
      dsimp only at hEq
      have h1 := hf_eq i₁ hi₁; have h2 := hf_eq i₂ hi₂
      rw [hEq] at h1; rw [Finset.mem_range] at hi₁ hi₂
      apply Subtype.ext; dsimp only; omega
    have hcard_le : d + 1 ≤ S.1.card := by
      rw [← Finset.card_range (d + 1), ← Finset.card_attach,
        ← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨⟨i, hi⟩, _, rfl⟩; exact hf_mem i hi
    have := S.2; omega
  rcases hex with ⟨i₀, hi₀_mem, hi₀_disj⟩
  rw [Finset.mem_range] at hi₀_mem
  let x₀ : Fin n := ⟨i₀, by omega⟩; let y₀ : Fin n := ⟨d + 1 + i₀, by omega⟩
  have hxy_ne : x₀ ≠ y₀ := fun h ↦ by have := congr_arg Fin.val h; simp [x₀, y₀] at this
  let σ : Equiv.Perm (Fin n) := Equiv.swap x₀ y₀
  let τ : Finset (Fin n) → Finset (Fin n) := fun T ↦ T.map σ.toEmbedding
  have hτ_inv : ∀ T : Finset (Fin n), τ (τ T) = T := fun T ↦ by ext z; simp [τ, σ]
  have hτ_sub : ∀ T : Finset (Fin n), S.1 ⊆ τ T ↔ S.1 ⊆ T := fun T ↦ by
    have hfix : ∀ z ∈ S.1, σ z = z := fun z hz ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ (hi₀_disj z hz).1 (by simp [h, x₀]))
        (fun h ↦ (hi₀_disj z hz).2 (by simp [h, y₀]))
    constructor <;> intro hsub z hz
    · rcases Finset.mem_map.mp (hsub hz) with ⟨w, hw, hEq⟩
      have hwz : w = z := σ.injective (by simpa [σ, hfix z hz] using hEq)
      rwa [← hwz]
    · exact Finset.mem_map.mpr ⟨z, hsub hz, by simpa [σ] using hfix z hz⟩
  have hσ_pair : ∀ i ∈ Finset.range (d + 1), ∀ z : Fin n,
      ((σ z).val = i ∨ (σ z).val = d + 1 + i) ↔ (z.val = i ∨ z.val = d + 1 + i) := fun i hi z ↦ by
    rw [Finset.mem_range] at hi
    by_cases hzx : z = x₀
    · subst hzx; simp only [σ, Equiv.swap_apply_left, x₀, y₀]; omega
    · by_cases hzy : z = y₀
      · subst hzy; simp only [σ, Equiv.swap_apply_right, x₀, y₀]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hcase : ∀ U : Finset (Fin n), x₀ ∈ U → y₀ ∉ U →
      ((τ U).filter fun z : Fin n ↦ z.val < d + 1) =
        (U.filter fun z : Fin n ↦ z.val < d + 1).erase x₀ := fun U _ hyU ↦ by
    ext z; simp only [τ, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
      by_cases hwx : w = x₀
      · subst hwx; simp [σ, x₀, y₀] at hlt; omega
      · by_cases hwy : w = y₀
        · subst hwy; exact absurd hw hyU
        · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy] at hlt ⊢; exact ⟨hwx, hw, hlt⟩
    · rintro ⟨hzx, hzU, hlt⟩
      have hzy : z ≠ y₀ := fun h ↦ by subst h; simp [y₀] at hlt; omega
      exact ⟨⟨z, hzU, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩, hlt⟩
  have hτ_neg : ∀ T : Finset (Fin n), constr3Vec n d k (τ T) = -constr3Vec n d k T := fun T ↦ by
    have hcard : (τ T).card = T.card := Finset.card_map _
    have hpair : ∀ i ∈ Finset.range (d + 1),
        ((τ T).filter fun z : Fin n ↦ z.val = i ∨ z.val = d + 1 + i).card =
        (T.filter fun z : Fin n ↦ z.val = i ∨ z.val = d + 1 + i).card := fun i hi ↦ by
      refine Finset.card_bij (fun z _ ↦ σ z) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
        (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, τ, Finset.mem_map, Equiv.coe_toEmbedding] at hz ⊢
        rcases hz with ⟨⟨w, hw, rfl⟩, hc⟩
        exact ⟨by simpa [σ] using hw, by simpa [σ] using (hσ_pair i hi w).mp hc⟩
      · simp only [Finset.mem_filter, τ, Finset.mem_map, Equiv.coe_toEmbedding] at hw ⊢
        exact ⟨σ w, ⟨⟨w, hw.1, rfl⟩, (hσ_pair i hi w).mpr hw.2⟩, by simp [σ]⟩
    simp only [constr3Vec_eq, hcard]
    by_cases hcond : T.card = k ∧ ∀ i ∈ Finset.range (d + 1),
        (T.filter fun z : Fin n ↦ z.val = i ∨ z.val = d + 1 + i).card = 1
    · have hcond' : T.card = k ∧ ∀ i ∈ Finset.range (d + 1),
          ((τ T).filter fun z : Fin n ↦ z.val = i ∨ z.val = d + 1 + i).card = 1 :=
        ⟨hcond.1, fun i hi ↦ (hpair i hi).trans (hcond.2 i hi)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      have hpair0 := hcond.2 i₀ (Finset.mem_range.mpr hi₀_mem)
      rw [show T.filter (fun z : Fin n ↦ z.val = i₀ ∨ z.val = d + 1 + i₀) =
          T.filter (fun z : Fin n ↦ z = x₀ ∨ z = y₀) by ext z; simp [Fin.ext_iff, x₀, y₀]]
        at hpair0
      have hxor : (x₀ ∈ T ∧ y₀ ∉ T) ∨ (x₀ ∉ T ∧ y₀ ∈ T) := by
        by_cases hx : x₀ ∈ T <;> by_cases hy : y₀ ∈ T
        · have h2le := Finset.card_le_card (show ({x₀, y₀} : Finset (Fin n)) ⊆
            T.filter (fun z : Fin n ↦ z = x₀ ∨ z = y₀) from fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · simp [hx]
              · rw [Finset.mem_singleton.mp hz]; simp [hy])
          rw [Finset.card_pair hxy_ne, hpair0] at h2le; omega
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
        · have hemp : T.filter (fun z : Fin n ↦ z = x₀ ∨ z = y₀) = ∅ := by
            ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            rintro hz (rfl | rfl)
            · exact hx hz
            · exact hy hz
          rw [hemp, Finset.card_empty] at hpair0; omega
      have hlow_eq : ∀ (A : Finset (Fin n)), x₀ ∈ A →
          (-1 : ℝ) ^ (A.erase x₀).card = -(-1 : ℝ) ^ A.card := fun A hxA ↦ by
        rw [Finset.card_erase_of_mem hxA]
        have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨x₀, hxA⟩
        conv_rhs => rw [show A.card = (A.card - 1) + 1 by omega, pow_succ]
        ring
      rcases hxor with ⟨hxT, hyT⟩ | ⟨hxT, hyT⟩
      · rw [hcase T hxT hyT]
        exact hlow_eq _ (Finset.mem_filter.mpr ⟨hxT, hi₀_mem⟩)
      · have hxτ : x₀ ∈ τ T := Finset.mem_map.mpr ⟨y₀, hyT, Equiv.swap_apply_right x₀ y₀⟩
        have hyτ : y₀ ∉ τ T := fun h ↦ by
          rcases Finset.mem_map.mp h with ⟨w, hw, hEq⟩
          have hwx : w = x₀ := σ.injective (by simpa [σ] using hEq)
          exact hxT (hwx ▸ hw)
        have hback := hcase (τ T) hxτ hyτ
        rw [hτ_inv T] at hback; rw [hback]
        have hxτ_mem : x₀ ∈ (τ T).filter fun z : Fin n ↦ z.val < d + 1 :=
          Finset.mem_filter.mpr ⟨hxτ, hi₀_mem⟩
        linarith [hlow_eq _ hxτ_mem]
    · have hcond' : ¬ (T.card = k ∧ ∀ i ∈ Finset.range (d + 1),
          ((τ T).filter fun z : Fin n ↦ z.val = i ∨ z.val = d + 1 + i).card = 1) :=
        fun h' ↦ hcond ⟨h'.1, fun i hi ↦ (hpair i hi).symm.trans (h'.2 i hi)⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), neg_zero]
  set sumVal : ℝ :=
    ∑ T : Finset (Fin n), (if S.1 ⊆ T then (1 : ℝ) else 0) * constr3Vec n d k T
  have hneg_sum : sumVal = -sumVal := by
    calc sumVal
        = ∑ T : Finset (Fin n),
            (if S.1 ⊆ τ T then (1 : ℝ) else 0) * constr3Vec n d k (τ T) :=
          (Finset.sum_bij (fun T _ ↦ τ T) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ by simpa [hτ_inv] using congr_arg τ h)
            (fun T _ ↦ ⟨τ T, Finset.mem_univ _, hτ_inv T⟩) (fun _ _ ↦ rfl)).symm
      _ = ∑ T : Finset (Fin n), -((if S.1 ⊆ T then (1 : ℝ) else 0) * constr3Vec n d k T) :=
          Finset.sum_congr rfl fun T _ ↦ by simp only [hτ_sub T, hτ_neg T, mul_neg]
      _ = -sumVal := by rw [Finset.sum_neg_distrib]
  linarith

/-- Non-degeneracy of Construction 3: for $2(d + 1) \le n$ and $d < k < n - d$,
$\mathrm{constr3Vec}(n, d, k) \ne 0$. -/
theorem constr3Vec_ne_zero {n d k : ℕ} (hd : 2 * (d + 1) ≤ n) (hk1 : d < k) (hk2 : k < n - d) :
    constr3Vec n d k ≠ 0 := by
  let A : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.val < d + 1
  let B : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
    2 * (d + 1) ≤ x.val ∧ x.val < 2 * (d + 1) + (k - (d + 1))
  have hAcard : A.card = d + 1 := by
    rw [← Finset.card_range (d + 1)]
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, by rw [Finset.mem_range] at hi; omega⟩, ?_, rfl⟩)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_range.mpr hx
    · rw [Finset.mem_range] at hi; simpa [A] using hi
  have hBcard : B.card = k - (d + 1) := by
    rw [← Finset.card_range (k - (d + 1))]
    refine Finset.card_bij (fun x _ ↦ x.val - 2 * (d + 1)) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) (fun j hj ↦ ?_)
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range]; omega
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact Fin.ext (by omega)
    · rw [Finset.mem_range] at hj
      refine ⟨⟨2 * (d + 1) + j, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB; omega
  let T : Finset (Fin n) := A ∪ B
  have hTcard : T.card = k := by rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
  have hTpairs : ∀ i ∈ Finset.range (d + 1),
      (T.filter fun x : Fin n ↦ x.val = i ∨ x.val = d + 1 + i).card = 1 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [show T.filter (fun x : Fin n ↦ x.val = i ∨ x.val = d + 1 + i) = {⟨i, by omega⟩} by
      ext x; simp only [T, A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      exact ⟨by rintro ⟨h1 | ⟨h2, _⟩, hEq | hEq⟩ <;> omega,
        fun hEq ↦ ⟨Or.inl (by omega), Or.inl hEq⟩⟩, Finset.card_singleton]
  intro hzero
  have hval := congr_fun hzero T
  simp only [Pi.zero_apply, constr3Vec_eq] at hval
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hTcard, hTpairs⟩ h)] at hval
  exact (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) hval

end Papers.lipics_itcs_2026_88

end
