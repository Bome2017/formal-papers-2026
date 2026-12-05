module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Papers.arxiv_2604_10771.RegularSymmetricRaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-Dimensional Regular Symmetric Spaces and Proposition 5.1

This module formalizes Proposition 5.1(ii) of Kania–Lewicki (`arXiv:2604.10771`) unconditionally
under standard Lean axioms and combines it with Proposition 5.1(i) from
`Papers.arxiv_2604_10771.RegularSymmetricTwoDim` into the complete statement of Proposition 5.1.

For every even integer `n ≥ 4` and every real parameter `a ≥ 0`, we construct the `n`-dimensional
regular symmetric subspace `regSymmEvenDim n a ⊆ PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)`
transported from `evenDimRawSubspace n a`, establish its exact relative projection constant
`rhoN n a = (2 ^ (n - 1) / (evenCombConst n + n * a) + a / (2 ^ (n - 1) + a))⁻¹`, and prove its
duplication stability `isDuplicationStable (regSymmEvenDim n a)`.

## Main declarations

- `Papers.arxiv_2604_10771.regSymmEvenDimBasisVec`,
  `Papers.arxiv_2604_10771.regSymmEvenDim`: `n`-dimensional regular symmetric subspace
  `V_{n, a} ⊆ ℓ_1^{2 n! 2^n}(ℝ)`.
- `Papers.arxiv_2604_10771.regSymmEvenDimProj`: canonical minimal projection onto
  `regSymmEvenDim n a`.
- `Papers.arxiv_2604_10771.finrank_regSymmEvenDim`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_regSymmEvenDim`,
  `Papers.arxiv_2604_10771.isMinimalProjection_regSymmEvenDimProj`,
  `Papers.arxiv_2604_10771.isDuplicationStable_regSymmEvenDim`,
  `Papers.arxiv_2604_10771.exists_regSymmEvenDim`: dimension, relative projection constant, and
  duplication stability of `regSymmEvenDim n a` (Proposition 5.1(ii)).
- `Papers.arxiv_2604_10771.proposition_5_1`: combined statement of Proposition 5.1(i)–(ii).

## Source correspondence

Corresponds to `main.tex`:
- Proposition 5.1(ii) (`\label{prop:regular-input}`, `lines 744–783`):
  `evenCombConst`, `rhoN`, `regSymmEvenDim`, `finrank_regSymmEvenDim`,
  `relativeProjectionConstant_regSymmEvenDim`, `isDuplicationStable_regSymmEvenDim`,
  `exists_regSymmEvenDim`, `proposition_5_1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Function Module
open scoped BigOperators ENNReal NNReal

/-! ### Proposition 5.1(ii): Even-dimensional regular symmetric spaces -/

section EvenDim

private lemma piLp_finset_sum_ofLp {α ι : Type*} (s : Finset α)
    (f : α → PiLp 1 (fun _ : ι ↦ ℝ)) (j : ι) :
    (∑ x ∈ s, f x).ofLp j = ∑ x ∈ s, (f x).ofLp j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma evenDim_dual_sum_row {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (k : Fin n) (i : EvenDimIdx n) :
    evenDimCMWeight n a i *
        ∑ j : EvenDimIdx n, evenDimSignMat n a i j * (evenDimRawBasisVec n a k).ofLp j =
      ((rhoN n a) / (n : ℝ)) * (evenDimRawBasisVec n a k).ofLp i := by
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ d => simp [pow_succ']
  have hperm_zero : ∀ r : Fin n,
      ∑ π : Equiv.Perm (Fin n), (if π ⟨0, hn1⟩ = r then (1 : ℝ) else 0) =
        ((n - 1).factorial : ℝ) := sum_perm_apply_zero_eq hn1
  by_cases ha0 : a = 0
  · simp only [evenDimCMWeight_def, evenDimSignMat_def, evenDimRowDot_def,
      evenDimRawBasisVec_apply, ha0, ↓reduceIte]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    simp_rw [sum_units_int_mul_sign_sum hn_even hn4 i.2.2 k]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, rhoN_zero]
    rw [h2n]
    field_simp
    ring
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
    have hb_pos : 0 < (n : ℝ) * a / (2 : ℝ) ^ (n - 1) := by positivity
    simp only [evenDimCMWeight_def, evenDimSignMat_def, evenDimRowDot_def, ha0, ↓reduceIte]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, evenDimRawBasisVec_false ha0,
      evenDimRawBasisVec_true hn1 ha0]
    cases hi : i.1
    · have ht1 : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
          Real.sign (∑ m : Fin n, (i.2.2 m : ℝ) * (ε m : ℝ)) * (ε k : ℝ) =
          (n.factorial : ℝ) * ((2 * (evenCombConst n : ℝ) / (n : ℝ)) * (i.2.2 k : ℝ)) := by
        simp_rw [sum_units_int_mul_sign_sum hn_even hn4 i.2.2 k]
        simp [Fintype.card_perm]
      have ht2 : ∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
          Real.sign (∑ m : Fin n, (i.2.2 m : ℝ) *
            (if π ⟨0, hn1⟩ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε m : ℝ) else 0)) *
            (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0) =
          ((n - 1).factorial : ℝ) * (2 : ℝ) ^ n *
            ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) := by
        have hterm : ∀ π : Equiv.Perm (Fin n), ∀ ε : Fin n → ℤˣ,
            Real.sign (∑ m : Fin n, (i.2.2 m : ℝ) *
              (if π ⟨0, hn1⟩ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε m : ℝ) else 0)) *
              (if π ⟨0, hn1⟩ = k then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0) =
            (if π ⟨0, hn1⟩ = k then (1 : ℝ) else 0) *
              ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k : ℝ) := by
          intro π ε
          by_cases hpk : π ⟨0, hn1⟩ = k
          · simp only [hpk, ↓reduceIte, one_mul]
            rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte]
              have hprod : (i.2.2 k : ℝ) * (((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ)) =
                  ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * ((i.2.2 k : ℝ) * (ε k : ℝ)) := by ring
              rw [hprod]
              rcases Int.units_eq_one_or (i.2.2 k) with h1 | h1 <;>
                rcases Int.units_eq_one_or (ε k) with h2 | h2
              · simp [h1, h2, Real.sign_of_pos hb_pos]
              · simp [h1, h2, Real.sign_of_neg (show -((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) < 0 by
                  linarith)]
              · simp [h1, h2, Real.sign_of_neg (show -((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) < 0 by
                  linarith)]
              · simp [h1, h2, Real.sign_of_pos hb_pos]
            · intro m _ hmk
              simp [Ne.symm hmk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          · simp [hpk]
        simp_rw [hterm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_units_int,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hperm_zero k]
        ring
      simp only [evenDimRawBasisVec_apply, ha0, hi, ↓reduceIte]
      rw [ht1, ht2, rhoN_def, hfact, h2n]
      field_simp
      ring
    · set k₀ := i.2.1 ⟨0, hn1⟩
      by_cases hkk₀ : k₀ = k
      · subst hkk₀
        have ht1 : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
            Real.sign (∑ m : Fin n,
              (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                (ε m : ℝ)) * (ε k₀ : ℝ) =
            (n.factorial : ℝ) * (2 : ℝ) ^ n * (i.2.2 k₀ : ℝ) := by
          have hterm : ∀ ε : Fin n → ℤˣ,
              Real.sign (∑ m : Fin n,
                (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                  (ε m : ℝ)) * (ε k₀ : ℝ) = (i.2.2 k₀ : ℝ) := by
            intro ε
            rw [Finset.sum_eq_single k₀]
            · simp only [↓reduceIte]
              have hprod : ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k₀ : ℝ) * (ε k₀ : ℝ) =
                  ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * ((i.2.2 k₀ : ℝ) * (ε k₀ : ℝ)) := by ring
              rw [hprod]
              rcases Int.units_eq_one_or (i.2.2 k₀) with h1 | h1 <;>
                rcases Int.units_eq_one_or (ε k₀) with h2 | h2
              · simp [h1, h2, Real.sign_of_pos hb_pos]
              · simp [h1, h2, Real.sign_of_neg (show -((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) < 0 by
                  linarith)]
              · simp [h1, h2, Real.sign_of_neg (show -((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) < 0 by
                  linarith)]
              · simp [h1, h2, Real.sign_of_pos hb_pos]
            · intro m _ hmk
              simp [Ne.symm hmk]
            · intro hk; exact absurd (Finset.mem_univ k₀) hk
          simp_rw [hterm]
          simp [Fintype.card_perm, mul_assoc]
        have ht2 : ∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
            Real.sign (∑ m : Fin n,
              (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
              (if π ⟨0, hn1⟩ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε m : ℝ) else 0)) *
              (if π ⟨0, hn1⟩ = k₀ then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k₀ : ℝ) else 0) =
            ((n - 1).factorial : ℝ) * (2 : ℝ) ^ n *
              ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k₀ : ℝ) := by
          have hterm : ∀ π : Equiv.Perm (Fin n), ∀ ε : Fin n → ℤˣ,
              Real.sign (∑ m : Fin n,
                (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                (if π ⟨0, hn1⟩ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε m : ℝ) else 0)) *
                (if π ⟨0, hn1⟩ = k₀ then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k₀ : ℝ) else 0) =
              (if π ⟨0, hn1⟩ = k₀ then (1 : ℝ) else 0) *
                ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k₀ : ℝ) := by
            intro π ε
            by_cases hpk : π ⟨0, hn1⟩ = k₀
            · simp only [hpk, ↓reduceIte, one_mul]
              rw [Finset.sum_eq_single k₀]
              · simp only [↓reduceIte]
                have hb2 : 0 < ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2 := sq_pos_of_pos hb_pos
                have hprod : ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 k₀ : ℝ) *
                    (((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k₀ : ℝ)) =
                    ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2 *
                      ((i.2.2 k₀ : ℝ) * (ε k₀ : ℝ)) := by ring
                rw [hprod]
                rcases Int.units_eq_one_or (i.2.2 k₀) with h1 | h1 <;>
                  rcases Int.units_eq_one_or (ε k₀) with h2 | h2
                · simp [h1, h2, Real.sign_of_pos hb2]
                · simp [h1, h2, Real.sign_of_neg
                    (show -(((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2) < 0 by linarith)]
                · simp [h1, h2, Real.sign_of_neg
                    (show -(((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) ^ 2) < 0 by linarith)]
                · simp [h1, h2, Real.sign_of_pos hb2]
              · intro m _ hmk
                simp [Ne.symm hmk]
              · intro hk; exact absurd (Finset.mem_univ k₀) hk
            · simp [hpk]
          simp_rw [hterm]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_units_int,
            Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hperm_zero k₀]
          ring
        simp only [evenDimRawBasisVec_true_coord hpos ha0 _ i hi,
          show i.2.1 ⟨0, hpos⟩ = k₀ from rfl, ↓reduceIte]
        rw [ht1, ht2, rhoN_def, hfact, h2n]
        field_simp
        ring
      · have ht1 : ∑ _ : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
            Real.sign (∑ m : Fin n,
              (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                (ε m : ℝ)) * (ε k : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun π _ ↦ ?_
          let flip : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
            { toFun := fun ε ↦ Function.update ε k (-ε k)
              invFun := fun ε ↦ Function.update ε k (-ε k)
              left_inv := fun ε ↦ by
                ext m; by_cases hm : m = k <;> simp [hm]
              right_inv := fun ε ↦ by
                ext m; by_cases hm : m = k <;> simp [hm] }
          have hinv : ∑ ε : Fin n → ℤˣ,
              Real.sign (∑ m : Fin n,
                (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                  (flip ε m : ℝ)) * (flip ε k : ℝ) =
              ∑ ε : Fin n → ℤˣ,
                Real.sign (∑ m : Fin n,
                  (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                    (ε m : ℝ)) * (ε k : ℝ) :=
            flip.sum_comp (fun ε : Fin n → ℤˣ ↦
              Real.sign (∑ m : Fin n,
                (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                  (ε m : ℝ)) * (ε k : ℝ))
          have hneg : ∑ ε : Fin n → ℤˣ,
              Real.sign (∑ m : Fin n,
                (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                  (flip ε m : ℝ)) * (flip ε k : ℝ) =
              -(∑ ε : Fin n → ℤˣ,
                Real.sign (∑ m : Fin n,
                  (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                    (ε m : ℝ)) * (ε k : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ε _ ↦ ?_
            have hsum_same : ∑ m : Fin n,
                (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                  (flip ε m : ℝ) =
                ∑ m : Fin n,
                  (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                    (ε m : ℝ) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hmk : m = k
              · subst hmk; simp [hkk₀]
              · simp [flip, hmk]
            rw [hsum_same]
            simp [flip]
          linarith
        have ht2 : ∑ π : Equiv.Perm (Fin n), ∑ ε : Fin n → ℤˣ,
            Real.sign (∑ m : Fin n,
              (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
              (if π ⟨0, hn1⟩ = m then
                ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε m : ℝ) else 0)) *
              (if π ⟨0, hn1⟩ = k then
                ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε k : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun π _ ↦ Finset.sum_eq_zero fun ε _ ↦ ?_
          by_cases hpk : π ⟨0, hn1⟩ = k
          · have hdot0 : ∑ m : Fin n,
                (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
                (if π ⟨0, hn1⟩ = m then
                  ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (ε m : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun m _ ↦ ?_
              by_cases hmk₀ : m = k₀
              · subst hmk₀; simp [hpk, Ne.symm hkk₀]
              · simp [Ne.symm hmk₀]
            rw [hdot0, Real.sign_zero, zero_mul]
          · simp [hpk]
        have hne : i.2.1 ⟨0, hpos⟩ ≠ k := hkk₀
        simp only [evenDimRawBasisVec_true_coord hpos ha0 _ i hi, hne, ↓reduceIte]
        rw [ht1, ht2, add_zero, mul_zero, mul_zero]

private lemma evenDim_chalmersMetcalf_mem {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (y : evenDimRawSubspace n a) :
    WithLp.toLp 1 (fun i : EvenDimIdx n ↦
      evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
        evenDimSignMat n a i j * (y : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp j) ∈
      evenDimRawSubspace n a := by
  obtain ⟨u, hu⟩ := y
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have heq : WithLp.toLp 1 (fun i : EvenDimIdx n ↦
        evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
          evenDimSignMat n a i j * (evenDimRawBasisVec n a k).ofLp j) =
        ((rhoN n a) / (n : ℝ)) • evenDimRawBasisVec n a k := by
      ext i
      exact evenDim_dual_sum_row hn_even hn4 ha k i
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  | zero =>
    have heq : WithLp.toLp 1 (fun i : EvenDimIdx n ↦
        evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
          evenDimSignMat n a i j * (0 : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp j) = 0 := by
      ext i; simp
    rw [heq]
    exact Submodule.zero_mem _
  | add x z hx hz ihx ihz =>
    have heq : WithLp.toLp 1 (fun i : EvenDimIdx n ↦
        evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
          evenDimSignMat n a i j * (x + z).ofLp j) =
        WithLp.toLp 1 (fun i : EvenDimIdx n ↦
          evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
            evenDimSignMat n a i j * x.ofLp j) +
        WithLp.toLp 1 (fun i : EvenDimIdx n ↦
          evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
            evenDimSignMat n a i j * z.ofLp j) := by
      ext i
      simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    rw [heq]
    exact Submodule.add_mem _ ihx ihz
  | smul r x hx ihx =>
    have heq : WithLp.toLp 1 (fun i : EvenDimIdx n ↦
        evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
          evenDimSignMat n a i j * (r • x).ofLp j) =
        r • WithLp.toLp 1 (fun i : EvenDimIdx n ↦
          evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
            evenDimSignMat n a i j * x.ofLp j) := by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (s₁ := (Finset.univ : Finset (EvenDimIdx n)))
        (s₂ := Finset.univ) rfl fun j _ ↦ by ring
    rw [heq]
    exact Submodule.smul_mem _ r ihx

private lemma evenDimRaw_unique_extremal_vec {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (i : EvenDimIdx n) (y : evenDimRawSubspace n a)
    (hy_norm : ‖(y : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ))‖ = rhoN n a)
    (hy_sign : ∀ j : EvenDimIdx n,
      evenDimSignMat n a i j * (y : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp j =
        |(y : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp j|) :
    (y : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)) =
      (evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < n := by omega
  obtain ⟨u, hu⟩ := y
  have hex_c : ∃ c : Fin n → ℝ, u = ∑ r : Fin n, c r • evenDimRawBasisVec n a r := by
    clear hy_norm hy_sign
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      refine ⟨fun m ↦ if m = r then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single r]
      · simp
      · intro m _ hm; simp [hm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    | zero =>
      exact ⟨fun _ ↦ 0, by simp⟩
    | add x z _ _ ihx ihz =>
      obtain ⟨c₁, rfl⟩ := ihx
      obtain ⟨c₂, rfl⟩ := ihz
      refine ⟨fun r ↦ c₁ r + c₂ r, ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    | smul s x _ ihx =>
      obtain ⟨c, rfl⟩ := ihx
      refine ⟨fun r ↦ s * c r, ?_⟩
      simp [Finset.smul_sum, mul_smul]
  obtain ⟨c, rfl⟩ := hex_c
  have hcol_mul : ∃ s : ℝ,
      ∑ r : Fin n, c r • evenDimRawBasisVec n a r =
        s • (evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)) := by
    by_cases ha0 : a = 0
    · have hsign_ε : ∀ ε : Fin n → ℤˣ,
          Real.sign (∑ r : Fin n, (ε r : ℝ)) *
            (∑ r : Fin n, (c r * (i.2.2 r : ℝ)) * (ε r : ℝ)) =
            |∑ r : Fin n, (c r * (i.2.2 r : ℝ)) * (ε r : ℝ)| := by
        intro ε
        let ε' : Fin n → ℤˣ := fun r ↦ i.2.2 r * ε r
        have hs := hy_sign (false, (Equiv.refl _, ε'))
        simp only [evenDimSignMat_def, evenDimRowDot_def] at hs
        simp only [piLp_finset_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
          evenDimRawBasisVec_of_zero ha0] at hs
        have hdot : ∑ r : Fin n, (i.2.2 r : ℝ) * (ε' r : ℝ) = ∑ r : Fin n, (ε r : ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [ε']; push_cast
          rcases Int.units_eq_one_or (i.2.2 r) with h | h <;> simp [h]
        have hval : ∑ r : Fin n, c r * (ε' r : ℝ) =
            ∑ r : Fin n, (c r * (i.2.2 r : ℝ)) * (ε r : ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [ε']; push_cast; ring
        rwa [hdot, hval] at hs
      have hconst := balanced_sign_vanishing_imp_const hn_even hn4
        (fun r ↦ c r * (i.2.2 r : ℝ)) hsign_ε
      let r₀ : Fin n := ⟨0, hn1⟩
      let α := c r₀ * (i.2.2 r₀ : ℝ)
      refine ⟨α * evenDimRawNormSq n 0, ?_⟩
      ext j
      simp only [piLp_finset_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
        evenDimRawProj_single_coord, ha0, evenDimRawWeight_def, evenDimRowDot_def,
        evenDimRawBasisVec_of_zero rfl, ↓reduceIte, mul_one]
      have hc_eq : ∀ r : Fin n, c r = α * (i.2.2 r : ℝ) := fun r ↦ by
        have h := hconst r r₀
        dsimp only [α]
        rcases Int.units_eq_one_or (i.2.2 r) with hr | hr <;> simp [hr] at h ⊢ <;> linarith
      simp_rw [hc_eq]
      have hden : evenDimRawNormSq n 0 ≠ 0 := (evenDimRawNormSq_pos hn4 le_rfl).ne'
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      field_simp
    · cases hi : i.1
      · have hsign_ε : ∀ ε : Fin n → ℤˣ,
            Real.sign (∑ r : Fin n, (ε r : ℝ)) *
              (∑ r : Fin n, (c r * (i.2.2 r : ℝ)) * (ε r : ℝ)) =
              |∑ r : Fin n, (c r * (i.2.2 r : ℝ)) * (ε r : ℝ)| := by
          intro ε
          let ε' : Fin n → ℤˣ := fun r ↦ i.2.2 r * ε r
          have hs := hy_sign (false, (Equiv.refl _, ε'))
          simp only [evenDimSignMat_def, evenDimRowDot_def] at hs
          simp only [piLp_finset_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
            evenDimRawBasisVec_apply, ha0, hi, ↓reduceIte] at hs
          have hdot : ∑ r : Fin n, (i.2.2 r : ℝ) * (ε' r : ℝ) = ∑ r : Fin n, (ε r : ℝ) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [ε']; push_cast
            rcases Int.units_eq_one_or (i.2.2 r) with h | h <;> simp [h]
          have hval : ∑ r : Fin n, c r * (ε' r : ℝ) =
              ∑ r : Fin n, (c r * (i.2.2 r : ℝ)) * (ε r : ℝ) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [ε']; push_cast; ring
          rwa [hdot, hval] at hs
        have hconst := balanced_sign_vanishing_imp_const hn_even hn4
          (fun r ↦ c r * (i.2.2 r : ℝ)) hsign_ε
        let r₀ : Fin n := ⟨0, hn1⟩
        let α := c r₀ * (i.2.2 r₀ : ℝ)
        refine ⟨α * evenDimRawNormSq n a, ?_⟩
        ext j
        simp only [piLp_finset_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
          evenDimRawProj_single_coord, evenDimRawWeight_def, evenDimRowDot_def,
          evenDimRawBasisVec_apply, ha0, hi, ↓reduceIte, mul_one]
        have hc_eq : ∀ r : Fin n, c r = α * (i.2.2 r : ℝ) := fun r ↦ by
          have h := hconst r r₀
          dsimp only [α]
          rcases Int.units_eq_one_or (i.2.2 r) with hr | hr <;> simp [hr] at h ⊢ <;> linarith
        simp_rw [hc_eq]
        have hden : evenDimRawNormSq n a ≠ 0 := (evenDimRawNormSq_pos hn4 ha).ne'
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        field_simp
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < (n : ℝ) * a / (2 : ℝ) ^ (n - 1) := by positivity
        set k₀ := i.2.1 ⟨0, hn1⟩
        have hc_zero : ∀ r : Fin n, r ≠ k₀ → c r = 0 := by
          intro r hr
          let πr : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn1⟩ r
          have hπr : πr ⟨0, hn1⟩ = r := Equiv.swap_apply_left ⟨0, hn1⟩ r
          have hs := hy_sign (true, (πr, fun _ ↦ 1))
          simp only [evenDimSignMat_def, evenDimRowDot_def] at hs
          simp only [piLp_finset_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
            evenDimRawBasisVec_true_coord hpos ha0 _ i hi,
            evenDimRawBasisVec_true hn1 ha0, hπr] at hs
          have hdot0 : ∑ m : Fin n,
              (if k₀ = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * (i.2.2 m : ℝ) else 0) *
              (if r = m then ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) * ((1 : ℤˣ) : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            by_cases hmk₀ : k₀ = m
            · subst hmk₀; simp [hr]
            · simp [hmk₀]
          rw [hdot0, Real.sign_zero, zero_mul, Finset.sum_eq_single r] at hs
          · simp only [↓reduceIte, Units.val_one, Int.cast_one, mul_one] at hs
            have habs0 : c r * ((n : ℝ) * a / (2 : ℝ) ^ (n - 1)) = 0 :=
              abs_eq_zero.mp hs.symm
            exact (mul_eq_zero.mp habs0).resolve_right hb_pos.ne'
          · intro m _ hmr
            simp [Ne.symm hmr]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        let b := (n : ℝ) * a / (2 : ℝ) ^ (n - 1)
        let w := (2 : ℝ) ^ (n - 1) * ((evenCombConst n : ℝ) + (n : ℝ) * a) /
          ((n : ℝ) * a * ((2 : ℝ) ^ (n - 1) + a))
        have hw_ne : w ≠ 0 := by
          have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
          have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          dsimp only [w]
          positivity
        refine ⟨(c k₀ * (i.2.2 k₀ : ℝ) / b) * (evenDimRawNormSq n a / w), ?_⟩
        ext j
        have hk₀_def : i.2.1 ⟨0, hpos⟩ = k₀ := rfl
        simp only [piLp_finset_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
          evenDimRawProj_single_coord, evenDimRawWeight_def, evenDimRowDot_def,
          evenDimRawBasisVec_true_coord hpos ha0 _ i hi, hk₀_def, ha0, hi, ↓reduceIte]
        rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
        · simp only [↓reduceIte]
          have hden : evenDimRawNormSq n a ≠ 0 := (evenDimRawNormSq_pos hn4 ha).ne'
          have hb_ne : b ≠ 0 := hb_pos.ne'
          have hk₀_eq : (i.2.2 k₀ : ℝ) * (i.2.2 k₀ : ℝ) = 1 := by
            rcases Int.units_eq_one_or (i.2.2 k₀) with h | h <;> simp [h]
          change c k₀ * (evenDimRawBasisVec n a k₀).ofLp j =
            (c k₀ * (i.2.2 k₀ : ℝ) / b) * (evenDimRawNormSq n a / w) *
              ((evenDimRawNormSq n a)⁻¹ * w *
                (b * (i.2.2 k₀ : ℝ) * (evenDimRawBasisVec n a k₀).ofLp j))
          calc c k₀ * (evenDimRawBasisVec n a k₀).ofLp j
              = c k₀ * ((i.2.2 k₀ : ℝ) * (i.2.2 k₀ : ℝ)) *
                  (evenDimRawBasisVec n a k₀).ofLp j := by rw [hk₀_eq, mul_one]
            _ = (c k₀ * (i.2.2 k₀ : ℝ) / b) * (evenDimRawNormSq n a / w) *
                  ((evenDimRawNormSq n a)⁻¹ * w *
                    (b * (i.2.2 k₀ : ℝ) * (evenDimRawBasisVec n a k₀).ofLp j)) := by
                  field_simp
        · intro m _ hmk; simp [Ne.symm hmk]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
        · intro m _ hmk; simp [hc_zero m hmk]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
  obtain ⟨s, hs_vec⟩ := hcol_mul
  change ‖∑ r : Fin n, c r • evenDimRawBasisVec n a r‖ = rhoN n a at hy_norm
  rw [hs_vec, norm_smul, Real.norm_eq_abs, evenDimRawProj_row_norm hn_even hn4 ha i] at hy_norm
  have hr_pos : 0 < rhoN n a := rhoN_pos hn4 ha
  have habs_s : |s| = 1 := mul_right_cancel₀ hr_pos.ne' (by linarith)
  have hdot_pos : 0 < evenDimRowDot n a i i := by
    rw [evenDimRowDot_def]
    by_cases ha0 : a = 0
    · simp only [evenDimRawBasisVec_of_zero ha0]
      have hle : (i.2.2 ⟨0, hn1⟩ : ℝ) * (i.2.2 ⟨0, hn1⟩ : ℝ) ≤
          ∑ k : Fin n, (i.2.2 k : ℝ) * (i.2.2 k : ℝ) :=
        Finset.single_le_sum (f := fun k : Fin n ↦ (i.2.2 k : ℝ) * (i.2.2 k : ℝ))
          (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ (⟨0, hn1⟩ : Fin n))
      have h1 : 0 < (i.2.2 ⟨0, hn1⟩ : ℝ) * (i.2.2 ⟨0, hn1⟩ : ℝ) := by
        rcases Int.units_eq_one_or (i.2.2 ⟨0, hn1⟩) with h | h <;> simp [h]
      linarith
    · cases hi : i.1
      · simp only [evenDimRawBasisVec_apply, ha0, hi, ↓reduceIte]
        have hle : (i.2.2 ⟨0, hn1⟩ : ℝ) * (i.2.2 ⟨0, hn1⟩ : ℝ) ≤
            ∑ k : Fin n, (i.2.2 k : ℝ) * (i.2.2 k : ℝ) :=
          Finset.single_le_sum (f := fun k : Fin n ↦ (i.2.2 k : ℝ) * (i.2.2 k : ℝ))
            (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ (⟨0, hn1⟩ : Fin n))
        have h1 : 0 < (i.2.2 ⟨0, hn1⟩ : ℝ) * (i.2.2 ⟨0, hn1⟩ : ℝ) := by
          rcases Int.units_eq_one_or (i.2.2 ⟨0, hn1⟩) with h | h <;> simp [h]
        linarith
      · simp only [evenDimRawBasisVec_true_coord hpos ha0 _ i hi]
        rw [Finset.sum_eq_single (i.2.1 ⟨0, hn1⟩)]
        · simp only [↓reduceIte]
          have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < (n : ℝ) * a / (2 : ℝ) ^ (n - 1) := by positivity
          rcases Int.units_eq_one_or (i.2.2 (i.2.1 ⟨0, hn1⟩)) with h | h <;>
            simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;>
            nlinarith [hb_pos]
        · intro k _ hne; simp [Ne.symm hne]
        · intro hk; exact absurd (Finset.mem_univ _) hk
  have hdiag_pos : 0 <
      (evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ)).ofLp i := by
    rw [evenDimRawProj_single_coord]
    have hden_pos : 0 < evenDimRawNormSq n a := evenDimRawNormSq_pos hn4 ha
    have hw_pos : 0 < evenDimRawWeight n a i := by
      by_cases ha0 : a = 0
      · simp [evenDimRawWeight_def, ha0]
      · simp only [evenDimRawWeight_def, ha0, ↓reduceIte]
        cases i.1
        · exact zero_lt_one
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
          have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
    positivity
  have hdiag_nonneg : 0 ≤ (∑ r : Fin n, c r • evenDimRawBasisVec n a r).ofLp i := by
    have hs := hy_sign i
    have hsign1 : evenDimSignMat n a i i = 1 := Real.sign_of_pos hdot_pos
    rw [hsign1, one_mul] at hs
    change (∑ r : Fin n, c r • evenDimRawBasisVec n a r).ofLp i =
      |(∑ r : Fin n, c r • evenDimRawBasisVec n a r).ofLp i| at hs
    rw [hs]
    exact abs_nonneg _
  rw [hs_vec, PiLp.smul_apply, smul_eq_mul] at hdiag_nonneg
  change ∑ r : Fin n, c r • evenDimRawBasisVec n a r =
    (evenDimRawProj n a (PiLp.single 1 i 1) : PiLp 1 (fun _ : EvenDimIdx n ↦ ℝ))
  rcases (abs_eq zero_le_one).mp habs_s with rfl | rfl
  · rw [hs_vec, one_smul]
  · linarith

/-- Canonical basis vector `w_k` (`k : Fin n`) of `regSymmEvenDim n a` in
`PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)`. -/
noncomputable def regSymmEvenDimBasisVec (n : ℕ) (a : ℝ) (k : Fin n) :
    PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ) :=
  piLpOneEquivOfEquiv (evenDimEquiv n) (evenDimRawBasisVec n a k)

/-- The `n`-dimensional regular symmetric subspace `V_{n, a} ⊆ ℓ_1^{2 n! 2^n}(ℝ)` for even
`n ≥ 4` and `a ≥ 0` (`Proposition 5.1(ii)`). -/
noncomputable def regSymmEvenDim (n : ℕ) (a : ℝ) :
    Submodule ℝ (PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)) :=
  Submodule.span ℝ (Set.range (regSymmEvenDimBasisVec n a))

private lemma regSymmEvenDim_eq_map (n : ℕ) (a : ℝ) :
    regSymmEvenDim n a =
      (evenDimRawSubspace n a).map
        (piLpOneEquivOfEquiv (evenDimEquiv n)).toLinearEquiv.toLinearMap := by
  rw [regSymmEvenDim, evenDimRawSubspace_def, Submodule.map_span, ← Set.range_comp]
  rfl

private lemma regSymmEvenDim_symm_mem {n : ℕ} {a : ℝ} (y : regSymmEvenDim n a) :
    (piLpOneEquivOfEquiv (evenDimEquiv n)).symm y ∈ evenDimRawSubspace n a := by
  let e := piLpOneEquivOfEquiv (evenDimEquiv n)
  have hy_map : (y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)) ∈
      (evenDimRawSubspace n a).map e.toLinearEquiv.toLinearMap :=
    regSymmEvenDim_eq_map n a ▸ y.2
  rcases hy_map with ⟨u, hu, hxu⟩
  have hxu' : e u = y := hxu
  have : e.symm y = u := e.injective (by rw [e.apply_symm_apply, hxu'])
  rwa [this]

/-- Canonical projection `P₀ : ℓ_1^{2 n! 2^n}(ℝ) →L[ℝ] regSymmEvenDim n a` transported from
`evenDimRawProj n a`. -/
noncomputable def regSymmEvenDimProj (n : ℕ) (a : ℝ) :
    PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ) →L[ℝ] regSymmEvenDim n a :=
  let e := piLpOneEquivOfEquiv (evenDimEquiv n)
  let P := (e.submoduleMap (evenDimRawSubspace n a)).toLinearIsometry.toContinuousLinearMap.comp
    ((evenDimRawProj n a).comp e.symm.toLinearIsometry.toContinuousLinearMap)
  (LinearEquiv.ofEq _ _
    (regSymmEvenDim_eq_map n a).symm).toContinuousLinearEquiv.toContinuousLinearMap.comp P

private lemma regSymmEvenDimProj_apply_self {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (y : regSymmEvenDim n a) :
    regSymmEvenDimProj n a y = y := by
  let e := piLpOneEquivOfEquiv (evenDimEquiv n)
  let hy0 : e.symm y ∈ evenDimRawSubspace n a := regSymmEvenDim_symm_mem y
  apply Subtype.ext
  change e (evenDimRawProj n a (e.symm y)) = y
  have hp : evenDimRawProj n a (e.symm y) = ⟨e.symm y, hy0⟩ :=
    evenDimRawProj_apply_self hn4 ha ⟨e.symm y, hy0⟩
  rw [hp]
  exact e.apply_symm_apply y

private noncomputable def evenDimTransportWeight (n : ℕ) (a : ℝ)
    (t : Fin (2 * n.factorial * 2 ^ n)) : ℝ :=
  evenDimCMWeight n a ((evenDimEquiv n).symm t)

private noncomputable def evenDimTransportSignMat (n : ℕ) (a : ℝ)
    (t s : Fin (2 * n.factorial * 2 ^ n)) : ℝ :=
  evenDimSignMat n a ((evenDimEquiv n).symm t) ((evenDimEquiv n).symm s)

private lemma regSymmEvenDimProj_col_eq (n : ℕ) (a : ℝ) (t : Fin (2 * n.factorial * 2 ^ n)) :
    (regSymmEvenDimProj n a (PiLp.single 1 t 1) :
      PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)) =
      piLpOneEquivOfEquiv (evenDimEquiv n)
        (evenDimRawProj n a (PiLp.single 1 ((evenDimEquiv n).symm t) 1)) := by
  change piLpOneEquivOfEquiv (evenDimEquiv n)
      (evenDimRawProj n a ((piLpOneEquivOfEquiv (evenDimEquiv n)).symm (PiLp.single 1 t 1))) = _
  rw [piLpOneEquivOfEquiv_symm_single]

private lemma evenDimTransportSignMat_align {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (t s : Fin (2 * n.factorial * 2 ^ n)) :
    evenDimTransportSignMat n a t s *
        (regSymmEvenDimProj n a (PiLp.single 1 t 1) :
          PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)).ofLp s =
      |(regSymmEvenDimProj n a (PiLp.single 1 t 1) :
        PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)).ofLp s| := by
  rw [regSymmEvenDimProj_col_eq, piLpOneEquivOfEquiv_apply_ofLp]
  exact evenDimSignMat_align hn4 ha ((evenDimEquiv n).symm t) ((evenDimEquiv n).symm s)

private lemma regSymmEvenDimProj_row_norm {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (t : Fin (2 * n.factorial * 2 ^ n)) :
    ‖(regSymmEvenDimProj n a (PiLp.single 1 t 1) :
      PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ))‖ = rhoN n a := by
  rw [regSymmEvenDimProj_col_eq, (piLpOneEquivOfEquiv (evenDimEquiv n)).norm_map]
  exact evenDimRawProj_row_norm hn_even hn4 ha ((evenDimEquiv n).symm t)

private lemma evenDimTransport_chalmersMetcalf_mem {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (y : regSymmEvenDim n a) :
    WithLp.toLp 1 (fun t : Fin (2 * n.factorial * 2 ^ n) ↦
      evenDimTransportWeight n a t * ∑ s : Fin (2 * n.factorial * 2 ^ n),
        evenDimTransportSignMat n a t s *
          (y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)).ofLp s) ∈
      regSymmEvenDim n a := by
  let e := piLpOneEquivOfEquiv (evenDimEquiv n)
  have hu : e.symm y ∈ evenDimRawSubspace n a := regSymmEvenDim_symm_mem y
  have hmem0 := evenDim_chalmersMetcalf_mem hn_even hn4 ha ⟨e.symm y, hu⟩
  suffices h : WithLp.toLp 1 (fun t : Fin (2 * n.factorial * 2 ^ n) ↦
      evenDimTransportWeight n a t * ∑ s : Fin (2 * n.factorial * 2 ^ n),
        evenDimTransportSignMat n a t s *
          (y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)).ofLp s) ∈
      (evenDimRawSubspace n a).map e.toLinearEquiv.toLinearMap from
    (Set.ext_iff.mp (congrArg SetLike.coe (regSymmEvenDim_eq_map n a)) _).mpr h
  refine ⟨_, hmem0, ?_⟩
  ext t
  change (e (WithLp.toLp 1 fun i : EvenDimIdx n ↦
      evenDimCMWeight n a i * ∑ j : EvenDimIdx n,
        evenDimSignMat n a i j * (e.symm y).ofLp j)).ofLp t = _
  rw [piLpOneEquivOfEquiv_apply_ofLp]
  dsimp only [evenDimTransportWeight, evenDimTransportSignMat]
  congr 1
  rw [← (evenDimEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu_coord : (y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)).ofLp
      (evenDimEquiv n j) = (e.symm y).ofLp j := by
    conv_lhs => rw [← e.apply_symm_apply y]
    rw [piLpOneEquivOfEquiv_apply_ofLp, Equiv.symm_apply_apply]
  rw [Equiv.symm_apply_apply, hu_coord]

/-- The dimension of `regSymmEvenDim n a` is `n` whenever `4 ≤ n` and `0 ≤ a`. -/
theorem finrank_regSymmEvenDim {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Module.finrank ℝ (regSymmEvenDim n a) = n := by
  rw [regSymmEvenDim_eq_map,
    ((piLpOneEquivOfEquiv (evenDimEquiv n)).toLinearEquiv.submoduleMap
      (evenDimRawSubspace n a)).symm.finrank_eq]
  exact finrank_evenDimRawSubspace hn4 ha

private lemma evenDimTransportWeight_sum {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∑ t : Fin (2 * n.factorial * 2 ^ n), evenDimTransportWeight n a t = 1 := by
  dsimp only [evenDimTransportWeight]
  rw [(evenDimEquiv n).symm.sum_comp (evenDimCMWeight n a)]
  exact evenDimCMWeight_sum hn4 ha

/-- `regSymmEvenDimProj n a` is a minimal projection onto `regSymmEvenDim n a`. -/
theorem isMinimalProjection_regSymmEvenDimProj {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) :
    isMinimalProjection (regSymmEvenDim n a) (regSymmEvenDimProj n a) :=
  chalmersMetcalf_isMinimalProjection (regSymmEvenDim n a) (regSymmEvenDimProj n a)
    (regSymmEvenDimProj_apply_self hn4 ha) (rhoN_pos hn4 ha) (evenDimTransportWeight n a)
    (fun t ↦ evenDimCMWeight_pos hn4 ha ((evenDimEquiv n).symm t))
    (evenDimTransportWeight_sum hn4 ha) (evenDimTransportSignMat n a)
    (fun t s ↦ evenDimSignMat_abs_le_one n a ((evenDimEquiv n).symm t) ((evenDimEquiv n).symm s))
    (evenDimTransportSignMat_align hn4 ha) (regSymmEvenDimProj_row_norm hn_even hn4 ha)
    (evenDimTransport_chalmersMetcalf_mem hn_even hn4 ha)

/-- **Exact relative projection constant of `regSymmEvenDim n a` (`Proposition 5.1(ii)`).** -/
theorem relativeProjectionConstant_regSymmEvenDim {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) :
    (regSymmEvenDim n a).relativeProjectionConstant = ENNReal.ofReal (rhoN n a) := by
  have : Nonempty (Fin (2 * n.factorial * 2 ^ n)) :=
    ⟨⟨0, by have := Nat.factorial_pos n; have := pow_pos (by omega : 0 < 2) n; positivity⟩⟩
  rw [← isMinimalProjection_enorm_eq (isMinimalProjection_regSymmEvenDimProj hn_even hn4 ha),
    ← ofReal_norm,
    opNorm_piLp_one_eq_of_const (regSymmEvenDimProj n a) (rhoN_pos hn4 ha).le
      (regSymmEvenDimProj_row_norm hn_even hn4 ha)]

private lemma evenDimTransport_chalmersMetcalf_row_eq {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 0 < m)
    {Q : PiLp 1 (fun _ : Fin ((2 * n.factorial * 2 ^ n) * m) ↦ ℝ) →L[ℝ]
      duplicatedSubspace (regSymmEvenDim n a) m hm}
    (hQ : isMinimalProjection (duplicatedSubspace (regSymmEvenDim n a) m hm) Q)
    (k : Fin ((2 * n.factorial * 2 ^ n) * m)) :
    let idxt : Fin (2 * n.factorial * 2 ^ n) :=
      ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩
    let y : regSymmEvenDim n a := (duplicatedSubspaceEquiv (regSymmEvenDim n a) m hm).symm
      (Q (PiLp.single 1 k 1))
    ‖(y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ))‖ = rhoN n a ∧
      ∀ t : Fin (2 * n.factorial * 2 ^ n),
        evenDimTransportSignMat n a idxt t *
            (y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)).ofLp t =
          |(y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)).ofLp t| :=
  chalmersMetcalf_duplicated_minimalProjection_row_eq (regSymmEvenDim n a) (regSymmEvenDimProj n a)
    (regSymmEvenDimProj_apply_self hn4 ha) (rhoN_pos hn4 ha) (evenDimTransportWeight n a)
    (fun t ↦ evenDimCMWeight_pos hn4 ha ((evenDimEquiv n).symm t))
    (evenDimTransportWeight_sum hn4 ha) (evenDimTransportSignMat n a)
    (fun t s ↦ evenDimSignMat_abs_le_one n a ((evenDimEquiv n).symm t) ((evenDimEquiv n).symm s))
    (evenDimTransportSignMat_align hn4 ha) (regSymmEvenDimProj_row_norm hn_even hn4 ha)
    (evenDimTransport_chalmersMetcalf_mem hn_even hn4 ha) hm hQ k

/-- **Duplication stability of `regSymmEvenDim n a` (`Proposition 5.1(ii)`).** -/
theorem isDuplicationStable_regSymmEvenDim {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) :
    isDuplicationStable (regSymmEvenDim n a) := by
  rw [isDuplicationStable_iff_forall_existsUnique]
  intro m hm
  refine ⟨duplicatedProjection (regSymmEvenDim n a) m hm (regSymmEvenDimProj n a),
    isMinimalProjection_duplicatedProjection
      (isMinimalProjection_regSymmEvenDimProj hn_even hn4 ha) m hm,
    fun Q hQ ↦ ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hx_sum : x = ∑ k : Fin ((2 * n.factorial * 2 ^ n) * m),
      x.ofLp k • PiLp.single 1 k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx_sum, map_sum]
  conv_rhs => rw [hx_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul]
  refine congrArg (x.ofLp k • ·) ?_
  apply Subtype.ext
  obtain ⟨hy_norm, hy_sign⟩ := evenDimTransport_chalmersMetcalf_row_eq hn_even hn4 ha hm hQ k
  let idxt : Fin (2 * n.factorial * 2 ^ n) :=
    ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩
  let y : regSymmEvenDim n a := (duplicatedSubspaceEquiv (regSymmEvenDim n a) m hm).symm
    (Q (PiLp.single 1 k 1))
  let e := piLpOneEquivOfEquiv (evenDimEquiv n)
  have hy0_mem : e.symm y ∈ evenDimRawSubspace n a := regSymmEvenDim_symm_mem y
  have hy0_norm : ‖e.symm y‖ = rhoN n a := by
    rw [e.symm.norm_map]
    exact hy_norm
  have hy0_sign : ∀ j : EvenDimIdx n,
      evenDimSignMat n a ((evenDimEquiv n).symm idxt) j * (e.symm y).ofLp j =
        |(e.symm y).ofLp j| := by
    intro j
    have hs := hy_sign (evenDimEquiv n j)
    dsimp only [evenDimTransportSignMat] at hs
    rw [Equiv.symm_apply_apply] at hs
    exact hs
  have hy0_eq := evenDimRaw_unique_extremal_vec hn_even hn4 ha ((evenDimEquiv n).symm idxt)
    ⟨e.symm y, hy0_mem⟩ hy0_norm hy0_sign
  have hy_vec : (y : PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)) =
      (regSymmEvenDimProj n a (PiLp.single 1 idxt 1) :
        PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)) := by
    rw [regSymmEvenDimProj_col_eq, ← hy0_eq]
    exact (e.apply_symm_apply y).symm
  have hQ_col :
      (Q (PiLp.single 1 k 1) :
        PiLp 1 (fun _ : Fin ((2 * n.factorial * 2 ^ n) * m) ↦ ℝ)) =
      duplicationIsometry ℝ (2 * n.factorial * 2 ^ n) m hm y := by
    rw [← coe_duplicatedSubspaceEquiv_apply (regSymmEvenDim n a) m hm y]
    exact congrArg Subtype.val
      ((duplicatedSubspaceEquiv (regSymmEvenDim n a) m hm).apply_symm_apply
        (Q (PiLp.single 1 k 1))).symm
  have hret : duplicationRetraction ℝ (2 * n.factorial * 2 ^ n) m hm (PiLp.single 1 k 1) =
      PiLp.single 1 idxt 1 := by
    ext t
    rw [duplicationRetraction_apply_ofLp]
    simp only [PiLp.single_apply]
    have hdiv_lt : k.1 / m + 1 ≤ 2 * n.factorial * 2 ^ n :=
      Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hm).mpr k.2)
    by_cases ht : t = idxt
    · subst ht
      have hr₀ : ⟨k.1 % m, Nat.mod_lt k.1 hm⟩ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨k.1 % m, Nat.mod_lt k.1 hm⟩]
      · have hidx : (⟨(k.1 / m) * m + k.1 % m,
            (Nat.add_lt_add_left (Nat.mod_lt k.1 hm) ((k.1 / m) * m)).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hdiv_lt)⟩ :
            Fin ((2 * n.factorial * 2 ^ n) * m)) = k := by
          apply Fin.ext
          change (k.1 / m) * m + k.1 % m = k.1
          rw [mul_comm, Nat.div_add_mod]
        simp only [show (⟨idxt.1 * m + k.1 % m,
            (Nat.add_lt_add_left (Nat.mod_lt k.1 hm) (idxt.1 * m)).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m idxt.2)⟩ :
            Fin ((2 * n.factorial * 2 ^ n) * m)) = k from hidx, ↓reduceIte]
      · intro r _ hr
        have hne : (⟨(k.1 / m) * m + r.1,
            (Nat.add_lt_add_left r.2 ((k.1 / m) * m)).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hdiv_lt)⟩ :
            Fin ((2 * n.factorial * 2 ^ n) * m)) ≠ k := by
          intro heq
          apply hr
          apply Fin.ext
          have hval := congrArg Fin.val heq
          change (k.1 / m) * m + r.1 = k.1 at hval
          have hmod := congrArg (· % m) hval
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2] at hmod
          exact hmod
        have hne' : (⟨idxt.1 * m + r.1,
            (Nat.add_lt_add_left r.2 (idxt.1 * m)).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m idxt.2)⟩ :
            Fin ((2 * n.factorial * 2 ^ n) * m)) ≠ k := hne
        simp only [hne', ↓reduceIte]
      · intro hnot; exact absurd hr₀ hnot
    · simp only [ht, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (⟨t.1 * m + r.1,
          (Nat.add_lt_add_left r.2 (t.1 * m)).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m t.2)⟩ :
          Fin ((2 * n.factorial * 2 ^ n) * m)) ≠ k := by
        intro heq
        apply ht
        apply Fin.ext
        have hval := congrArg Fin.val heq
        change t.1 * m + r.1 = k.1 at hval
        have hdiv := congrArg (· / m) hval
        rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero] at hdiv
        exact hdiv
      simp only [hne, ↓reduceIte]
  rw [hQ_col, hy_vec, coe_duplicatedProjection_apply, hret]

/-- **Proposition 5.1(ii)** of Kania–Lewicki (`arXiv:2604.10771`): for every even `n ≥ 4` and
every `a ≥ 0`, there exists an `n`-dimensional regular symmetric subspace
`V ⊆ ℓ_1^{2 n! 2^n}(ℝ)` with relative projection constant `rhoN n a` that is duplication-stable. -/
theorem exists_regSymmEvenDim {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∃ V : Submodule ℝ (PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)),
      Module.finrank ℝ V = n ∧
      V.relativeProjectionConstant = ENNReal.ofReal (rhoN n a) ∧
      isDuplicationStable V :=
  ⟨regSymmEvenDim n a, finrank_regSymmEvenDim hn4 ha,
    relativeProjectionConstant_regSymmEvenDim hn_even hn4 ha,
    isDuplicationStable_regSymmEvenDim hn_even hn4 ha⟩

/-- **Proposition 5.1** of Kania–Lewicki (`arXiv:2604.10771`):
existence of duplication-stable regular symmetric subspaces of `ℓ_1^8(ℝ)` (dimension `2`) and
`ℓ_1^{2 n! 2^n}(ℝ)` (even dimension `n ≥ 4`) realizing the relative projection constants
`(a ^ 2 + a * b) / (a ^ 2 + b ^ 2)` and `rhoN n a`. -/
theorem proposition_5_1 :
    (∀ {a b : ℝ}, 0 < b → b < a →
      ∃ V : Submodule ℝ (PiLp 1 (fun _ : Fin 8 ↦ ℝ)),
        Module.finrank ℝ V = 2 ∧
        V.relativeProjectionConstant = ENNReal.ofReal ((a ^ 2 + a * b) / (a ^ 2 + b ^ 2)) ∧
        isDuplicationStable V) ∧
    (∀ {n : ℕ}, Even n → 4 ≤ n → ∀ {a : ℝ}, 0 ≤ a →
      ∃ V : Submodule ℝ (PiLp 1 (fun _ : Fin (2 * n.factorial * 2 ^ n) ↦ ℝ)),
        Module.finrank ℝ V = n ∧
        V.relativeProjectionConstant = ENNReal.ofReal (rhoN n a) ∧
        isDuplicationStable V) :=
  ⟨fun {_ _} hb hab ↦ exists_regSymmTwoDim hb hab,
    fun {_} hn_even hn4 {_} ha ↦ exists_regSymmEvenDim hn_even hn4 ha⟩

end EvenDim

end Papers.arxiv_2604_10771
