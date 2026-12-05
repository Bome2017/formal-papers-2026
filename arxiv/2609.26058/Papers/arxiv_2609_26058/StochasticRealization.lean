module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.ModulusBound
public import Papers.arxiv_2609_26058.BranchMonotonicity
public import Papers.arxiv_2609_26058.RealizingMatrix

import Papers.arxiv_2609_26058.RealizingPermutations
import Papers.arxiv_2609_26058.RealizingDetTerms
import Papers.arxiv_2609_26058.PolygonCriterion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Realization of the Karpelevič Boundary

Formalization of Section 5.1 ("Stochastic realization of the bound") from *A proof of the
Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`), building on `RealizingMatrix`,
`RealizingPermutations`, and `RealizingDetTerms`:

* **Characteristic polynomial & sparse realization**: `charpoly_realizingMatrix`
  (`eq:independent-characteristic`), `independent_realization` (`thm:independent-realization`),
  `charpoly_realizingMatrix_const`, and `sparse_realization` (`thm:sparse-realization`,
  `eq:realizing-polynomial`).
* **Attainment along every ray**: `candidateModulus_mul_exp_mem_karpelevicSet` and
  `candidateModulus_le_radialMax` for `4 ≤ n` and `θ ∈ [0, π]`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped ComplexConjugate Polynomial
open Matrix

namespace Papers.arxiv_2609_26058

/-! ### Characteristic Polynomial of `realizingMatrix` (`eq:independent-characteristic`) -/

private lemma sum_blocksPerm_terms_eq {m q : ℕ} (n₀ : ℕ)
    (hn₀ : m * q ≤ n₀) (β : Fin m → ℝ) :
    ∑ J : Finset (Fin m),
        (-1 : ℝ[X]) ^ J.card * Polynomial.X ^ (n₀ - q * J.card) *
          Polynomial.C (∏ j ∈ J, β j) =
      Polynomial.X ^ (n₀ - m * q) *
        ∏ j : Fin m, (Polynomial.X ^ q - Polynomial.C (β j)) := by
  have hprod : ∏ j : Fin m, (Polynomial.X ^ q - Polynomial.C (β j)) =
      ∑ J : Finset (Fin m),
        (-1 : ℝ[X]) ^ J.card * Polynomial.X ^ (q * (m - J.card)) *
          Polynomial.C (∏ j ∈ J, β j) := by
    rw [show (∏ j : Fin m, (Polynomial.X ^ q - Polynomial.C (β j))) =
        ∏ j : Fin m, (-Polynomial.C (β j) + Polynomial.X ^ q) from
          Finset.prod_congr rfl fun j _ ↦ by ring]
    rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have h1 : ∏ j ∈ J, -Polynomial.C (β j) =
        (-1 : ℝ[X]) ^ J.card * Polynomial.C (∏ j ∈ J, β j) := by
      rw [Finset.prod_neg, map_prod]
    have h2 : ∏ _j ∈ Finset.univ \ J, (Polynomial.X : ℝ[X]) ^ q =
        Polynomial.X ^ (q * (m - J.card)) := by
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
    rw [h1, h2]; ring
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hJ_le : J.card ≤ m := (Finset.card_le_univ J).trans_eq (Fintype.card_fin m)
  have hle1 : q * J.card ≤ m * q := (Nat.mul_le_mul_left q hJ_le).trans_eq (mul_comm q m)
  have hmul_sub : q * (m - J.card) = m * q - q * J.card := by zify [hJ_le, hle1]; ring
  rw [show Polynomial.X ^ (n₀ - m * q) *
      ((-1 : ℝ[X]) ^ J.card * Polynomial.X ^ (q * (m - J.card)) *
        Polynomial.C (∏ j ∈ J, β j)) =
      (-1 : ℝ[X]) ^ J.card * (Polynomial.X ^ (n₀ - m * q) * Polynomial.X ^ (q * (m - J.card))) *
        Polynomial.C (∏ j ∈ J, β j) by ring,
    ← pow_add, show n₀ - m * q + q * (m - J.card) = n₀ - q * J.card by omega]

private lemma charpoly_realizingMatrix_one_eq (q : ℕ) (hq : 0 < q) (β : Fin 1 → ℝ) :
    let n₀ := max (1 * q) q
    (realizingMatrix 1 q q β).charpoly =
      Polynomial.X ^ (n₀ - 1 * q) * (∏ j : Fin 1, (Polynomial.X ^ q - Polynomial.C (β j))) -
        Polynomial.X ^ (n₀ - q) * Polynomial.C (∏ j : Fin 1, (1 - β j)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hn₀ : max (1 * q) q = q := by simp
  let e : Fin (max (1 * q) q) ≃ Fin q := finCongr hn₀
  have hreindex : Matrix.reindex e e (realizingMatrix 1 q q β) =
      (finRotate q).permMatrix ℝ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq]
    have hi_val : (e.symm i).val = i.val := by simp [e]
    have hj_val : (e.symm j).val = j.val := by simp [e]
    have hi_lt : (e.symm i).val < 1 * q := by rw [hi_val, one_mul]; exact i.isLt
    by_cases hk : i.val + 1 < q
    · have hq2 : 1 < q := by omega
      have h1_val : ((1 : Fin q) : ℕ) = 1 := by rw [Fin.val_one' q, Nat.mod_eq_of_lt hq2]
      have hk' : (e.symm i).val % q + 1 < q := by
        rw [hi_val, Nat.mod_eq_of_lt i.isLt]; exact hk
      rw [realizingMatrix_apply_inner hi_lt hk', hi_val, hj_val]
      have hrot : (finRotate q i).val = i.val + 1 := by
        rw [finRotate_apply, Fin.val_add, h1_val, Nat.mod_eq_of_lt hk]
      simp only [Fin.ext_iff, hrot, eq_comm]
    · have hk' : ¬ (e.symm i).val % q + 1 < q := by
        rw [hi_val, Nat.mod_eq_of_lt i.isLt]; exact hk
      have hj0 : (e.symm i).val / q < 1 := (Nat.div_lt_iff_lt_mul hq).mpr hi_lt
      rw [realizingMatrix_apply_tail hi_lt hk' hj0]
      have hdiv0 : (e.symm i).val / q = 0 :=
        Nat.div_eq_of_lt (by simpa [one_mul] using hi_lt)
      have hfin0 : (⟨(e.symm i).val / q, hj0⟩ : Fin 1) = 0 := Fin.ext hdiv0
      have htarg : realizingNextTarget 1 q q (0 : ℕ) = 0 := by
        rw [realizingNextTarget_def]; simp
      have hrot : (finRotate q i).val = 0 := by
        rcases Nat.eq_or_lt_of_le hq with rfl | hq2
        · fin_cases i; simp
        · have h1_val : ((1 : Fin q) : ℕ) = 1 := by rw [Fin.val_one' q, Nat.mod_eq_of_lt hq2]
          have hi_eq : i.val + 1 = q := by omega
          rw [finRotate_apply, Fin.val_add, h1_val, hi_eq, Nat.mod_self]
      rw [hfin0, hdiv0, htarg, zero_mul, hj_val]
      simp only [Fin.ext_iff, hrot, eq_comm]
      split_ifs <;> ring
  rw [← Matrix.charpoly_reindex e, hreindex, charpoly_permMatrix_finRotate q hq]
  dsimp only
  simp only [one_mul, max_self, Nat.sub_self, pow_zero, Fin.prod_univ_one,
    Polynomial.C_sub, Polynomial.C_1]
  ring

/-- **Independent-parameter characteristic polynomial (`thm:independent-realization`,
`eq:independent-characteristic`)**: for `0 < m`, `0 < q`, `(m - 1) * q < s`, and any
`β : Fin m → ℝ`,
`det(tI - A(β)) = t^{n₀ - mq} ∏_{j < m} (t^q - β_j) - t^{n₀ - s} ∏_{j < m} (1 - β_j)`. -/
theorem charpoly_realizingMatrix {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) (β : Fin m → ℝ) :
    let n₀ := max (m * q) s
    (realizingMatrix m q s β).charpoly =
      Polynomial.X ^ (n₀ - m * q) *
          (∏ j : Fin m, (Polynomial.X ^ q - Polynomial.C (β j))) -
        Polynomial.X ^ (n₀ - s) * Polynomial.C (∏ j : Fin m, (1 - β j)) := by
  classical
  let n₀ := max (m * q) s
  have hdet : (realizingMatrix m q s β).charpoly =
      ∑ σ : Equiv.Perm (Fin n₀), ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
        ∏ i : Fin n₀, (realizingMatrix m q s β).charmatrix i (σ i) := by
    rw [Matrix.charpoly, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Matrix.transpose_apply]; rfl
  by_cases h11 : m = 1 ∧ s = q
  · rcases h11 with ⟨rfl, hsq⟩
    subst hsq
    exact charpoly_realizingMatrix_one_eq s hq β
  · by_cases hm1s1 : m = 1 ∧ s = 1
    · rcases hm1s1 with ⟨rfl, rfl⟩
      have hq2 : 2 ≤ q := by
        by_contra hq1; exact h11 ⟨rfl, by omega⟩
      have : NeZero n₀ := ⟨by dsimp [n₀]; omega⟩
      let cyc : Equiv.Perm (Fin n₀) := blocksPerm 1 q 1 hq {0}
      have hne_cyc : (1 : Equiv.Perm (Fin n₀)) ≠ cyc := fun h ↦ by
        have hv := congrArg (fun f : Equiv.Perm (Fin n₀) ↦ (f 0).val) h
        have h0_lt : (0 : Fin n₀).val < 1 * q := by simp [hq]
        rw [Equiv.Perm.one_apply, blocksPerm_apply, dite_eq_left h0_lt] at hv
        simp at hv
        omega
      have hkill : ∀ σ : Equiv.Perm (Fin n₀), σ ∉ ({1, cyc} : Finset _) →
          ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
            ∏ i : Fin n₀, (realizingMatrix 1 q 1 β).charmatrix i (σ i) = 0 := by
        intro σ hmem
        by_cases hall : IsAllowed 1 q 1 σ
        · obtain ⟨J, rfl⟩ := isAllowed_eq_blocksPerm hm hq hs hall (Or.inr ⟨rfl, rfl⟩)
          exfalso
          have hsub : J ⊆ ({0} : Finset (Fin 1)) := fun j _ ↦ by
            fin_cases j; exact Finset.mem_singleton_self 0
          rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
          · exact hmem (by rw [blocksPerm_empty]; simp)
          · exact hmem (by simp [cyc])
        · rw [prod_charmatrix_eq_zero_of_not_isAllowed β hall, mul_zero]
      rw [hdet, ← Finset.sum_subset (Finset.subset_univ ({1, cyc} : Finset _))
        fun σ _ hmem ↦ hkill σ hmem, Finset.sum_pair hne_cyc]
      have hn₀_eq : n₀ = q := by dsimp [n₀]; omega
      have ht1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin n₀)) : ℤ) : ℝ[X]) *
          ∏ i : Fin n₀, (realizingMatrix 1 q 1 β).charmatrix i ((1 : Equiv.Perm (Fin n₀)) i) =
          Polynomial.X ^ q - Polynomial.X ^ (q - 1) * Polynomial.C (1 - β 0) := by
        rw [Equiv.Perm.sign_one]; simp only [Units.val_one, Int.cast_one, one_mul,
          Equiv.Perm.one_apply]
        let e : Fin q ≃ Fin n₀ := finCongr hn₀_eq.symm
        rw [← Equiv.prod_comp e]
        let lastQ : Fin q := ⟨q - 1, by omega⟩
        have hsplit : ∏ i : Fin q, (realizingMatrix 1 q 1 β).charmatrix (e i) (e i) =
            (∏ i ∈ Finset.univ.erase lastQ,
              (realizingMatrix 1 q 1 β).charmatrix (e i) (e i)) *
              (realizingMatrix 1 q 1 β).charmatrix (e lastQ) (e lastQ) := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ lastQ), mul_comm]
        rw [hsplit]
        have hrest : ∏ i ∈ Finset.univ.erase lastQ,
            (realizingMatrix 1 q 1 β).charmatrix (e i) (e i) = Polynomial.X ^ (q - 1) := by
          calc ∏ i ∈ Finset.univ.erase lastQ,
                (realizingMatrix 1 q 1 β).charmatrix (e i) (e i)
              = ∏ _i ∈ Finset.univ.erase lastQ, (Polynomial.X : ℝ[X]) := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hne : i.val ≠ q - 1 := fun h ↦
                  (Finset.mem_erase.mp hi).1 (Fin.ext h)
                have hi_val : (e i).val = i.val := by simp [e]
                have hi_lt : (e i).val < 1 * q := by rw [hi_val, one_mul]; exact i.isLt
                have hk_lt : (e i).val % q + 1 < q := by
                  rw [hi_val, Nat.mod_eq_of_lt i.isLt]; have := i.isLt; omega
                rw [Matrix.charmatrix_apply_eq, realizingMatrix_apply_inner hi_lt hk_lt,
                  ite_eq_right (by omega), Polynomial.C_0, sub_zero]
            _ = Polynomial.X ^ (q - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]
        have hlast : (realizingMatrix 1 q 1 β).charmatrix (e lastQ) (e lastQ) =
            Polynomial.X - Polynomial.C (1 - β 0) := by
          have hval : (e lastQ).val = q - 1 := by simp [e, lastQ]
          have hi_lt : (e lastQ).val < 1 * q := by rw [hval, one_mul]; omega
          have hk_lt : ¬ (e lastQ).val % q + 1 < q := by
            rw [hval, Nat.mod_eq_of_lt (by omega)]; omega
          have hj0 : (e lastQ).val / q < 1 := (Nat.div_lt_iff_lt_mul hq).mpr hi_lt
          have hdiv0 : (e lastQ).val / q = 0 := by rw [hval, Nat.div_eq_of_lt (by omega)]
          have htarg : realizingNextTarget 1 q 1 (0 : ℕ) = q - 1 := by
            rw [realizingNextTarget_def]; simp [show 1 ≤ q by omega]
          have hfin0 : (⟨(e lastQ).val / q, hj0⟩ : Fin 1) = 0 := Fin.ext hdiv0
          rw [Matrix.charmatrix_apply_eq, realizingMatrix_apply_tail hi_lt hk_lt hj0, hfin0,
            hdiv0, zero_mul, htarg, hval, ite_eq_right (by omega), ite_eq_left rfl, zero_add]
        rw [hrest, hlast, mul_sub, ← pow_succ, Nat.sub_add_cancel hq]
      have ht2 : ((Equiv.Perm.sign cyc : ℤ) : ℝ[X]) *
          ∏ i : Fin n₀, (realizingMatrix 1 q 1 β).charmatrix i (cyc i) =
          - Polynomial.C (β 0) := by
        have hcyc_sign : Equiv.Perm.sign cyc = (-1) ^ (q - 1) := by
          dsimp [cyc]; rw [sign_blocksPerm]; simp
        let e : Fin q ≃ Fin n₀ := finCongr hn₀_eq.symm
        rw [← Equiv.prod_comp e]
        have hfac : ∀ i : Fin q,
            (realizingMatrix 1 q 1 β).charmatrix (e i) (cyc (e i)) =
            (-1 : ℝ[X]) * (if i.val + 1 < q then 1 else Polynomial.C (β 0)) := fun i ↦ by
          have hi_val : (e i).val = i.val := by simp [e]
          have hi_lt : (e i).val < 1 * q := by rw [hi_val, one_mul]; exact i.isLt
          have hcyc_val : (cyc (e i)).val = if i.val + 1 < q then i.val + 1 else 0 := by
            dsimp [cyc]; rw [blocksPerm_apply, dite_eq_left hi_lt]
            have h0 : (⟨(e i).val / q, (Nat.div_lt_iff_lt_mul hq).mpr hi_lt⟩ : Fin 1) = 0 :=
              Fin.ext (by simp [hi_val, Nat.div_eq_of_lt i.isLt])
            rw [h0, ite_eq_left (Finset.mem_singleton_self 0), hi_val, Nat.mod_eq_of_lt i.isLt]
            split_ifs <;> simp [Nat.div_eq_of_lt i.isLt]
          have hne : cyc (e i) ≠ e i := fun h ↦ by
            have hv := congrArg Fin.val h
            rw [hcyc_val, hi_val] at hv
            split_ifs at hv <;> omega
          rw [Matrix.charmatrix_apply_ne _ _ _ hne.symm]
          by_cases hk : i.val + 1 < q
          · have hk' : (e i).val % q + 1 < q := by
              rw [hi_val, Nat.mod_eq_of_lt i.isLt]; exact hk
            rw [realizingMatrix_apply_inner hi_lt hk',
              ite_eq_left (by rw [hcyc_val, hi_val, ite_eq_left hk]),
              ite_eq_left hk, Polynomial.C_1, mul_one]
          · have hk' : ¬ (e i).val % q + 1 < q := by
              rw [hi_val, Nat.mod_eq_of_lt i.isLt]; exact hk
            have hj0 : (e i).val / q < 1 := (Nat.div_lt_iff_lt_mul hq).mpr hi_lt
            have hdiv0 : (e i).val / q = 0 := by rw [hi_val, Nat.div_eq_of_lt i.isLt]
            have htarg : realizingNextTarget 1 q 1 (0 : ℕ) = q - 1 := by
              rw [realizingNextTarget_def]; simp [show 1 ≤ q by omega]
            have hfin0 : (⟨(e i).val / q, hj0⟩ : Fin 1) = 0 := Fin.ext hdiv0
            have hcyc_eq0 : (cyc (e i)).val = 0 := by rw [hcyc_val, ite_eq_right hk]
            have hcyc_ne_targ : (cyc (e i)).val ≠ q - 1 := by rw [hcyc_eq0]; omega
            rw [realizingMatrix_apply_tail hi_lt hk' hj0, hfin0, hdiv0, zero_mul, htarg,
              ite_eq_left hcyc_eq0, ite_eq_right hcyc_ne_targ, add_zero, ite_eq_right hk]
            ring
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        have hprodβ : ∏ i : Fin q,
            (if i.val + 1 < q then (1 : ℝ[X]) else Polynomial.C (β 0)) =
            Polynomial.C (β 0) := by
          rw [Finset.prod_eq_single ⟨q - 1, by omega⟩]
          · simp [show ¬ q - 1 + 1 < q by omega]
          · intro i _ hine
            have : i.val + 1 < q := by
              have := i.isLt; have : i.val ≠ q - 1 := fun h ↦ hine (Fin.ext h); omega
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hprodβ, hcyc_sign]
        push_cast
        rw [← mul_assoc, ← pow_add, show q - 1 + q = 2 * (q - 1) + 1 by omega, pow_add, pow_mul]
        norm_num
      rw [ht1, ht2]
      dsimp only
      have hsub1 : max (1 * q) 1 - 1 * q = 0 := by rw [one_mul, max_eq_left hq]; omega
      have hsub2 : max (1 * q) 1 - 1 = q - 1 := by rw [one_mul, max_eq_left hq]
      rw [hsub1, hsub2, pow_zero, one_mul, Fin.prod_univ_one, Fin.prod_univ_one]
      ring
    · have hs2 : 2 ≤ s := by
        by_contra hs1
        have hsq1 : s = 1 := by have : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs; omega
        have hm1 : m = 1 := by
          by_contra hm2
          have : 1 ≤ m - 1 := by omega
          have : 1 ≤ (m - 1) * q := Nat.mul_pos (by omega) hq
          omega
        exact hm1s1 ⟨hm1, hsq1⟩
      by_cases hq1 : q = 1
      · subst hq1
        have hms : m ≤ s := by omega
        have hn₀_eq : n₀ = s := max_eq_right (by omega)
        let cyc : Equiv.Perm (Fin n₀) := sCycle m 1 s hs
        have hne_cyc : (1 : Equiv.Perm (Fin n₀)) ≠ cyc := fun h ↦ by
          let vTop : Fin n₀ := ⟨n₀ - 1, by omega⟩
          have hv := congrArg (fun f : Equiv.Perm (Fin n₀) ↦ (f vTop).val) h
          have hvTop_val : vTop.val = s - 1 := by simp [vTop, hn₀_eq]
          have hmax : max (m * 1) s = s := max_eq_right (by omega)
          rw [Equiv.Perm.one_apply, sCycle_apply hs, hvTop_val, hmax,
            ite_eq_right (by omega), ite_eq_right (by omega)] at hv
          omega
        have hkill : ∀ σ : Equiv.Perm (Fin n₀), σ ∉ ({1, cyc} : Finset _) →
            ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
              ∏ i : Fin n₀, (realizingMatrix m 1 s β).charmatrix i (σ i) = 0 := by
          intro σ hmem
          by_cases hall : IsAllowed m 1 s σ
          · let vLast : Fin n₀ := ⟨m * 1 - 1, lt_of_lt_of_le (Nat.sub_lt (by omega) one_pos)
              (le_max_left _ _)⟩
            by_cases hlast : (σ vLast).val = realizingNextTarget m 1 s (m - 1)
            · exfalso
              have hsc := isAllowed_eq_sCycle hm one_pos hs h11 hall hlast
              exact hmem (hsc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self cyc))
            · obtain ⟨J, rfl⟩ := isAllowed_eq_blocksPerm hm one_pos hs hall (Or.inl hlast)
              have hbp1 : blocksPerm m 1 s one_pos J = 1 := by
                ext x; rw [blocksPerm_apply]
                split_ifs with hx hJ hk
                · omega
                · simp
                · rfl
                · rfl
              exfalso; exact hmem (by rw [hbp1]; simp)
          · rw [prod_charmatrix_eq_zero_of_not_isAllowed β hall, mul_zero]
        rw [hdet, ← Finset.sum_subset (Finset.subset_univ ({1, cyc} : Finset _))
          fun σ _ hmem ↦ hkill σ hmem, Finset.sum_pair hne_cyc]
        have ht1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin n₀)) : ℤ) : ℝ[X]) *
            ∏ i : Fin n₀, (realizingMatrix m 1 s β).charmatrix i ((1 : Equiv.Perm (Fin n₀)) i) =
            Polynomial.X ^ (n₀ - m * 1) *
              ∏ j : Fin m, (Polynomial.X ^ 1 - Polynomial.C (β j)) := by
          rw [Equiv.Perm.sign_one]; simp only [Units.val_one, Int.cast_one, one_mul,
            Equiv.Perm.one_apply]
          have hsplit : m + (n₀ - m) = n₀ := Nat.add_sub_cancel' (by omega)
          let e : Fin m ⊕ Fin (n₀ - m) ≃ Fin n₀ := finSumFinEquiv.trans (finCongr hsplit)
          rw [← Equiv.prod_comp e, Fintype.prod_sum_type, mul_comm]
          congr 1
          · calc ∏ i : Fin (n₀ - m),
                  (realizingMatrix m 1 s β).charmatrix (e (Sum.inr i)) (e (Sum.inr i))
                = ∏ _i : Fin (n₀ - m), (Polynomial.X : ℝ[X]) :=
                  Finset.prod_congr rfl fun i _ ↦ by
                    have hextra : m * 1 ≤ (e (Sum.inr i)).val := by simp [e]
                    have hne_i : (e (Sum.inr i)).val ≠
                        (if (e (Sum.inr i)).val + 1 < s then (e (Sum.inr i)).val + 1 else 0) := by
                      have : (e (Sum.inr i)).val = m + i.val := by simp [e]
                      rw [this]; split_ifs <;> omega
                    rw [Matrix.charmatrix_apply_eq, realizingMatrix_apply_extra hextra,
                      ite_eq_right hne_i, Polynomial.C_0, sub_zero]
              _ = Polynomial.X ^ (n₀ - m * 1) := by simp
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hval_j : (e (Sum.inl j)).val = j.val := by simp [e]
            have hj_lt : (e (Sum.inl j)).val < m * 1 := by simp [e]
            have hk_lt : ¬ (e (Sum.inl j)).val % 1 + 1 < 1 := by simp
            have hj_div : (e (Sum.inl j)).val / 1 < m := by simp [e]
            have hdiv_eq : (e (Sum.inl j)).val / 1 = j.val := by simp [e]
            have hfin_j : (⟨(e (Sum.inl j)).val / 1, hj_div⟩ : Fin m) = j := Fin.ext hdiv_eq
            have hne_targ : (e (Sum.inl j)).val ≠ realizingNextTarget m 1 s j.val := by
              rw [hval_j, realizingNextTarget_def]
              split_ifs with hj1 hsmq
              · omega
              · have hjeq : j.val = m - 1 := by omega
                have hsmq' : s = m := by omega
                rw [hjeq, hsmq', mul_one, Nat.sub_self]
                intro h
                exact h11 ⟨by omega, by omega⟩
              · omega
            rw [Matrix.charmatrix_apply_eq, realizingMatrix_apply_tail hj_lt hk_lt hj_div,
              hfin_j, hdiv_eq, show j.val * 1 = j.val from Nat.mul_one _,
              ite_eq_left hval_j, ite_eq_right hne_targ, add_zero, pow_one]
        have ht2 : ((Equiv.Perm.sign cyc : ℤ) : ℝ[X]) *
            ∏ i : Fin n₀, (realizingMatrix m 1 s β).charmatrix i (cyc i) =
            - Polynomial.X ^ (n₀ - s) * Polynomial.C (∏ j : Fin m, (1 - β j)) :=
          sCycle_term_eq hm one_pos hs hs2 h11 β
        rw [ht1, ht2]; ring
      · have hq2 : 2 ≤ q := by omega
        let cyc : Equiv.Perm (Fin n₀) := sCycle m q s hs
        let imgBlocks : Finset (Equiv.Perm (Fin n₀)) :=
          Finset.univ.image (blocksPerm m q s hq)
        have hblocks_inj : Function.Injective (blocksPerm m q s hq) := fun J₁ J₂ heq ↦ by
          ext j
          have hj_lt : j.val * q + (q - 1) < m * q := by
            have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
            rw [Nat.add_mul, one_mul] at hmul; omega
          let idx : Fin n₀ := ⟨j.val * q + (q - 1), lt_of_lt_of_le hj_lt (le_max_left _ _)⟩
          have hv := congrArg (fun f : Equiv.Perm (Fin n₀) ↦ (f idx).val) heq
          have hdiv : idx.val / q = j.val := mul_add_div_eq (by omega)
          have hnot_lt : ¬ idx.val % q + 1 < q := by
            dsimp [idx]; rw [mul_add_mod_eq (by omega)]; omega
          have hfin : (⟨idx.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hj_lt⟩ : Fin m) = j :=
            Fin.ext hdiv
          have hb1 : (blocksPerm m q s hq J₁ idx).val =
              if j ∈ J₁ then j.val * q else j.val * q + (q - 1) := by
            rw [blocksPerm_apply, dite_eq_left hj_lt, hfin]
            by_cases h1 : j ∈ J₁
            · rw [ite_eq_left h1, ite_eq_right hnot_lt, hdiv, ite_eq_left h1]
            · rw [ite_eq_right h1, ite_eq_right h1]
          have hb2 : (blocksPerm m q s hq J₂ idx).val =
              if j ∈ J₂ then j.val * q else j.val * q + (q - 1) := by
            rw [blocksPerm_apply, dite_eq_left hj_lt, hfin]
            by_cases h2 : j ∈ J₂
            · rw [ite_eq_left h2, ite_eq_right hnot_lt, hdiv, ite_eq_left h2]
            · rw [ite_eq_right h2, ite_eq_right h2]
          rw [hb1, hb2] at hv
          by_cases h1 : j ∈ J₁ <;> by_cases h2 : j ∈ J₂ <;> simp [h1, h2] at hv
          · exact iff_of_true h1 h2
          · exfalso; omega
          · exfalso; omega
          · exact iff_of_false h1 h2
        have hcyc_not_mem : cyc ∉ imgBlocks := by
          rw [Finset.mem_image]
          rintro ⟨J, _, hJ⟩
          have hmq_pos : 0 < m * q := Nat.mul_pos hm hq
          let vLast : Fin n₀ := ⟨m * q - 1, lt_of_lt_of_le
            (Nat.sub_lt hmq_pos one_pos) (le_max_left _ _)⟩
          have hv := congrArg (fun f : Equiv.Perm (Fin n₀) ↦ (f vLast).val) hJ
          have hvLast_lt : vLast.val < m * q := Nat.sub_lt hmq_pos one_pos
          have hvLast_val : vLast.val = m * q - 1 := rfl
          have hmul : m * q = (m - 1) * q + q := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
          have hdiv : vLast.val / q = m - 1 := by
            rw [hvLast_val, show m * q - 1 = (m - 1) * q + (q - 1) by omega]
            exact mul_add_div_eq (by omega)
          have hnot_lt : ¬ vLast.val % q + 1 < q := by
            rw [hvLast_val, show m * q - 1 = (m - 1) * q + (q - 1) by omega,
              mul_add_mod_eq (by omega)]; omega
          have hbp : (blocksPerm m q s hq J vLast).val =
              if (⟨m - 1, by omega⟩ : Fin m) ∈ J then (m - 1) * q else m * q - 1 := by
            rw [blocksPerm_apply, dite_eq_left hvLast_lt]
            have hfin_m : (⟨vLast.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hvLast_lt⟩ : Fin m) =
                ⟨m - 1, by omega⟩ := Fin.ext hdiv
            rw [hfin_m]
            by_cases hJm : (⟨m - 1, by omega⟩ : Fin m) ∈ J
            · rw [ite_eq_left hJm, ite_eq_right hnot_lt, hdiv, ite_eq_left hJm]
            · rw [ite_eq_right hJm, ite_eq_right hJm]
          have hsc : (cyc vLast).val = if m * q < s then m * q else m * q - s := by
            dsimp [cyc]
            by_cases hsmq : s ≤ m * q
            · rw [sCycle_apply_le hs hsmq vLast, hvLast_val,
                ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (not_lt.mpr hsmq)]
            · have hmqs : m * q < s := not_le.mp hsmq
              rw [sCycle_apply_gt hs hmqs vLast, hvLast_val,
                Nat.sub_add_cancel hmq_pos, ite_eq_left hmqs, ite_eq_left hmqs]
          rw [hbp, hsc] at hv
          split_ifs at hv with hJmem hmqs
          · omega
          · have hsq : s = q := by omega
            have hm_eq : m = 1 := by
              by_contra hm_ne
              have : q ≤ (m - 1) * q := Nat.le_mul_of_pos_left q (by omega)
              omega
            exact h11 ⟨hm_eq, hsq⟩
          · omega
          · omega
        let T : Finset (Equiv.Perm (Fin n₀)) := insert cyc imgBlocks
        have hkill : ∀ σ : Equiv.Perm (Fin n₀), σ ∉ T →
            ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
              ∏ i : Fin n₀, (realizingMatrix m q s β).charmatrix i (σ i) = 0 := by
          intro σ hmem
          by_cases hall : IsAllowed m q s σ
          · let vLast : Fin n₀ := ⟨m * q - 1, lt_of_lt_of_le
              (Nat.sub_lt (Nat.mul_pos hm hq) one_pos) (le_max_left _ _)⟩
            by_cases hlast : (σ vLast).val = realizingNextTarget m q s (m - 1)
            · exfalso
              have := isAllowed_eq_sCycle hm hq hs h11 hall hlast
              exact hmem (this ▸ Finset.mem_insert_self cyc imgBlocks)
            · obtain ⟨J, rfl⟩ := isAllowed_eq_blocksPerm hm hq hs hall (Or.inl hlast)
              exfalso
              exact hmem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨J, Finset.mem_univ J, rfl⟩))
          · rw [prod_charmatrix_eq_zero_of_not_isAllowed β hall, mul_zero]
        rw [hdet, ← Finset.sum_subset (Finset.subset_univ T) fun σ _ hmem ↦ hkill σ hmem]
        rw [Finset.sum_insert hcyc_not_mem, Finset.sum_image fun J₁ _ J₂ _ h ↦ hblocks_inj h]
        rw [sCycle_term_eq hm hq hs hs2 h11 β]
        have hblocks_sum :
            ∑ J : Finset (Fin m),
                ((Equiv.Perm.sign (blocksPerm m q s hq J) : ℤ) : ℝ[X]) *
                  ∏ i : Fin n₀, (realizingMatrix m q s β).charmatrix i
                    (blocksPerm m q s hq J i) =
              Polynomial.X ^ (n₀ - m * q) *
                ∏ j : Fin m, (Polynomial.X ^ q - Polynomial.C (β j)) := by
          calc ∑ J : Finset (Fin m),
                ((Equiv.Perm.sign (blocksPerm m q s hq J) : ℤ) : ℝ[X]) *
                  ∏ i : Fin n₀, (realizingMatrix m q s β).charmatrix i
                    (blocksPerm m q s hq J i)
              = ∑ J : Finset (Fin m), (-1 : ℝ[X]) ^ J.card *
                  Polynomial.X ^ (n₀ - q * J.card) * Polynomial.C (∏ j ∈ J, β j) :=
                Finset.sum_congr rfl fun J _ ↦ blocksPerm_term_eq hm hq2 hs hs2 h11 β J
            _ = Polynomial.X ^ (n₀ - m * q) *
                  ∏ j : Fin m, (Polynomial.X ^ q - Polynomial.C (β j)) :=
                sum_blocksPerm_terms_eq n₀ (le_max_left _ _) β
        rw [hblocks_sum]
        ring

/-! ### Independent and Sparse Realization Theorems (`thm:independent-realization`,
    `thm:sparse-realization`) -/

/-- **Independent stochastic realization (`thm:independent-realization`)**: for `0 < m`, `0 < q`,
`(m - 1) * q < s`, and `β : Fin m → [0, 1]`, `realizingMatrix m q s β` is row-stochastic of
order `n₀ = max (m * q) s`, has characteristic polynomial given by `eq:independent-characteristic`,
every entry equals `0`, `1`, `β j`, or `1 - β j`, and varies continuously in `β`. -/
theorem independent_realization {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Icc (0 : ℝ) 1) :
    let n₀ := max (m * q) s
    let A := realizingMatrix m q s β
    A ∈ Matrix.rowStochastic ℝ (Fin n₀) ∧
      A.charpoly = Polynomial.X ^ (n₀ - m * q) *
          (∏ j : Fin m, (Polynomial.X ^ q - Polynomial.C (β j))) -
        Polynomial.X ^ (n₀ - s) * Polynomial.C (∏ j : Fin m, (1 - β j)) ∧
      (∀ u v : Fin n₀, A u v = 0 ∨ A u v = 1 ∨
        ∃ j : Fin m, A u v = β j ∨ A u v = 1 - β j) ∧
      Continuous (realizingMatrix m q s) :=
  ⟨realizingMatrix_mem_rowStochastic hq hs hβ,
    charpoly_realizingMatrix hm hq hs β,
    fun u v ↦ realizingMatrix_entry_mem hq β u v,
    continuous_realizingMatrix m q s⟩

/-- Specialization of `charpoly_realizingMatrix` to equal parameters `β_j = β`. -/
theorem charpoly_realizingMatrix_const {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) (β : ℝ) :
    let n₀ := max (m * q) s
    (realizingMatrix m q s (fun _ ↦ β)).charpoly =
      Polynomial.X ^ (n₀ - m * q) * (Polynomial.X ^ q - Polynomial.C β) ^ m -
        Polynomial.X ^ (n₀ - s) * Polynomial.C ((1 - β) ^ m) := by
  rw [charpoly_realizingMatrix hm hq hs]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Sparse stochastic realization (`thm:sparse-realization`, `eq:realizing-polynomial`)**: for
`0 < m`, `0 < q`, `(m - 1) * q < s`, and `β ∈ (0, 1)`, `A = realizingMatrix m q s (fun _ ↦ β)`
is a real row-stochastic matrix of order `n₀ = max (m * q) s` having every nonzero complex root
of `μ ^ s * (μ ^ q - β) ^ m = (1 - β) ^ m * μ ^ (m * q)` as an eigenvalue. -/
theorem sparse_realization {m q s : ℕ} (hm : 0 < m) (hq : 0 < q) (hs : (m - 1) * q < s)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let n₀ := max (m * q) s
    let A := realizingMatrix m q s (fun _ ↦ β)
    A ∈ Matrix.rowStochastic ℝ (Fin n₀) ∧
      ∀ μ : ℂ, μ ≠ 0 →
        μ ^ s * (μ ^ q - (β : ℂ)) ^ m = ((1 - β : ℝ) : ℂ) ^ m * μ ^ (m * q) →
        (A.map Complex.ofReal).charpoly.IsRoot μ ∧
          μ ∈ karpelevicSet n₀ ∧
          ∃ v : Fin n₀ → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = μ • v := by
  let n₀ := max (m * q) s
  let A := realizingMatrix m q s (fun _ ↦ β)
  have hA_stoch : A ∈ Matrix.rowStochastic ℝ (Fin n₀) :=
    realizingMatrix_mem_rowStochastic hq hs fun _ ↦ ⟨hβ.1.le, hβ.2.le⟩
  refine ⟨hA_stoch, fun μ hμ0 heq ↦ ?_⟩
  have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := by ext i j; rfl
  have hchar : (A.map Complex.ofReal).charpoly =
      (Polynomial.X ^ (n₀ - m * q) * (Polynomial.X ^ q - Polynomial.C β) ^ m -
        Polynomial.X ^ (n₀ - s) * Polynomial.C ((1 - β) ^ m)).map Complex.ofRealHom := by
    rw [hmap, Matrix.charpoly_map, charpoly_realizingMatrix_const hm hq hs β]
  have heval : (A.map Complex.ofReal).charpoly.eval μ =
      μ ^ (n₀ - m * q) * (μ ^ q - (β : ℂ)) ^ m -
        μ ^ (n₀ - s) * ((1 - β : ℝ) : ℂ) ^ m := by
    rw [hchar, Polynomial.eval_map]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Complex.ofRealHom_eq_coe]
    push_cast
    rfl
  have hmq_le : m * q ≤ n₀ := le_max_left _ _
  have hs_le : s ≤ n₀ := le_max_right _ _
  have hn₀_le : n₀ ≤ m * q + s := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  let k : ℕ := m * q + s - n₀
  have hk_ne : μ ^ k ≠ 0 := pow_ne_zero k hμ0
  have hmul0 : μ ^ k * (A.map Complex.ofReal).charpoly.eval μ = 0 := by
    rw [heval, mul_sub]
    have h1 : μ ^ k * (μ ^ (n₀ - m * q) * (μ ^ q - (β : ℂ)) ^ m) =
        μ ^ s * (μ ^ q - (β : ℂ)) ^ m := by
      rw [← mul_assoc, ← pow_add, show k + (n₀ - m * q) = s by omega]
    have h2 : μ ^ k * (μ ^ (n₀ - s) * ((1 - β : ℝ) : ℂ) ^ m) =
        ((1 - β : ℝ) : ℂ) ^ m * μ ^ (m * q) := by
      rw [← mul_assoc, ← pow_add, show k + (n₀ - s) = m * q by omega, mul_comm]
    rw [h1, h2, heq, sub_self]
  have hroot : (A.map Complex.ofReal).charpoly.IsRoot μ :=
    (mul_eq_zero.mp hmul0).resolve_left hk_ne
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heig
  have hAv : (A.map Complex.ofReal) *ᵥ v = μ • v := by
    simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hv.1
  have hmem : μ ∈ karpelevicSet n₀ :=
    mem_karpelevicSet_iff.mpr ⟨A, hA_stoch, v, hv.2, hAv⟩
  exact ⟨hroot, hmem, v, hv.2, hAv⟩

/-! ### Attainment along Every Ray for `n ≥ 4` -/

/-- **Ray attainment**: for every `n ≥ 4` and `θ ∈ [0, π]`, the candidate boundary point
$K_n(\theta) e^{i\theta}$ belongs to $\Theta_n = \mathrm{karpelevicSet}\; n$. -/
theorem candidateModulus_mul_exp_mem_karpelevicSet {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (candidateModulus n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ karpelevicSet n := by
  have hpi := Real.two_pi_pos
  let x : ℝ := θ / (2 * Real.pi)
  have hx0 : 0 ≤ x := div_nonneg hθ.1 hpi.le
  have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ hpi (by norm_num)]; linarith [hθ.2]
  by_cases hmem : ∃ r ∈ fareyPos n, (r : ℝ) = x
  · rcases hmem with ⟨r, hr, hrx⟩
    rw [candidateModulus_eq_one_of_mem hθ.1 hθ.2 hr hrx, Complex.ofReal_one, one_mul]
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I θ
    refine (mem_karpelevicSet_of_norm_eq_one_iff (by omega) hnorm).mpr
      ⟨r.den, r.pos, (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hr).1).2, ?_⟩
    have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hθ_eq : (r.den : ℝ) * θ = 2 * Real.pi * (r.num : ℝ) := by
      have hrat : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
        simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) r.num_div_den.symm
      have hx_eq : θ = 2 * Real.pi * x := by dsimp only [x]; field_simp
      rw [hx_eq, ← hrx, hrat]; field_simp
    rw [← Complex.exp_nat_mul]
    have harg : (r.den : ℂ) * ((θ : ℂ) * Complex.I) =
        (r.num : ℂ) * (2 * Real.pi * Complex.I) := by
      have hc := congrArg (fun t : ℝ ↦ (t : ℂ) * Complex.I) hθ_eq
      push_cast at hc ⊢
      linear_combination hc
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · push Not at hmem
    have h3n : 3 ≤ n := by omega
    have h2n : 2 ≤ n := by omega
    have hleft := isConsecutiveFareyPos_fareyLeftEndpoint h2n hx0 hx1 hmem
    let f := fareyLeftEndpoint n x
    let g := Rat.fareySucc n f
    have hspec := orientFareyPair_spec h2n hleft.1 hleft.2.1 hleft.2.2
    have hbud := angle_budget h3n hleft.1 hleft.2.1 hleft.2.2
    have heq_p := equal_parameters_of_farey_arc h3n hleft.1 hleft.2.1 hleft.2.2
    have hmod := candidateModulus_eq_of_between h3n hleft.1 hleft.2.1 hleft.2.2
    rcases hd_eq : orientFareyPair f g x with ⟨p, q, r, s, y⟩
    dsimp only at hspec hbud heq_p hmod
    rw [hd_eq] at hspec hbud heq_p hmod
    dsimp only at hspec hbud heq_p hmod
    let m := arcM n q
    let ϑ := 2 * Real.pi * y
    let A := arcA q p ϑ
    let B := arcB m s r ϑ
    let ρ := candidateRoot q s m A B
    let ω : ℂ := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
    let α := branchAlpha s m A B ρ
    let β := branchBeta q A B ρ
    have hq_pos : 0 < q := hspec.1
    have hs_le : s ≤ n := hspec.2.2.1
    have hm_pos : 0 < m := hspec.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hms : (m - 1) * q < s := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hmq_le : m * q ≤ n := Nat.div_mul_le_self n q
    have hn₀_le : max (m * q) s ≤ n := max_le hmq_le hs_le
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ, m, A, B, ϑ]; rw [← hmod]; exact candidateModulus_pos h3n hθ
    have hω_ne : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
      (Complex.exp_ne_zero _)
    have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := heq_p.2.1
    have hα_eq : (α : ℂ) = ((1 - β : ℝ) : ℂ) := by
      congr 1; linarith [heq_p.2.2.1]
    have hito_α : ω ^ s * (ω ^ q - (β : ℂ)) ^ m = (α : ℂ) ^ m * ω ^ (m * q) :=
      heq_p.2.2.2.2.2.1
    have hito : ω ^ s * (ω ^ q - (β : ℂ)) ^ m = ((1 - β : ℝ) : ℂ) ^ m * ω ^ (m * q) := by
      rwa [hα_eq] at hito_α
    have hω_mem_n₀ : ω ∈ karpelevicSet (max (m * q) s) :=
      (sparse_realization hm_pos hq_pos hms hβ_mem).2 ω hω_ne hito |>.2.1
    have hω_mem_n : ω ∈ karpelevicSet n := karpelevicSet_mono hn₀_le hω_mem_n₀
    rw [hmod]
    by_cases hden : f.den ≤ g.den
    · have hy_eq : y = x := by
        have h1 := orientFareyPair_of_le hden x
        rw [hd_eq] at h1
        exact congrArg (fun t ↦ t.2.2.2.2) h1
      have hϑ_eq : ϑ = θ := by
        dsimp only [ϑ]; rw [hy_eq]; dsimp only [x]; field_simp
      rw [← hϑ_eq]
      exact hω_mem_n
    · have hden_lt : g.den < f.den := lt_of_not_ge hden
      have hy_eq : y = 1 - x := by
        have h1 := orientFareyPair_of_lt hden_lt x
        rw [hd_eq] at h1
        exact congrArg (fun t ↦ t.2.2.2.2) h1
      have hϑ_eq : ϑ = 2 * Real.pi - θ := by
        dsimp only [ϑ]; rw [hy_eq]; dsimp only [x]; field_simp
      have hconj : conj ω = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp only [ω]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 1
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I, hϑ_eq]
        have hexp_eq : ((2 * Real.pi - θ : ℝ) : ℂ) * -Complex.I =
            (θ : ℂ) * Complex.I - ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hexp_eq, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      rw [← hconj, conj_mem_karpelevicSet_iff]
      exact hω_mem_n

/-- Lower bound `candidateModulus n θ ≤ radialMax n θ` for all `4 ≤ n` and `θ ∈ [0, π]`. -/
theorem candidateModulus_le_radialMax {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) : candidateModulus n θ ≤ radialMax n θ :=
  (mem_karpelevicSet_iff_le_radialMax (by omega) (candidateModulus_nonneg n θ) θ).mp
    (candidateModulus_mul_exp_mem_karpelevicSet hn hθ)

end Papers.arxiv_2609_26058
