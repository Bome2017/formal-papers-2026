module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Papers.arxiv_2610_14985.DualityInverse
public import Papers.arxiv_2610_14985.Linusson
public import Papers.arxiv_2610_14985.TransferMatrix
public import Papers.arxiv_2610_14985.CountingTheorems
public import Papers.arxiv_2610_14985.PerronGrowth
public import Papers.arxiv_2610_14985.PolyAsymptotics
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Delimiting Counterexamples

This module formalizes the concrete worked examples and delimiting counterexamples from Jan
Snellman's paper *"Hilbert functions over the exterior algebra and $f$-vectors in higher rank II:
Generalizing Linusson's count to sumsets of f-vectors"* (`arXiv:2610.14985`), including:

- `ex-A`, `ex-uT`, `ex-factors`: explicit joint-distribution and transfer matrices at $n = 3$,
  non-commutation $T_3(1) T_3(2) \ne T_3(2) T_3(1)$, and the rank-3 count $607$.
- `rem-gap-reversal` (`eq:no-permutation-invariance`): $(0,0,1) \mapsto 96$, $(0,1,0) \mapsto 111$,
  $(1,0,0) \mapsto 96$ at $n = 2, r = 4$.
- `rem-proper-not-reversible`: $|\mathrm{FF}_{\mathrm{pr}}(3;0,0,1)| = 45 \ne 51 =
  |\mathrm{FF}_{\mathrm{pr}}(3;0,1,1)|$ while both improper counts equal $236$.
- `ex-water-filling`: the water-filling clamp on $\boldsymbol{x} = (2, 5, 4, 1) \in
  \mathrm{FF}(3; 0, 0)$.
- `rem-sorted`: $(1, 2) \notin \mathrm{FF}(1; 0, 0)$.
- `mex-recurrences`: characteristic polynomials and values $5, 20, 76, 285, 1065$ at $n = 2$,
  $\delta = 1$ and $10, 69, 426, 2532, 14847$ at $n = 3$, $\delta = 1$.
- `rem-reversal-only-at-p-n`: $6696 \ne 6592$ at $p = 4$ and $94402 \ne 87165$ at $p = 5$ for
  gaps $(1, 2)$ vs $(2, 1)$ at $n = 3$.
- `rem-asymptotics-zero-gaps`: failure of the product leading-coefficient formula at $n = 2$,
  $\delta = 0$ ($1 \ne 1/6$).
- `rem-proper-sequences`: initial verified values of $|S_n|$ and
  $|\mathrm{FF}_{\mathrm{pr}}(n;0,\delta)|$.
-/

namespace Papers.arxiv_2610_14985

open scoped BigOperators Matrix

public section

/-! ### Computable Mirror of Linusson's Recursion for Exact Evaluation -/

private def linussonEStep (prev : ℤ → ℤ → ℕ) (p : ℕ) (m k : ℤ) : ℕ :=
  if m < -1 ∨ k < -1 ∨ m < k ∨ (p : ℤ) < m then 0
  else if k = -1 then 1
  else if k = m then 1
  else ∑ i ∈ Finset.Icc k.toNat m.toNat, prev m (i : ℤ) * prev ((i : ℤ) - 1) (k - 1)

private def linussonECalc : ℕ → ℤ → ℤ → ℕ
  | 0, m, k =>
    if m < -1 ∨ k < -1 ∨ m < k ∨ (0 : ℤ) < m then 0
    else if k = -1 then 1
    else if k = m then 1
    else 0
  | p + 1, m, k =>
    if m = ((p + 1 : ℕ) : ℤ) then
      if k < -1 ∨ m < k then 0
      else if k = -1 then 1
      else if k = m then 1
      else linussonEStep (linussonECalc p) p (p : ℤ) k
    else linussonEStep (linussonECalc p) p m k

private lemma linussonECalc_eq (p : ℕ) :
    ∀ m k : ℤ, m ≤ (p : ℤ) → linussonECalc p m k = linussonE p m k := by
  induction p with
  | zero =>
    intro m k hmp
    simp only [linussonECalc]
    split_ifs with h1 h2 h3
    · rcases h1 with hm | hk | hmk | hm0
      · symm; rw [linussonE_def]; simp [show ¬(-1 ≤ m) by omega]
      · symm; rw [linussonE_def]; simp [show ¬(-1 ≤ k) by omega]
      · exact (linussonE_eq_zero_of_gt hmk).symm
      · omega
    · subst h2; exact (linussonE_neg_one_right (by omega)).symm
    · subst h3; exact (linussonE_self (by omega) hmp).symm
    · omega
  | succ p ih =>
    have hstep : ∀ m k : ℤ, m ≤ (p : ℤ) →
        linussonEStep (linussonECalc p) p m k = linussonE (p + 1) m k := by
      intro m k hmp
      simp only [linussonEStep]
      split_ifs with h1 h2 h3
      · rcases h1 with hm | hk | hmk | hm0
        · symm; rw [linussonE_def]; simp [show ¬(-1 ≤ m) by omega]
        · symm; rw [linussonE_def]; simp [show ¬(-1 ≤ k) by omega]
        · exact (linussonE_eq_zero_of_gt hmk).symm
        · omega
      · subst h2; exact (linussonE_neg_one_right (by omega)).symm
      · subst h3; exact (linussonE_self (by omega) (by omega)).symm
      · have hm0 : 0 ≤ m := by omega
        have hk0 : 0 ≤ k := by omega
        have hm1 : 1 ≤ m.toNat := by omega
        have hlt : m.toNat < p + 1 := by omega
        have hkm : k.toNat ≤ m.toNat := by omega
        have hrec := linussonE_rec_lt (p := p + 1) hm1 hlt hkm
        simp only [Nat.add_sub_cancel] at hrec
        have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
        rw [← hm_eq, ← hk_eq, hrec]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [hm_eq, hk_eq, ih m (i : ℤ) hmp, ih ((i : ℤ) - 1) (k - 1) (by omega)]
    intro m k hmp
    simp only [linussonECalc]
    split_ifs with hmeq h1 h2 h3
    · subst hmeq
      rcases h1 with hk | hmk
      · symm; rw [linussonE_def]; simp [show ¬(-1 ≤ k) by omega]
      · exact (linussonE_eq_zero_of_gt hmk).symm
    · subst hmeq; subst h2; exact (linussonE_neg_one_right (by omega)).symm
    · subst hmeq; subst h3; exact (linussonE_self (by omega) le_rfl).symm
    · subst hmeq
      have hk0 : 0 ≤ k := by omega
      have hkp : k.toNat < p + 1 := by omega
      have hself := linussonE_self_of_lt (p := p + 1) (k := k.toNat) hkp
      simp only [Nat.add_sub_cancel, Int.toNat_of_nonneg hk0] at hself
      rw [hstep (p : ℤ) k le_rfl, ← hself]
    · exact hstep m k (by omega)

private def jointDistCalc (n p : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j ↦
    linussonECalc p ((i.val : ℤ) - 1) ((j.val : ℤ) - 1) -
      linussonECalc p ((i.val : ℤ) - 1 - 1) ((j.val : ℤ) - 1)

private lemma jointDistCalc_eq {n p : ℕ} (hnp : n ≤ p) :
    jointDistCalc n p = jointDistMatGen n p := by
  ext i j
  have h1 := jointDistMatGen_eq_sub_linussonE n p i j
  have h2 := linussonECalc_eq p (rowTau i) ((j.val : ℤ) - 1) (by rw [rowTau_apply]; omega)
  have h3 := linussonECalc_eq p (rowTau i - 1) ((j.val : ℤ) - 1) (by rw [rowTau_apply]; omega)
  rw [rowTau_apply] at h1 h2 h3
  simp only [jointDistCalc, Matrix.of_apply, h2, h3]
  omega

private def uVecCalc (n p : ℕ) : Fin (n + 2) → ℕ :=
  fun i ↦ ∑ j : Fin (n + 2), jointDistCalc n p i j

private lemma uVecCalc_eq {n p : ℕ} (hnp : n ≤ p) : uVecCalc n p = uVecGen n p := by
  ext i; simp only [uVecCalc, uVecGen_apply, jointDistCalc_eq hnp]

private def transferCalc (n p δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i i' ↦
    ∑ j : Fin (n + 2),
      if (i.val : ℤ) - 1 - (δ : ℤ) < (j.val : ℤ) then jointDistCalc n p i' j else 0

private lemma transferCalc_eq {n p : ℕ} (hnp : n ≤ p) (δ : ℕ) :
    transferCalc n p δ = transferMatGen n p δ := by
  ext i i'
  simp only [transferCalc, Matrix.of_apply, transferMatGen_apply, rowTau_apply,
    jointDistCalc_eq hnp]

private def jointDistProperCalc (n p : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j ↦ if 2 ≤ j.val then jointDistCalc n p i j else 0

private lemma jointDistProperCalc_eq {n p : ℕ} (hnp : n ≤ p) :
    jointDistProperCalc n p = jointDistProperMatGen n p := by
  ext i j
  simp only [jointDistProperCalc, Matrix.of_apply, jointDistProperMatGen_apply,
    jointDistCalc_eq hnp]

private def uProperCalc (n p : ℕ) : Fin (n + 2) → ℕ :=
  fun i ↦ ∑ j : Fin (n + 2), jointDistProperCalc n p i j

private lemma uProperCalc_eq {n p : ℕ} (hnp : n ≤ p) :
    uProperCalc n p = uProperVecGen n p := by
  ext i; simp only [uProperCalc, uProperVecGen_apply, jointDistProperCalc_eq hnp]

private def transferProperCalc (n p δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i i' ↦
    ∑ j : Fin (n + 2),
      if (i.val : ℤ) - 1 - (δ : ℤ) < (j.val : ℤ) then jointDistProperCalc n p i' j else 0

private lemma transferProperCalc_eq {n p : ℕ} (hnp : n ≤ p) (δ : ℕ) :
    transferProperCalc n p δ = transferProperMatGen n p δ := by
  ext i i'
  simp only [transferProperCalc, Matrix.of_apply, transferProperMatGen_apply, rowTau_apply,
    jointDistProperCalc_eq hnp]

private def gapListCalc {r : ℕ} (d : Fin r → ℤ) : List ℕ :=
  List.ofFn fun i : Fin (r - 1) ↦
    (d ⟨i.val + 1, by omega⟩ - d ⟨i.val, by omega⟩).toNat

private lemma gapListCalc_succ_succ {r : ℕ} (d : Fin (r + 2) → ℤ) :
    gapListCalc d =
      gapListCalc (Fin.init d) ++
        [(d (Fin.last (r + 1)) - d (Fin.castSucc (Fin.last r))).toNat] := by
  apply List.ext_getElem
  · simp [gapListCalc]
  · intro i hi1 _
    simp only [gapListCalc, List.length_ofFn] at hi1
    by_cases hlt : i < r
    · rw [List.getElem_append_left (by simp only [gapListCalc, List.length_ofFn]; omega)]
      simp only [gapListCalc, List.getElem_ofFn, Fin.init, Fin.castSucc, Fin.castAdd_mk]
    · have hieq : i = r := by omega
      subst hieq
      rw [List.getElem_append_right (by simp only [gapListCalc, List.length_ofFn]; omega)]
      simp only [gapListCalc, List.length_ofFn, List.getElem_singleton,
        List.getElem_ofFn, Fin.last, Fin.castSucc, Fin.castAdd_mk]

private lemma gapListCalc_eq : ∀ {r : ℕ} (d : Fin r → ℤ), gapListCalc d = gapList d
  | 0, d => by
    have h1 : (gapListCalc d).length = 0 := by simp [gapListCalc]
    have h2 : (gapList d).length = 0 := by simp [gapList_length]
    rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | 1, d => by
    have h1 : (gapListCalc d).length = 0 := by simp [gapListCalc]
    rw [List.eq_nil_of_length_eq_zero h1, gapList_one]
  | r + 2, d => by
    rw [gapListCalc_succ_succ, gapList_succ_succ, gapListCalc_eq (Fin.init d)]

private lemma card_FFSetGen_eq_calc {n p r : ℕ} (hnp : n ≤ p) (hr : 1 ≤ r)
    {d : Fin r → ℤ} (hd : Monotone d) :
    (FFSetGen n p d).card =
      ∑ i : Fin (n + 2), (uVecCalc n p ᵥ* ((gapListCalc d).map (transferCalc n p)).prod) i := by
  rw [card_FFSetGen_eq_transferProdGen n p hr hd, dotProduct_onesVec, transferProdGen_def,
    uVecCalc_eq hnp, gapListCalc_eq]
  have hmap : (gapList d).map (transferCalc n p) = (gapList d).map (transferMatGen n p) :=
    List.map_congr_left fun δ _ ↦ transferCalc_eq hnp δ
  rw [hmap]

private lemma card_FFProperGen_eq_calc {n p r : ℕ} (hp : 1 ≤ p) (hnp : n ≤ p) (hr : 1 ≤ r)
    {d : Fin r → ℤ} (hd : Monotone d) :
    (FFProperGen n p d).card =
      ∑ i : Fin (n + 2),
        (uProperCalc n p ᵥ* ((gapListCalc d).map (transferProperCalc n p)).prod) i := by
  rw [(card_FFProperGen_eq_transferProperProdGen hp hr hd).1,
    (card_FFProperGen_eq_transferProperProdGen hp hr hd).2, dotProduct_onesVec,
    transferProperProdGen_def, uProperCalc_eq hnp, gapListCalc_eq]
  have hmap : (gapList d).map (transferProperCalc n p) =
      (gapList d).map (transferProperMatGen n p) :=
    List.map_congr_left fun δ _ ↦ transferProperCalc_eq hnp δ
  rw [hmap]

/-! ### Examples `ex-A`, `ex-uT`, and `ex-factors` ($n = 3$) -/

/-- **Example `ex-A`**: the $5 \times 5$ joint-distribution matrix $A_3$ and its row sums
$\boldsymbol{u}_3 = (1, 1, 3, 4, 1)$, with $|\mathcal{F}_3| = 10$. -/
theorem example_jointDistMat_three :
    jointDistMat 3 =
      Matrix.of ![![1, 0, 0, 0, 0],
                  ![0, 1, 0, 0, 0],
                  ![0, 2, 1, 0, 0],
                  ![0, 1, 2, 1, 0],
                  ![0, 0, 0, 0, 1]] ∧
    uVec 3 = ![1, 1, 3, 4, 1] ∧
    (FSet 3).card = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jointDistMat_def, ← jointDistCalc_eq le_rfl]; decide
  · rw [uVec_def, ← uVecCalc_eq le_rfl]; decide
  · rw [← sum_uVec, uVec_def, ← uVecCalc_eq le_rfl]; decide

/-- **Example `ex-uT`**: explicit matrices $T_3(0)$, $T_3(1)$, $T_3(4)$ and rank-2 counts
$|\mathrm{FF}(3; 0, 0)| = 43$, $|\mathrm{FF}(3; 0, 4)| = 100$. -/
theorem example_transferMat_three :
    transferMat 3 0 =
      Matrix.of ![![1, 1, 3, 4, 1],
                  ![0, 1, 3, 4, 1],
                  ![0, 0, 1, 3, 1],
                  ![0, 0, 0, 1, 1],
                  ![0, 0, 0, 0, 1]] ∧
    transferMat 3 1 =
      Matrix.of ![![1, 1, 3, 4, 1],
                  ![1, 1, 3, 4, 1],
                  ![0, 1, 3, 4, 1],
                  ![0, 0, 1, 3, 1],
                  ![0, 0, 0, 1, 1]] ∧
    transferMat 3 4 =
      Matrix.of ![![1, 1, 3, 4, 1],
                  ![1, 1, 3, 4, 1],
                  ![1, 1, 3, 4, 1],
                  ![1, 1, 3, 4, 1],
                  ![1, 1, 3, 4, 1]] ∧
    (FFSet 3 ![0, 0]).card = 43 ∧
    (FFSet 3 ![0, 4]).card = 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [transferMat_def, ← transferCalc_eq le_rfl]; decide
  · rw [transferMat_def, ← transferCalc_eq le_rfl]; decide
  · rw [transferMat_def, ← transferCalc_eq le_rfl]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide

/-- **Example `ex-factors`**: intermediate row vectors, equal total $607$ for gaps $(1, 2)$ and
$(2, 1)$ at $n = 3$, and non-commutation $T_3(1) T_3(2) \ne T_3(2) T_3(1)$. -/
theorem example_factors_three :
    uVec 3 ᵥ* transferMat 3 1 = ![2, 5, 19, 33, 10] ∧
    (uVec 3 ᵥ* transferMat 3 1) ᵥ* transferMat 3 2 = ![26, 59, 187, 266, 69] ∧
    uVec 3 ᵥ* transferMat 3 2 = ![5, 9, 28, 39, 10] ∧
    (FFSet 3 ![0, 1, 3]).card = 607 ∧
    (FFSet 3 ![0, 2, 3]).card = 607 ∧
    transferMat 3 1 * transferMat 3 2 ≠ transferMat 3 2 * transferMat 3 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uVec_def, transferMat_def, ← uVecCalc_eq le_rfl, ← transferCalc_eq le_rfl]; decide
  · rw [uVec_def, transferMat_def, transferMat_def, ← uVecCalc_eq le_rfl,
      ← transferCalc_eq le_rfl, ← transferCalc_eq le_rfl]; decide
  · rw [uVec_def, transferMat_def, ← uVecCalc_eq le_rfl, ← transferCalc_eq le_rfl]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [transferMat_def, transferMat_def, ← transferCalc_eq le_rfl, ← transferCalc_eq le_rfl]
    decide

/-! ### Delimiting Counterexamples (`rem-gap-reversal`, `rem-proper-not-reversible`) -/

/-- **Remark `rem-gap-reversal` (`eq:no-permutation-invariance`)**: at $n = 2, r = 4$, gap
multisets $\{0, 0, 1\}$ yield $(0, 0, 1) \mapsto 96$, $(0, 1, 0) \mapsto 111$, and
$(1, 0, 0) \mapsto 96$, so permutation invariance fails beyond gap reversal. -/
theorem example_no_permutation_invariance :
    (FFSet 2 ![0, 0, 0, 1]).card = 96 ∧
    (FFSet 2 ![0, 0, 1, 1]).card = 111 ∧
    (FFSet 2 ![0, 1, 1, 1]).card = 96 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide

/-- **Remark `rem-proper-not-reversible`** (`eq:proper-not-reversible`,
`eq:proper-not-reversible-b`): at $n = 3$, $|\mathrm{FF}_{\mathrm{pr}}(3; 0, 0, 1)| = 45 \ne 51 =
|\mathrm{FF}_{\mathrm{pr}}(3; 0, 1, 1)|$, while both improper counts equal $236$. -/
theorem example_proper_not_reversible :
    (FFProper 3 ![0, 0, 1]).card = 45 ∧
    (FFProper 3 ![0, 1, 1]).card = 51 ∧
    (FFSet 3 ![0, 0, 1]).card = 236 ∧
    (FFSet 3 ![0, 1, 1]).card = 236 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [FFSet_def, card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide

/-- **Remark `rem-reversal-only-at-p-n`**: for $n = 3$ and reversed gap vectors $(1, 2)$ vs
$(2, 1)$, the counts agree at $p = 3$ ($607$) but diverge at $p = 4$ ($6696 \ne 6592$) and $p = 5$
($94402 \ne 87165$), so the rational polynomials in $p$ are distinct. -/
theorem example_reversal_only_at_p_eq_n :
    (FFSetGen 3 3 ![0, 1, 3]).card = 607 ∧
    (FFSetGen 3 3 ![0, 2, 3]).card = 607 ∧
    (FFSetGen 3 4 ![0, 1, 3]).card = 6696 ∧
    (FFSetGen 3 4 ![0, 2, 3]).card = 6592 ∧
    (FFSetGen 3 5 ![0, 1, 3]).card = 94402 ∧
    (FFSetGen 3 5 ![0, 2, 3]).card = 87165 ∧
    FFPoly 3 ![0, 1, 3] ≠ FFPoly 3 ![0, 2, 3] := by
  have h4a : (FFSetGen 3 4 ![0, 1, 3]).card = 6696 := by
    rw [card_FFSetGen_eq_calc (by omega) (by omega) (by decide)]; decide
  have h4b : (FFSetGen 3 4 ![0, 2, 3]).card = 6592 := by
    rw [card_FFSetGen_eq_calc (by omega) (by omega) (by decide)]; decide
  refine ⟨?_, ?_, h4a, h4b, ?_, ?_, ?_⟩
  · rw [card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [card_FFSetGen_eq_calc le_rfl (by omega) (by decide)]; decide
  · rw [card_FFSetGen_eq_calc (by omega) (by omega) (by decide)]; decide
  · rw [card_FFSetGen_eq_calc (by omega) (by omega) (by decide)]; decide
  · intro heq
    have hv := congrArg (fun P : Polynomial ℚ ↦ P.eval ((4 : ℕ) : ℚ)) heq
    rw [FFPoly_eval (n := 3) (p := 4) (r := 3) (by omega) (by omega) (by decide),
      FFPoly_eval (n := 3) (p := 4) (r := 3) (by omega) (by omega) (by decide), h4a, h4b] at hv
    norm_num at hv

/-! ### Example `ex-water-filling` and Remark `rem-sorted` -/

/-- **Example `ex-water-filling`**: at $n = 3, r = 2, \boldsymbol{d} = (0, 0)$, the sum
$\boldsymbol{x} = (2, 5, 4, 1) = (1, 2, 1, 0) + (1, 3, 3, 1)$ has two decompositions in
$\mathcal{F}_3^2$, of which only $((1, 2, 1, 0), (1, 3, 3, 1))$ is chained, and $\Phi_{(0,0)}$
recovers it. -/
theorem example_water_filling :
    let Δ₁ : LowerSet (Finset (Fin 3)) :=
      { carrier := {σ : Finset (Fin 3) | (2 : Fin 3) ∉ σ}
        lower' := fun _ _ hle hσ h2 ↦ hσ (hle h2) }
    let s₁ : ℤ →₀ ℤ := fVec Δ₁
    let s₂ : ℤ →₀ ℤ := fVec (⊤ : LowerSet (Finset (Fin 3)))
    let x : ℤ →₀ ℤ := sumsetMap ![0, 0] ![s₁, s₂]
    (∀ j : Fin 4, s₁ (j.val : ℤ) = ![1, 2, 1, 0] j) ∧
    (∀ j : Fin 4, s₂ (j.val : ℤ) = ![1, 3, 3, 1] j) ∧
    (∀ j : Fin 4, x (j.val : ℤ) = ![2, 5, 4, 1] j) ∧
    topStat s₁ = 2 ∧ indegStat 3 s₂ = 4 ∧
    topStat s₂ = 3 ∧ indegStat 3 s₁ = 1 ∧
    IsChainedGen 3 ![0, 0] ![s₁, s₂] ∧
    ¬ IsChainedGen 3 ![0, 0] ![s₂, s₁] ∧
    sumsetMap ![0, 0] ![s₂, s₁] = x ∧
    waterFillPhi 3 ![0, 0] x = ![s₁, s₂] := by
  intro Δ₁ s₁ s₂ x
  have hfc1 : ∀ k : ℕ, Δ₁.faceCount k = (2 : ℕ).choose k := fun k ↦ by
    rw [LowerSet.faceCount_def]
    have hcard : (Δ₁.facesOfCard k).card =
        (Finset.univ.powersetCard k : Finset (Finset (Fin 2))).card := by
      refine Finset.card_bij (fun σ _ ↦ Finset.univ.filter fun a : Fin 2 ↦ a.castSucc ∈ σ)
        ?_ ?_ ?_
      · intro σ hσ
        rw [LowerSet.mem_facesOfCard] at hσ
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [← hσ.2]
        refine Finset.card_bij (fun a _ ↦ a.castSucc)
          (fun a ha ↦ (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
          (fun b hb ↦ ?_)
        have hb2 : b ≠ (2 : Fin 3) := fun h ↦ hσ.1 (h ▸ hb)
        have hlt : b.val < 2 := by have := b.isLt; omega
        exact ⟨⟨b.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : (⟨b.val, hlt⟩ : Fin 2).castSucc = b := Fin.ext rfl
          rwa [this]⟩, Fin.ext rfl⟩
      · intro σ₁ hσ₁ σ₂ hσ₂ h
        rw [LowerSet.mem_facesOfCard] at hσ₁ hσ₂
        ext b
        by_cases hb2 : b = (2 : Fin 3)
        · subst hb2; exact iff_of_false hσ₁.1 hσ₂.1
        · have hlt : b.val < 2 := by have := b.isLt; omega
          have hmem := Finset.ext_iff.mp h ⟨b.val, hlt⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have heq : (⟨b.val, hlt⟩ : Fin 2).castSucc = b := Fin.ext rfl
          rwa [heq] at hmem
      · intro τ hτ
        rw [Finset.mem_powersetCard] at hτ
        refine ⟨τ.map Fin.castSuccEmb, LowerSet.mem_facesOfCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro h2; rw [Finset.mem_map] at h2
          obtain ⟨a, _, ha⟩ := h2; have := congrArg Fin.val ha; simp at this; omega
        · rw [Finset.card_map, hτ.2]
        · ext a; simp
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hs1_val : ∀ j : Fin 4, s₁ (j.val : ℤ) = ![1, 2, 1, 0] j := fun j ↦ by
    rw [fVec_apply_natCast, hfc1]
    fin_cases j <;> decide
  have hs2_val : ∀ j : Fin 4, s₂ (j.val : ℤ) = ![1, 3, 3, 1] j := fun j ↦ by
    rw [fVec_top_apply_natCast]
    fin_cases j <;> decide
  have hx_val : ∀ j : Fin 4, x (j.val : ℤ) = ![2, 5, 4, 1] j := fun j ↦ by
    have h1 := hs1_val j; have h2 := hs2_val j
    simp only [x, sumsetMap_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero]
    fin_cases j <;> simp at h1 h2 ⊢ <;> omega
  have htop1 : topStat s₁ = 2 := by
    rw [topStat_eq_iff (by omega)]
    refine ⟨by have h := hs1_val 2; simp at h; omega, fun j hj ↦ ?_⟩
    by_cases hj3 : j = 3
    · subst hj3; have h := hs1_val 3; simp at h; omega
    · have h0 : s₁ j = 0 := fVec_apply_of_gt Δ₁ (by omega)
      omega
  have hind1 : indegStat 3 s₁ = 1 := by
    rw [indegStat_eq_iff (by omega)]
    refine ⟨fun j hj ↦ ?_, by
      have h := hs1_val 1
      change s₁ ((1 : ℕ) : ℤ) = 2 at h
      rw [h]; decide⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have h := hs1_val 0
    change s₁ ((0 : ℕ) : ℤ) = 1 at h
    rw [h]; decide
  have htop2 : topStat s₂ = 3 := by
    rw [topStat_eq_iff (by omega)]
    refine ⟨by have h := hs2_val 3; simp at h; omega, fun j hj ↦ by
      have h0 : s₂ j = 0 := fVec_apply_of_gt ⊤ (by omega)
      omega⟩
  have hind2 : indegStat 3 s₂ = 4 := by
    have hfull : fullSkeleton 3 3 = ⊤ := by
      ext σ; exact iff_of_true (mem_fullSkeleton_iff.mpr (by simpa using Finset.card_le_univ σ))
        trivial
    have : s₂ = fVec (fullSkeleton 3 3) := by rw [hfull]
    rw [this]; exact indegStat_fVec_fullSkeleton le_rfl
  have hch12 : IsChainedGen 3 ![0, 0] ![s₁, s₂] := by
    rw [isChainedGen_def]
    intro i hi
    have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hi0; simp [htop1, hind2]
  have hch21 : ¬ IsChainedGen 3 ![0, 0] ![s₂, s₁] := by
    rw [isChainedGen_def]; intro h
    have h0 := h 0 (by simp)
    simp [htop2, hind1] at h0
  have hcomm : sumsetMap ![0, 0] ![s₂, s₁] = x := by
    ext j; simp [x, sumsetMap_apply, Fin.sum_univ_two, add_comm]
  have hphi : waterFillPhi 3 ![0, 0] x = ![s₁, s₂] := by
    have ht : ∀ i : Fin 2, (![s₁, s₂] : Fin 2 → ℤ →₀ ℤ) i ∈ FSet 3 := fun i ↦ by
      fin_cases i
      · exact mem_FSet_iff.mpr ⟨Δ₁, rfl⟩
      · exact mem_FSet_iff.mpr ⟨⊤, rfl⟩
    exact waterFillPhi_sumsetMap_of_isChained
      (fun i ↦ isInBinomialBox_of_mem_FSet (ht i))
      (fun i ↦ indegStat_le_topStat_add_one (ht i)) hch12
  exact ⟨hs1_val, hs2_val, hx_val, htop1, hind2, htop2, hind1, hch12, hch21, hcomm, hphi⟩

/-- **Remark `rem-sorted`**: at $n = 1, r = 2, \boldsymbol{d} = (0, 0)$, the vector $(1, 2)$ does
not lie in $\mathrm{FF}(1; 0, 0)$ (counterexample to Amata–Crupi Theorem 4.2(b) $\Rightarrow$ (a)).
-/
theorem example_not_mem_FFSet_one :
    Finsupp.single (0 : ℤ) (1 : ℤ) + Finsupp.single (1 : ℤ) (2 : ℤ) ∉ FFSet 1 ![0, 0] := by
  intro hmem
  rw [mem_FFSet_iff] at hmem
  obtain ⟨s, hs, hsum⟩ := hmem
  have h0 := congrArg (fun f : ℤ →₀ ℤ ↦ f 0) hsum
  have h1 := congrArg (fun f : ℤ →₀ ℤ ↦ f 1) hsum
  simp only [sumsetMap_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : ℤ) ≠ 1), add_zero, zero_add] at h0 h1
  have hle : ∀ i : Fin 2, s i 1 ≤ s i 0 := fun i ↦ by
    obtain ⟨Δ, hΔ⟩ := mem_FSet_iff.mp (hs i)
    rw [← hΔ, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      fVec_apply_natCast, fVec_apply_natCast, Nat.cast_le]
    by_cases hne : Δ.faceCount 1 = 0
    · omega
    · rw [LowerSet.faceCount_def] at hne
      obtain ⟨σ, hσ⟩ := Finset.card_ne_zero.mp hne
      rw [LowerSet.mem_facesOfCard] at hσ
      have h0mem : (∅ : Finset (Fin 1)) ∈ Δ := Δ.lower (Finset.empty_subset σ) hσ.1
      have hcard1 : Δ.faceCount 1 ≤ 1 := by
        rw [LowerSet.faceCount_def]
        calc (Δ.facesOfCard 1).card ≤
              (Finset.univ.powersetCard 1 : Finset (Finset (Fin 1))).card :=
              Finset.card_le_card fun τ hτ ↦ Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ τ, (LowerSet.mem_facesOfCard.mp hτ).2⟩
          _ = 1 := by simp
      have hcard0 : 1 ≤ Δ.faceCount 0 := by
        rw [LowerSet.faceCount_def]
        exact Finset.card_pos.mpr ⟨∅, LowerSet.mem_facesOfCard.mpr ⟨h0mem, Finset.card_empty⟩⟩
      omega
  have := hle 0; have := hle 1; omega

/-! ### Example `mex-recurrences`, `rem-asymptotics-zero-gaps`, and `rem-proper-sequences` -/

/-- **Example `mex-recurrences`**: at $n = 2, \delta = 1$, the characteristic polynomial of
$T_2(1)$ is $X (X - 1) (X^2 - 4X + 1)$ and the first five constant-gap counts are
$5, 20, 76, 285, 1065$, satisfying $a_5 = 5 a_4 - 5 a_3 + a_2$. -/
theorem example_recurrence_two_one :
    ((transferMat 2 1).map (Nat.cast : ℕ → ℤ)).charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X ^ 2 - 4 * Polynomial.X + 1) ∧
    constGapCount 2 1 1 = 5 ∧
    constGapCount 2 1 2 = 20 ∧
    constGapCount 2 1 3 = 76 ∧
    constGapCount 2 1 4 = 285 ∧
    constGapCount 2 1 5 = 1065 ∧
    (constGapCount 2 1 5 : ℤ) =
      5 * constGapCount 2 1 4 - 5 * constGapCount 2 1 3 + constGapCount 2 1 2 := by
  have h1 : constGapCount 2 1 1 = 5 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 1 1),
      gapListCalc_eq, gapList_constShift]; decide
  have h2 : constGapCount 2 1 2 = 20 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 2 1),
      gapListCalc_eq, gapList_constShift]; decide
  have h3 : constGapCount 2 1 3 = 76 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 3 1),
      gapListCalc_eq, gapList_constShift]; decide
  have h4 : constGapCount 2 1 4 = 285 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 4 1),
      gapListCalc_eq, gapList_constShift]; decide
  have h5 : constGapCount 2 1 5 = 1065 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 5 1),
      gapListCalc_eq, gapList_constShift]; decide
  refine ⟨?_, h1, h2, h3, h4, h5, by omega⟩
  have hT : transferMat 2 1 =
      Matrix.of ![![1, 1, 2, 1], ![1, 1, 2, 1], ![0, 1, 2, 1], ![0, 0, 1, 1]] := by
    rw [transferMat_def, ← transferCalc_eq le_rfl]; decide
  rw [hT]
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]
  ring

/-- **Example `mex-recurrences`**: at $n = 3, \delta = 1$, the characteristic polynomial of
$T_3(1)$ is $X (X^4 - 9X^3 + 21X^2 - 15X + 3)$ and the first five constant-gap counts are
$10, 69, 426, 2532, 14847$, satisfying $a_5 = 9 a_4 - 21 a_3 + 15 a_2 - 3 a_1$. -/
theorem example_recurrence_three_one :
    ((transferMat 3 1).map (Nat.cast : ℕ → ℤ)).charpoly =
      Polynomial.X *
        (Polynomial.X ^ 4 - 9 * Polynomial.X ^ 3 + 21 * Polynomial.X ^ 2 -
          15 * Polynomial.X + 3) ∧
    constGapCount 3 1 1 = 10 ∧
    constGapCount 3 1 2 = 69 ∧
    constGapCount 3 1 3 = 426 ∧
    constGapCount 3 1 4 = 2532 ∧
    constGapCount 3 1 5 = 14847 ∧
    (constGapCount 3 1 5 : ℤ) =
      9 * constGapCount 3 1 4 - 21 * constGapCount 3 1 3 +
        15 * constGapCount 3 1 2 - 3 * constGapCount 3 1 1 := by
  have hu : uVecCalc 3 3 = ![1, 1, 3, 4, 1] := by decide
  have hTc : transferCalc 3 3 1 =
      Matrix.of ![![1, 1, 3, 4, 1],
                  ![1, 1, 3, 4, 1],
                  ![0, 1, 3, 4, 1],
                  ![0, 0, 1, 3, 1],
                  ![0, 0, 0, 1, 1]] := by decide
  have hpow : ∀ r : ℕ, ((gapList (constShift r 1)).map (transferCalc 3 3)).prod =
      transferCalc 3 3 1 ^ (r - 1) := fun r ↦ by simp
  have hv0 : uVecCalc 3 3 ᵥ* transferCalc 3 3 1 ^ 0 = ![1, 1, 3, 4, 1] := by
    rw [pow_zero, Matrix.vecMul_one, hu]
  have hv1 : uVecCalc 3 3 ᵥ* transferCalc 3 3 1 ^ 1 = ![2, 5, 19, 33, 10] := by
    rw [pow_one, hu, hTc]; decide
  have hv2 : uVecCalc 3 3 ᵥ* transferCalc 3 3 1 ^ 2 = ![7, 26, 111, 213, 69] := by
    rw [pow_succ (transferCalc 3 3 1) 1, ← Matrix.vecMul_vecMul, hv1, hTc]; decide
  have hv3 : uVecCalc 3 3 ᵥ* transferCalc 3 3 1 ^ 3 = ![33, 144, 645, 1284, 426] := by
    rw [pow_succ (transferCalc 3 3 1) 2, ← Matrix.vecMul_vecMul, hv2, hTc]; decide
  have hv4 : uVecCalc 3 3 ᵥ* transferCalc 3 3 1 ^ 4 = ![177, 822, 3750, 7566, 2532] := by
    rw [pow_succ (transferCalc 3 3 1) 3, ← Matrix.vecMul_vecMul, hv3, hTc]; decide
  have h1 : constGapCount 3 1 1 = 10 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 1 1),
      gapListCalc_eq, hpow, show (1 - 1 : ℕ) = 0 from rfl, hv0]; decide
  have h2 : constGapCount 3 1 2 = 69 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 2 1),
      gapListCalc_eq, hpow, show (2 - 1 : ℕ) = 1 from rfl, hv1]; decide
  have h3 : constGapCount 3 1 3 = 426 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 3 1),
      gapListCalc_eq, hpow, show (3 - 1 : ℕ) = 2 from rfl, hv2]; decide
  have h4 : constGapCount 3 1 4 = 2532 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 4 1),
      gapListCalc_eq, hpow, show (4 - 1 : ℕ) = 3 from rfl, hv3]; decide
  have h5 : constGapCount 3 1 5 = 14847 := by
    rw [constGapCount_def, FFSet_def,
      card_FFSetGen_eq_calc le_rfl (by omega) (constShift_monotone 5 1),
      gapListCalc_eq, hpow, show (5 - 1 : ℕ) = 4 from rfl, hv4]; decide
  refine ⟨?_, h1, h2, h3, h4, h5, by omega⟩
  have hT : (transferMat 3 1).map (Nat.cast : ℕ → ℤ) =
      Matrix.of ![![1, 1, 3, 4, 1],
                  ![1, 1, 3, 4, 1],
                  ![0, 1, 3, 4, 1],
                  ![0, 0, 1, 3, 1],
                  ![0, 0, 0, 1, 1]] := by
    rw [transferMat_def, ← transferCalc_eq le_rfl, hTc]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hT, Matrix.charpoly, ← Matrix.det_transpose]
  let X : Polynomial ℤ := Polynomial.X
  let A : Matrix (Fin 5) (Fin 5) (Polynomial ℤ) :=
    Matrix.of ![![X - 1, -1, 0, 0, 0],
                ![-1, X - 1, -1, 0, 0],
                ![-3, -3, X - 3, -1, 0],
                ![-4, -4, -4, X - 3, -1],
                ![-1, -1, -1, -1, X - 1]]
  have hA : (Matrix.of ![![1, 1, 3, 4, 1], ![1, 1, 3, 4, 1], ![0, 1, 3, 4, 1], ![0, 0, 1, 3, 1],
      ![0, 0, 0, 1, 1]] : Matrix (Fin 5) (Fin 5) ℤ).charmatrixᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.charmatrix]
  rw [hA]
  have hdetA : A.det = (X - 1) * (A.submatrix Fin.succ (Fin.succAbove 0)).det +
      (A.submatrix Fin.succ (Fin.succAbove 1)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    have h0 : A 0 0 = X - 1 := rfl
    have h1 : A 0 1 = -1 := rfl
    have h2 : A 0 2 = 0 := rfl
    have h3 : A 0 3 = 0 := rfl
    have h4 : A 0 4 = 0 := rfl
    rw [h0, h1, h2, h3, h4]
    simp only [zero_mul, mul_zero, add_zero, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    ring
  let B0 : Matrix (Fin 4) (Fin 4) (Polynomial ℤ) :=
    Matrix.of ![![X - 1, -1, 0, 0], ![-3, X - 3, -1, 0], ![-4, -4, X - 3, -1], ![-1, -1, -1, X - 1]]
  let B1 : Matrix (Fin 4) (Fin 4) (Polynomial ℤ) :=
    Matrix.of ![![-1, -1, 0, 0], ![-3, X - 3, -1, 0], ![-4, -4, X - 3, -1], ![-1, -1, -1, X - 1]]
  have hB0 : A.submatrix Fin.succ (Fin.succAbove 0) = B0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB1 : A.submatrix Fin.succ (Fin.succAbove 1) = B1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  let C0 : Matrix (Fin 3) (Fin 3) (Polynomial ℤ) :=
    Matrix.of ![![X - 3, -1, 0], ![-4, X - 3, -1], ![-1, -1, X - 1]]
  let C1 : Matrix (Fin 3) (Fin 3) (Polynomial ℤ) :=
    Matrix.of ![![-3, -1, 0], ![-4, X - 3, -1], ![-1, -1, X - 1]]
  have hB0_det : B0.det = (X - 1) * C0.det + C1.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hm0 : B0.submatrix Fin.succ (Fin.succAbove 0) = C0 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hm1 : B0.submatrix Fin.succ (Fin.succAbove 1) = C1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h0 : B0 0 0 = X - 1 := rfl
    have h1 : B0 0 1 = -1 := rfl
    have h2 : B0 0 2 = 0 := rfl
    have h3 : B0 0 3 = 0 := rfl
    rw [h0, h1, h2, h3, hm0, hm1]
    simp only [zero_mul, mul_zero, add_zero, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    ring
  have hB1_det : B1.det = -C0.det + C1.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hm0 : B1.submatrix Fin.succ (Fin.succAbove 0) = C0 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hm1 : B1.submatrix Fin.succ (Fin.succAbove 1) = C1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h0 : B1 0 0 = -1 := rfl
    have h1 : B1 0 1 = -1 := rfl
    have h2 : B1 0 2 = 0 := rfl
    have h3 : B1 0 3 = 0 := rfl
    rw [h0, h1, h2, h3, hm0, hm1]
    simp only [zero_mul, mul_zero, add_zero, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    ring
  have hC0 : C0.det = X ^ 3 - 7 * X ^ 2 + 10 * X - 3 := by
    rw [Matrix.det_fin_three]; simp [C0]; ring
  have hC1 : C1.det = -3 * X ^ 2 + 8 * X - 3 := by
    rw [Matrix.det_fin_three]; simp [C1]; ring
  rw [hdetA, hB0, hB1, hB0_det, hB1_det, hC0, hC1]; dsimp [X]; ring

/-- **Remark `rem-asymptotics-zero-gaps`**: at $n = 2$ and $\boldsymbol{d} = (0, 0)$ (zero gap),
the leading coefficient of $|\mathrm{FF}^{(p)}(2; 0, 0)|$ in $p$ is $1$, whereas the product
$\mathrm{lc}(F^\bullet(2)) \cdot \mathrm{lc}(E^\bullet(2, 2))$ equals $1/6$, showing the hypothesis
$\delta_i \ge 1$ in `thm-asymptotics-p` is sharp. -/
theorem example_asymptotics_zero_gap_sharp :
    (FFPoly 2 ![0, 0]).natDegree = 3 ∧
    (FFPoly 2 ![0, 0]).leadingCoeff = 1 ∧
    (linussonFPoly 2).leadingCoeff * (linussonEPoly 2 2).leadingCoeff = (1 : ℚ) / 6 := by
  have hdeg : (FFPoly 2 (![0, 0] : Fin 2 → ℤ)).natDegree = 3 := by
    rw [FFPoly_natDegree (n := 2) (r := 2) (by omega) (by omega) (![0, 0] : Fin 2 → ℤ),
      ← gapListCalc_eq]
    decide
  have hE21 : (linussonEPoly 2 1).leadingCoeff = (1 : ℚ) / 2 := by
    have h := linussonEPoly_leadingCoeff_succ (n := 2) (k := 1) le_rfl (by omega)
    have h10 : (linussonEPoly 1 0).leadingCoeff = 1 := by
      have h' := linussonEPoly_leadingCoeff_zero (n := 1) le_rfl
      rw [linussonEPoly_leadingCoeff_self] at h'
      norm_num [Nat.choose] at h'
      exact h'
    rw [linussonEPoly_leadingCoeff_self, h10] at h
    norm_num [Nat.choose] at h
    exact h
  have hF2 : (linussonFPoly 2).leadingCoeff = (1 : ℚ) / 6 := by
    rw [linussonFPoly_leadingCoeff (by omega), linussonEPoly_leadingCoeff_zero (by omega), hE21]
    norm_num [Nat.choose]
  have hprod : (linussonFPoly 2).leadingCoeff * (linussonEPoly 2 2).leadingCoeff = (1 : ℚ) / 6 := by
    rw [hF2, linussonEPoly_leadingCoeff_self, mul_one]
  have hpoly : FFPoly 2 (![0, 0] : Fin 2 → ℤ) =
      Polynomial.X ^ 3 - Polynomial.C ((1 : ℚ) / 2) * Polynomial.X ^ 2 +
        Polynomial.C ((5 : ℚ) / 2) * Polynomial.X + Polynomial.C 3 := by
    set Q : Polynomial ℚ :=
      Polynomial.X ^ 3 - Polynomial.C ((1 : ℚ) / 2) * Polynomial.X ^ 2 +
        Polynomial.C ((5 : ℚ) / 2) * Polynomial.X + Polynomial.C 3
    have hQdeg : Q.natDegree ≤ 3 := by
      have h1 : (Polynomial.X ^ 3 - Polynomial.C ((1 : ℚ) / 2) * Polynomial.X ^ 2).natDegree ≤ 3 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have h2 : (Polynomial.C ((5 : ℚ) / 2) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))) (by simp))
    have hev : ∀ p ∈ ({2, 3, 4, 5} : Finset ℕ),
        (FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q).eval (p : ℚ) = 0 := by
      intro p hp
      rw [Polynomial.eval_sub, sub_eq_zero]
      have h2le : 2 ≤ p := by fin_cases hp <;> omega
      rw [FFPoly_eval (n := 2) (p := p) (r := 2) h2le (by omega) (by decide),
        card_FFSetGen_eq_calc h2le (by omega) (by decide)]
      fin_cases hp
      · have hval : (∑ i : Fin 4,
            (uVecCalc 2 2 ᵥ* ((gapListCalc (![0, 0] : Fin 2 → ℤ)).map (transferCalc 2 2)).prod) i) =
              14 := by decide
        rw [hval]; norm_num [Q]
      · have hval : (∑ i : Fin 4,
            (uVecCalc 2 3 ᵥ* ((gapListCalc (![0, 0] : Fin 2 → ℤ)).map (transferCalc 2 3)).prod) i) =
              33 := by decide
        rw [hval]; norm_num [Q]
      · have hval : (∑ i : Fin 4,
            (uVecCalc 2 4 ᵥ* ((gapListCalc (![0, 0] : Fin 2 → ℤ)).map (transferCalc 2 4)).prod) i) =
              69 := by decide
        rw [hval]; norm_num [Q]
      · have hval : (∑ i : Fin 4,
            (uVecCalc 2 5 ᵥ* ((gapListCalc (![0, 0] : Fin 2 → ℤ)).map (transferCalc 2 5)).prod) i) =
              128 := by decide
        rw [hval]; norm_num [Q]
    by_contra hne
    have hsub_ne : FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q).natDegree ≤ 3 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg.le hQdeg)
    have hroots : ({2, 3, 4, 5} : Finset ℚ) ⊆
        (FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q).roots.toFinset := by
      intro q hq
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def]
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hev 2 (by simp)
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hev 3 (by simp)
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hev 4 (by simp)
          · rcases Finset.mem_singleton.mp hq with rfl
            exact hev 5 (by simp)
    have hcard : 4 ≤ (FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q).roots.card :=
      calc 4 = ({2, 3, 4, 5} : Finset ℚ).card := by decide
        _ ≤ (FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q).roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ (FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q).roots.card := Multiset.toFinset_card_le _
    have hbound := Polynomial.card_roots' (FFPoly 2 (![0, 0] : Fin 2 → ℤ) - Q)
    omega
  refine ⟨hdeg, ?_, hprod⟩
  rw [Polynomial.leadingCoeff, hdeg, hpoly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- **Remark `rem-proper-sequences`** (`eq:auto-17`, `eq:auto-18`): initial verified values of
$|S_n|$, $|\mathrm{FF}_{\mathrm{pr}}(n; 0, 0)|$, and $|\mathrm{FF}_{\mathrm{pr}}(n; 0, 1)|$. -/
theorem example_proper_sequences :
    (SProper 1).card = 1 ∧ (SProper 2).card = 2 ∧
    (SProper 3).card = 5 ∧ (SProper 4).card = 16 ∧
    (FFProper 2 ![0, 0]).card = 3 ∧ (FFProper 3 ![0, 0]).card = 12 ∧
    (FFProper 4 ![0, 0]).card = 69 ∧
    (FFProper 2 ![0, 1]).card = 4 ∧ (FFProper 3 ![0, 1]).card = 22 ∧
    (FFProper 4 ![0, 1]).card = 162 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sum_uProperVec (by omega), uProperVec_def, ← uProperCalc_eq le_rfl]; decide
  · rw [← sum_uProperVec (by omega), uProperVec_def, ← uProperCalc_eq le_rfl]; decide
  · rw [← sum_uProperVec (by omega), uProperVec_def, ← uProperCalc_eq le_rfl]; decide
  · rw [← sum_uProperVec (by omega), uProperVec_def, ← uProperCalc_eq le_rfl]; decide
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide
  · rw [FFProper_def, card_FFProperGen_eq_calc (by omega) le_rfl (by omega) (by decide)]; decide

end

end Papers.arxiv_2610_14985
