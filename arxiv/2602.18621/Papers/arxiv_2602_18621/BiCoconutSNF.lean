module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Smith, "The Sandpile Group of a Cone
   Over a Bi-Coconut Tree", arXiv:2602.18621, https://arxiv.org/abs/2602.18621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18621.BiCoconutPresentation
public import Papers.arxiv_2602_18621.SpanningTreesAndCombTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Smith Normal Form Reductions and Main Sandpile Theorem for Bi-Coconut Tree Cones

This module formalizes, under standard Lean axioms, the unimodular Smith-normal-form cokernel
decompositions of `leafRelMatrix p s₁ s₂` across all residue and parity regimes, the star-graph
base case $p = 1$, and the full classification of `coneSandpileGroup (biCoconutTree p s₁ s₂)`
and `sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂))`
(`arXiv:2602.18621v1`, Section 4).

## Main declarations

* `Papers.arxiv_2602_18621.intCokernel_leafRelMatrix_one_one`: path-specialization isomorphism
  $\mathbb{Z}^2 / \mathrm{im}(M'(p, 1, 1)) \cong \mathbb{Z}_{a(p, 1, 1)}$.
* `Papers.arxiv_2602_18621.intCokernel_leafRelMatrix_mod_three_eq_one`: unimodular reduction for
  $p \equiv 1 \pmod 3$.
* `Papers.arxiv_2602_18621.intCokernel_leafRelMatrix_right_one`: boundary reduction for
  $p \not\equiv 1 \pmod 3$, $2 \le s_1$, and $s_2 = 1$.
* `Papers.arxiv_2602_18621.intCokernel_leafRelMatrix_odd_left_two_le_right`: unimodular
  reduction for $p \not\equiv 1 \pmod 3$, $s_1$ odd, $2 \le s_1$, and $2 \le s_2$.
* `Papers.arxiv_2602_18621.intCokernel_leafRelMatrix_even_even`: unimodular reduction for
  $p \not\equiv 1 \pmod 3$ and $s_1, s_2$ both even.
* `Papers.arxiv_2602_18621.coneSandpileGroup_biCoconutTree_one`: direct unimodular reduction
  of the $p = 1$ star cone.
* `Papers.arxiv_2602_18621.intCokernelLeafRelMatrixEquivConeSandpileGroup`:
  cardinality-matched bijection showing `leafCokernelSurj` is an isomorphism for $2 \le p$,
  $1 \le s_1$, and $1 \le s_2$.
* `Papers.arxiv_2602_18621.biCoconut_sandpile_group_mod_three_eq_one`,
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_one_one`,
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_odd_sum`,
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_odd_odd`,
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_even_even`, and
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_classification`: complete group structure of
  `sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂))` across all
  parameters $p, s_1, s_2 \ge 1$.

## Source correspondence

Section 4 of `main.tex` (`arXiv:2602.18621v1`, lines 254–278 and
1450–2005):
* `\label{sandpile-group-theorem}`,
  `\label{eq:promising-three-block-matrix}`:
  `intCokernel_leafRelMatrix_one_one`, `intCokernel_leafRelMatrix_mod_three_eq_one`,
  `intCokernel_leafRelMatrix_right_one`, `intCokernel_leafRelMatrix_odd_left_two_le_right`,
  `intCokernel_leafRelMatrix_even_even`, `coneSandpileGroup_biCoconutTree_one`,
  `intCokernelLeafRelMatrixEquivConeSandpileGroup`, and
  `biCoconut_sandpile_group_*`.

## Formalization Notes

* In `\label{sandpile-group-theorem}` (`main.tex` line 264 of `arXiv:2602.18621v1`), at the single
  boundary pair $(s_1, s_2) = (1, 1)$ with $p \not\equiv 1 \pmod 3$, the formal exponent
  $s_1 + s_2 - 3 = -1$ in $\mathbb{Z}_2^{s_1 + s_2 - 3} \oplus \mathbb{Z}_{2a}$ is negative, whereas
  the actual group is $\mathbb{Z}_a$ (`biCoconut_sandpile_group_one_one`). We certify this
  discrepancy at $(p, s_1, s_2) = (2, 1, 1)$ (where $a = F_8 = 21$) in
  `biCoconut_sandpile_group_two_one_one_not_two_a`.
-/

public section

namespace Papers.arxiv_2602_18621

open scoped BigOperators Matrix

/-! ### 1. Smith-Normal-Form Cokernel Isomorphisms for `leafRelMatrix` -/

/-- Path-specialization cokernel isomorphism
$\mathbb{Z}^2 / \mathrm{im}(M'(p, 1, 1)) \cong \mathbb{Z}_{a(p, 1, 1)}$ for $1 \le p$. -/
theorem intCokernel_leafRelMatrix_one_one {p : ℕ} (hp : 1 ≤ p) :
    Nonempty (Matrix.intCokernel (leafRelMatrix p 1 1) ≃+ ZMod (aParam p 1 1)) := by
  let e : Fin 2 ≃ LeafRelIdx 1 1 :=
    { toFun := fun i ↦ if i = 0 then Sum.inl () else Sum.inr (Sum.inl 0)
      invFun := fun | Sum.inl () => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr k) => k.elim0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl j) => by simp [Fin.eq_zero j]
        | Sum.inr (Sum.inr k) => k.elim0 }
  let A : Matrix (Fin 2) (Fin 2) ℤ := (leafRelMatrix p 1 1).submatrix e e
  have hdet : A.det.natAbs = 1 * aParam p 1 1 := by
    rw [Matrix.det_submatrix_equiv_self e, natAbs_det_leafRelMatrix hp le_rfl le_rfl, one_mul]
    simpa using (two_pow_mul_aParam hp le_rfl le_rfl).symm
  have hdvd : ∀ c : ℤ, (∀ i j, c ∣ A i j) ↔ c ∣ (1 : ℤ) := fun c ↦
    ⟨fun h ↦ by
      have h10 := (h 1 0).neg_right
      simpa [A, e, leafRelMatrix_def] using h10,
      fun hc _ _ ↦ hc.trans (one_dvd _)⟩
  obtain ⟨eA⟩ := intCokernel_fin2_of_content Nat.one_pos (aParam_pos hp le_rfl le_rfl)
    (one_dvd _) hdet hdvd
  exact ⟨(Matrix.intCokernelEquivSubmatrix e (leafRelMatrix p 1 1)).symm.trans <|
    eA.trans (zmodOneProdEquiv _)⟩

private noncomputable def borderNegTwoCokernelEquiv (x : ℤ) (m : ℕ) :
    Matrix.intCokernel
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ x) 0
        (Matrix.replicateCol Unit (fun _ : Fin (m + 1) ↦ (-1 : ℤ)))
        ((-2 : ℤ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))) ≃+
      (Fin m → ZMod 2) × ZMod (2 * x).natAbs := by
  let eRow : Unit ⊕ (Unit ⊕ Fin m) ≃ Unit ⊕ Fin (m + 1) :=
    { toFun
        | Sum.inl () => Sum.inr 0
        | Sum.inr (Sum.inl ()) => Sum.inl ()
        | Sum.inr (Sum.inr t) => Sum.inr t.succ
      invFun
        | Sum.inl () => Sum.inr (Sum.inl ())
        | Sum.inr i => Fin.cases (Sum.inl ()) (fun t ↦ Sum.inr (Sum.inr t)) i
      left_inv := fun | Sum.inl () => rfl | Sum.inr (Sum.inl ()) => rfl
                      | Sum.inr (Sum.inr _) => by simp
      right_inv := fun | Sum.inl () => rfl | Sum.inr i => by cases i using Fin.cases <;> rfl }
  let eCol : Unit ⊕ (Unit ⊕ Fin m) ≃ Unit ⊕ Fin (m + 1) :=
    Equiv.sumCongr (Equiv.refl Unit) (finSplitHead (Nat.succ_le_succ (Nat.zero_le m)))
  have hcol_inl : eCol (Sum.inr (Sum.inl ())) = Sum.inr 0 := by
    change Sum.inr (finSplitHead (Nat.succ_le_succ (Nat.zero_le m)) (Sum.inl ())) = Sum.inr 0
    simp; rfl
  have hcol_inr (t : Fin m) : eCol (Sum.inr (Sum.inr t)) = Sum.inr t.succ := by
    change Sum.inr (finSplitHead (Nat.succ_le_succ (Nat.zero_le m)) (Sum.inr t)) = Sum.inr t.succ
    simp; rfl
  let M0 := Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ x) 0
    (Matrix.replicateCol Unit (fun _ : Fin (m + 1) ↦ (-1 : ℤ)))
    ((-2 : ℤ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))
  have hcol0 : eCol (Sum.inl ()) = Sum.inl () := rfl
  have hpiv : M0 (eRow (Sum.inl ())) (eCol (Sum.inl ())) = -1 := by
    change M0 (Sum.inr 0) (eCol (Sum.inl ())) = -1; rfl
  let S : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℤ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ -(2 * x)) 0
      (Matrix.replicateCol Unit (fun _ : Fin m ↦ (2 : ℤ)))
      ((-2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))
  have hS : (Matrix.of fun i j : Unit ⊕ Fin m ↦
      M0 (eRow (Sum.inr i)) (eCol (Sum.inr j)) +
        M0 (eRow (Sum.inr i)) (eCol (Sum.inl ())) *
          M0 (eRow (Sum.inl ())) (eCol (Sum.inr j))) = S := by
    ext (⟨⟩ | t) (⟨⟩ | t')
    · simp only [Matrix.of_apply, eRow, hcol_inl, M0, S]
      change 0 + x * (-2 : ℤ) = -(2 * x); ring
    · simp only [Matrix.of_apply, eRow, hcol_inr, M0, S, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      change 0 + x * (if (0 : Fin (m + 1)) = t'.succ then (-2 : ℤ) else 0) = 0
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Fin.succ_ne_zero t' h.symm))]; ring
    · simp only [Matrix.of_apply, eRow, hcol_inl, M0, S, Matrix.fromBlocks_apply₂₁,
        Matrix.replicateCol_apply]
      change (if t.succ = (0 : Fin (m + 1)) then (-2 : ℤ) else 0) + (-1) * (-2) = 2
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Fin.succ_ne_zero t h))]; ring
    · change M0 (Sum.inr t.succ) (eCol (Sum.inr (Sum.inr t'))) +
          M0 (Sum.inr t.succ) (eCol (Sum.inl ())) *
            M0 (Sum.inr 0) (eCol (Sum.inr (Sum.inr t'))) =
        S (Sum.inr t) (Sum.inr t')
      rw [hcol0, hcol_inr]
      simp only [M0, S, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₂₁, Matrix.replicateCol_apply]
      have hne : (0 : Fin (m + 1)) ≠ t'.succ := (Fin.succ_ne_zero t').symm
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]
      simp [Fin.succ_inj]
  let R : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℤ :=
    Matrix.fromBlocks 1 0 (Matrix.replicateCol Unit (fun _ : Fin m ↦ (1 : ℤ))) 1
  have hR : IsUnit R.det := by simp [R]
  have hSR : (1 : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℤ) * S * R =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ -(2 * x)) 0 0
        ((-2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) := by
    rw [Matrix.one_mul]; dsimp only [S, R]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    ext (⟨⟩ | t) (⟨⟩ | t')
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.replicateCol_apply,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
      ring
    · simp
  let eHead : Matrix.intCokernel (Matrix.of fun _ _ : Unit ↦ -(2 * x)) ≃+ ZMod (2 * x).natAbs :=
    (intCokernelCongr (by ext ⟨⟩ ⟨⟩; simp :
      (Matrix.of fun _ _ : Unit ↦ -(2 * x)) = Matrix.diagonal (fun _ : Unit ↦ -(2 * x)))).trans <|
      (intCokernelDiagonalEquiv (fun _ : Unit ↦ -(2 * x))).trans
        ((AddEquiv.piUnique _).trans (zmodCongr (Int.natAbs_neg (2 * x))))
  exact (intCokernelPivotElim eRow eCol M0 hpiv).trans <|
    (intCokernelCongr hS).trans <|
      (Matrix.intCokernelEquivOfUnitMul (by simp) hR).symm.trans <|
        (intCokernelCongr hSR).trans <|
          (intCokernelFromBlocksZero _ _).trans <|
            (eHead.prodCongr (intCokernelTwoSmulOne (by decide))).trans AddEquiv.prodComm

/-- Cokernel isomorphism
$\mathbb{Z}^{s_1 + s_2} / \mathrm{im}(M') \cong \mathbb{Z}_2^{s_1 + s_2 - 2} \oplus
\mathbb{Z}_{a(p, s_1, s_2)}$ when $p \equiv 1 \pmod 3$, for $1 \le p$, $1 \le s_1$, and
$1 \le s_2$. -/
theorem intCokernel_leafRelMatrix_mod_three_eq_one {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (hp3 : p % 3 = 1) :
    Nonempty (Matrix.intCokernel (leafRelMatrix p s₁ s₂) ≃+
      (Fin (s₁ + s₂ - 2) → ZMod 2) × ZMod (aParam p s₁ s₂)) := by
  have hg_even : Even (gCoeff p) := by rw [gCoeff_def, even_intFib_iff]; omega
  obtain ⟨q, hq⟩ := hg_even
  have hq2 : 2 * q = gCoeff p := by linarith
  have hf4_not_even : ¬ Even (Int.fib (2 * (p : ℤ) - 4)) := by rw [even_intFib_iff]; omega
  have hd_not_even : ¬ Even (dCoeff p s₁) := by
    rw [dCoeff_def]
    intro hd
    exact hf4_not_even (by
      have hmul : Even (((s₁ : ℤ) + 2) * gCoeff p) := by
        rw [← hq2, show ((s₁ : ℤ) + 2) * (2 * q) = 2 * (((s₁ : ℤ) + 2) * q) by ring]
        exact even_two_mul (((s₁ : ℤ) + 2) * q)
      rw [← gCoeff_def] at hd
      convert hmul.sub hd using 1; ring)
  obtain ⟨r, hr⟩ : ∃ r : ℤ, dCoeff p s₁ = 2 * r + 1 := by
    rcases Int.even_or_odd (dCoeff p s₁) with he | ⟨r, hr⟩
    · exact (hd_not_even he).elim
    · exact ⟨r, hr⟩
  let xInt : ℤ := 2 * (dCoeff p s₁ * fCoeff s₂ + eCoeff p s₁) - (s₂ : ℤ) * dCoeff p s₁ -
    (s₁ : ℤ) * (gCoeff p * fCoeff s₂ + hCoeff p - (s₂ : ℤ) * q)
  have hred := step3_mul_leafRelMatrix (R := ℤ) p s₁ hs₂ q hq2
  have hmap_id : (leafRelMatrix p s₁ s₂).map (Int.castRingHom ℤ) = leafRelMatrix p s₁ s₂ := by
    ext i j; simp
  rw [hmap_id] at hred
  change step3Left p s₁ s₂ q * leafRelMatrix p s₁ s₂ * step3Right s₁ s₂ q =
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ xInt) 0
      (Matrix.replicateCol Unit
        (Sum.elim (fun _ : Fin s₁ ↦ (-1 : ℤ)) (fun _ : Fin (s₂ - 1) ↦ -dCoeff p s₁)))
      ((-2 : ℤ) • 1) at hred
  let R₂ : Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) ℤ :=
    Matrix.fromBlocks 1 0
      (Matrix.replicateCol Unit
        (Sum.elim (fun _ : Fin s₁ ↦ (0 : ℤ)) (fun _ : Fin (s₂ - 1) ↦ -r))) 1
  have hL_unit : IsUnit (step3Left p s₁ s₂ q).det := by simp [det_step3Left]
  have hR_unit : IsUnit (step3Right s₁ s₂ q * R₂).det := by
    rw [Matrix.det_mul, det_step3Right]; simp [R₂]
  have hred2 : step3Left p s₁ s₂ q * leafRelMatrix p s₁ s₂ * (step3Right s₁ s₂ q * R₂) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ xInt) 0
        (Matrix.replicateCol Unit (fun _ : Fin s₁ ⊕ Fin (s₂ - 1) ↦ (-1 : ℤ)))
        ((-2 : ℤ) • 1) := by
    rw [← Matrix.mul_assoc _ _ R₂, hred]; dsimp only [R₂]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul]
    ext (⟨⟩ | (j | k)) (⟨⟩ | (j' | k'))
    · simp
    · simp
    · simp
    · simp
    · by_cases h : j = j' <;> simp [h]
    · simp
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.replicateCol_apply,
        Sum.elim_inr, Matrix.smul_apply, smul_eq_mul]
      linarith [hr]
    · simp
    · by_cases h : k = k' <;> simp [h]
  let eTail : Fin ((s₁ + s₂ - 2) + 1) ≃ Fin s₁ ⊕ Fin (s₂ - 1) :=
    (Fin.castOrderIso (show (s₁ + s₂ - 2) + 1 = s₁ + (s₂ - 1) by omega)).toEquiv.trans
      finSumFinEquiv.symm
  let eAll : Unit ⊕ Fin ((s₁ + s₂ - 2) + 1) ≃ LeafRelIdx s₁ s₂ :=
    Equiv.sumCongr (Equiv.refl Unit) eTail
  have hsub : (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ xInt) 0
      (Matrix.replicateCol Unit (fun _ : Fin s₁ ⊕ Fin (s₂ - 1) ↦ (-1 : ℤ)))
      ((-2 : ℤ) • (1 : Matrix _ _ ℤ))).submatrix eAll eAll =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ xInt) 0
        (Matrix.replicateCol Unit (fun _ : Fin ((s₁ + s₂ - 2) + 1) ↦ (-1 : ℤ)))
        ((-2 : ℤ) • 1) := by
    ext (⟨⟩ | t) (⟨⟩ | t')
    · rfl
    · rfl
    · rfl
    · change ((-2 : ℤ) • (1 : Matrix _ _ ℤ)) (eTail t) (eTail t') =
        ((-2 : ℤ) • (1 : Matrix _ _ ℤ)) t t'
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eTail.apply_eq_iff_eq]
  have hx_abs : (2 * xInt).natAbs = aParam p s₁ s₂ := by
    have hq_rat : (q : ℚ) = (gCoeff p : ℚ) / 2 := by
      have hq' : 2 * (q : ℚ) = (gCoeff p : ℚ) := by exact_mod_cast hq2
      linarith
    have hxQ : (xInt : ℚ) = xVal p s₁ s₂ := by
      dsimp only [xInt]; push_cast
      rw [hq_rat, xVal_eq_block_expr p s₁ s₂, dCoeff_def, eCoeff_def, fCoeff_def, gCoeff_def,
        hCoeff_def]
      push_cast; ring
    have h2x : (2 * xInt : ℤ) = (aParam p s₁ s₂ : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [hxQ, two_mul_xVal_eq_aParam hp hs₁ hs₂]
    rw [h2x, Int.natAbs_natCast]
  exact ⟨(Matrix.intCokernelEquivOfUnitMul hL_unit hR_unit).symm.trans <|
    (intCokernelCongr hred2).trans <|
      (Matrix.intCokernelEquivSubmatrix eAll _).symm.trans <|
        (intCokernelCongr hsub).trans <|
          (borderNegTwoCokernelEquiv xInt (s₁ + s₂ - 2)).trans
            ((AddEquiv.refl _).prodCongr (zmodCongr hx_abs))⟩

private def yCoeff (p s₂ : ℕ) : ℤ :=
  2 * (gCoeff p * fCoeff s₂ + hCoeff p) - (s₂ : ℤ) * gCoeff p

private def zCoeff (p s₁ s₂ : ℕ) : ℤ :=
  2 * (dCoeff p s₁ * fCoeff s₂ + eCoeff p s₁) - (s₂ : ℤ) * dCoeff p s₁

private lemma two_mul_zCoeff_sub_mul_yCoeff {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    2 * zCoeff p s₁ s₂ - (s₁ : ℤ) * yCoeff p s₂ = (aParam p s₁ s₂ : ℤ) := by
  rw [aParam_int_eq_fib_comb hp hs₁ hs₂, zCoeff, yCoeff, dCoeff_def, eCoeff_def, fCoeff_def,
    gCoeff_def, hCoeff_def]
  ring

private def case2Step6Matrix (p s₁ s₂ : ℕ) :
    Matrix (Unit ⊕ Fin (s₁ - 1) ⊕ Fin (s₂ - 1)) (Unit ⊕ Fin (s₁ - 1) ⊕ Fin (s₂ - 1)) ℤ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (), Sum.inl () => yCoeff p s₂ - 2 * zCoeff p s₁ s₂
    | Sum.inl (), Sum.inr (Sum.inl _) => yCoeff p s₂
    | Sum.inl (), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl _), Sum.inl () => 2
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inl () => -1
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0

private noncomputable def intCokernelCase2Step6 {p s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hp3 : p % 3 ≠ 1) :
    Matrix.intCokernel (leafRelMatrix p s₁ s₂) ≃+
      Matrix.intCokernel (case2Step6Matrix p s₁ s₂) := by
  have hs₂_cast : ((s₂ - 1 : ℕ) : ℤ) = (s₂ : ℤ) - 1 := by omega
  have hg_not_even : ¬ Even (gCoeff p) := by rw [gCoeff_def, even_intFib_iff]; omega
  let r : ℤ := (gCoeff p - 1) / 2
  have hr : gCoeff p = 2 * r + 1 := by
    have hmod : gCoeff p % 2 = 1 := Int.odd_iff.mp (Int.not_even_iff_odd.mp hg_not_even)
    dsimp only [r]; omega
  let L₁ : Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) ℤ :=
    Matrix.fromBlocks 1
      (Matrix.replicateRow Unit
        (Sum.elim (fun _ : Fin s₁ ↦ (0 : ℤ)) (fun _ : Fin (s₂ - 1) ↦ (1 : ℤ)))) 0 1
  let R₁ : Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) ℤ :=
    Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks (1 : Matrix (Fin s₁) (Fin s₁) ℤ) 0
        (Matrix.of fun (_ : Fin (s₂ - 1)) (_ : Fin s₁) ↦ -r)
        (1 : Matrix (Fin (s₂ - 1)) (Fin (s₂ - 1)) ℤ))
  have hL₁ : IsUnit L₁.det := by simp [L₁]
  have hR₁ : IsUnit R₁.det := by simp [R₁]
  let barM : Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) ℤ :=
    Matrix.of fun i j ↦ match i, j with
      | Sum.inl (), Sum.inl () => zCoeff p s₁ s₂
      | Sum.inl (), Sum.inr (Sum.inl _) => yCoeff p s₂
      | Sum.inl (), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inl _), Sum.inl () => -1
      | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inr _), Sum.inl () => -dCoeff p s₁
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => -1
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0
  let M₁ : Matrix (LeafRelIdx s₁ s₂) (LeafRelIdx s₁ s₂) ℤ :=
    Matrix.of fun i j ↦ match i, j with
      | Sum.inl (), Sum.inl () => zCoeff p s₁ s₂
      | Sum.inl (), Sum.inr (Sum.inl _) => yCoeff p s₂
      | Sum.inl (), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inl _), Sum.inl () => -1
      | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inr _), Sum.inl () => -dCoeff p s₁
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => -gCoeff p
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0
  have hM₁ : L₁ * leafRelMatrix p s₁ s₂ = M₁ := by
    ext (⟨⟩ | (j | k)) (⟨⟩ | (j' | k'))
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, L₁,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply, ↓reduceIte, leafRelMatrix_def, one_mul,
        Matrix.fromBlocks_apply₁₂, Matrix.replicateRow_apply, Sum.elim_inl, zero_mul,
        Finset.sum_const_zero, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_unique, Nat.cast_one, nsmul_eq_mul, M₁, Matrix.of_apply, zCoeff]
      rw [hs₂_cast]; ring
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, L₁,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply, ↓reduceIte, leafRelMatrix_def, one_mul,
        Matrix.fromBlocks_apply₁₂, Matrix.replicateRow_apply, Sum.elim_inl, zero_mul,
        Finset.sum_const_zero, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_unique, Nat.cast_one, nsmul_eq_mul, M₁, Matrix.of_apply, yCoeff]
      rw [hs₂_cast]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, L₁, leafRelMatrix_def, M₁]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, L₁, leafRelMatrix_def, M₁, Matrix.one_apply]
    · by_cases h : j = j' <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, L₁, leafRelMatrix_def, M₁, h]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, L₁, leafRelMatrix_def, M₁, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, L₁, leafRelMatrix_def, M₁, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, L₁, leafRelMatrix_def, M₁, Matrix.one_apply]
    · by_cases h : k = k' <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, L₁, leafRelMatrix_def, M₁, h]
  have hbar : L₁ * leafRelMatrix p s₁ s₂ * R₁ = barM := by
    rw [hM₁]
    ext (⟨⟩ | (j | k)) (⟨⟩ | (j' | k'))
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM]
    · by_cases h : j = j' <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM, h]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, Matrix.of_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply, ite_mul, mul_one, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.fromBlocks_apply₁₂, mul_ite, Finset.sum_const_zero, zero_add, barM]
      linarith [hr]
    · by_cases h : k = k' <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, M₁, R₁, barM, h]
  let κ := Unit ⊕ Fin (s₁ - 1) ⊕ Fin (s₂ - 1)
  let eRow : Unit ⊕ κ ≃ LeafRelIdx s₁ s₂ :=
    { toFun
        | Sum.inl () => Sum.inr (Sum.inl ⟨0, hs₁⟩)
        | Sum.inr (Sum.inl ()) => Sum.inl ()
        | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl ⟨j.1 + 1, by omega⟩)
        | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr k)
      invFun
        | Sum.inl () => Sum.inr (Sum.inl ())
        | Sum.inr (Sum.inl i) =>
          if hi : i.1 = 0 then Sum.inl () else Sum.inr (Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩))
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr (Sum.inr k))
      left_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl ()) => rfl
        | Sum.inr (Sum.inr (Sum.inl _)) => by simp
        | Sum.inr (Sum.inr (Sum.inr _)) => rfl
      right_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl i) => by
          by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceDIte]
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hi.symm)
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
        | Sum.inr (Sum.inr _) => rfl }
  let eCol : Unit ⊕ κ ≃ LeafRelIdx s₁ s₂ :=
    { toFun
        | Sum.inl () => Sum.inl ()
        | Sum.inr (Sum.inl ()) => Sum.inr (Sum.inl ⟨0, hs₁⟩)
        | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl ⟨j.1 + 1, by omega⟩)
        | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr k)
      invFun
        | Sum.inl () => Sum.inl ()
        | Sum.inr (Sum.inl i) =>
          if hi : i.1 = 0 then Sum.inr (Sum.inl ())
          else Sum.inr (Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩))
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr (Sum.inr k))
      left_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl ()) => rfl
        | Sum.inr (Sum.inr (Sum.inl _)) => by simp
        | Sum.inr (Sum.inr (Sum.inr _)) => rfl
      right_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl i) => by
          by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceDIte]
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hi.symm)
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
        | Sum.inr (Sum.inr _) => rfl }
  have hpiv : barM (eRow (Sum.inl ())) (eCol (Sum.inl ())) = -1 := rfl
  let R₆ : Matrix κ κ ℤ :=
    Matrix.fromBlocks 1 0
      (Matrix.replicateCol Unit
        (Sum.elim (fun _ : Fin (s₁ - 1) ↦ (0 : ℤ)) (fun _ : Fin (s₂ - 1) ↦ dCoeff p s₁))) 1
  have hR₆ : IsUnit R₆.det := by dsimp only [R₆]; rw [Matrix.det_fromBlocks_zero₁₂]; simp
  let S₅ := Matrix.of fun i j : κ ↦
    barM (eRow (Sum.inr i)) (eCol (Sum.inr j)) +
      barM (eRow (Sum.inr i)) (eCol (Sum.inl ())) *
        barM (eRow (Sum.inl ())) (eCol (Sum.inr j))
  have hS₅ : S₅ = Matrix.of fun i j : κ ↦ match i, j with
      | Sum.inl (), Sum.inl () => yCoeff p s₂ - 2 * zCoeff p s₁ s₂
      | Sum.inl (), Sum.inr (Sum.inl _) => yCoeff p s₂
      | Sum.inl (), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inl _), Sum.inl () => 2
      | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j = j' then -2 else 0
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inr _), Sum.inl () => 2 * dCoeff p s₁ - 1
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => -1
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then -2 else 0 := by
    ext (⟨⟩ | (j | k)) (⟨⟩ | (j' | k'))
    · simp [S₅, eRow, eCol, barM]; ring
    · simp [S₅, eRow, eCol, barM]
    · simp [S₅, eRow, eCol, barM]
    · simp [S₅, eRow, eCol, barM]
    · simp only [S₅, Matrix.of_apply, eRow, eCol, Equiv.coe_fn_mk, barM]
      by_cases h : j = j'
      · subst h; simp
      · have hne : (⟨j.1 + 1, by omega⟩ : Fin s₁) ≠ ⟨j'.1 + 1, by omega⟩ :=
          fun heq ↦ h (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
        simp [hne, h]
    · simp [S₅, eRow, eCol, barM]
    · simp [S₅, eRow, eCol, barM]; ring
    · simp [S₅, eRow, eCol, barM]
    · by_cases h : k = k' <;> simp [S₅, eRow, eCol, barM, h]
  have hS₆ : (1 : Matrix κ κ ℤ) * S₅ * R₆ = case2Step6Matrix p s₁ s₂ := by
    rw [Matrix.one_mul, hS₅]
    ext (⟨⟩ | (j | k)) (⟨⟩ | (j' | k')) <;> dsimp only [κ]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix]
    · by_cases h : j = j' <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix, Matrix.one_apply, h]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix, Matrix.one_apply]
    · by_cases h : k = k' <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, R₆, case2Step6Matrix, Matrix.one_apply, h]
  exact (Matrix.intCokernelEquivOfUnitMul hL₁ hR₁).symm.trans <|
    (intCokernelCongr hbar).trans <|
      (intCokernelPivotElim eRow eCol barM hpiv).trans <|
        (Matrix.intCokernelEquivOfUnitMul (by simp) hR₆).symm.trans
          (intCokernelCongr hS₆)

/-- Boundary cokernel isomorphism
$\mathbb{Z}^{s_1 + 1} / \mathrm{im}(M'(p, s_1, 1)) \cong \mathbb{Z}_2^{s_1 - 2} \oplus
\mathbb{Z}_{2 a(p, s_1, 1)}$ for $1 \le p$, $2 \le s_1$, and $p \not\equiv 1 \pmod 3$. -/
theorem intCokernel_leafRelMatrix_right_one {p s₁ : ℕ} (hp : 1 ≤ p) (hs₁2 : 2 ≤ s₁)
    (hp3 : p % 3 ≠ 1) :
    Nonempty (Matrix.intCokernel (leafRelMatrix p s₁ 1) ≃+
      (Fin (s₁ - 2) → ZMod 2) × ZMod (2 * aParam p s₁ 1)) := by
  let eIdx : Fin 2 ⊕ Fin (s₁ - 2) ≃ Unit ⊕ Fin (s₁ - 1) ⊕ Fin (1 - 1) :=
    { toFun
        | Sum.inl 0 => Sum.inl ()
        | Sum.inl 1 => Sum.inr (Sum.inl ⟨0, by omega⟩)
        | Sum.inr t => Sum.inr (Sum.inl ⟨t.1 + 1, by omega⟩)
      invFun
        | Sum.inl () => Sum.inl 0
        | Sum.inr (Sum.inl j) =>
          if hj : j.1 = 0 then Sum.inl 1 else Sum.inr ⟨j.1 - 1, by omega⟩
        | Sum.inr (Sum.inr k) => k.elim0
      left_inv
        | Sum.inl i => by fin_cases i <;> rfl
        | Sum.inr _ => by simp
      right_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl j) => by
          by_cases hj : j.1 = 0 <;> simp only [hj, ↓reduceDIte]
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hj.symm)
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
        | Sum.inr (Sum.inr k) => k.elim0 }
  let B := (case2Step6Matrix p s₁ 1).submatrix eIdx eIdx
  let L : Matrix (Fin 2 ⊕ Fin (s₁ - 2)) (Fin 2 ⊕ Fin (s₁ - 2)) ℤ :=
    Matrix.fromBlocks 1 (Matrix.of fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then 0 else 1) 0 1
  let R_a : Matrix (Fin 2 ⊕ Fin (s₁ - 2)) (Fin 2 ⊕ Fin (s₁ - 2)) ℤ :=
    Matrix.fromBlocks 1
      (Matrix.of fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then 0 else -1) 0 1
  let R_b : Matrix (Fin 2 ⊕ Fin (s₁ - 2)) (Fin 2 ⊕ Fin (s₁ - 2)) ℤ :=
    Matrix.fromBlocks 1 0
      (Matrix.of fun (_ : Fin (s₁ - 2)) (j : Fin 2) ↦ if j = 0 then 1 else 0) 1
  have hL : IsUnit L.det := by simp [L]
  have hR : IsUnit (R_a * R_b).det := by rw [Matrix.det_mul]; simp [R_a, R_b]
  let N₁ : Matrix (Fin 2) (Fin 2) ℤ :=
    !![yCoeff p 1 - 2 * zCoeff p s₁ 1, yCoeff p 1; 2 * ((s₁ : ℤ) - 1), -2]
  have hs₁_cast : ((s₁ - 2 : ℕ) : ℤ) = (s₁ : ℤ) - 2 := by omega
  have hB_eq : B = Matrix.fromBlocks !![yCoeff p 1 - 2 * zCoeff p s₁ 1, yCoeff p 1; 2, -2]
      (Matrix.of fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then yCoeff p 1 else 0)
      (Matrix.of fun (_ : Fin (s₁ - 2)) (j : Fin 2) ↦ if j = 0 then 2 else 0)
      ((-2 : ℤ) • 1) := by
    ext (i | t) (j | t')
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · simp only [B, Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, case2Step6Matrix,
        Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.ext_iff]
      by_cases h : t = t'
      · subst h; simp
      · simp [Fin.ext_iff.not.mp h]
  have hmul : L * B * (R_a * R_b) = Matrix.fromBlocks N₁ 0 0 ((-2 : ℤ) • 1) := by
    rw [hB_eq]; dsimp only [L, R_a, R_b]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    have hLB11 : !![yCoeff p 1 - 2 * zCoeff p s₁ 1, yCoeff p 1; (2 : ℤ), -2] +
        Matrix.of (fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then (0 : ℤ) else 1) *
          Matrix.of (fun (_ : Fin (s₁ - 2)) (j : Fin 2) ↦ if j = 0 then (2 : ℤ) else 0) = N₁ := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, N₁]
      · simp [Matrix.mul_apply, N₁]
      · simp [Matrix.mul_apply, N₁, hs₁_cast]; ring
      · simp [Matrix.mul_apply, N₁]
    have hLB12 : Matrix.of (fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then yCoeff p 1 else 0) +
        Matrix.of (fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then (0 : ℤ) else 1) *
          ((-2 : ℤ) • (1 : Matrix (Fin (s₁ - 2)) (Fin (s₁ - 2)) ℤ)) =
        Matrix.of (fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then yCoeff p 1 else -2) := by
      rw [Matrix.mul_smul, Matrix.mul_one]
      ext i t; fin_cases i <;> simp
    rw [hLB11, hLB12, ← Matrix.mul_assoc _ R_a R_b, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    have hR12 :
        N₁ * Matrix.of (fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then (0 : ℤ) else -1) +
        Matrix.of (fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then yCoeff p 1 else -2) =
        0 := by
      ext i t
      rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [N₁]
    have hR22 : Matrix.of (fun (_ : Fin (s₁ - 2)) (j : Fin 2) ↦ if j = 0 then (2 : ℤ) else 0) *
        Matrix.of (fun (i : Fin 2) (_ : Fin (s₁ - 2)) ↦ if i = 0 then (0 : ℤ) else -1) = 0 := by
      ext t t'; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hR12, hR22, zero_add, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext (i | t) (j | t')
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul,
        Matrix.zero_apply]
      fin_cases j <;> simp
    · simp
  have hN₁_det : N₁.det.natAbs = 1 * (2 * aParam p s₁ 1) := by
    have hd : N₁.det = 2 * (aParam p s₁ 1 : ℤ) := by
      rw [← two_mul_zCoeff_sub_mul_yCoeff hp (by omega) le_rfl]
      simp only [N₁, Matrix.det_fin_two_of]; ring
    rw [hd, one_mul,
      show (2 * (aParam p s₁ 1 : ℤ)) = ((2 * aParam p s₁ 1 : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast]
  have hy_odd : ∃ u : ℤ, yCoeff p 1 = 2 * u + 1 := by
    have hg_not_even : ¬ Even (gCoeff p) := by rw [gCoeff_def, even_intFib_iff]; omega
    have hg_odd : Odd (gCoeff p) := Int.not_even_iff_odd.mp hg_not_even
    obtain ⟨u, hu⟩ := hg_odd
    refine ⟨5 * u + 2 + hCoeff p, ?_⟩
    rw [yCoeff, fCoeff_def, hu]; push_cast; ring
  have hN₁_dvd : ∀ c : ℤ, (∀ i j, c ∣ N₁ i j) ↔ c ∣ (1 : ℤ) := fun c ↦ by
    refine ⟨fun h ↦ ?_, fun hc _ _ ↦ hc.trans (one_dvd _)⟩
    obtain ⟨u, hu⟩ := hy_odd
    have h01 : c ∣ 2 * u + 1 := hu ▸ h 0 1
    have h11 : c ∣ -2 := h 1 1
    have hsum := dvd_add h01 (dvd_mul_of_dvd_right h11 u)
    rwa [show 2 * u + 1 + u * (-2 : ℤ) = 1 by ring] at hsum
  obtain ⟨eN₁⟩ := intCokernel_fin2_of_content Nat.one_pos
    (Nat.mul_pos (by decide) (aParam_pos hp (by omega) le_rfl)) (one_dvd _) hN₁_det hN₁_dvd
  exact ⟨(intCokernelCase2Step6 (by omega) le_rfl hp3).trans <|
    (Matrix.intCokernelEquivSubmatrix eIdx _).symm.trans <|
      (Matrix.intCokernelEquivOfUnitMul hL hR).symm.trans <|
        (intCokernelCongr hmul).trans <|
          (intCokernelFromBlocksZero _ _).trans <|
            (((eN₁.trans (zmodOneProdEquiv _)).prodCongr
              (intCokernelTwoSmulOne (by decide))).trans AddEquiv.prodComm)⟩

private noncomputable def intCokernelCase2TwoLe {p s₁ s₂ : ℕ} (hs₁2 : 2 ≤ s₁) (hs₂2 : 2 ≤ s₂)
    (hp3 : p % 3 ≠ 1) :
    Matrix.intCokernel (leafRelMatrix p s₁ s₂) ≃+
      (Fin (s₁ + s₂ - 4) → ZMod 2) ×
        Matrix.intCokernel
          ((2 : ℤ) • !![-zCoeff p s₁ s₂, -yCoeff p s₂; (s₁ : ℤ), 2]) := by
  let τ := Fin (s₁ - 2) ⊕ Fin (s₂ - 2)
  let κ₂ := Fin 2 ⊕ τ
  let eRow : Unit ⊕ κ₂ ≃ Unit ⊕ Fin (s₁ - 1) ⊕ Fin (s₂ - 1) :=
    { toFun
        | Sum.inl () => Sum.inr (Sum.inr ⟨0, by omega⟩)
        | Sum.inr (Sum.inl 0) => Sum.inl ()
        | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inl ⟨0, by omega⟩)
        | Sum.inr (Sum.inr (Sum.inl t)) => Sum.inr (Sum.inl ⟨t.1 + 1, by omega⟩)
        | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩)
      invFun
        | Sum.inl () => Sum.inr (Sum.inl 0)
        | Sum.inr (Sum.inl j) =>
          if hj : j.1 = 0 then Sum.inr (Sum.inl 1)
          else Sum.inr (Sum.inr (Sum.inl ⟨j.1 - 1, by omega⟩))
        | Sum.inr (Sum.inr k) =>
          if hk : k.1 = 0 then Sum.inl ()
          else Sum.inr (Sum.inr (Sum.inr ⟨k.1 - 1, by omega⟩))
      left_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl i) => by fin_cases i <;> rfl
        | Sum.inr (Sum.inr (Sum.inl _)) => by simp
        | Sum.inr (Sum.inr (Sum.inr _)) => by simp
      right_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl j) => by
          by_cases hj : j.1 = 0 <;> simp only [hj, ↓reduceDIte]
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hj.symm)
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
        | Sum.inr (Sum.inr k) => by
          by_cases hk : k.1 = 0 <;> simp only [hk, ↓reduceDIte]
          · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext hk.symm)
          · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega)) }
  let eCol : Unit ⊕ κ₂ ≃ Unit ⊕ Fin (s₁ - 1) ⊕ Fin (s₂ - 1) :=
    { toFun
        | Sum.inl () => Sum.inr (Sum.inl ⟨0, by omega⟩)
        | Sum.inr (Sum.inl 0) => Sum.inl ()
        | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inr ⟨0, by omega⟩)
        | Sum.inr (Sum.inr (Sum.inl t)) => Sum.inr (Sum.inl ⟨t.1 + 1, by omega⟩)
        | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩)
      invFun
        | Sum.inl () => Sum.inr (Sum.inl 0)
        | Sum.inr (Sum.inl j) =>
          if hj : j.1 = 0 then Sum.inl ()
          else Sum.inr (Sum.inr (Sum.inl ⟨j.1 - 1, by omega⟩))
        | Sum.inr (Sum.inr k) =>
          if hk : k.1 = 0 then Sum.inr (Sum.inl 1)
          else Sum.inr (Sum.inr (Sum.inr ⟨k.1 - 1, by omega⟩))
      left_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl i) => by fin_cases i <;> rfl
        | Sum.inr (Sum.inr (Sum.inl _)) => by simp
        | Sum.inr (Sum.inr (Sum.inr _)) => by simp
      right_inv
        | Sum.inl () => rfl
        | Sum.inr (Sum.inl j) => by
          by_cases hj : j.1 = 0 <;> simp only [hj, ↓reduceDIte]
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hj.symm)
          · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
        | Sum.inr (Sum.inr k) => by
          by_cases hk : k.1 = 0 <;> simp only [hk, ↓reduceDIte]
          · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext hk.symm)
          · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega)) }
  let M₆ := case2Step6Matrix p s₁ s₂
  have hpiv : M₆ (eRow (Sum.inl ())) (eCol (Sum.inl ())) = -1 := rfl
  let S := Matrix.of fun i j : κ₂ ↦
    M₆ (eRow (Sum.inr i)) (eCol (Sum.inr j)) +
      M₆ (eRow (Sum.inr i)) (eCol (Sum.inl ())) *
        M₆ (eRow (Sum.inl ())) (eCol (Sum.inr j))
  have hS_blk : S = Matrix.fromBlocks !![-2 * zCoeff p s₁ s₂, -2 * yCoeff p s₂; 4, 4]
      (Matrix.of fun (i : Fin 2) (x : τ) ↦
        match i, x with | 1, Sum.inl _ => 2 | _, _ => 0)
      (Matrix.of fun (x : τ) (j : Fin 2) ↦
        match x, j with | Sum.inl _, 0 => 2 | Sum.inr _, 1 => 2 | _, _ => 0)
      ((-2 : ℤ) • 1) := by
    ext (i | (t | k)) (j | (t' | k'))
    · fin_cases i <;> fin_cases j <;> simp [S, M₆, case2Step6Matrix, eRow, eCol] <;> ring
    · fin_cases i <;> simp [S, M₆, case2Step6Matrix, eRow, eCol]
    · fin_cases i <;> simp [S, M₆, case2Step6Matrix, eRow, eCol]
    · fin_cases j <;> simp [S, M₆, case2Step6Matrix, eRow, eCol]
    · simp only [S, Matrix.of_apply, eRow, eCol, Equiv.coe_fn_mk, M₆, case2Step6Matrix,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : t = t'
      · subst h; simp
      · have hne : (⟨t.1 + 1, by omega⟩ : Fin (s₁ - 1)) ≠ ⟨t'.1 + 1, by omega⟩ :=
          fun heq ↦ h (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
        have hsne : (Sum.inl t : τ) ≠ Sum.inl t' := fun heq ↦ h (Sum.inl.inj heq)
        simp [hne, hsne]
    · rfl
    · fin_cases j <;> simp [S, M₆, case2Step6Matrix, eRow, eCol]
    · rfl
    · simp only [S, Matrix.of_apply, eRow, eCol, Equiv.coe_fn_mk, M₆, case2Step6Matrix,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : k = k'
      · subst h; simp
      · have hne : (⟨k.1 + 1, by omega⟩ : Fin (s₂ - 1)) ≠ ⟨k'.1 + 1, by omega⟩ :=
          fun heq ↦ h (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
        have hsne : (Sum.inr k : τ) ≠ Sum.inr k' := fun heq ↦ h (Sum.inr.inj heq)
        simp [hne, hsne]
  let L : Matrix κ₂ κ₂ ℤ :=
    Matrix.fromBlocks 1
      (Matrix.of fun (i : Fin 2) (x : τ) ↦ match i, x with | 1, Sum.inl _ => 1 | _, _ => 0) 0 1
  let R : Matrix κ₂ κ₂ ℤ :=
    Matrix.fromBlocks 1 0
      (Matrix.of fun (x : τ) (j : Fin 2) ↦
        match x, j with | Sum.inl _, 0 => 1 | Sum.inr _, 1 => 1 | _, _ => 0) 1
  have hL : IsUnit L.det := by dsimp only [L]; rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hR : IsUnit R.det := by dsimp only [R]; rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hs₁_cast : ((s₁ - 2 : ℕ) : ℤ) = (s₁ : ℤ) - 2 := by omega
  have hLSR : L * S * R =
      Matrix.fromBlocks ((2 : ℤ) • !![-zCoeff p s₁ s₂, -yCoeff p s₂; (s₁ : ℤ), 2]) 0 0
        ((-2 : ℤ) • 1) := by
    rw [hS_blk]; dsimp only [L, R]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    have h11 : !![-2 * zCoeff p s₁ s₂, -2 * yCoeff p s₂; (4 : ℤ), 4] +
        Matrix.of (fun (i : Fin 2) (x : τ) ↦ match i, x with | 1, Sum.inl _ => (1 : ℤ) | _, _ => 0)
          * Matrix.of (fun (x : τ) (j : Fin 2) ↦
              match x, j with | Sum.inl _, 0 => (2 : ℤ) | Sum.inr _, 1 => 2 | _, _ => 0) =
        (2 : ℤ) • !![-zCoeff p s₁ s₂, -yCoeff p s₂; (s₁ : ℤ), 2] := by
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      fin_cases i <;> fin_cases j
      · simp
      · simp
      · simp [hs₁_cast]; ring
      · simp
    have h12 : Matrix.of (fun (i : Fin 2) (x : τ) ↦
          match i, x with | 1, Sum.inl _ => (2 : ℤ) | _, _ => 0) +
        Matrix.of (fun (i : Fin 2) (x : τ) ↦ match i, x with | 1, Sum.inl _ => (1 : ℤ) | _, _ => 0)
          * ((-2 : ℤ) • (1 : Matrix τ τ ℤ)) = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one]
      ext i (t | k) <;> fin_cases i <;> simp
    rw [h11, h12, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.smul_mul,
      Matrix.one_mul]
    ext (i | (t | k)) (j | (t' | k'))
    · simp
    · simp
    · simp
    · fin_cases j <;> simp
    · simp
    · simp
    · fin_cases j <;> simp
    · simp
    · simp
  let eTau : τ ≃ Fin (s₁ + s₂ - 4) :=
    finSumFinEquiv.trans
      (Fin.castOrderIso (show (s₁ - 2) + (s₂ - 2) = s₁ + s₂ - 4 by omega)).toEquiv
  exact (intCokernelCase2Step6 (by omega) (by omega) hp3).trans <|
    (intCokernelPivotElim eRow eCol M₆ hpiv).trans <|
      (Matrix.intCokernelEquivOfUnitMul hL hR).symm.trans <|
        (intCokernelCongr hLSR).trans <|
          (intCokernelFromBlocksZero _ _).trans <|
            ((AddEquiv.refl _).prodCongr
              ((intCokernelTwoSmulOne (by decide)).trans (piCongrLeftAddEquiv eTau))).trans
              AddEquiv.prodComm

/-- Cokernel isomorphism
$\mathbb{Z}^{s_1 + s_2} / \mathrm{im}(M') \cong \mathbb{Z}_2^{s_1 + s_2 - 3} \oplus
\mathbb{Z}_{2 a(p, s_1, s_2)}$ when $p \not\equiv 1 \pmod 3$, $s_1$ is odd, $2 \le s_1$, and
$2 \le s_2$. -/
theorem intCokernel_leafRelMatrix_odd_left_two_le_right {p s₁ s₂ : ℕ} (hp : 1 ≤ p)
    (hp3 : p % 3 ≠ 1) (hs₁_odd : Odd s₁) (hs₁2 : 2 ≤ s₁) (hs₂2 : 2 ≤ s₂) :
    Nonempty (Matrix.intCokernel (leafRelMatrix p s₁ s₂) ≃+
      (Fin (s₁ + s₂ - 3) → ZMod 2) × ZMod (2 * aParam p s₁ s₂)) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    (2 : ℤ) • !![-zCoeff p s₁ s₂, -yCoeff p s₂; (s₁ : ℤ), 2]
  have hdet : A.det.natAbs = 2 * (2 * aParam p s₁ s₂) := by
    have hd : A.det = -(4 * (aParam p s₁ s₂ : ℤ)) := by
      rw [← two_mul_zCoeff_sub_mul_yCoeff hp (by omega) (by omega)]
      simp only [A, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]; ring
    rw [hd, Int.natAbs_neg,
      show (4 * (aParam p s₁ s₂ : ℤ)) = ((2 * (2 * aParam p s₁ s₂) : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
  have hdvd : ∀ c : ℤ, (∀ i j, c ∣ A i j) ↔ c ∣ (2 : ℤ) := fun c ↦ by
    refine ⟨fun h ↦ ?_, fun hc i j ↦ hc.trans ?_⟩
    · obtain ⟨u, hu⟩ := hs₁_odd
      have h10 : c ∣ 2 * (2 * (u : ℤ) + 1) := by
        simpa [A, hu, Nat.cast_add, Nat.cast_mul] using h 1 0
      have h11 : c ∣ 4 := h 1 1
      simpa [show 2 * (2 * (u : ℤ) + 1) - (u : ℤ) * 4 = 2 by ring] using
        dvd_sub h10 (dvd_mul_of_dvd_right h11 (u : ℤ))
    · fin_cases i <;> fin_cases j
      · exact ⟨-zCoeff p s₁ s₂, by simp [A]⟩
      · exact ⟨-yCoeff p s₂, by simp [A]⟩
      · exact ⟨(s₁ : ℤ), by simp [A]⟩
      · exact ⟨2, by simp [A]⟩
  obtain ⟨eA⟩ := intCokernel_fin2_of_content (by decide)
    (Nat.mul_pos (by decide) (aParam_pos hp (by omega) (by omega))) ⟨_, rfl⟩ hdet hdvd
  let eAssoc : ((Fin (s₁ + s₂ - 4) → ZMod 2) × ZMod 2) × ZMod (2 * aParam p s₁ s₂) ≃+
      (Fin (s₁ + s₂ - 4) → ZMod 2) × (ZMod 2 × ZMod (2 * aParam p s₁ s₂)) :=
    { toEquiv := Equiv.prodAssoc _ _ _
      map_add' := fun _ _ ↦ rfl }
  let eHead : (Fin (s₁ + s₂ - 4) → ZMod 2) × (ZMod 2 × ZMod (2 * aParam p s₁ s₂)) ≃+
      (Fin (s₁ + s₂ - 3) → ZMod 2) × ZMod (2 * aParam p s₁ s₂) :=
    eAssoc.symm.trans
      (((AddEquiv.prodComm.trans (zmodTwoProdPiEquiv (s₁ + s₂ - 4))).trans
        (piCongrLeftAddEquiv (Fin.castOrderIso (by omega)).toEquiv)).prodCongr
          (AddEquiv.refl _))
  exact ⟨(intCokernelCase2TwoLe hs₁2 hs₂2 hp3).trans (((AddEquiv.refl _).prodCongr eA).trans eHead)⟩

/-- Cokernel isomorphism
$\mathbb{Z}^{s_1 + s_2} / \mathrm{im}(M') \cong \mathbb{Z}_2^{s_1 + s_2 - 4} \oplus
\mathbb{Z}_4 \oplus \mathbb{Z}_{a(p, s_1, s_2)}$ when $p \not\equiv 1 \pmod 3$ and both $s_1, s_2$
are even ($1 \le p$, $1 \le s_1$, $1 \le s_2$). -/
theorem intCokernel_leafRelMatrix_even_even {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (hp3 : p % 3 ≠ 1) (hs₁_even : Even s₁) (hs₂_even : Even s₂) :
    Nonempty (Matrix.intCokernel (leafRelMatrix p s₁ s₂) ≃+
      (Fin (s₁ + s₂ - 4) → ZMod 2) × ZMod 4 × ZMod (aParam p s₁ s₂)) := by
  obtain ⟨u, rfl⟩ := hs₁_even
  obtain ⟨v, rfl⟩ := hs₂_even
  have hs₁2 : 2 ≤ u + u := by omega
  have hs₂2 : 2 ≤ v + v := by omega
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    (2 : ℤ) • !![-zCoeff p (u + u) (v + v), -yCoeff p (v + v); ((u + u : ℕ) : ℤ), 2]
  have h4_dvd_a : 4 ∣ aParam p (u + u) (v + v) := by
    rw [← Int.ofNat_dvd, aParam_int_eq_fib_comb hp hs₁ hs₂]
    refine ⟨(2 * (u : ℤ) + 2 * v + (u : ℤ) * v + 4) * Int.fib (2 * (p : ℤ) - 2) -
      ((u : ℤ) + v + 4) * Int.fib (2 * (p : ℤ) - 4) + Int.fib (2 * (p : ℤ) - 6), ?_⟩
    push_cast; ring
  have hdet : A.det.natAbs = 4 * aParam p (u + u) (v + v) := by
    have hd : A.det = -(4 * (aParam p (u + u) (v + v) : ℤ)) := by
      rw [← two_mul_zCoeff_sub_mul_yCoeff hp hs₁ hs₂]
      simp only [A, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]; ring
    rw [hd, Int.natAbs_neg,
      show (4 * (aParam p (u + u) (v + v) : ℤ)) =
        ((4 * aParam p (u + u) (v + v) : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast]
  have hz_even : (2 : ℤ) ∣ -zCoeff p (u + u) (v + v) := by
    rw [zCoeff, dCoeff_def, eCoeff_def, fCoeff_def]
    refine ⟨-((4 * (u : ℤ) + 2 * (u : ℤ) * v + 4 + 2 * (v : ℤ)) * Int.fib (2 * (p : ℤ) - 2) -
      (2 * (u : ℤ) + (v : ℤ) + 4) * Int.fib (2 * (p : ℤ) - 4) + Int.fib (2 * (p : ℤ) - 6)), ?_⟩
    push_cast; ring
  have hy_even : (2 : ℤ) ∣ -yCoeff p (v + v) := by
    rw [yCoeff, fCoeff_def, gCoeff_def, hCoeff_def]
    refine ⟨-(((v : ℤ) + 2) * Int.fib (2 * (p : ℤ) - 2) - Int.fib (2 * (p : ℤ) - 4)), ?_⟩
    push_cast; ring
  have hdvd : ∀ c : ℤ, (∀ i j, c ∣ A i j) ↔ c ∣ (4 : ℤ) := fun c ↦ by
    refine ⟨fun h ↦ h 1 1, fun hc i j ↦ hc.trans ?_⟩
    fin_cases i <;> fin_cases j
    · obtain ⟨w, hw⟩ := hz_even; exact ⟨w, by simp [A, hw]; ring⟩
    · obtain ⟨w, hw⟩ := hy_even; exact ⟨w, by simp [A, hw]; ring⟩
    · exact ⟨u, by simp [A]; ring⟩
    · exact ⟨1, by simp [A]⟩
  obtain ⟨eA⟩ := intCokernel_fin2_of_content (by decide) (aParam_pos hp hs₁ hs₂) h4_dvd_a hdet hdvd
  exact ⟨(intCokernelCase2TwoLe hs₁2 hs₂2 hp3).trans ((AddEquiv.refl _).prodCongr eA)⟩

/-! ### 2. Star Base Case $p = 1$ -/

/-- Rooted cone sandpile isomorphism
$K(\mathrm{Cone}(T(1, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 2} \oplus
\mathbb{Z}_{a(1, s_1, s_2)}$ for the $p = 1$ star tree with $1 \le s_1$ and $1 \le s_2$. -/
theorem coneSandpileGroup_biCoconutTree_one {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    Nonempty (coneSandpileGroup (biCoconutTree 1 s₁ s₂) ≃+
      (Fin (s₁ + s₂ - 2) → ZMod 2) × ZMod (aParam 1 s₁ s₂)) := by
  let m := s₁ + s₂
  have hm2 : 2 ≤ m := by omega
  let eStar : Unit ⊕ Fin m ≃ BiCoconutVert 1 s₁ s₂ :=
    Equiv.sumCongr ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ (Fin.eq_zero i).symm⟩
      finSumFinEquiv.symm
  have hdeg_center : (biCoconutTree 1 s₁ s₂).degree (biCoconutPath 0) = m := by
    have hnb : (biCoconutTree 1 s₁ s₂).neighborFinset (biCoconutPath 0) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w; rw [SimpleGraph.mem_neighborFinset]
      rcases w with ⟨i, hi⟩ | (j | k)
      · have hi0 : i = 0 := by omega
        subst hi0
        change (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath 0) (biCoconutPath 0) ↔ _
        rw [biCoconutTree_adj_path_path]; simp
      · change (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath 0) (biCoconutLeftLeaf j) ↔ _
        rw [biCoconutTree_adj_path_leftLeaf, Finset.mem_map]
        exact ⟨fun _ ↦ ⟨Sum.inl j, Finset.mem_univ _, rfl⟩, fun _ ↦ rfl⟩
      · change (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath 0) (biCoconutRightLeaf k) ↔ _
        rw [biCoconutTree_adj_path_rightLeaf, Finset.mem_map]
        exact ⟨fun _ ↦ ⟨Sum.inr k, Finset.mem_univ _, rfl⟩, fun _ ↦ rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let L₀ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℤ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (m : ℤ) + 1)
      (Matrix.replicateRow Unit (fun _ : Fin m ↦ (-1 : ℤ)))
      (Matrix.replicateCol Unit (fun _ : Fin m ↦ (-1 : ℤ)))
      ((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))
  have hsub : (coneReducedLaplacian (biCoconutTree 1 s₁ s₂)).submatrix eStar eStar = L₀ := by
    ext (⟨⟩ | t) (⟨⟩ | t')
    · change coneReducedLaplacian (biCoconutTree 1 s₁ s₂) (biCoconutPath 0) (biCoconutPath 0) = _
      rw [coneReducedLaplacian_apply_diag, hdeg_center]; rfl
    · have hadj : (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath 0) (eStar (Sum.inr t')) := by
        change (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath 0) (Sum.inr (finSumFinEquiv.symm t'))
        rcases finSumFinEquiv.symm t' with j | k
        · exact (biCoconutTree_adj_path_leftLeaf (0 : Fin 1) j).mpr rfl
        · exact (biCoconutTree_adj_path_rightLeaf (0 : Fin 1) k).mpr rfl
      exact coneReducedLaplacian_apply_of_adj _ hadj
    · have hadj : (biCoconutTree 1 s₁ s₂).Adj (eStar (Sum.inr t)) (biCoconutPath 0) := by
        change (biCoconutTree 1 s₁ s₂).Adj (Sum.inr (finSumFinEquiv.symm t)) (biCoconutPath 0)
        rcases finSumFinEquiv.symm t with j | k
        · exact (biCoconutTree_adj_leftLeaf_path j (0 : Fin 1)).mpr rfl
        · exact (biCoconutTree_adj_rightLeaf_path k (0 : Fin 1)).mpr rfl
      exact coneReducedLaplacian_apply_of_adj _ hadj
    · by_cases h : t = t'
      · subst h
        change coneReducedLaplacian _ (eStar (Sum.inr t)) (eStar (Sum.inr t)) = _
        have hleaf : IsSimpleLeaf (biCoconutTree 1 s₁ s₂) (eStar (Sum.inr t)) := by
          change IsSimpleLeaf (biCoconutTree 1 s₁ s₂) (Sum.inr (finSumFinEquiv.symm t))
          rcases finSumFinEquiv.symm t with j | k
          · exact isSimpleLeaf_biCoconutLeftLeaf le_rfl j
          · exact isSimpleLeaf_biCoconutRightLeaf le_rfl k
        rw [coneReducedLaplacian_apply_diag, (isSimpleLeaf_iff_degree_eq_one _ _).mp hleaf]
        simp only [L₀, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul]
        norm_num
      · have hne : eStar (Sum.inr t) ≠ eStar (Sum.inr t') :=
          fun heq ↦ h (Sum.inr.inj (eStar.injective heq))
        have hnadj : ¬ (biCoconutTree 1 s₁ s₂).Adj (eStar (Sum.inr t)) (eStar (Sum.inr t')) :=
          biCoconutTree_adj_inr_inr _ _
        change coneReducedLaplacian _ _ _ = _
        rw [coneReducedLaplacian_apply_of_ne_of_not_adj _ hne hnadj]
        simp only [L₀, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply]
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), smul_eq_mul, mul_zero]
  let eRow₁ : Unit ⊕ (Unit ⊕ Fin (m - 1)) ≃ Unit ⊕ Fin m :=
    { toFun
        | Sum.inl () => Sum.inr ⟨0, by omega⟩
        | Sum.inr (Sum.inl ()) => Sum.inl ()
        | Sum.inr (Sum.inr t) => Sum.inr ⟨t.1 + 1, by omega⟩
      invFun
        | Sum.inl () => Sum.inr (Sum.inl ())
        | Sum.inr i => if hi : i.1 = 0 then Sum.inl () else Sum.inr (Sum.inr ⟨i.1 - 1, by omega⟩)
      left_inv := fun | Sum.inl () => rfl | Sum.inr (Sum.inl ()) => rfl
                      | Sum.inr (Sum.inr _) => by simp
      right_inv := fun
        | Sum.inl () => rfl
        | Sum.inr i => by
          by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceDIte]
          · exact congrArg Sum.inr (Fin.ext hi.symm)
          · exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let eCol₁ : Unit ⊕ (Unit ⊕ Fin (m - 1)) ≃ Unit ⊕ Fin m :=
    Equiv.sumCongr (Equiv.refl Unit) (finSplitHead (by omega))
  have hc1_0 : eCol₁ (Sum.inl ()) = Sum.inl () := rfl
  have hc1_inl : eCol₁ (Sum.inr (Sum.inl ())) = Sum.inr ⟨0, by omega⟩ := by
    change Sum.inr (finSplitHead _ (Sum.inl ())) = Sum.inr ⟨0, by omega⟩
    rw [finSplitHead_inl]
  have hc1_inr (t : Fin (m - 1)) : eCol₁ (Sum.inr (Sum.inr t)) = Sum.inr ⟨t.1 + 1, by omega⟩ := by
    change Sum.inr (finSplitHead _ (Sum.inr t)) = Sum.inr ⟨t.1 + 1, by omega⟩
    rw [finSplitHead_inr]
  have hpiv₁ : L₀ (eRow₁ (Sum.inl ())) (eCol₁ (Sum.inl ())) = -1 := by
    change L₀ (Sum.inr ⟨0, by omega⟩) (eCol₁ (Sum.inl ())) = -1
    rw [hc1_0]; rfl
  let S₁ : Matrix (Unit ⊕ Fin (m - 1)) (Unit ⊕ Fin (m - 1)) ℤ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl (), Sum.inl () => 2 * (m : ℤ) + 1
      | Sum.inl (), Sum.inr _ => -1
      | Sum.inr _, Sum.inl () => -2
      | Sum.inr t, Sum.inr t' => if t = t' then 2 else 0
  have hS₁ : (Matrix.of fun i j : Unit ⊕ Fin (m - 1) ↦
      L₀ (eRow₁ (Sum.inr i)) (eCol₁ (Sum.inr j)) +
        L₀ (eRow₁ (Sum.inr i)) (eCol₁ (Sum.inl ())) *
          L₀ (eRow₁ (Sum.inl ())) (eCol₁ (Sum.inr j))) = S₁ := by
    ext (⟨⟩ | t) (⟨⟩ | t')
    · change L₀ (Sum.inl ()) (eCol₁ (Sum.inr (Sum.inl ()))) +
          L₀ (Sum.inl ()) (eCol₁ (Sum.inl ())) *
            L₀ (Sum.inr ⟨0, by omega⟩) (eCol₁ (Sum.inr (Sum.inl ()))) =
        2 * (m : ℤ) + 1
      rw [hc1_0, hc1_inl]
      change (-1 : ℤ) + ((m : ℤ) + 1) * 2 = 2 * (m : ℤ) + 1; ring
    · change L₀ (Sum.inl ()) (eCol₁ (Sum.inr (Sum.inr t'))) +
          L₀ (Sum.inl ()) (eCol₁ (Sum.inl ())) *
            L₀ (Sum.inr ⟨0, by omega⟩) (eCol₁ (Sum.inr (Sum.inr t'))) = -1
      rw [hc1_0, hc1_inr]
      simp only [L₀, Matrix.fromBlocks_apply₁₂, Matrix.replicateRow_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨t'.1 + 1, by omega⟩ :=
        Fin.ext_iff.not.mpr (Nat.zero_ne_add_one t'.1)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]; ring
    · change L₀ (Sum.inr ⟨t.1 + 1, by omega⟩) (eCol₁ (Sum.inr (Sum.inl ()))) +
          L₀ (Sum.inr ⟨t.1 + 1, by omega⟩) (eCol₁ (Sum.inl ())) *
            L₀ (Sum.inr ⟨0, by omega⟩) (eCol₁ (Sum.inr (Sum.inl ()))) = -2
      rw [hc1_0, hc1_inl]
      simp only [L₀, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₂₁, Matrix.replicateCol_apply]
      have hne : (⟨t.1 + 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
        Fin.ext_iff.not.mpr (Nat.add_one_ne_zero t.1)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]; simp
    · change L₀ (Sum.inr ⟨t.1 + 1, by omega⟩) (eCol₁ (Sum.inr (Sum.inr t'))) +
          L₀ (Sum.inr ⟨t.1 + 1, by omega⟩) (eCol₁ (Sum.inl ())) *
            L₀ (Sum.inr ⟨0, by omega⟩) (eCol₁ (Sum.inr (Sum.inr t'))) =
        if t = t' then (2 : ℤ) else 0
      rw [hc1_0, hc1_inr]
      simp only [L₀, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₂₁, Matrix.replicateCol_apply]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨t'.1 + 1, by omega⟩ :=
        Fin.ext_iff.not.mpr (Nat.zero_ne_add_one t'.1)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), mul_zero, mul_zero, add_zero]
      by_cases h : t = t'
      · subst h; simp
      · have hne' : (⟨t.1 + 1, by omega⟩ : Fin m) ≠ ⟨t'.1 + 1, by omega⟩ :=
          fun heq ↦ h (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
        simp [hne', h]
  have hm1 : 1 ≤ m - 1 := by omega
  let eRow₂ : Unit ⊕ (Unit ⊕ Fin (m - 2)) ≃ Unit ⊕ Fin (m - 1) :=
    Equiv.sumCongr (Equiv.refl Unit) (finSplitHead hm1)
  let eCol₂ : Unit ⊕ (Unit ⊕ Fin (m - 2)) ≃ Unit ⊕ Fin (m - 1) :=
    { toFun
        | Sum.inl () => Sum.inr ⟨0, hm1⟩
        | Sum.inr (Sum.inl ()) => Sum.inl ()
        | Sum.inr (Sum.inr t) => Sum.inr ⟨t.1 + 1, by have := t.isLt; omega⟩
      invFun
        | Sum.inl () => Sum.inr (Sum.inl ())
        | Sum.inr i =>
          if hi : i.1 = 0 then Sum.inl ()
          else Sum.inr (Sum.inr ⟨i.1 - 1, by have := i.isLt; omega⟩)
      left_inv := fun | Sum.inl () => rfl | Sum.inr (Sum.inl ()) => rfl
                      | Sum.inr (Sum.inr _) => by simp
      right_inv := fun
        | Sum.inl () => rfl
        | Sum.inr i => by
          by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceDIte]
          · exact congrArg Sum.inr (Fin.ext hi.symm)
          · exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  have hr2_0 : eRow₂ (Sum.inl ()) = Sum.inl () := rfl
  have hr2_inl : eRow₂ (Sum.inr (Sum.inl ())) = Sum.inr ⟨0, hm1⟩ := by
    change Sum.inr (finSplitHead _ (Sum.inl ())) = Sum.inr ⟨0, hm1⟩
    rw [finSplitHead_inl]
  have hr2_inr (t : Fin (m - 2)) :
      eRow₂ (Sum.inr (Sum.inr t)) =
        Sum.inr ⟨t.1 + 1, by have := t.isLt; dsimp only [m] at *; omega⟩ := by
    have ht_lt : t.1 + 1 < m - 1 := by have := t.isLt; dsimp only [m] at *; omega
    change Sum.inr (finSplitHead _ (Sum.inr t)) = Sum.inr ⟨t.1 + 1, ht_lt⟩
    rw [finSplitHead_inr]
  have hpiv₂ : S₁ (eRow₂ (Sum.inl ())) (eCol₂ (Sum.inl ())) = -1 := by
    rw [hr2_0]; rfl
  let S₂ : Matrix (Unit ⊕ Fin (m - 2)) (Unit ⊕ Fin (m - 2)) ℤ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ 4 * (m : ℤ))
      (Matrix.replicateRow Unit (fun _ : Fin (m - 2) ↦ (-2 : ℤ)))
      (Matrix.replicateCol Unit (fun _ : Fin (m - 2) ↦ (-2 : ℤ)))
      ((2 : ℤ) • (1 : Matrix (Fin (m - 2)) (Fin (m - 2)) ℤ))
  have hS₂ : (Matrix.of fun i j : Unit ⊕ Fin (m - 2) ↦
      S₁ (eRow₂ (Sum.inr i)) (eCol₂ (Sum.inr j)) +
        S₁ (eRow₂ (Sum.inr i)) (eCol₂ (Sum.inl ())) *
          S₁ (eRow₂ (Sum.inl ())) (eCol₂ (Sum.inr j))) = S₂ := by
    ext (⟨⟩ | t) (⟨⟩ | t')
    · change S₁ (eRow₂ (Sum.inr (Sum.inl ()))) (Sum.inl ()) +
          S₁ (eRow₂ (Sum.inr (Sum.inl ()))) (Sum.inr ⟨0, by omega⟩) *
            S₁ (eRow₂ (Sum.inl ())) (Sum.inl ()) = 4 * (m : ℤ)
      rw [hr2_0, hr2_inl]
      change (-2 : ℤ) + 2 * (2 * (m : ℤ) + 1) = 4 * (m : ℤ); ring
    · change S₁ (eRow₂ (Sum.inr (Sum.inl ()))) (Sum.inr ⟨t'.1 + 1, by omega⟩) +
          S₁ (eRow₂ (Sum.inr (Sum.inl ()))) (Sum.inr ⟨0, by omega⟩) *
            S₁ (eRow₂ (Sum.inl ())) (Sum.inr ⟨t'.1 + 1, by omega⟩) = -2
      rw [hr2_0, hr2_inl]
      simp only [S₁, Matrix.of_apply]
      have hne : (⟨0, by omega⟩ : Fin (m - 1)) ≠ ⟨t'.1 + 1, by omega⟩ :=
        Fin.ext_iff.not.mpr (Nat.zero_ne_add_one t'.1)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]; simp
    · change S₁ (eRow₂ (Sum.inr (Sum.inr t))) (Sum.inl ()) +
          S₁ (eRow₂ (Sum.inr (Sum.inr t))) (Sum.inr ⟨0, by omega⟩) *
            S₁ (eRow₂ (Sum.inl ())) (Sum.inl ()) = -2
      rw [hr2_0, hr2_inr]
      simp only [S₁, Matrix.of_apply]
      have hne : (⟨t.1 + 1, by omega⟩ : Fin (m - 1)) ≠ ⟨0, by omega⟩ :=
        Fin.ext_iff.not.mpr (Nat.add_one_ne_zero t.1)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]; ring
    · change S₁ (eRow₂ (Sum.inr (Sum.inr t))) (Sum.inr ⟨t'.1 + 1, by omega⟩) +
          S₁ (eRow₂ (Sum.inr (Sum.inr t))) (Sum.inr ⟨0, by omega⟩) *
            S₁ (eRow₂ (Sum.inl ())) (Sum.inr ⟨t'.1 + 1, by omega⟩) =
        S₂ (Sum.inr t) (Sum.inr t')
      rw [hr2_0, hr2_inr]
      simp only [S₁, Matrix.of_apply, S₂, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      have hne : (⟨t.1 + 1, by omega⟩ : Fin (m - 1)) ≠ ⟨0, by omega⟩ :=
        Fin.ext_iff.not.mpr (Nat.add_one_ne_zero t.1)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), zero_mul, add_zero]
      by_cases h : t = t'
      · subst h; simp
      · have hne' : (⟨t.1 + 1, by omega⟩ : Fin (m - 1)) ≠ ⟨t'.1 + 1, by omega⟩ :=
          fun heq ↦ h (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
        simp [hne', h]
  let L_end : Matrix (Unit ⊕ Fin (m - 2)) (Unit ⊕ Fin (m - 2)) ℤ :=
    Matrix.fromBlocks 1 (Matrix.replicateRow Unit (fun _ : Fin (m - 2) ↦ (1 : ℤ))) 0 1
  let R_end : Matrix (Unit ⊕ Fin (m - 2)) (Unit ⊕ Fin (m - 2)) ℤ :=
    Matrix.fromBlocks 1 0 (Matrix.replicateCol Unit (fun _ : Fin (m - 2) ↦ (1 : ℤ))) 1
  have hL_end : IsUnit L_end.det := by simp [L_end]
  have hR_end : IsUnit R_end.det := by simp [R_end]
  have ha1 : 4 * (m : ℤ) - 2 * ((m - 2 : ℕ) : ℤ) = (aParam 1 s₁ s₂ : ℤ) := by
    have hm_cast : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have hf4 : Int.fib (-4) = -3 := by decide
    rw [hm_cast, aParam_int_eq_fib_comb le_rfl hs₁ hs₂]
    simp only [Nat.cast_one, show 2 * (1 : ℤ) - 2 = 0 by ring, show 2 * (1 : ℤ) - 4 = -2 by ring,
      show 2 * (1 : ℤ) - 6 = -4 by ring, Int.fib_zero, Int.fib_neg_two, hf4, m]
    push_cast; ring
  have hEnd : L_end * S₂ * R_end =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (aParam 1 s₁ s₂ : ℤ)) 0 0
        ((2 : ℤ) • (1 : Matrix (Fin (m - 2)) (Fin (m - 2)) ℤ)) := by
    dsimp only [L_end, R_end, S₂]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    have h12 : Matrix.replicateRow Unit (fun _ : Fin (m - 2) ↦ (-2 : ℤ)) +
        Matrix.replicateRow Unit (fun _ : Fin (m - 2) ↦ (1 : ℤ)) *
          ((2 : ℤ) • (1 : Matrix (Fin (m - 2)) (Fin (m - 2)) ℤ)) = 0 := by
      ext ⟨⟩ t
      simp only [Matrix.add_apply, Matrix.replicateRow_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
      ring
    rw [h12, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext (⟨⟩ | t) (⟨⟩ | t')
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        Matrix.replicateRow_apply, Matrix.replicateCol_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← ha1]
      ring
    · simp
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.replicateCol_apply,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
      ring
    · by_cases h : t = t' <;> simp [h]
  let eHead : Matrix.intCokernel (Matrix.of fun _ _ : Unit ↦ (aParam 1 s₁ s₂ : ℤ)) ≃+
      ZMod (aParam 1 s₁ s₂) :=
    (intCokernelCongr (by ext ⟨⟩ ⟨⟩; simp :
      (Matrix.of fun _ _ : Unit ↦ (aParam 1 s₁ s₂ : ℤ)) =
        Matrix.diagonal (fun _ : Unit ↦ (aParam 1 s₁ s₂ : ℤ)))).trans <|
      (intCokernelDiagonalEquiv _).trans
        ((AddEquiv.piUnique _).trans (zmodCongr (Int.natAbs_natCast _)))
  exact ⟨(Matrix.intCokernelEquivSubmatrix eStar _).symm.trans <|
    (intCokernelCongr hsub).trans <|
      (intCokernelPivotElim eRow₁ eCol₁ L₀ hpiv₁).trans <|
        (intCokernelCongr hS₁).trans <|
          (intCokernelPivotElim eRow₂ eCol₂ S₁ hpiv₂).trans <|
            (intCokernelCongr hS₂).trans <|
              (Matrix.intCokernelEquivOfUnitMul hL_end hR_end).symm.trans <|
                (intCokernelCongr hEnd).trans <|
                  (intCokernelFromBlocksZero _ _).trans <|
                    (eHead.prodCongr (intCokernelTwoSmulOne (by decide))).trans AddEquiv.prodComm⟩

/-! ### 3. Main Classification Theorem for Bi-Coconut Tree Cones -/

/-- For $2 \le p$, $1 \le s_1$, and $1 \le s_2$, the surjective homomorphism `leafCokernelSurj` is
a bijection, hence an `AddEquiv` between `Matrix.intCokernel (leafRelMatrix p s₁ s₂)` and
`coneSandpileGroup (biCoconutTree p s₁ s₂)`. -/
noncomputable def intCokernelLeafRelMatrixEquivConeSandpileGroup
    {p s₁ s₂ : ℕ} (hp : 2 ≤ p) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    Matrix.intCokernel (leafRelMatrix p s₁ s₂) ≃+ coneSandpileGroup (biCoconutTree p s₁ s₂) :=
  AddEquiv.ofBijective (leafCokernelSurj s₁ hp hs₂) (by
    have hcard : Nat.card (Matrix.intCokernel (leafRelMatrix p s₁ s₂)) =
        Nat.card (coneSandpileGroup (biCoconutTree p s₁ s₂)) := by
      rw [natCard_intCokernel_leafRelMatrix (by omega) hs₁ hs₂,
        natCard_coneSandpileGroup_biCoconutTree (by omega) hs₁ hs₂]
    have _ : Finite (Matrix.intCokernel (leafRelMatrix p s₁ s₂)) :=
      Nat.finite_of_card_ne_zero (by
        rw [natCard_intCokernel_leafRelMatrix (by omega) hs₁ hs₂]
        exact (tCount_pos (by omega) s₁ s₂).ne')
    have _ : Finite (coneSandpileGroup (biCoconutTree p s₁ s₂)) :=
      Nat.finite_of_card_ne_zero (by
        rw [natCard_coneSandpileGroup_biCoconutTree (by omega) hs₁ hs₂]
        exact (tCount_pos (by omega) s₁ s₂).ne')
    exact (Nat.bijective_iff_surjective_and_card (leafCokernelSurj s₁ hp hs₂)).mpr
      ⟨leafCokernelSurj_surjective hp hs₁ hs₂, hcard⟩)

private noncomputable def coneSandpileGroupEquivIntCokernelLeaf {p s₁ s₂ : ℕ} (hp : 2 ≤ p)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
      Matrix.intCokernel (leafRelMatrix p s₁ s₂) :=
  (coneSandpileGroupEquivSandpileGroup _).symm.trans
    (intCokernelLeafRelMatrixEquivConeSandpileGroup hp hs₁ hs₂).symm

/-- Bi-coconut sandpile group for $p \equiv 1 \pmod 3$:
$K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 2} \oplus
\mathbb{Z}_{a(p, s_1, s_2)}$. -/
theorem biCoconut_sandpile_group_mod_three_eq_one {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (hp3 : p % 3 = 1) :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
      (Fin (s₁ + s₂ - 2) → ZMod 2) × ZMod (aParam p s₁ s₂)) := by
  by_cases hp1 : p = 1
  · subst hp1
    obtain ⟨e⟩ := coneSandpileGroup_biCoconutTree_one hs₁ hs₂
    exact ⟨(coneSandpileGroupEquivSandpileGroup _).symm.trans e⟩
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨e⟩ := intCokernel_leafRelMatrix_mod_three_eq_one hp hs₁ hs₂ hp3
    exact ⟨(coneSandpileGroupEquivIntCokernelLeaf hp2 hs₁ hs₂).trans e⟩

/-- Path-specialization $(s_1, s_2) = (1, 1)$ (so $T(p, 1, 1) \cong P_{p + 2}$):
$K(\mathrm{Cone}(T(p, 1, 1))) \cong \mathbb{Z}_{a(p, 1, 1)}$ for all $p \ge 1$. -/
theorem biCoconut_sandpile_group_one_one {p : ℕ} (hp : 1 ≤ p) :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p 1 1)) ≃+
      ZMod (aParam p 1 1)) := by
  by_cases hp1 : p = 1
  · subst hp1
    obtain ⟨e⟩ := coneSandpileGroup_biCoconutTree_one le_rfl le_rfl
    have e0 : (Fin (1 + 1 - 2) → ZMod 2) × ZMod (aParam 1 1 1) ≃+ ZMod (aParam 1 1 1) :=
      { toFun := fun q ↦ q.2
        invFun := fun z ↦ (fun i ↦ i.elim0, z)
        left_inv := fun q ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨(coneSandpileGroupEquivSandpileGroup _).symm.trans (e.trans e0)⟩
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨e⟩ := intCokernel_leafRelMatrix_one_one hp
    exact ⟨(coneSandpileGroupEquivIntCokernelLeaf hp2 le_rfl le_rfl).trans e⟩

/-- Bi-coconut sandpile group when $p \not\equiv 1 \pmod 3$, $s_1 + s_2$ is odd, and
$2 \le s_1 + s_2$ (automatically $3 \le s_1 + s_2$):
$K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 3} \oplus
\mathbb{Z}_{2 a(p, s_1, s_2)}$. -/
theorem biCoconut_sandpile_group_odd_sum {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (hp3 : p % 3 ≠ 1) (hodd : Odd (s₁ + s₂)) :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
      (Fin (s₁ + s₂ - 3) → ZMod 2) × ZMod (2 * aParam p s₁ s₂)) := by
  have hp2 : 2 ≤ p := by omega
  rcases Nat.even_or_odd s₁ with hs₁_even | hs₁_odd
  · have hs₂_odd : Odd s₂ := by
      rcases Nat.even_or_odd s₂ with hs₂_even | hs₂_odd
      · exact absurd (hs₁_even.add hs₂_even) (Nat.not_even_iff_odd.mpr hodd)
      · exact hs₂_odd
    let iso : SimpleGraph.coneGraph (biCoconutTree p s₁ s₂) ≃g
        SimpleGraph.coneGraph (biCoconutTree p s₂ s₁) :=
      coneGraphIso (biCoconutTreeSymmIso p s₁ s₂)
    have hsw : s₂ + s₁ - 3 = s₁ + s₂ - 3 := by omega
    have ha : aParam p s₂ s₁ = aParam p s₁ s₂ := aParam_symm p s₂ s₁
    rcases eq_or_ne s₁ 1 with hs₁_eq | hs₁_ne
    · exact absurd hs₁_even (hs₁_eq ▸ by decide)
    · have hs₁2 : 2 ≤ s₁ := by omega
      rcases eq_or_ne s₂ 1 with hs₂_eq | hs₂_ne
      · subst hs₂_eq
        obtain ⟨e⟩ := intCokernel_leafRelMatrix_right_one hp hs₁2 hp3
        have hsw' : s₁ - 2 = s₁ + 1 - 3 := by omega
        exact ⟨(coneSandpileGroupEquivIntCokernelLeaf hp2 hs₁ le_rfl).trans <|
          e.trans ((piCongrLeftAddEquiv (Fin.castOrderIso hsw').toEquiv).prodCongr
            (AddEquiv.refl _))⟩
      · have hs₂2 : 2 ≤ s₂ := by omega
        obtain ⟨e⟩ := intCokernel_leafRelMatrix_odd_left_two_le_right hp hp3 hs₂_odd hs₂2 hs₁2
        exact ⟨(sandpileGroupCongrIso iso).trans <|
          (coneSandpileGroupEquivIntCokernelLeaf hp2 hs₂ hs₁).trans <|
            e.trans ((piCongrLeftAddEquiv (Fin.castOrderIso hsw).toEquiv).prodCongr
              (zmodCongr (congrArg (2 * ·) ha)))⟩
  · have hs₂_even : Even s₂ := by
      rcases Nat.even_or_odd s₂ with hs₂_even | hs₂_odd
      · exact hs₂_even
      · exact absurd (hs₁_odd.add_odd hs₂_odd) (Nat.not_even_iff_odd.mpr hodd)
    rcases eq_or_ne s₂ 1 with hs₂_eq | hs₂_ne
    · exact absurd hs₂_even (hs₂_eq ▸ by decide)
    · have hs₂2 : 2 ≤ s₂ := by omega
      rcases eq_or_ne s₁ 1 with hs₁_eq | hs₁_ne
      · subst hs₁_eq
        let iso : SimpleGraph.coneGraph (biCoconutTree p 1 s₂) ≃g
            SimpleGraph.coneGraph (biCoconutTree p s₂ 1) :=
          coneGraphIso (biCoconutTreeSymmIso p 1 s₂)
        obtain ⟨e⟩ := intCokernel_leafRelMatrix_right_one hp hs₂2 hp3
        have hsw : s₂ - 2 = 1 + s₂ - 3 := by omega
        have ha : aParam p s₂ 1 = aParam p 1 s₂ := aParam_symm p s₂ 1
        exact ⟨(sandpileGroupCongrIso iso).trans <|
          (coneSandpileGroupEquivIntCokernelLeaf hp2 hs₂ le_rfl).trans <|
            e.trans ((piCongrLeftAddEquiv (Fin.castOrderIso hsw).toEquiv).prodCongr
              (zmodCongr (congrArg (2 * ·) ha)))⟩
      · have hs₁2 : 2 ≤ s₁ := by omega
        obtain ⟨e⟩ := intCokernel_leafRelMatrix_odd_left_two_le_right hp hp3 hs₁_odd hs₁2 hs₂2
        exact ⟨(coneSandpileGroupEquivIntCokernelLeaf hp2 hs₁ hs₂).trans e⟩

/-- Bi-coconut sandpile group when $p \not\equiv 1 \pmod 3$, $s_1, s_2$ are both odd, and
$3 \le s_1 + s_2$ (without loss of generality $s_1 \ge 2$ or $s_2 \ge 2$):
$K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 3} \oplus
\mathbb{Z}_{2 a(p, s_1, s_2)}$. -/
theorem biCoconut_sandpile_group_odd_odd {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (hp3 : p % 3 ≠ 1) (hs₁_odd : Odd s₁) (hs₂_odd : Odd s₂)
    (hsum : 3 ≤ s₁ + s₂) :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
      (Fin (s₁ + s₂ - 3) → ZMod 2) × ZMod (2 * aParam p s₁ s₂)) := by
  have hp2 : 2 ≤ p := by omega
  rcases le_or_gt 2 s₂ with hs₂2 | hs₂1
  · rcases le_or_gt 2 s₁ with hs₁2 | hs₁1
    · obtain ⟨e⟩ := intCokernel_leafRelMatrix_odd_left_two_le_right hp hp3 hs₁_odd hs₁2 hs₂2
      exact ⟨(coneSandpileGroupEquivIntCokernelLeaf hp2 hs₁ hs₂).trans e⟩
    · have hs₁_eq : s₁ = 1 := by omega
      subst hs₁_eq
      let iso : SimpleGraph.coneGraph (biCoconutTree p 1 s₂) ≃g
          SimpleGraph.coneGraph (biCoconutTree p s₂ 1) :=
        coneGraphIso (biCoconutTreeSymmIso p 1 s₂)
      have hs₂2' : 2 ≤ s₂ := by omega
      obtain ⟨e⟩ := intCokernel_leafRelMatrix_right_one hp hs₂2' hp3
      have hsw : s₂ - 2 = 1 + s₂ - 3 := by omega
      have ha : aParam p s₂ 1 = aParam p 1 s₂ := aParam_symm p s₂ 1
      exact ⟨(sandpileGroupCongrIso iso).trans <|
        (coneSandpileGroupEquivIntCokernelLeaf hp2 hs₂ le_rfl).trans <|
          e.trans ((piCongrLeftAddEquiv (Fin.castOrderIso hsw).toEquiv).prodCongr
            (zmodCongr (congrArg (2 * ·) ha)))⟩
  · have hs₂_eq : s₂ = 1 := by omega
    subst hs₂_eq
    have hs₁2 : 2 ≤ s₁ := by omega
    obtain ⟨e⟩ := intCokernel_leafRelMatrix_right_one hp hs₁2 hp3
    have hsw : s₁ - 2 = s₁ + 1 - 3 := by omega
    exact ⟨(coneSandpileGroupEquivIntCokernelLeaf hp2 hs₁ le_rfl).trans <|
      e.trans ((piCongrLeftAddEquiv (Fin.castOrderIso hsw).toEquiv).prodCongr (AddEquiv.refl _))⟩

/-- Bi-coconut sandpile group when $p \not\equiv 1 \pmod 3$ and $s_1, s_2$ are both even:
$K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 4} \oplus \mathbb{Z}_4 \oplus
\mathbb{Z}_{a(p, s_1, s_2)}$. -/
theorem biCoconut_sandpile_group_even_even {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (hp3 : p % 3 ≠ 1) (hs₁_even : Even s₁) (hs₂_even : Even s₂) :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
      (Fin (s₁ + s₂ - 4) → ZMod 2) × ZMod 4 × ZMod (aParam p s₁ s₂)) := by
  have hp2 : 2 ≤ p := by omega
  obtain ⟨e⟩ := intCokernel_leafRelMatrix_even_even hp hs₁ hs₂ hp3 hs₁_even hs₂_even
  exact ⟨(coneSandpileGroupEquivIntCokernelLeaf hp2 hs₁ hs₂).trans e⟩

/-- Complete classification of the sandpile group of the cone over a bi-coconut tree
$T(p, s_1, s_2)$ for all $p, s_1, s_2 \ge 1$. -/
theorem biCoconut_sandpile_group_classification {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    (p % 3 = 1 →
      Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
        (Fin (s₁ + s₂ - 2) → ZMod 2) × ZMod (aParam p s₁ s₂))) ∧
    (p % 3 ≠ 1 → s₁ = 1 ∧ s₂ = 1 →
      Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
        ZMod (aParam p s₁ s₂))) ∧
    (p % 3 ≠ 1 → (Odd s₁ ∨ Odd s₂) → 3 ≤ s₁ + s₂ →
      Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
        (Fin (s₁ + s₂ - 3) → ZMod 2) × ZMod (2 * aParam p s₁ s₂))) ∧
    (p % 3 ≠ 1 → Even s₁ → Even s₂ →
      Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)) ≃+
        (Fin (s₁ + s₂ - 4) → ZMod 2) × ZMod 4 × ZMod (aParam p s₁ s₂))) := by
  refine ⟨fun hp3 ↦ biCoconut_sandpile_group_mod_three_eq_one hp hs₁ hs₂ hp3, ?_, ?_, ?_⟩
  · rintro _ ⟨rfl, rfl⟩
    exact biCoconut_sandpile_group_one_one hp
  · intro hp3 hpar hsum
    rcases Nat.even_or_odd (s₁ + s₂) with hsum_even | hsum_odd
    · rcases hpar with hs₁_odd | hs₂_odd
      · have hs₂_odd : Odd s₂ := by
          rcases Nat.even_or_odd s₂ with hs₂_even | hs₂_odd
          · exact absurd hsum_even (Nat.not_even_iff_odd.mpr (hs₁_odd.add_even hs₂_even))
          · exact hs₂_odd
        exact biCoconut_sandpile_group_odd_odd hp hs₁ hs₂ hp3 hs₁_odd hs₂_odd hsum
      · have hs₁_odd : Odd s₁ := by
          rcases Nat.even_or_odd s₁ with hs₁_even | hs₁_odd
          · exact absurd hsum_even (Nat.not_even_iff_odd.mpr (hs₁_even.add_odd hs₂_odd))
          · exact hs₁_odd
        exact biCoconut_sandpile_group_odd_odd hp hs₁ hs₂ hp3 hs₁_odd hs₂_odd hsum
    · exact biCoconut_sandpile_group_odd_sum hp hs₁ hs₂ hp3 hsum_odd
  · exact fun hp3 he₁ he₂ ↦ biCoconut_sandpile_group_even_even hp hs₁ hs₂ hp3 he₁ he₂

/-- Concrete boundary witness at $(p, s_1, s_2) = (2, 1, 1)$ showing that the formal
`2 * a(2, 1, 1)` factor from the generic odd-case formula does not match the actual sandpile group
$K(\mathrm{Cone}(T(2, 1, 1))) \cong \mathbb{Z}_{21}$ (whose cardinality is $21 \ne 42$). -/
theorem biCoconut_sandpile_group_two_one_one_not_two_a :
    IsEmpty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree 2 1 1)) ≃+
      ZMod (2 * aParam 2 1 1)) := by
  refine ⟨fun e ↦ ?_⟩
  have ha : aParam 2 1 1 = 21 := by
    rw [aParam_one_one (by decide)]; decide
  have ht : tCount 2 1 1 = 21 := by
    rw [← two_pow_mul_aParam (by decide) le_rfl le_rfl, ha]; decide
  have hcard1 : Nat.card (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree 2 1 1))) = 21 := by
    rw [natCard_sandpileGroup_cone_biCoconutTree (by decide) le_rfl le_rfl, ht]
  have hcard2 : Nat.card (ZMod (2 * aParam 2 1 1)) = 42 := by rw [ha, Nat.card_zmod]
  have h := Nat.card_congr e.toEquiv
  rw [hcard1, hcard2] at h
  omega

/-- Stronger boundary witness at $(p, s_1, s_2) = (2, 1, 1)$: for every additive commutative
group $H$, $K(\mathrm{Cone}(T(2, 1, 1)))$ is not isomorphic to $H \oplus \mathbb{Z}_{2 a(2, 1, 1)}$.
-/
theorem biCoconut_sandpile_group_two_one_one_not_prod_two_a (H : Type*) [AddCommGroup H] :
    IsEmpty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree 2 1 1)) ≃+
      H × ZMod (2 * aParam 2 1 1)) := by
  refine ⟨fun e ↦ ?_⟩
  have ha : aParam 2 1 1 = 21 := by rw [aParam_one_one (by decide)]; decide
  have ht : tCount 2 1 1 = 21 := by rw [← two_pow_mul_aParam (by decide) le_rfl le_rfl, ha]; decide
  have hcard1 : Nat.card (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree 2 1 1))) = 21 := by
    rw [natCard_sandpileGroup_cone_biCoconutTree (by decide) le_rfl le_rfl, ht]
  have _ : Finite (H × ZMod (2 * aParam 2 1 1)) := Finite.of_equiv _ e.toEquiv
  have hcard := Nat.card_congr e.toEquiv
  rw [hcard1, Nat.card_prod, ha, Nat.card_zmod] at hcard
  omega

/-- Specialization of the bi-coconut sandpile classification to the cone over a coconut tree
$\mathrm{CT}(p, s) \cong T(p - 1, 1, s)$ for $2 \le p$ and $1 \le s$. -/
theorem coconut_sandpile_group_classification {p s : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) :
    (s = 1 →
      Nonempty (sandpileGroup (SimpleGraph.coneGraph (coconutTree p s)) ≃+
        ZMod (aParam (p - 1) 1 1))) ∧
    ((p - 1) % 3 = 1 →
      Nonempty (sandpileGroup (SimpleGraph.coneGraph (coconutTree p s)) ≃+
        (Fin (s - 1) → ZMod 2) × ZMod (aParam (p - 1) 1 s))) ∧
    ((p - 1) % 3 ≠ 1 → 2 ≤ s →
      Nonempty (sandpileGroup (SimpleGraph.coneGraph (coconutTree p s)) ≃+
        (Fin (s - 2) → ZMod 2) × ZMod (2 * aParam (p - 1) 1 s))) := by
  let iso := sandpileGroupCongrIso (coneGraphIso (coconutTreeIsoBiCoconutTree s hp))
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨e⟩ := biCoconut_sandpile_group_one_one (p := p - 1) (by omega)
    exact ⟨iso.trans e⟩
  · intro hp3
    obtain ⟨e⟩ := biCoconut_sandpile_group_mod_three_eq_one (by omega) le_rfl hs hp3
    have hsw : 1 + s - 2 = s - 1 := by omega
    exact ⟨iso.trans (e.trans ((piCongrLeftAddEquiv (Fin.castOrderIso hsw).toEquiv).prodCongr
      (AddEquiv.refl _)))⟩
  · intro hp3 hs2
    obtain ⟨e⟩ := (biCoconut_sandpile_group_classification (p := p - 1) (s₁ := 1) (s₂ := s)
      (by omega) le_rfl hs).2.2.1 hp3 (Or.inl ⟨0, rfl⟩) (by omega)
    have hsw : 1 + s - 3 = s - 2 := by omega
    exact ⟨iso.trans (e.trans ((piCongrLeftAddEquiv (Fin.castOrderIso hsw).toEquiv).prodCongr
      (AddEquiv.refl _)))⟩

/-- Concrete non-degenerate benchmark in the $p \equiv 1 \pmod 3$ branch:
$K(\mathrm{Cone}(T(4, 2, 2))) \cong \mathbb{Z}_2^2 \oplus \mathbb{Z}_{a(4, 2, 2)}$. -/
theorem biCoconut_sandpile_group_four_two_two :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree 4 2 2)) ≃+
      (Fin 2 → ZMod 2) × ZMod (aParam 4 2 2)) :=
  biCoconut_sandpile_group_mod_three_eq_one (by decide) (by decide) (by decide) (by decide)

/-- Concrete non-degenerate benchmark in the $p \not\equiv 1 \pmod 3$, odd-parameter branch:
$K(\mathrm{Cone}(T(2, 2, 1))) \cong \mathbb{Z}_{2 a(2, 2, 1)}$. -/
theorem biCoconut_sandpile_group_two_two_one :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree 2 2 1)) ≃+
      (Fin 0 → ZMod 2) × ZMod (2 * aParam 2 2 1)) :=
  biCoconut_sandpile_group_odd_sum (by decide) (by decide) le_rfl (by decide) (by decide)

/-- Concrete non-degenerate benchmark in the $p \not\equiv 1 \pmod 3$, even-even branch:
$K(\mathrm{Cone}(T(2, 2, 2))) \cong \mathbb{Z}_4 \oplus \mathbb{Z}_{a(2, 2, 2)}$. -/
theorem biCoconut_sandpile_group_two_two_two :
    Nonempty (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree 2 2 2)) ≃+
      (Fin 0 → ZMod 2) × ZMod 4 × ZMod (aParam 2 2 2)) :=
  biCoconut_sandpile_group_even_even (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end Papers.arxiv_2602_18621
