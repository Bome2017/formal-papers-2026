module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29422.Defs
public import PaperLib.Analysis.BanachLocalTheory.MaximalProjection
import PaperLib.Analysis.BanachLocalTheory.ChalmersLewicki
import PaperLib.Analysis.BanachLocalTheory.WeightedSeidel
import PaperLib.Analysis.Matrix.MetricProjection
import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
import Mathlib.Tactic.FinCases

/-!
# Nonexistence of Maximal Real ETFs in `ℝ^4` and Basso's Theorem `λ_ℝ(4, 6) = 5/3`

This module proves two finite-dimensional results used in the proof of Theorem 3.1 of
Deregowska and Lewandowska's paper *From Sidelnikov-Welch bounds to projection constants*
(`arXiv:2609.29422`), under standard Lean axioms:

- `Papers.arxiv_2609_29422.not_hasMaximalRealETF_four`: there is no maximal real
  equiangular tight frame of `10` vectors in `ℝ^4` (Neumann's integrality obstruction).
- `Papers.arxiv_2609_29422.maxRelProjConst_real_four_six`: Basso's exact formula
  `NormedSpace.maxRelProjConst 4 6 = 5 / 3`, proved via an explicit `6 × 4` Stiefel witness
  for the lower bound and exact rational sum-of-squares dual certificates across all `16`
  Seidel switching classes of `6 × 6` sign matrices for the upper bound.
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace Matrix

/-! ### Part 1: Nonexistence of a maximal real ETF in `ℝ^4` -/

/-- There is no maximal real equiangular tight frame in `ℝ^4` (`10` equiangular unit vectors). -/
theorem not_hasMaximalRealETF_four : ¬ HasMaximalRealETF 4 := by
  rw [hasMaximalRealETF_iff, hasETF_iff, maximalETFCountReal_apply]
  change ¬ ∃ (Φ : Matrix (Fin 4) (Fin 10) ℝ) (A a : ℝ), Matrix.IsETF Φ A 1 a
  rintro ⟨Φ, A, a, hETF⟩
  have hA_eq : A = 5 / 2 := by
    have hcard := hETF.card_mul_bound_eq_card_mul_sq_norm
    simp only [Fintype.card_fin] at hcard
    norm_num at hcard
    linarith
  have ha_sq : a ^ 2 = 1 / 6 := by
    have hcoh := hETF.coherence_sq_eq (by decide : 1 < Fintype.card (Fin 10))
    simp only [Fintype.card_fin] at hcoh
    norm_num at hcoh
    exact hcoh
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0] at ha_sq
    norm_num at ha_sq
  let G : Matrix (Fin 10) (Fin 10) ℝ := Φᴴ * Φ
  have hG_sq : G * G = A • G := hETF.isTightFrameMatrix.gram_mul_self
  have hG_diag (i : Fin 10) : G i i = 1 := by
    change (Φᴴ * Φ) i i = 1
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, real_inner_self_eq_norm_sq]
    exact hETF.isEquiangular.norm_frameCol_sq i
  have hG_off {i j : Fin 10} (hij : i ≠ j) : |G i j| = a := by
    change |(Φᴴ * Φ) i j| = a
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, ← Real.norm_eq_abs]
    exact hETF.isEquiangular.norm_inner_frameCol_of_ne hij
  let S : Matrix (Fin 10) (Fin 10) ℤ :=
    Matrix.of fun i j ↦ if i = j then 0 else if 0 ≤ G i j then 1 else -1
  let T : Matrix (Fin 10) (Fin 10) ℝ := S.map Int.cast
  have hG_decomp : G = (1 : Matrix (Fin 10) (Fin 10) ℝ) + a • T := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      T, Matrix.map_apply, S, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp [hG_diag i]
    · simp only [hij, ↓reduceIte, zero_add]
      have habs := hG_off hij
      split_ifs with hnn
      · rw [abs_of_nonneg hnn] at habs
        simp [habs]
      · have hlt : G i j < 0 := not_le.mp hnn
        have hneg : -G i j = a := by rw [← abs_of_neg hlt, habs]
        push_cast
        linarith
  have h01 : ((0 : Fin 10) ≠ (1 : Fin 10)) := by decide
  have hS01_sq : (S 0 1 : ℝ) ^ 2 = 1 := by
    simp only [S, Matrix.of_apply, h01, ↓reduceIte]
    split_ifs <;> norm_num
  have hTT01 : (T * T) 0 1 = ((S * S) 0 1 : ℝ) := by
    simp only [Matrix.mul_apply, T, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  have hGG01 : (G * G) 0 1 = (A • G) 0 1 := congrFun (congrFun hG_sq 0) 1
  rw [hG_decomp] at hGG01
  have hLHS :
      (((1 : Matrix (Fin 10) (Fin 10) ℝ) + a • T) *
        ((1 : Matrix (Fin 10) (Fin 10) ℝ) + a • T)) 0 1 =
        2 * a * (S 0 1 : ℝ) + a ^ 2 * ((S * S) 0 1 : ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.one_apply,
      h01, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, hTT01, T, Matrix.map_apply]
    ring
  have hRHS : (A • ((1 : Matrix (Fin 10) (Fin 10) ℝ) + a • T)) 0 1 =
      (5 / 2) * a * (S 0 1 : ℝ) := by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, h01, ↓reduceIte,
      smul_eq_mul, zero_add, hA_eq, T, Matrix.map_apply]
    ring
  rw [hLHS, hRHS] at hGG01
  have hlin : a * ((S * S) 0 1 : ℝ) = (1 / 2) * (S 0 1 : ℝ) := by
    have : a * (a * ((S * S) 0 1 : ℝ) - (1 / 2) * (S 0 1 : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 ha_ne
    · linarith
  have hsq : (a * ((S * S) 0 1 : ℝ)) ^ 2 = ((1 / 2) * (S 0 1 : ℝ)) ^ 2 := by rw [hlin]
  have hcast : ((2 * ((S * S) 0 1) ^ 2 : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by
    push_cast
    nlinarith [ha_sq, hS01_sq, hsq]
  have hint : (2 * ((S * S) 0 1) ^ 2 : ℤ) = 3 := Int.cast_injective hcast
  omega

/-! ### Part 2: Lower bound `5 / 3 ≤ NormedSpace.maxRelProjConst 4 6` -/

private lemma five_thirds_le_maxRelProjConst_four_six :
    (5 / 3 : ℝ) ≤ NormedSpace.maxRelProjConst 4 6 := by
  let s6 : ℝ := (Real.sqrt 6)⁻¹
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs6_sq : s6 * s6 = 1 / 6 := by
    dsimp only [s6]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hs2_sq : s2 * s2 = 1 / 2 := by
    dsimp only [s2]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let U : Matrix (Fin 6) (Fin 4) ℝ := Matrix.of ![
    ![s6,  s2,   0,   0],
    ![s6,   0,  s2,   0],
    ![s6,   0,   0,  s2],
    ![s6, -s2,   0,   0],
    ![s6,   0, -s2,   0],
    ![s6,   0,   0, -s2]
  ]
  let w : Fin 6 → ℝ := fun _ ↦ s6
  have hU : U ∈ Matrix.stiefelMatrixSet (Fin 6) (Fin 4) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_six, hs6_sq, hs2_sq] <;> norm_num
  have hw : Matrix.IsFeasibleWeight w := by
    rw [Matrix.isFeasibleWeight_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [w, dotProduct, hs6_sq]
  have hval : Matrix.gramAbsSum U w = 5 / 3 := by
    rw [Matrix.gramAbsSum_def]
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, U, w, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, neg_mul, mul_neg,
      neg_neg, hs6_sq, hs2_sq]
    norm_num
  rw [← hval]
  exact Matrix.gramAbsSum_le_maxRelProjConst (by norm_num) (by norm_num) hU hw

/-! ### Part 3: Elementary PSD dual trace bound -/

private def evalTermsR : List (ℝ × (Fin 6 → ℝ)) → Fin 6 → Fin 6 → ℝ
  | [], _, _ => 0
  | (c, z) :: rest, i, j => c * z i * z j + evalTermsR rest i j

private lemma trace_rankOne_nonneg {m : ℕ} (X : Matrix (Fin 6) (Fin m) ℝ) (w : Fin 6 → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (z : Fin 6 → ℝ) :
    0 ≤ (Xᵀ * (Matrix.diagonal w * Matrix.of (fun i j ↦ c * z i * z j) *
      Matrix.diagonal w) * X).trace := by
  have hD : Matrix.diagonal w * Matrix.of (fun i j ↦ c * z i * z j) * Matrix.diagonal w =
      Matrix.of (fun i j ↦ w i * (c * z i * z j) * w j) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hD]
  have hrew :
      (Xᵀ * Matrix.of (fun i j ↦ w i * (c * z i * z j) * w j) * X).trace =
        c * ∑ a : Fin m, (∑ i : Fin 6, w i * z i * X i a) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrew]
  exact mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma trace_evalTermsR_nonneg {m : ℕ} (X : Matrix (Fin 6) (Fin m) ℝ) (w : Fin 6 → ℝ)
    (L : List (ℝ × (Fin 6 → ℝ))) (hL : ∀ p ∈ L, 0 ≤ p.1) :
    0 ≤ (Xᵀ * (Matrix.diagonal w * Matrix.of (evalTermsR L) * Matrix.diagonal w) * X).trace := by
  induction L with
  | nil =>
    have h0 : Matrix.of (evalTermsR []) = (0 : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j; rfl
    simp [h0]
  | cons p rest ih =>
    rcases p with ⟨c, z⟩
    have hc : 0 ≤ c := hL (c, z) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, 0 ≤ q.1 := fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have hsplit : Matrix.of (evalTermsR ((c, z) :: rest)) =
        Matrix.of (fun i j ↦ c * z i * z j) + Matrix.of (evalTermsR rest) := by
      ext i j; rfl
    rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    exact add_nonneg (trace_rankOne_nonneg X w hc z) (ih hrest)

private lemma trace_stiefel_add_compl {U : Matrix (Fin 6) (Fin 4) ℝ} (hU : Uᵀ * U = 1)
    (M : Matrix (Fin 6) (Fin 6) ℝ) :
    let Q : Matrix (Fin 6) (Fin 6) ℝ := 1 - U * Uᵀ
    (Uᵀ * M * U).trace + (Qᵀ * M * Q).trace = M.trace := by
  intro Q
  have hQt : Qᵀ = Q := by
    simp [Q, Matrix.transpose_sub, Matrix.transpose_mul]
  have hQsq : Q * Q = Q := by
    have hPsq : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
      calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (1 : Matrix (Fin 4) (Fin 4) ℝ) * Uᵀ := by rw [hU]
        _ = U * Uᵀ := by simp
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPsq]
    abel
  have h1 : (Uᵀ * M * U).trace = (U * Uᵀ * M).trace := by
    rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc]
  have h2 : (Qᵀ * M * Q).trace = (Q * M).trace := by
    rw [Matrix.trace_mul_comm (Qᵀ * M) Q, ← Matrix.mul_assoc, hQt, hQsq]
  rw [h1, h2, ← Matrix.trace_add, ← Matrix.add_mul]
  have hsum : U * Uᵀ + Q = 1 := by simp [Q]
  rw [hsum, Matrix.one_mul]

private lemma trace_le_five_thirds_of_cert {U : Matrix (Fin 6) (Fin 4) ℝ} (hU : Uᵀ * U = 1)
    {w : Fin 6 → ℝ} (hw : ∑ i : Fin 6, w i ^ 2 = 1)
    {A : Matrix (Fin 6) (Fin 6) ℝ} (hAdiag : ∀ i : Fin 6, A i i = 1)
    (LR LAR : List (ℝ × (Fin 6 → ℝ)))
    (hLR_nn : ∀ p ∈ LR, 0 ≤ p.1) (hLAR_nn : ∀ p ∈ LAR, 0 ≤ p.1)
    (hR_diag : ∀ i : Fin 6, evalTermsR LR i i ≤ 2 / 3)
    (hAR_eq : ∀ i j : Fin 6, A i j + evalTermsR LR i j = evalTermsR LAR i j) :
    (Uᵀ * (Matrix.diagonal w * A * Matrix.diagonal w) * U).trace ≤ 5 / 3 := by
  let R : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of (evalTermsR LR)
  let MA : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal w * A * Matrix.diagonal w
  let MR : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal w * R * Matrix.diagonal w
  let Q : Matrix (Fin 6) (Fin 6) ℝ := 1 - U * Uᵀ
  have hAR_mat : A + R = Matrix.of (evalTermsR LAR) := by
    ext i j; exact hAR_eq i j
  have hQ_AR : 0 ≤ (Qᵀ * MA * Q).trace + (Qᵀ * MR * Q).trace := by
    have hsum : MA + MR = Matrix.diagonal w * Matrix.of (evalTermsR LAR) * Matrix.diagonal w := by
      rw [← hAR_mat, Matrix.mul_add, Matrix.add_mul]
    have h0 := trace_evalTermsR_nonneg Q w LAR hLAR_nn
    rw [← hsum, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add] at h0
    exact h0
  have hU_R : 0 ≤ (Uᵀ * MR * U).trace := trace_evalTermsR_nonneg U w LR hLR_nn
  have hsplitA : (Uᵀ * MA * U).trace + (Qᵀ * MA * Q).trace = MA.trace :=
    trace_stiefel_add_compl hU MA
  have hsplitR : (Uᵀ * MR * U).trace + (Qᵀ * MR * Q).trace = MR.trace :=
    trace_stiefel_add_compl hU MR
  have htrA : MA.trace = 1 := by
    simp only [MA, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hAdiag, mul_one]
    simpa [sq] using hw
  have htrR : MR.trace ≤ 2 / 3 := by
    simp only [MR, R, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.of_apply]
    calc ∑ i : Fin 6, w i * evalTermsR LR i i * w i
        = ∑ i : Fin 6, w i ^ 2 * evalTermsR LR i i :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin 6, w i ^ 2 * (2 / 3) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hR_diag i) (sq_nonneg (w i))
      _ = (∑ i : Fin 6, w i ^ 2) * (2 / 3) := (Finset.sum_mul ..).symm
      _ = 2 / 3 := by rw [hw, one_mul]
  linarith

/-! ### Part 4: Rational dual certificates for the 16 switching classes -/

private structure RankOneTerm where
  num : Nat
  den : Nat
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int

private def RankOneTerm.vec (t : RankOneTerm) : Fin 6 → Int
  | ⟨0, _⟩ => t.v0
  | ⟨1, _⟩ => t.v1
  | ⟨2, _⟩ => t.v2
  | ⟨3, _⟩ => t.v3
  | ⟨4, _⟩ => t.v4
  | ⟨5, _⟩ => t.v5

private def evalTermsFrac : List RankOneTerm → Fin 6 → Fin 6 → Int × Nat
  | [], _, _ => (0, 1)
  | t :: rest, i, j =>
    let (rn, rd) := evalTermsFrac rest i j
    let tn : Int := (t.num : Int) * t.vec i * t.vec j
    (tn * (rd : Int) + rn * (t.den : Int), t.den * rd)

private noncomputable def pullbackTerms (p : Fin 6 → Fin 6) (s : Fin 6 → ℝ) :
    List RankOneTerm → List (ℝ × (Fin 6 → ℝ))
  | [] => []
  | t :: rest =>
    (((t.num : ℝ) / (t.den : ℝ)), fun i ↦ s i * (t.vec (p i) : ℝ)) ::
      pullbackTerms p s rest

private lemma pullbackTerms_nonneg (p : Fin 6 → Fin 6) (s : Fin 6 → ℝ) (L : List RankOneTerm) :
    ∀ q ∈ pullbackTerms p s L, 0 ≤ q.1 := by
  induction L with
  | nil => intro q hq; cases hq
  | cons t rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · positivity
    · exact ih q hmem

private lemma evalTermsFrac_den_pos (L : List RankOneTerm) (hden : ∀ t ∈ L, t.den ≠ 0)
    (i j : Fin 6) : (evalTermsFrac L i j).2 ≠ 0 := by
  induction L with
  | nil => simp [evalTermsFrac]
  | cons t rest ih =>
    simp only [evalTermsFrac]
    exact Nat.mul_ne_zero (hden t (List.mem_cons_self ..))
      (ih fun u hu ↦ hden u (List.mem_cons_of_mem _ hu))

private lemma evalTermsR_pullbackTerms (p : Fin 6 → Fin 6) (s : Fin 6 → ℝ)
    (L : List RankOneTerm) (hden : ∀ t ∈ L, t.den ≠ 0) (i j : Fin 6) :
    evalTermsR (pullbackTerms p s L) i j =
      s i * s j * (((evalTermsFrac L (p i) (p j)).1 : ℝ) /
        ((evalTermsFrac L (p i) (p j)).2 : ℝ)) := by
  induction L with
  | nil => simp [pullbackTerms, evalTermsR, evalTermsFrac]
  | cons t rest ih =>
    have ht : (t.den : ℝ) ≠ 0 := by exact_mod_cast hden t (List.mem_cons_self ..)
    have hrest_den : ∀ u ∈ rest, u.den ≠ 0 := fun u hu ↦ hden u (List.mem_cons_of_mem _ hu)
    have hrd : ((evalTermsFrac rest (p i) (p j)).2 : ℝ) ≠ 0 := by
      exact_mod_cast evalTermsFrac_den_pos rest hrest_den (p i) (p j)
    simp only [pullbackTerms, evalTermsR, evalTermsFrac]
    rw [ih hrest_den]
    push_cast
    field_simp [ht, hrd]

private def pairBitNat (a b : Nat) : Option Nat :=
  match a, b with
  | 4, 5 | 5, 4 => some 0
  | 3, 5 | 5, 3 => some 1
  | 2, 5 | 5, 2 => some 2
  | 1, 5 | 5, 1 => some 3
  | 3, 4 | 4, 3 => some 4
  | 2, 4 | 4, 2 => some 5
  | 1, 4 | 4, 1 => some 6
  | 2, 3 | 3, 2 => some 7
  | 1, 3 | 3, 1 => some 8
  | 1, 2 | 2, 1 => some 9
  | _, _ => none

private def maskBitNat (m a b : Nat) : Bool :=
  match pairBitNat a b with
  | some k => (m / 2 ^ k) % 2 == 1
  | none => false

private def pairBit (i j : Fin 6) : Option Nat :=
  pairBitNat i.val j.val

private def maskBit (m : Nat) (i j : Fin 6) : Bool :=
  maskBitNat m i.val j.val

private def maskSignZ (m : Nat) (i j : Fin 6) : Int :=
  if maskBit m i j then -1 else 1

private def canonMaskNat : Nat → Nat
  | 0 => 0 | 1 => 512 | 2 => 768 | 3 => 896 | 4 => 192 | 5 => 704 | 6 => 960 | 7 => 480
  | 8 => 992 | 9 => 424 | 10 => 1008 | 11 => 184 | 12 => 696 | 13 => 860 | 14 => 220
  | _ => 1023

private def canonMask (c : Fin 16) : Nat :=
  canonMaskNat c.val

private def canonRTerms (c : Fin 16) : List RankOneTerm :=
  match c.val with
  | 0 => []
  | 1 => [
      ⟨1, 336, -5, 14, 14, -5, -5, -5⟩,
      ⟨1, 112, 1, 0, 0, 1, 1, 1⟩
    ]
  | 2 => [
      ⟨1, 9480, -40, 79, 53, 53, -40, -40⟩,
      ⟨1, 1829640, -13, 0, 193, 35, -13, -13⟩,
      ⟨1, 2640240, -13, 0, 0, 228, -13, -13⟩,
      ⟨1, 1135440, 83, 0, 0, 0, -31, -31⟩,
      ⟨1, 517920, 0, 0, 0, 0, 52, -31⟩,
      ⟨7, 2080, 0, 0, 0, 0, 0, 1⟩
    ]
  | 3 => [
      ⟨1, 384, -9, 16, 16, 16, -9, -9⟩,
      ⟨1, 5760, 15, 0, 0, 0, -1, -1⟩,
      ⟨1, 5040, 0, 0, 0, 0, 14, -1⟩,
      ⟨13, 336, 0, 0, 0, 0, 0, 1⟩
    ]
  | 4 => [
      ⟨1, 24, -1, 4, -2, -2, 4, -1⟩,
      ⟨1, 8, -1, 0, 2, 2, 0, -1⟩
    ]
  | 5 => [
      ⟨1, 2220, -21, 37, 16, -5, 28, -21⟩,
      ⟨1, 663780, -219, 0, 558, 598, -337, -219⟩,
      ⟨1, 1154140, -87, 0, 193, 0, -11, -87⟩,
      ⟨11, 34740, 1, 0, 0, 0, 9, 1⟩,
      ⟨1, 180, 1, 0, 0, 0, 0, 1⟩
    ]
  | 6 => [
      ⟨1, 9480, -56, 79, 65, 65, 27, -56⟩,
      ⟨1, 30535080, 11, 0, -2308, -2308, 3221, 11⟩,
      ⟨1, 3218165520, -2655, 0, 8326, 5105, 0, -2655⟩,
      ⟨1, 1491020080, -885, 0, 0, 4477, 0, -885⟩,
      ⟨1, 2350962240, 4376, 0, 0, 0, 0, -101⟩,
      ⟨285, 35008, 0, 0, 0, 0, 0, 1⟩
    ]
  | 7 => [
      ⟨1, 3, 1, -1, -1, -1, -1, 1⟩
    ]
  | 8 => [
      ⟨1, 24, -3, 4, 4, 3, 3, -3⟩,
      ⟨1, 24, 1, 0, 0, -1, -1, 1⟩
    ]
  | 9 => [
      ⟨1, 9480, -33, 79, -39, 33, -60, 60⟩,
      ⟨1, 11186400, -1947, 0, 2360, 1947, 1200, -1200⟩,
      ⟨1, 828360, 0, 0, 0, 0, 117, 1⟩,
      ⟨29, 1755, 0, 0, 0, 0, 0, 1⟩,
      ⟨1, 74400, 31, 0, 0, -11, 0, 0⟩,
      ⟨7, 620, 0, 0, 0, 1, 0, 0⟩
    ]
  | 10 => [
      ⟨1, 24, -3, 4, 4, 4, 4, -3⟩,
      ⟨1, 8, 1, 0, 0, 0, 0, 1⟩
    ]
  | 11 => [
      ⟨1, 384, 0, 16, -13, -13, -13, 16⟩,
      ⟨1, 312, 13, 0, -7, -7, -7, 0⟩,
      ⟨347, 4992, 0, 0, 1, 1, 1, 0⟩
    ]
  | 12 => [
      ⟨1, 24, 4, -2, -3, -2, -2, 0⟩,
      ⟨1, 24, 0, 3, -2, -3, -3, 4⟩,
      ⟨1, 8, 0, 1, 0, -1, -1, 0⟩,
      ⟨1, 8, 0, 0, 1, 0, 0, 0⟩
    ]
  | 13 => [
      ⟨1, 6, 2, -2, -1, -1, -1, -1⟩,
      ⟨1, 2, 0, 0, 1, -1, -1, 1⟩
    ]
  | 14 => [
      ⟨1, 1000, 25, -11, -11, -11, -11, -11⟩,
      ⟨1, 126000, 0, 252, -198, -198, 77, 77⟩,
      ⟨1, 236880, 0, 0, -198, 198, 329, -319⟩,
      ⟨1, 47376, 0, 0, 36, 11, 0, 11⟩,
      ⟨1, 25200, 0, 0, 0, 25, 0, -11⟩,
      ⟨1, 50, 0, 0, 0, 0, 0, 1⟩
    ]
  | _ => [
      ⟨2, 3, 1, -1, -1, -1, -1, -1⟩
    ]

private def canonARTerms (c : Fin 16) : List RankOneTerm :=
  match c.val with
  | 0 => [
      ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
    ]
  | 1 => [
      ⟨1, 912, 19, 38, -10, 19, 19, 19⟩,
      ⟨1, 532, 19, 0, 28, 19, 19, 19⟩,
      ⟨1, 112, 1, 0, 0, 1, 1, 1⟩
    ]
  | 2 => [
      ⟨1, 23880, 80, 199, -67, -67, 80, 80⟩,
      ⟨1, 643637640, 23867, 0, 26953, 26555, 23867, 23867⟩,
      ⟨1, 86532067440, 23867, 0, 0, 53508, 23867, 23867⟩,
      ⟨1, 158607343440, 49403, 0, 0, 0, 22649, 22649⟩,
      ⟨1, 427150194720, 0, 0, 0, 0, 72052, 22649⟩,
      ⟨31567, 2882080, 0, 0, 0, 0, 0, 1⟩
    ]
  | 3 => [
      ⟨1, 960, 15, 40, -8, -8, 15, 15⟩,
      ⟨1, 640, 15, 0, 32, -8, 15, 15⟩,
      ⟨3, 128, 5, 0, 0, 8, 5, 5⟩,
      ⟨1, 2880, 15, 0, 0, 0, 7, 7⟩,
      ⟨1, 7920, 0, 0, 0, 0, 22, 7⟩,
      ⟨29, 528, 0, 0, 0, 0, 0, 1⟩
    ]
  | 4 => [
      ⟨1, 60, 5, 10, 4, 4, -2, 5⟩,
      ⟨1, 40, 5, 0, 4, 4, 8, 5⟩,
      ⟨1, 1, 0, 0, 1, -1, 0, 0⟩,
      ⟨1, 8, 1, 0, 0, 0, 0, 1⟩
    ]
  | 5 => [
      ⟨1, 5820, 39, 97, -44, 55, -32, 39⟩,
      ⟨1, 46542540, 6195, 0, 3927, 5446, 7997, 6195⟩,
      ⟨1, 50352020, 3069, 0, 6926, -4195, 0, 3069⟩,
      ⟨31, 814428340, 301, 0, 0, 1069, 0, 301⟩,
      ⟨443, 64140, 1, 0, 0, 0, 0, 1⟩
    ]
  | 6 => [
      ⟨1, 23880, 64, 199, -55, -55, -93, 64⟩,
      ⟨1, 863930640, 18047, 0, 36178, -11781, 17372, 18047⟩,
      ⟨241, 105916159920, 18047, 0, 0, 24397, 17372, 18047⟩,
      ⟨1, 446309935080, 152447, 0, 0, 0, 42921, 128050⟩,
      ⟨1, 1579350920, 0, 0, 0, 0, 753, 4921⟩,
      ⟨29, 2072, 0, 0, 0, 0, 1, 0⟩
    ]
  | 7 => [
      ⟨1, 3, 2, 1, 1, 1, 1, 2⟩,
      ⟨1, 1, 0, 1, 1, -1, -1, 0⟩
    ]
  | 8 => [
      ⟨1, 60, 3, 10, -2, -3, -3, 3⟩,
      ⟨1, 40, 3, 0, 8, -3, -3, 3⟩,
      ⟨1, 600, 25, 0, 0, 23, 23, 25⟩,
      ⟨4, 25, 0, 0, 0, 1, 1, 0⟩
    ]
  | 9 => [
      ⟨1, 23880, 87, 199, 81, -87, 60, -60⟩,
      ⟨1, 197248800, 5133, 0, 16520, -5133, -8400, 8400⟩,
      ⟨1, 50954760, 7080, 0, 0, 7080, 7197, 7081⟩,
      ⟨29, 13062555, 60, 0, 0, 60, 0, 121⟩,
      ⟨1, 100808584800, 49591, 0, 0, 949, 0, 0⟩,
      ⟨24187, 991820, 0, 0, 0, 1, 0, 0⟩
    ]
  | 10 => [
      ⟨1, 60, 3, 10, -2, -2, -2, 3⟩,
      ⟨1, 40, 3, 0, 8, -2, -2, 3⟩,
      ⟨1, 24, 3, 0, 0, 6, -2, 3⟩,
      ⟨1, 12, 3, 0, 0, 0, 4, 3⟩
    ]
  | 11 => [
      ⟨1, 960, 24, 40, 11, 11, 11, -8⟩,
      ⟨1, 640, 24, 0, 11, 11, 11, 32⟩,
      ⟨1, 199296, 8, 0, 519, -249, -249, 0⟩,
      ⟨1, 70065, 8, 0, 0, 270, -249, 0⟩,
      ⟨1, 2835, 8, 0, 0, 0, 21, 0⟩,
      ⟨1, 56, 1, 0, 0, 0, 0, 0⟩
    ]
  | 12 => [
      ⟨1, 60, 10, 4, 3, 4, 4, 6⟩,
      ⟨1, 5460, 0, -72, 91, -42, -42, 22⟩,
      ⟨1, 728, 0, -4, 0, 28, -24, 7⟩,
      ⟨1, 2856, 0, -32, 0, 0, 28, 51⟩,
      ⟨1, 357, 0, 5, 0, 0, 2, 0⟩
    ]
  | 13 => [
      ⟨1, 15, 5, 1, 2, 2, 2, 2⟩,
      ⟨2, 5, 0, 2, -1, -1, -1, -1⟩,
      ⟨1, 1, 0, 0, 1, 0, 0, -1⟩,
      ⟨1, 1, 0, 0, 0, 1, -1, 0⟩
    ]
  | 14 => [
      ⟨1, 2600, 65, 29, 29, 29, 29, 29⟩,
      ⟨1, 2199600, 0, 1692, 522, 522, -1363, -1363⟩,
      ⟨1, 4162320, 0, 0, 2214, -2204, 1363, -1363⟩,
      ⟨1, 832464, 0, 0, 0, 94, -29, 29⟩,
      ⟨1, 439920, 0, 0, 0, 0, 65, 29⟩,
      ⟨1, 130, 0, 0, 0, 0, 0, 1⟩
    ]
  | _ => [
      ⟨1, 15, 5, 1, 1, 1, 1, 1⟩,
      ⟨1, 10, 0, 4, -1, -1, -1, -1⟩,
      ⟨1, 6, 0, 0, 3, -1, -1, -1⟩,
      ⟨1, 3, 0, 0, 0, 2, -1, -1⟩,
      ⟨1, 1, 0, 0, 0, 0, 1, -1⟩
    ]

private def certChunk (b : Fin 16) : List Nat :=
  match b.val with
  | 0 => [
      716640, 289441, 358561, 196802, 367201, 205442, 240002, 242242, 368161, 206402, 240962,
      243682, 243842, 240802, 206242, 368081, 669601, 404162, 421442, 421443, 567844, 285605,
      337445, 196326, 569764, 286565, 338405, 196806, 196486, 338165, 286325, 569684, 678241,
      412802, 464164, 181925, 432962, 432963, 343205, 202086, 578404, 289445, 205126, 349685,
      349925, 205446, 289205, 578324, 654722, 656962, 544805, 403686, 550565, 409446, 567847,
      285608, 411526, 556565, 283209, 288649, 288969, 282889, 556725, 411686
    ]
  | 1 => [
      679201, 413762, 466084, 182885, 474724, 185765, 204166, 349205, 434402, 434403, 345125,
      203526, 350885, 206406, 287285, 577364, 655682, 658402, 545765, 404166, 412486, 557045,
      179529, 184969, 552485, 410886, 569767, 286568, 289449, 280489, 558165, 413606, 658562,
      655522, 403846, 545525, 557285, 412806, 185289, 179209, 558245, 413766, 185769, 176809,
      578407, 289448, 552405, 410726, 413602, 679121, 182645, 466004, 185525, 474644, 349365,
      204326, 183605, 473684, 350805, 206246, 345045, 203366, 434322, 434323
    ]
  | 2 => [
      712801, 429604, 481922, 216485, 484802, 325925, 484803, 219366, 612964, 239686, 358565,
      366965, 367205, 358325, 240006, 612884, 689282, 527525, 708802, 420966, 567845, 550567,
      461286, 337448, 480646, 317769, 608405, 357769, 358089, 608565, 317449, 480806, 692162,
      429605, 464165, 343207, 705922, 429606, 464166, 343208, 477766, 329289, 363849, 602805,
      602645, 363529, 328969, 477926, 692163, 530406, 564966, 544808, 567846, 550568, 567848,
      567850, 716651, 181932, 216492, 96332, 219372, 102092, 119372, 716571
    ]
  | 3 => [
      716644, 654406, 688006, 421449, 685126, 432969, 612971, 285612, 633766, 577931, 486249,
      338412, 492009, 349932, 368172, 243853, 669605, 678005, 712085, 668809, 674889, 706485,
      527532, 511052, 693609, 545772, 637845, 560972, 716654, 715609, 699289, 557052, 678245,
      669365, 669129, 712245, 706325, 674569, 530412, 516812, 699369, 557292, 612974, 611929,
      634965, 563852, 693529, 545532, 654726, 716564, 421129, 688166, 432649, 685286, 637772,
      612891, 679212, 658573, 491929, 349692, 486169, 338172, 634006, 577771
    ]
  | 4 => [
      713761, 431524, 482882, 217445, 492004, 238726, 237605, 366485, 486242, 327845, 486243,
      220806, 368165, 356405, 240966, 611924, 690242, 528485, 710242, 421446, 481606, 196809,
      608885, 236809, 569765, 552487, 462726, 338408, 358569, 610005, 315049, 482726, 699364,
      653446, 688966, 404169, 633286, 578411, 484809, 337452, 685606, 434409, 612491, 286572,
      474729, 350892, 367212, 226573, 652325, 677525, 712565, 651529, 692169, 544812, 637365,
      562892, 676329, 706965, 528492, 509132, 699374, 716569, 698329, 608892
    ]
  | 5 => [
      693602, 431525, 466085, 345127, 478246, 330729, 365289, 603285, 706882, 431526, 466086,
      345128, 602165, 363049, 328489, 479366, 693603, 531846, 566406, 545768, 716171, 182892,
      217452, 94412, 569766, 552488, 569768, 569770, 220812, 101132, 118412, 715611, 679205,
      667445, 669609, 713685, 578409, 558252, 492014, 612889, 705845, 674089, 531852, 515852,
      634005, 566252, 691609, 602172, 655686, 715604, 418729, 690086, 678252, 537613, 490969,
      712572, 432169, 686726, 636812, 611931, 484249, 705852, 634966, 577291
    ]
  | 6 => [
      710402, 421126, 690082, 528245, 609125, 237129, 481926, 196489, 610085, 237609, 482886,
      194089, 612967, 569685, 358568, 462566, 482722, 217205, 713681, 431444, 237365, 366645,
      491924, 238886, 235445, 368085, 490964, 240806, 327765, 486162, 220646, 486163, 712805,
      651849, 652085, 677685, 637205, 564972, 691849, 603212, 716649, 578414, 609132, 577369,
      686805, 676249, 529292, 528252, 689286, 403849, 699284, 653606, 484489, 706892, 633446,
      578331, 713772, 474649, 710413, 366972, 434329, 685846, 286332, 612331
    ]
  | 7 => [
      713765, 652329, 650165, 679125, 612969, 474734, 610092, 578329, 636725, 566412, 691369,
      602252, 685845, 674329, 531692, 515772, 690246, 401449, 698324, 655526, 712812, 473689,
      606733, 678012, 484009, 705932, 634886, 577371, 432409, 686806, 636732, 611851, 716647,
      466005, 431445, 693522, 479445, 365209, 330649, 478486, 478485, 363289, 328729, 479446,
      706962, 431446, 466006, 345048, 669608, 566246, 531686, 693523, 218252, 217212, 182652,
      716011, 220652, 101052, 118332, 715531, 569686, 552408, 569688, 569690
    ]
  | 8 => [
      716641, 434404, 486244, 230086, 491522, 226085, 243365, 354965, 492002, 330725, 365285,
      353525, 492003, 226566, 243846, 603284, 693604, 644806, 627526, 569771, 691846, 412809,
      481929, 343212, 691366, 431529, 466089, 345132, 606731, 289452, 358572, 220813, 698882,
      537125, 484486, 205449, 716002, 432966, 606005, 239689, 578405, 558247, 367209, 612885,
      474246, 349928, 312169, 491366, 658085, 666005, 689289, 550572, 709685, 654409, 631605,
      577292, 679209, 715605, 693614, 713689, 537132, 503372, 686809, 606012
    ]
  | 9 => [
      699362, 434405, 484006, 327849, 474725, 350887, 368169, 611925, 715522, 434406, 605045,
      354409, 474726, 350888, 314089, 490886, 676325, 664565, 569769, 552492, 678249, 716565,
      486254, 610009, 708725, 665449, 631125, 577772, 537612, 504332, 685849, 605052, 699363,
      537606, 710411, 185772, 577926, 557288, 226092, 88652, 578406, 558248, 226572, 89612,
      578408, 578410, 109772, 706971, 658566, 706964, 669612, 531853, 415849, 698726, 479449,
      709692, 417769, 698246, 478489, 708732, 628172, 603291, 637846, 562891
    ]
  | 10 => [
      716162, 432646, 606245, 240009, 698722, 536885, 484806, 205129, 612965, 349929, 610087,
      578325, 491526, 260329, 367208, 474086, 709925, 654729, 631445, 567852, 657845, 666165,
      688969, 611852, 713769, 676334, 698325, 679129, 606252, 634969, 520652, 536892, 491362,
      225845, 243125, 355125, 716561, 434324, 486164, 230246, 229685, 365205, 330645, 491922,
      479444, 243686, 226406, 491923, 692166, 412489, 481609, 715532, 693524, 644966, 627686,
      569691, 716652, 466009, 431449, 691606, 716173, 358332, 289212, 606571
    ]
  | 11 => [
      716645, 557289, 610089, 365294, 644405, 676245, 612972, 569689, 628085, 577932, 691605,
      665689, 685609, 605132, 537452, 504252, 713767, 474645, 490965, 368089, 434325, 699282,
      327769, 484246, 484245, 354649, 715602, 434326, 314329, 490966, 474646, 350808, 698886,
      52969, 709932, 116569, 686804, 658406, 612493, 669372, 478249, 708812, 418009, 698326,
      637766, 562971, 628092, 603211, 678248, 577766, 209612, 225852, 537446, 699283, 185532,
      710251, 226412, 89532, 578326, 558168, 109692, 706891, 578328, 578330
    ]
  | 12 => [
      716642, 432166, 486245, 345129, 492005, 350889, 368167, 577365, 698242, 535925, 486246,
      268009, 492006, 262249, 368168, 473606, 693605, 552489, 630005, 569772, 712809, 434414,
      699285, 558169, 656885, 665685, 630889, 612332, 606732, 634009, 521612, 535932, 699365,
      558249, 609129, 330734, 627125, 578412, 693525, 552409, 645365, 674325, 612492, 631129,
      633769, 606572, 536012, 521532, 679207, 473685, 491925, 350809, 486165, 345049, 716562,
      432406, 432405, 698322, 268249, 486166, 262489, 491926, 473686, 368088
    ]
  | 13 => [
      490882, 224885, 242165, 354645, 230645, 363285, 328725, 490962, 715601, 432404, 484244,
      230726, 478484, 242246, 224966, 490963, 693606, 60649, 112489, 716012, 716172, 112729,
      60889, 693526, 691604, 645446, 628166, 567291, 716653, 356412, 287292, 605131, 699366,
      54889, 710412, 115609, 115369, 710252, 55129, 699286, 685844, 656966, 612973, 667452,
      636806, 561531, 627132, 602251, 679208, 577286, 210572, 224892, 224972, 210492, 577366,
      679128, 536006, 698323, 183612, 708811, 108732, 705931, 577368, 577370
    ]
  | 14 => [
      716643, 658571, 606726, 237612, 612486, 243372, 609128, 36812, 612966, 243852, 610088,
      37772, 612968, 40652, 612970, 637851, 710406, 652332, 637844, 566413, 381289, 393049,
      716006, 657852, 383209, 392089, 715526, 656892, 645452, 706966, 516891, 511051, 716166,
      658092, 70249, 82009, 634964, 577933, 710246, 652092, 391849, 383449, 656972, 715606,
      706886, 645372, 511131, 516811, 712808, 140492, 612326, 243132, 606566, 237372, 716563,
      658411, 243692, 612886, 37692, 610008, 40572, 612888, 637771, 612890
    ]
  | _ => [
      716646, 658572, 72169, 81049, 80809, 72409, 658412, 716566, 634004, 578413, 708806,
      650172, 705926, 644412, 509691, 515851, 713768, 141452, 611846, 242172, 242252, 611926,
      141372, 713688, 605126, 235452, 715603, 656971, 39612, 611928, 636811, 611930, 716648,
      144332, 230732, 603286, 603206, 230652, 144252, 716568, 602246, 229692, 143292, 715608,
      706963, 645451, 628171, 603290, 716650, 119451, 102171, 96331, 96411, 102091, 119371,
      716570, 94971, 101131, 118411, 715610, 109771, 706970, 637850, 716655
    ]

private def checkClassCert (c : Fin 16) : Bool :=
  let cm := canonMask c
  let rL := canonRTerms c
  let arL := canonARTerms c
  rL.all (fun t ↦ t.den != 0) && arL.all (fun t ↦ t.den != 0) &&
  (List.finRange 6).all fun i ↦
    let (rn, rd) := evalTermsFrac rL i i
    decide (3 * rn ≤ 2 * (rd : Int)) &&
    (List.finRange 6).all fun j ↦
      let (rnj, rdj) := evalTermsFrac rL i j
      let (arn, ard) := evalTermsFrac arL i j
      decide ((maskSignZ cm i j * (rdj : Int) + rnj) * (ard : Int) = arn * (rdj : Int))

private theorem all_class_certs_ok :
    (List.finRange 16).all checkClassCert = true := by
  decide

private lemma canon_cert_den_R (c : Fin 16) : ∀ t ∈ canonRTerms c, t.den ≠ 0 := by
  have hc := List.all_eq_true.mp all_class_certs_ok c (List.mem_finRange c)
  have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  intro t ht
  simpa using List.all_eq_true.mp h1 t ht

private lemma canon_cert_den_AR (c : Fin 16) : ∀ t ∈ canonARTerms c, t.den ≠ 0 := by
  have hc := List.all_eq_true.mp all_class_certs_ok c (List.mem_finRange c)
  have h2 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  intro t ht
  simpa using List.all_eq_true.mp h2 t ht

private lemma canon_cert_diag (c : Fin 16) (i : Fin 6) :
    ((evalTermsFrac (canonRTerms c) i i).1 : ℝ) /
      ((evalTermsFrac (canonRTerms c) i i).2 : ℝ) ≤ 2 / 3 := by
  have hc := List.all_eq_true.mp all_class_certs_ok c (List.mem_finRange c)
  have h3 := (Bool.and_eq_true_iff.mp hc).2
  have hi := List.all_eq_true.mp h3 i (List.mem_finRange i)
  have hle : 3 * (evalTermsFrac (canonRTerms c) i i).1 ≤
      2 * ((evalTermsFrac (canonRTerms c) i i).2 : Int) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hi).1
  have hpos : (0 : ℝ) < ((evalTermsFrac (canonRTerms c) i i).2 : ℝ) := by
    have hne := evalTermsFrac_den_pos (canonRTerms c) (canon_cert_den_R c) i i
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hleR : 3 * ((evalTermsFrac (canonRTerms c) i i).1 : ℝ) ≤
      2 * ((evalTermsFrac (canonRTerms c) i i).2 : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma canon_cert_sum (c : Fin 16) (i j : Fin 6) :
    (maskSignZ (canonMask c) i j : ℝ) +
      ((evalTermsFrac (canonRTerms c) i j).1 : ℝ) /
        ((evalTermsFrac (canonRTerms c) i j).2 : ℝ) =
      ((evalTermsFrac (canonARTerms c) i j).1 : ℝ) /
        ((evalTermsFrac (canonARTerms c) i j).2 : ℝ) := by
  have hc := List.all_eq_true.mp all_class_certs_ok c (List.mem_finRange c)
  have h3 := (Bool.and_eq_true_iff.mp hc).2
  have hi := List.all_eq_true.mp h3 i (List.mem_finRange i)
  have hj := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hi).2 j (List.mem_finRange j)
  have heq :
      (maskSignZ (canonMask c) i j * ((evalTermsFrac (canonRTerms c) i j).2 : Int) +
        (evalTermsFrac (canonRTerms c) i j).1) *
        ((evalTermsFrac (canonARTerms c) i j).2 : Int) =
      (evalTermsFrac (canonARTerms c) i j).1 *
        ((evalTermsFrac (canonRTerms c) i j).2 : Int) := of_decide_eq_true hj
  have hrd : ((evalTermsFrac (canonRTerms c) i j).2 : ℝ) ≠ 0 := by
    exact_mod_cast evalTermsFrac_den_pos (canonRTerms c) (canon_cert_den_R c) i j
  have hard : ((evalTermsFrac (canonARTerms c) i j).2 : ℝ) ≠ 0 := by
    exact_mod_cast evalTermsFrac_den_pos (canonARTerms c) (canon_cert_den_AR c) i j
  have heqR :
      ((maskSignZ (canonMask c) i j : ℝ) * ((evalTermsFrac (canonRTerms c) i j).2 : ℝ) +
        ((evalTermsFrac (canonRTerms c) i j).1 : ℝ)) *
        ((evalTermsFrac (canonARTerms c) i j).2 : ℝ) =
      ((evalTermsFrac (canonARTerms c) i j).1 : ℝ) *
        ((evalTermsFrac (canonRTerms c) i j).2 : ℝ) := by exact_mod_cast heq
  field_simp [hrd, hard]
  linarith

/-! ### Part 5: Switching-class reduction for all 1,024 normalized sign matrices -/

private def decodeClass (e : Nat) : Fin 16 := ⟨e % 16, Nat.mod_lt e (by decide)⟩

private def decodePerm (e : Nat) : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨(e / 16) % 6, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨(e / 96) % 6, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => ⟨(e / 576) % 6, Nat.mod_lt _ (by decide)⟩
  | ⟨3, _⟩ => ⟨(e / 3456) % 6, Nat.mod_lt _ (by decide)⟩
  | ⟨4, _⟩ => ⟨(e / 20736) % 6, Nat.mod_lt _ (by decide)⟩
  | ⟨5, _⟩ => ⟨(e / 124416) % 6, Nat.mod_lt _ (by decide)⟩

private def checkPair (m cm : Nat) (p : Fin 6 → Fin 6) (i j : Fin 6) : Bool :=
  maskBit m i j ==
    (maskBit cm (p 0) (p i) ^^ maskBit cm (p 0) (p j) ^^ maskBit cm (p i) (p j))

private def checkEntry (m e : Nat) : Bool :=
  let cm := canonMaskNat (e % 16)
  let p0 := (e / 16) % 6
  let p1 := (e / 96) % 6
  let p2 := (e / 576) % 6
  let p3 := (e / 3456) % 6
  let p4 := (e / 20736) % 6
  let p5 := (e / 124416) % 6
  let s1 := maskBitNat cm p0 p1
  let s2 := maskBitNat cm p0 p2
  let s3 := maskBitNat cm p0 p3
  let s4 := maskBitNat cm p0 p4
  let s5 := maskBitNat cm p0 p5
  (maskBitNat m 4 5 == (s4 ^^ s5 ^^ maskBitNat cm p4 p5)) &&
  (maskBitNat m 3 5 == (s3 ^^ s5 ^^ maskBitNat cm p3 p5)) &&
  (maskBitNat m 2 5 == (s2 ^^ s5 ^^ maskBitNat cm p2 p5)) &&
  (maskBitNat m 1 5 == (s1 ^^ s5 ^^ maskBitNat cm p1 p5)) &&
  (maskBitNat m 3 4 == (s3 ^^ s4 ^^ maskBitNat cm p3 p4)) &&
  (maskBitNat m 2 4 == (s2 ^^ s4 ^^ maskBitNat cm p2 p4)) &&
  (maskBitNat m 1 4 == (s1 ^^ s4 ^^ maskBitNat cm p1 p4)) &&
  (maskBitNat m 2 3 == (s2 ^^ s3 ^^ maskBitNat cm p2 p3)) &&
  (maskBitNat m 1 3 == (s1 ^^ s3 ^^ maskBitNat cm p1 p3)) &&
  (maskBitNat m 1 2 == (s1 ^^ s2 ^^ maskBitNat cm p1 p2))

private def checkChunkList (k target : Nat) : List Nat → Bool
  | [] => k == target
  | e :: rest => checkEntry k e && checkChunkList (k + 1) target rest

private def checkChunk (b : Fin 16) : Bool :=
  checkChunkList (b.val * 64) (b.val * 64 + 64) (certChunk b)

private theorem all_chunks_ok : (List.finRange 16).all checkChunk = true := by
  decide

private lemma exists_checkEntry_of_checkChunkList {k target m : Nat} {L : List Nat}
    (h : checkChunkList k target L = true) (hkm : k ≤ m) (hm : m < target) :
    ∃ e, checkEntry m e = true := by
  induction L generalizing k with
  | nil =>
    simp only [checkChunkList, beq_iff_eq] at h
    omega
  | cons e rest ih =>
    simp only [checkChunkList, Bool.and_eq_true] at h
    by_cases heq : k = m
    · exact ⟨e, heq ▸ h.1⟩
    · exact ih h.2 (by omega)

private lemma maskBit_self (m : Nat) (i : Fin 6) : maskBit m i i = false := by
  fin_cases i <;> rfl

private lemma maskBit_zero_left (m : Nat) (j : Fin 6) : maskBit m 0 j = false := by
  fin_cases j <;> rfl

private lemma maskBit_comm (m : Nat) (i j : Fin 6) : maskBit m i j = maskBit m j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma fin6_rel_of_upper {P : Fin 6 → Fin 6 → Prop}
    (hsym : ∀ a b, P a b → P b a) (hself : ∀ a, P a a) (hzero : ∀ b, P 0 b)
    (h45 : P 4 5) (h35 : P 3 5) (h25 : P 2 5) (h15 : P 1 5) (h34 : P 3 4)
    (h24 : P 2 4) (h14 : P 1 4) (h23 : P 2 3) (h13 : P 1 3) (h12 : P 1 2)
    (i j : Fin 6) : P i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i with
  | 0 => exact hzero ⟨j, hj⟩
  | 1 => match j with
    | 0 => exact hsym 0 1 (hzero 1) | 1 => exact hself 1 | 2 => exact h12
    | 3 => exact h13 | 4 => exact h14 | 5 => exact h15 | _ + 6 => omega
  | 2 => match j with
    | 0 => exact hsym 0 2 (hzero 2) | 1 => exact hsym 1 2 h12 | 2 => exact hself 2
    | 3 => exact h23 | 4 => exact h24 | 5 => exact h25 | _ + 6 => omega
  | 3 => match j with
    | 0 => exact hsym 0 3 (hzero 3) | 1 => exact hsym 1 3 h13 | 2 => exact hsym 2 3 h23
    | 3 => exact hself 3 | 4 => exact h34 | 5 => exact h35 | _ + 6 => omega
  | 4 => match j with
    | 0 => exact hsym 0 4 (hzero 4) | 1 => exact hsym 1 4 h14 | 2 => exact hsym 2 4 h24
    | 3 => exact hsym 3 4 h34 | 4 => exact hself 4 | 5 => exact h45 | _ + 6 => omega
  | 5 => match j with
    | 0 => exact hsym 0 5 (hzero 5) | 1 => exact hsym 1 5 h15 | 2 => exact hsym 2 5 h25
    | 3 => exact hsym 3 5 h35 | 4 => exact hsym 4 5 h45 | 5 => exact hself 5 | _ + 6 => omega
  | _ + 6 => omega

private lemma checkPair_of_checkEntry {m e : Nat} (he : checkEntry m e = true) (i j : Fin 6) :
    checkPair m (canonMask (decodeClass e)) (decodePerm e) i j = true := by
  simp only [checkEntry, Bool.and_eq_true, and_assoc] at he
  let cm := canonMask (decodeClass e)
  let p := decodePerm e
  have hsym (a b : Fin 6) (hab : checkPair m cm p a b = true) :
      checkPair m cm p b a = true := by
    simp only [checkPair, beq_iff_eq] at hab ⊢
    rw [maskBit_comm m b a, hab, maskBit_comm cm (p b) (p a)]
    cases maskBit cm (p 0) (p a) <;> cases maskBit cm (p 0) (p b) <;>
      cases maskBit cm (p a) (p b) <;> rfl
  have hself (a : Fin 6) : checkPair m cm p a a = true := by
    simp only [checkPair, beq_iff_eq, maskBit_self]
    cases maskBit cm (p 0) (p a) <;> rfl
  have hzeroL (b : Fin 6) : checkPair m cm p 0 b = true := by
    simp only [checkPair, beq_iff_eq, maskBit_zero_left, maskBit_self]
    cases maskBit cm (p 0) (p b) <;> rfl
  exact fin6_rel_of_upper (P := fun a b ↦ checkPair m cm p a b = true) hsym hself hzeroL
    he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2.1 he.2.2.2.2.2.2.1
    he.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2 i j

private lemma exists_canon_pullback (m : Nat) (hm : m < 1024) :
    ∃ (c : Fin 16) (p : Fin 6 → Fin 6), ∀ i j : Fin 6,
      maskSignZ m i j =
        maskSignZ (canonMask c) (p 0) (p i) *
        maskSignZ (canonMask c) (p 0) (p j) *
        maskSignZ (canonMask c) (p i) (p j) := by
  let b : Fin 16 := ⟨m / 64, by omega⟩
  have hb : checkChunk b = true := List.all_eq_true.mp all_chunks_ok b (List.mem_finRange b)
  obtain ⟨e, he⟩ := exists_checkEntry_of_checkChunkList (m := m) hb
    (by dsimp only [b]; omega) (by dsimp only [b]; omega)
  refine ⟨decodeClass e, decodePerm e, fun i j ↦ ?_⟩
  have hcp := checkPair_of_checkEntry he i j
  simp only [checkPair, beq_iff_eq] at hcp
  simp only [maskSignZ, hcp]
  cases maskBit (canonMask (decodeClass e)) (decodePerm e 0) (decodePerm e i) <;>
    cases maskBit (canonMask (decodeClass e)) (decodePerm e 0) (decodePerm e j) <;>
    cases maskBit (canonMask (decodeClass e)) (decodePerm e i) (decodePerm e j) <;>
    decide

/-! ### Part 6: Upper bound and Basso's theorem `λ_ℝ(4, 6) = 5 / 3` -/

private lemma signMatrix_eq_maskSign {A' : Matrix (Fin 6) (Fin 6) ℝ}
    (hsym : ∀ i j, A' i j = A' j i) (hdiag : ∀ i, A' i i = 1)
    (hrow0 : ∀ j, A' 0 j = 1) (hpm : ∀ i j, A' i j = 1 ∨ A' i j = -1) :
    ∃ m : Nat, m < 1024 ∧ ∀ i j : Fin 6, A' i j = (maskSignZ m i j : ℝ) := by
  classical
  let bit (a b : Fin 6) : Nat := if A' a b = -1 then 1 else 0
  let m : Nat :=
    bit 4 5 + 2 * (bit 3 5 + 2 * (bit 2 5 + 2 * (bit 1 5 + 2 * (bit 3 4 +
      2 * (bit 2 4 + 2 * (bit 1 4 + 2 * (bit 2 3 + 2 * (bit 1 3 + 2 * bit 1 2))))))))
  have hbit_le (a b : Fin 6) : bit a b ≤ 1 := by
    dsimp only [bit]; split_ifs <;> omega
  have hm : m < 1024 := by
    have := hbit_le 4 5; have := hbit_le 3 5; have := hbit_le 2 5
    have := hbit_le 1 5; have := hbit_le 3 4; have := hbit_le 2 4
    have := hbit_le 1 4; have := hbit_le 2 3; have := hbit_le 1 3; have := hbit_le 1 2
    omega
  have hpair_eq (a b : Fin 6) (k : Nat) (hk : pairBitNat a.val b.val = some k)
      (hdiv : (m / 2 ^ k) % 2 = bit a b) :
      A' a b = (maskSignZ m a b : ℝ) := by
    simp only [maskSignZ, maskBit, maskBitNat, hk, hdiv]
    rcases hpm a b with h1 | hm1
    · simp [bit, h1]
    · simp [bit, hm1]
  have hsym_eq (a b : Fin 6) (hab : A' a b = (maskSignZ m a b : ℝ)) :
      A' b a = (maskSignZ m b a : ℝ) := by
    rw [hsym b a, hab]
    simp only [maskSignZ, maskBit_comm m b a]
  refine ⟨m, hm, fun i j ↦ ?_⟩
  have := hbit_le 4 5; have := hbit_le 3 5; have := hbit_le 2 5
  have := hbit_le 1 5; have := hbit_le 3 4; have := hbit_le 2 4
  have := hbit_le 1 4; have := hbit_le 2 3; have := hbit_le 1 3; have := hbit_le 1 2
  have hzero (b : Fin 6) : A' 0 b = (maskSignZ m 0 b : ℝ) := by
    simp [hrow0 b, maskSignZ, maskBit_zero_left]
  have hself (a : Fin 6) : A' a a = (maskSignZ m a a : ℝ) := by
    simp [hdiag a, maskSignZ, maskBit_self]
  exact fin6_rel_of_upper (P := fun a b ↦ A' a b = (maskSignZ m a b : ℝ)) hsym_eq hself hzero
    (hpair_eq 4 5 0 rfl (by omega)) (hpair_eq 3 5 1 rfl (by omega))
    (hpair_eq 2 5 2 rfl (by omega)) (hpair_eq 1 5 3 rfl (by omega))
    (hpair_eq 3 4 4 rfl (by omega)) (hpair_eq 2 4 5 rfl (by omega))
    (hpair_eq 1 4 6 rfl (by omega)) (hpair_eq 2 3 7 rfl (by omega))
    (hpair_eq 1 3 8 rfl (by omega)) (hpair_eq 1 2 9 rfl (by omega)) i j

private lemma maxRelProjConst_four_six_le_five_thirds :
    NormedSpace.maxRelProjConst 4 6 ≤ 5 / 3 := by
  classical
  obtain ⟨U, hU_mem, w, hw, hEq⟩ :=
    Matrix.exists_stiefel_feasibleWeight_attaining_maxRelProjConst (r := 4) (n := 6)
      (by norm_num) (by norm_num)
  rw [← hEq]
  have hU : Uᵀ * U = 1 :=
    (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU_mem))
  let G : SimpleGraph (Fin 6) := {
    Adj := fun i j ↦ i ≠ j ∧ ∑ k : Fin 4, U i k * U j k < 0
    symm := ⟨fun _ _ ⟨hne, hlt⟩ ↦ ⟨hne.symm, by simpa [mul_comm] using hlt⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
  }
  rw [Matrix.gramAbsSum_eq_trace_of_adj_iff G U w (fun _ _ ↦ Iff.rfl)]
  let A : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if G.Adj i j then -1 else 1
  have hGmat : G.weightedSeidelMatrix w = Matrix.diagonal w * A * Matrix.diagonal w := by
    ext i j
    simp only [SimpleGraph.weightedSeidelMatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      A, Matrix.of_apply]
    ring
  rw [hGmat]
  have hA_diag (i : Fin 6) : A i i = 1 := by simp [A]
  have hA_sym (i j : Fin 6) : A i j = A j i := by
    simp only [A, Matrix.of_apply, eq_comm (a := i), G.adj_comm]
  have hA_pm (i j : Fin 6) : A i j = 1 ∨ A i j = -1 := by
    simp only [A, Matrix.of_apply]; split_ifs <;> simp
  let s0 : Fin 6 → ℝ := fun i ↦ A 0 i
  have hs0_sq (i : Fin 6) : s0 i * s0 i = 1 := by
    rcases hA_pm 0 i with h | h <;> simp [s0, h]
  let A' : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦ s0 i * s0 j * A i j
  have hA'_sym (i j : Fin 6) : A' i j = A' j i := by
    simp only [A', Matrix.of_apply, hA_sym i j]; ring
  have hA'_diag (i : Fin 6) : A' i i = 1 := by
    simp only [A', Matrix.of_apply, hA_diag i, mul_one, hs0_sq i]
  have hA'_row0 (j : Fin 6) : A' 0 j = 1 := by
    simp only [A', Matrix.of_apply, s0, hA_diag 0, one_mul, hs0_sq j]
  have hA'_pm (i j : Fin 6) : A' i j = 1 ∨ A' i j = -1 := by
    simp only [A', Matrix.of_apply, s0]
    rcases hA_pm 0 i with h1 | h1 <;> rcases hA_pm 0 j with h2 | h2 <;>
      rcases hA_pm i j with h3 | h3 <;> simp [h1, h2, h3]
  obtain ⟨m, hm, hA'_mask⟩ := signMatrix_eq_maskSign hA'_sym hA'_diag hA'_row0 hA'_pm
  obtain ⟨c, p, hp⟩ := exists_canon_pullback m hm
  let s : Fin 6 → ℝ := fun i ↦ s0 i * (maskSignZ (canonMask c) (p 0) (p i) : ℝ)
  have hs_sq (i : Fin 6) : s i * s i = 1 := by
    have hms : (maskSignZ (canonMask c) (p 0) (p i) : ℝ) *
        (maskSignZ (canonMask c) (p 0) (p i) : ℝ) = 1 := by
      simp only [maskSignZ]
      split_ifs <;> norm_num
    dsimp only [s]
    calc (s0 i * (maskSignZ (canonMask c) (p 0) (p i) : ℝ)) *
          (s0 i * (maskSignZ (canonMask c) (p 0) (p i) : ℝ))
        = (s0 i * s0 i) * ((maskSignZ (canonMask c) (p 0) (p i) : ℝ) *
          (maskSignZ (canonMask c) (p 0) (p i) : ℝ)) := by ring
      _ = 1 * 1 := by rw [hs0_sq i, hms]
      _ = 1 := one_mul 1
  have hA_eq (i j : Fin 6) : A i j = s i * s j * (maskSignZ (canonMask c) (p i) (p j) : ℝ) := by
    have h1 : A i j = s0 i * s0 j * A' i j := by
      simp only [A', Matrix.of_apply]
      calc A i j = (s0 i * s0 i) * (s0 j * s0 j) * A i j := by rw [hs0_sq i, hs0_sq j]; ring
        _ = s0 i * s0 j * (s0 i * s0 j * A i j) := by ring
    rw [h1, hA'_mask i j, hp i j]
    push_cast
    dsimp only [s]
    ring
  refine trace_le_five_thirds_of_cert hU hw.sum_sq hA_diag
    (pullbackTerms p s (canonRTerms c)) (pullbackTerms p s (canonARTerms c))
    (pullbackTerms_nonneg p s _) (pullbackTerms_nonneg p s _) ?_ ?_
  · intro i
    rw [evalTermsR_pullbackTerms p s (canonRTerms c) (canon_cert_den_R c), hs_sq i, one_mul]
    exact canon_cert_diag c (p i)
  · intro i j
    rw [hA_eq i j,
      evalTermsR_pullbackTerms p s (canonRTerms c) (canon_cert_den_R c),
      evalTermsR_pullbackTerms p s (canonARTerms c) (canon_cert_den_AR c),
      ← mul_add, canon_cert_sum c (p i) (p j)]

/-- Basso's theorem: the maximal relative projection constant of 4-dimensional subspaces of
`ℓ_∞^6` equals `5 / 3`. -/
theorem maxRelProjConst_real_four_six : NormedSpace.maxRelProjConst 4 6 = 5 / 3 :=
  le_antisymm maxRelProjConst_four_six_le_five_thirds five_thirds_le_maxRelProjConst_four_six

end Papers.arxiv_2609_29422
