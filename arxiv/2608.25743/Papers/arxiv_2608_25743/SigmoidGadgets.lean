module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2608_25743.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Sparse Network Perturbation, Sigmoid Gadgets, and Partition-of-Unity Taylor Bounds

This module develops the deterministic perturbation bound (`le3`) from Section 5.1 of Kohler,
Krzyżak, and Molinero Römer (`arXiv:2608.25743v1`), together with the Vandermonde sigmoid
multiplication gadgets, 1D logistic partition of unity, and multivariate `(p, C)`-smooth Taylor
remainder bounds used in the constructive proof of Lemma 1 (`le1`, Kohler 2026 Theorem 3) in
`SubnetworkApprox.lean`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- , , : `weightSupDist`, `le3_evalLayerNet`, `le3`.
- Sigmoid multiplication gadgets and 1D partition of unity for  (Kohler 2026
  Theorem 3): `prodGadget_approx_bound`, `prodGadget_eq_sum_sigmoid`, `psi1D_eq_sum_two`,
  `abs_sub_taylorPoly_le`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_25743

/-! ### Weight Supremum Distance and Lemma `le3` -/

section LemmaLe3

/-- Coordinatewise `ℓ^∞` distance `‖w - wTilde‖_∞` between two weight vectors. -/
noncomputable def weightSupDist {d L r_n : ℕ} (w wTilde : WeightVec d L r_n) : ℝ :=
  (((Finset.univ : Finset (WeightIdx d L r_n)).sup fun e ↦ ‖w e - wTilde e‖₊ : ℝ≥0) : ℝ)

lemma weightSupDist_def {d L r_n : ℕ} (w wTilde : WeightVec d L r_n) :
    weightSupDist w wTilde =
      (((Finset.univ : Finset (WeightIdx d L r_n)).sup fun e ↦ ‖w e - wTilde e‖₊ : ℝ≥0) : ℝ) := rfl

lemma weightSupDist_nonneg {d L r_n : ℕ} (w wTilde : WeightVec d L r_n) :
    0 ≤ weightSupDist w wTilde := NNReal.coe_nonneg _

lemma abs_sub_le_weightSupDist {d L r_n : ℕ} (w wTilde : WeightVec d L r_n)
    (e : WeightIdx d L r_n) : |w e - wTilde e| ≤ weightSupDist w wTilde := by
  simpa [weightSupDist_def, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun e' ↦ ‖w e' - wTilde e'‖₊) (Finset.mem_univ e))

lemma weightSupDist_le_iff {d L r_n : ℕ} {w wTilde : WeightVec d L r_n} {ε : ℝ} (hε : 0 ≤ ε) :
    weightSupDist w wTilde ≤ ε ↔ ∀ e : WeightIdx d L r_n, |w e - wTilde e| ≤ ε := by
  rw [weightSupDist_def]
  refine ⟨fun h e ↦ (abs_sub_le_weightSupDist w wTilde e).trans h, fun h ↦ ?_⟩
  rw [← Real.coe_toNNReal ε hε, NNReal.coe_le_coe]
  exact Finset.sup_le fun e _ ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal ε hε]; exact h e

lemma weightSupDist_le_norm {d L r_n : ℕ} (w wTilde : WeightVec d L r_n) :
    weightSupDist w wTilde ≤ ‖w - wTilde‖ :=
  (weightSupDist_le_iff (norm_nonneg _)).mpr fun e ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - wTilde) e

private lemma abs_sigmoid_sub_le (a b : ℝ) : |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| := by
  have hL : LipschitzWith 1 Real.sigmoid := lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt) fun z ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, Real.deriv_sigmoid_apply,
      abs_of_pos (mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z)))]
    nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]
  simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hL.dist_le_mul a b

/-- Layerwise `‖·‖_∞` Lipschitz stability for `evalLayerNet` under hidden-weight bound `B` and
combined active support bound `r` (`le3`, `le3eq1`, `le3eq2`). -/
theorem le3_evalLayerNet {d L r_n r : ℕ} {α B : ℝ} (hα : 1 ≤ α) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hr : 1 ≤ r) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d α)
    {w wTilde : WeightVec d L r_n}
    (hwB : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w (.hiddenW l i k)| ≤ B)
    (hsparse : ∀ (l : Fin (L - 1)) (i : Fin r_n),
      ({k : Fin r_n | w (.hiddenW l i k) ≠ 0 ∨ wTilde (.hiddenW l i k) ≠ 0} :
        Finset (Fin r_n)).card ≤ r) : ∀ l : ℕ, l < L → ∀ i : Fin r_n,
      |evalLayerNet w l i x - evalLayerNet wTilde l i x| ≤
        (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l * B ^ l * weightSupDist w wTilde := by
  set eps := weightSupDist w wTilde; have heps0 : 0 ≤ eps := weightSupDist_nonneg w wTilde
  intro l; induction l with
  | zero =>
    intro _ i; rw [evalLayerNet_zero, evalLayerNet_zero, pow_zero, pow_zero, mul_one, mul_one]
    refine (abs_sigmoid_sub_le _ _).trans ?_
    have h1 : |∑ j : Fin d, (w (.inputW i j) - wTilde (.inputW i j)) * x j| ≤ (d : ℝ) * α * eps :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ eps * α) fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (abs_sub_le_weightSupDist w wTilde (.inputW i j))
            (abs_le.mpr (hx j)) (abs_nonneg _) heps0).trans_eq (by simp; ring)
    have h2 : |w (.inputB i) - wTilde (.inputB i)| ≤ α * eps :=
      (abs_sub_le_weightSupDist w wTilde (.inputB i)).trans (le_mul_of_one_le_left heps0 hα)
    rw [show (∑ j : Fin d, w (.inputW i j) * x j) + w (.inputB i) -
        ((∑ j : Fin d, wTilde (.inputW i j) * x j) + wTilde (.inputB i)) =
        (∑ j : Fin d, (w (.inputW i j) - wTilde (.inputW i j)) * x j) +
          (w (.inputB i) - wTilde (.inputB i)) by simp_rw [sub_mul, Finset.sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  | succ l' ih =>
    intro hl i; have hl' : l' < L - 1 := by omega
    let lIdx : Fin (L - 1) := ⟨l', hl'⟩
    let S : Finset (Fin r_n) :=
      Finset.univ.filter fun k ↦ w (.hiddenW lIdx i k) ≠ 0 ∨ wTilde (.hiddenW lIdx i k) ≠ 0
    have hScard : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsparse lIdx i
    rw [evalLayerNet_succ w hl', evalLayerNet_succ wTilde hl']
    refine (abs_sigmoid_sub_le _ _).trans ?_
    have hsubS : ∑ k : Fin r_n, (w (.hiddenW lIdx i k) * evalLayerNet w l' k x -
          wTilde (.hiddenW lIdx i k) * evalLayerNet wTilde l' k x) =
        ∑ k ∈ S, (w (.hiddenW lIdx i k) * evalLayerNet w l' k x -
          wTilde (.hiddenW lIdx i k) * evalLayerNet wTilde l' k x) := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hkS
      simp [hkS.1, hkS.2]
    have h1 : |∑ k ∈ S, w (.hiddenW lIdx i k) *
        (evalLayerNet w l' k x - evalLayerNet wTilde l' k x)| ≤
          (r : ℝ) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1)) * eps :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
        (g := fun _ ↦ B * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ l' * eps)) fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hwB lIdx i k) (ih (by omega) k) (abs_nonneg _)
            (by linarith)).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul, show (r : ℝ) * ((d + 1 : ℝ) * α *
            (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1)) * eps = (r : ℝ) * (B * ((d + 1 : ℝ) * α *
            (2 * (r : ℝ) + 1) ^ l' * B ^ l' * eps)) by rw [pow_succ']; ring]
        exact mul_le_mul_of_nonneg_right hScard (by positivity)
    have h2 : |∑ k ∈ S, (w (.hiddenW lIdx i k) - wTilde (.hiddenW lIdx i k)) *
        evalLayerNet wTilde l' k x| ≤ (r : ℝ) * eps :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
        simpa [abs_mul] using mul_le_mul (abs_sub_le_weightSupDist w wTilde (.hiddenW lIdx i k))
          (abs_evalLayerNet_le_one wTilde l' k x) (abs_nonneg _) heps0).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hScard heps0)
    have hscale : 1 ≤ (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hα)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]))) (one_le_pow₀ hB)
    have hrem : ((r : ℝ) + 1) * eps ≤
        ((r : ℝ) + 1) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' * B ^ (l' + 1)) * eps :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hscale) heps0
    have h3 := abs_sub_le_weightSupDist w wTilde (.hiddenB lIdx i)
    have hpow : (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ (l' + 1) * B ^ (l' + 1) * eps =
        ((r : ℝ) + ((r : ℝ) + 1)) * ((d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ l' *
          B ^ (l' + 1)) * eps := by rw [pow_succ]; ring
    rw [show (∑ k, w (.hiddenW lIdx i k) * evalLayerNet w l' k x) + w (.hiddenB lIdx i) -
        ((∑ k, wTilde (.hiddenW lIdx i k) * evalLayerNet wTilde l' k x) + wTilde (.hiddenB lIdx i))
        = (∑ k ∈ S, w (.hiddenW lIdx i k) * (evalLayerNet w l' k x - evalLayerNet wTilde l' k x)) +
          (∑ k ∈ S, (w (.hiddenW lIdx i k) - wTilde (.hiddenW lIdx i k)) *
            evalLayerNet wTilde l' k x) + (w (.hiddenB lIdx i) - wTilde (.hiddenB lIdx i)) by
      rw [show (∑ k, w (.hiddenW lIdx i k) * evalLayerNet w l' k x) + w (.hiddenB lIdx i) -
          ((∑ k, wTilde (.hiddenW lIdx i k) * evalLayerNet wTilde l' k x) +
            wTilde (.hiddenB lIdx i)) = (∑ k, (w (.hiddenW lIdx i k) * evalLayerNet w l' k x -
            wTilde (.hiddenW lIdx i k) * evalLayerNet wTilde l' k x)) +
            (w (.hiddenB lIdx i) - wTilde (.hiddenB lIdx i)) by rw [Finset.sum_sub_distrib]; ring,
        hsubS, ← Finset.sum_add_distrib]
      exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring)]
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

/-- Output-layer specialization of `le3_evalLayerNet` at layer `L - 1` (`le3`). -/
theorem le3 {d L r_n r : ℕ} {α B : ℝ} (hα : 1 ≤ α) (hB : 1 ≤ B) (hL : 1 ≤ L) (hr : 1 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d α) {w wTilde : WeightVec d L r_n}
    (hwB : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w (.hiddenW l i k)| ≤ B)
    (hsparse : ∀ (l : Fin (L - 1)) (i : Fin r_n),
      ({k : Fin r_n | w (.hiddenW l i k) ≠ 0 ∨ wTilde (.hiddenW l i k) ≠ 0} :
        Finset (Fin r_n)).card ≤ r) (i₀ : Fin r_n) :
    |evalLayerNet w (L - 1) i₀ x - evalLayerNet wTilde (L - 1) i₀ x| ≤
      (d + 1 : ℝ) * α * (2 * (r : ℝ) + 1) ^ (L - 1) * B ^ (L - 1) * weightSupDist w wTilde :=
  le3_evalLayerNet hα hB hL hr hx hwB hsparse (L - 1) (by omega) i₀

end LemmaLe3

/-! ### Sigmoid Vandermonde Multiplication Gadgets -/

section SigmoidProdGadget

open Polynomial in
private noncomputable def sigmoidPoly : ℕ → ℝ[X]
  | 0 => X
  | n + 1 => (sigmoidPoly n).derivative * (X * (1 - X))

open Polynomial in
private lemma sigmoidPoly_eval_sigmoid (n : ℕ) (x : ℝ) :
    iteratedDeriv n Real.sigmoid x = (sigmoidPoly n).eval (Real.sigmoid x) := by
  induction n generalizing x with
  | zero => simp [sigmoidPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, sigmoidPoly]
    exact (((sigmoidPoly n).hasDerivAt (Real.sigmoid x)).comp x
      (Real.hasDerivAt_sigmoid x)).deriv.trans (by simp)

open Polynomial in
private lemma sigmoidPoly_coeff_one (n : ℕ) : (sigmoidPoly n).coeff 1 = 1 := by
  induction n with
  | zero => simp [sigmoidPoly]
  | succ n ih =>
    rw [sigmoidPoly, show X * ((1 : ℝ[X]) - X) = X - X ^ 2 by ring, mul_sub, coeff_sub,
      show X ^ 2 = X * X by ring, ← mul_assoc, coeff_mul_X, coeff_mul_X, coeff_mul_X_zero,
      sub_zero, coeff_derivative]; simpa using ih

private lemma exists_sigmoid_iteratedDeriv_ne_zero (N : ℕ) :
    ∃ z₀ : ℝ, ∀ n ≤ N, iteratedDeriv n Real.sigmoid z₀ ≠ 0 := by
  classical
  let bad : Finset ℝ := (Finset.range (N + 1)).biUnion fun n ↦ (sigmoidPoly n).roots.toFinset
  obtain ⟨u, huIoo, hu_not⟩ := (Set.Ioo_infinite zero_lt_one).exists_notMem_finset bad
  refine ⟨Real.log (u / (1 - u)), fun n hn ↦ ?_⟩
  rw [sigmoidPoly_eval_sigmoid, Real.sigmoid_log_div_one_sub huIoo.1 huIoo.2]; intro h0
  have hne : sigmoidPoly n ≠ 0 := fun h ↦ by
    have hc := sigmoidPoly_coeff_one n; rw [h, Polynomial.coeff_zero] at hc; norm_num at hc
  exact hu_not (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)⟩)

/-- Distinct squared integer nodes `(j + 1)^2` for Vandermonde parity-polynomial interpolation. -/
noncomputable def vandermondeNodes (M : ℕ) : Fin M → ℝ := fun j ↦ ((j.val + 1 : ℕ) : ℝ) ^ 2

private lemma vandermondeNodes_injective (M : ℕ) : Function.Injective (vandermondeNodes M) := by
  intro i j hij; dsimp [vandermondeNodes] at hij
  have hi : (0 : ℝ) ≤ (i.val + 1 : ℕ) := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ (j.val + 1 : ℕ) := Nat.cast_nonneg _
  have hsq : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
    nlinarith [sq_nonneg (((i.val + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ))]
  exact Fin.ext (by have := Nat.cast_injective hsq; omega)

/-- Solution to the transposed Vandermonde system on `vandermondeNodes M` via Cramer's rule. -/
noncomputable def vandermondeSolve (M : ℕ) (b : Fin M → ℝ) : Fin M → ℝ :=
  let A := (Matrix.vandermonde (vandermondeNodes M)).transpose; (A.det)⁻¹ • A.cramer b

private lemma sum_vandermondeSolve_mul_pow (M : ℕ) (b : Fin M → ℝ) (m : Fin M) :
    ∑ j : Fin M, vandermondeSolve M b j * ((j.val + 1 : ℕ) : ℝ) ^ (2 * m.val) = b m := by
  let A := (Matrix.vandermonde (vandermondeNodes M)).transpose
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (vandermondeNodes_injective M)
  have hmul : A.mulVec (vandermondeSolve M b) = b := by
    dsimp [vandermondeSolve]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer A b, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  rw [← congrFun hmul m, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [A, Matrix.transpose_apply, Matrix.vandermonde_apply, vandermondeNodes, ← pow_mul]; ring

private lemma integral_one_sub_pow_approx (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at h; rw [h, integral_pow]; norm_num

private lemma taylor_remainder_bound {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (n : ℕ) (z₀ t C : ℝ)
    (hC : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (n + 1) f (z₀ + τ * t)| ≤ C) :
    |f (z₀ + t) - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * iteratedDeriv k f z₀ * t ^ k|
      ≤ ((n + 1).factorial : ℝ)⁻¹ * C * |t| ^ (n + 1) := by
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := z₀) (y := t)
    (n := n) (fun _ _ ↦ (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  have hsmul : ∀ (k : ℕ) (x : ℝ), iteratedFDeriv ℝ k f x (fun _ ↦ t) =
      iteratedDeriv k f x * t ^ k := fun k x ↦ by
    rw [show (fun _ : Fin k ↦ t) = fun _ : Fin k ↦ t • (1 : ℝ) from
        funext fun _ ↦ (smul_eq_mul t 1).trans (mul_one t) |>.symm,
      (iteratedFDeriv ℝ k f x).map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv]
    simp [Finset.prod_const, mul_comm]
  rw [show f (z₀ + t) - ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℝ)⁻¹ * iteratedDeriv k f z₀ * t ^ k = (n.factorial : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..1,
        (1 - τ) ^ n * (iteratedDeriv (n + 1) f (z₀ + τ * t) * t ^ (n + 1)) by
      rw [htay]; simp_rw [smul_eq_mul, hsmul, mul_assoc, add_sub_cancel_left],
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hcd := hf.continuous_iteratedDeriv (n + 1) (WithTop.coe_le_coe.mpr le_top)
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦
      (1 - τ) ^ n * (iteratedDeriv (n + 1) f (z₀ + τ * t) * t ^ (n + 1))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow n).mul
      ((hcd.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        continuous_const)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ n * (C * |t| ^ (n + 1))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow n).mul continuous_const).intervalIntegrable 0 1
  have hnorm := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hint1.norm hint2 fun τ hτ ↦ by
      have h1m : 0 ≤ (1 - τ) ^ n := pow_nonneg (sub_nonneg.mpr hτ.2) n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1m, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC τ hτ)
        (pow_nonneg (abs_nonneg _) _)) h1m)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_one_sub_pow_approx n] at hnorm
  refine (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; ring

/-- Real sign `{±1}` associated with a Boolean flag (`true ↦ 1`, `false ↦ -1`). -/
def boolSgn (b : Bool) : ℝ := if b then 1 else -1

/-- Degree `2 * m + (if isEven then 2 else 1)` of the `m`-th same-parity Taylor monomial. -/
def parityDeg (isEven : Bool) (m : ℕ) : ℕ := 2 * m + if isEven then 2 else 1

/-- Sigmoid linear-combination weights cancelling all lower same-parity Taylor derivatives below
`parityDeg isEven kTgt`. -/
noncomputable def diffParityWeights (isEven : Bool) (M : ℕ) (z₀ : ℝ)
    (kTgt j : Fin M) : ℝ :=
  let d := parityDeg isEven kTgt.val
  vandermondeSolve M (Pi.single kTgt 1) j * (d.factorial : ℝ) /
    (2 * ((j.val + 1 : ℕ) : ℝ) ^ (if isEven then 2 else 1) * iteratedDeriv d Real.sigmoid z₀)

/-- 1D sigmoid linear combination approximating `t ^ parityDeg isEven kTgt` near `t = 0`. -/
noncomputable def diffParityEval (isEven : Bool) (M : ℕ) (z₀ : ℝ)
    (kTgt : Fin M) (t : ℝ) : ℝ :=
  ∑ j : Fin M, diffParityWeights isEven M z₀ kTgt j *
    (Real.sigmoid (z₀ + ((j.val + 1 : ℕ) : ℝ) * t) +
      boolSgn isEven * Real.sigmoid (z₀ - ((j.val + 1 : ℕ) : ℝ) * t) -
      (if isEven then 2 * Real.sigmoid z₀ else 0))

private lemma sum_parity_range (isEven : Bool) (M : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * M + if isEven then 2 else 1),
      (g k + boolSgn isEven * (-1 : ℝ) ^ k * g k) =
    (if isEven then 2 * g 0 else 0) + ∑ m : Fin M, 2 * g (parityDeg isEven m.val) := by
  induction M with
  | zero => cases isEven <;> [simp [boolSgn]; (simp [boolSgn, Finset.sum_range_succ]; ring)]
  | succ M ih =>
    have hlen : 2 * (M + 1) + (if isEven then 2 else 1) =
        (2 * M + if isEven then 2 else 1) + 2 := by cases isEven <;> simp <;> omega
    have hpow : (-1 : ℝ) ^ (2 * M) = 1 := (even_two_mul M).neg_one_pow
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, ih, Fin.sum_univ_castSucc]
    cases isEven <;> simp [boolSgn, parityDeg, pow_add, hpow] <;> ring

private lemma diffParity_taylor_approx (isEven : Bool) (M : ℕ) (z₀ : ℝ) (kTgt : Fin M)
    (hz : iteratedDeriv (parityDeg isEven kTgt.val) Real.sigmoid z₀ ≠ 0) :
    ∃ Cerr : ℝ, 0 ≤ Cerr ∧ ∀ t : ℝ,
      |diffParityEval isEven M z₀ kTgt t - t ^ parityDeg isEven kTgt.val| ≤
        Cerr * |t| ^ (2 * M + if isEven then 2 else 1) := by
  classical
  let N : ℕ := 2 * M + if isEven then 1 else 0
  obtain ⟨Csig, hCsig⟩ := Real.exists_abs_iteratedDeriv_sigmoid_le (N + 1)
  have hCsig0 : 0 ≤ Csig := (abs_nonneg _).trans (hCsig 0)
  have hN_eq : N + 1 = 2 * M + if isEven then 2 else 1 := by cases isEven <;> simp [N]
  rw [← hN_eq]
  refine ⟨∑ j : Fin M, |diffParityWeights isEven M z₀ kTgt j| *
      (2 * (((N + 1).factorial : ℝ)⁻¹ * Csig * ((j.val + 1 : ℕ) : ℝ) ^ (N + 1))),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun t ↦ ?_⟩
  let tail : Fin M → ℝ := fun j ↦ ∑ m : Fin M, 2 * ((parityDeg isEven m.val).factorial : ℝ)⁻¹ *
    iteratedDeriv (parityDeg isEven m.val) Real.sigmoid z₀ *
    (((j.val + 1 : ℕ) : ℝ) * t) ^ parityDeg isEven m.val
  have hsingle : ∀ j : Fin M, |Real.sigmoid (z₀ + ((j.val + 1 : ℕ) : ℝ) * t) +
      boolSgn isEven * Real.sigmoid (z₀ - ((j.val + 1 : ℕ) : ℝ) * t) -
      (if isEven then 2 * Real.sigmoid z₀ else 0) - tail j| ≤
      2 * (((N + 1).factorial : ℝ)⁻¹ * Csig * ((j.val + 1 : ℕ) : ℝ) ^ (N + 1)) * |t| ^ (N + 1) :=
    fun j ↦ (by
      set u := ((j.val + 1 : ℕ) : ℝ) * t
      have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) Real.sigmoid := NeuralNetwork.contDiff_sigmoid'.of_le le_top
      have hp := taylor_remainder_bound hs N z₀ u Csig fun _ _ ↦ hCsig _
      have hm := taylor_remainder_bound hs N z₀ (-u) Csig fun _ _ ↦ hCsig _
      rw [show z₀ + -u = z₀ - u by ring, abs_neg] at hm
      let g : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.sigmoid z₀ * u ^ k
      have hpoly : (∑ k ∈ Finset.range (N + 1), g k) + boolSgn isEven *
          (∑ k ∈ Finset.range (N + 1),
            (k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.sigmoid z₀ * (-u) ^ k) -
          (if isEven then 2 * Real.sigmoid z₀ else 0) = tail j := by
        have hadd : (∑ k ∈ Finset.range (N + 1), g k) + boolSgn isEven *
              (∑ k ∈ Finset.range (N + 1),
                (k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.sigmoid z₀ * (-u) ^ k) =
            ∑ k ∈ Finset.range (N + 1), (g k + boolSgn isEven * (-1 : ℝ) ^ k * g k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [g]; rw [← neg_one_mul u, mul_pow]; ring
        rw [hadd, hN_eq, sum_parity_range]; cases isEven <;> simp [tail, g, u] <;> ring_nf
      have hbs : |boolSgn isEven| = 1 := by cases isEven <;> simp [boolSgn]
      have htri : |Real.sigmoid (z₀ + u) + boolSgn isEven * Real.sigmoid (z₀ - u) -
            (if isEven then 2 * Real.sigmoid z₀ else 0) - tail j| ≤
          |Real.sigmoid (z₀ + u) - ∑ k ∈ Finset.range (N + 1), g k| +
          |Real.sigmoid (z₀ - u) - ∑ k ∈ Finset.range (N + 1),
            (k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.sigmoid z₀ * (-u) ^ k| := by
        rw [show Real.sigmoid (z₀ + u) + boolSgn isEven * Real.sigmoid (z₀ - u) -
            (if isEven then 2 * Real.sigmoid z₀ else 0) - tail j =
            (Real.sigmoid (z₀ + u) - ∑ k ∈ Finset.range (N + 1), g k) + boolSgn isEven *
            (Real.sigmoid (z₀ - u) - ∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ)⁻¹ *
              iteratedDeriv k Real.sigmoid z₀ * (-u) ^ k) by rw [← hpoly]; ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul, hbs, one_mul]))
      rw [show |u| ^ (N + 1) = ((j.val + 1 : ℕ) : ℝ) ^ (N + 1) * |t| ^ (N + 1) by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_pow]] at hp hm
      linarith)
  have hmain : ∑ j : Fin M, diffParityWeights isEven M z₀ kTgt j * tail j =
      t ^ parityDeg isEven kTgt.val := by
    simp_rw [tail, Finset.mul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m _ ↦ (by
      let c_m : ℝ := ((parityDeg isEven kTgt.val).factorial : ℝ) /
        ((parityDeg isEven m.val).factorial : ℝ) * (iteratedDeriv (parityDeg isEven m.val)
          Real.sigmoid z₀ / iteratedDeriv (parityDeg isEven kTgt.val) Real.sigmoid z₀) *
          t ^ parityDeg isEven m.val
      have hfactor : ∀ j : Fin M, diffParityWeights isEven M z₀ kTgt j * (2 *
            ((parityDeg isEven m.val).factorial : ℝ)⁻¹ * iteratedDeriv (parityDeg isEven m.val)
            Real.sigmoid z₀ * (((j.val + 1 : ℕ) : ℝ) * t) ^ parityDeg isEven m.val) =
            (vandermondeSolve M (Pi.single kTgt 1) j * ((j.val + 1 : ℕ) : ℝ) ^ (2 * m.val)) *
              c_m := fun j ↦ (by
        have hjpos : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmfac : ((parityDeg isEven m.val).factorial : ℝ) ≠ 0 := by positivity
        dsimp [diffParityWeights, parityDeg, c_m]
        cases isEven <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          [rw [mul_pow, pow_succ ((j.val + 1 : ℕ) : ℝ) (2 * m.val)]; rw [mul_pow, pow_add]] <;>
          field_simp [hz, hjpos, hmfac])
      rw [Finset.sum_congr rfl fun j _ ↦ hfactor j, ← Finset.sum_mul, sum_vandermondeSolve_mul_pow]
      by_cases hm : m = kTgt
      · subst hm; simp only [↓reduceIte, Pi.single_eq_same, one_mul]; dsimp [c_m]
        field_simp [hz, show ((parityDeg isEven m.val).factorial : ℝ) ≠ 0 by positivity]
      · simp only [hm, ↓reduceIte, Pi.single_eq_of_ne hm, zero_mul] :
      ∑ j : Fin M, diffParityWeights isEven M z₀ kTgt j * (2 * ((parityDeg isEven m.val).factorial
        : ℝ)⁻¹ * iteratedDeriv (parityDeg isEven m.val) Real.sigmoid z₀ *
        (((j.val + 1 : ℕ) : ℝ) * t) ^ parityDeg isEven m.val) =
        if m = kTgt then t ^ parityDeg isEven kTgt.val else 0)).trans (by simp)
  rw [show diffParityEval isEven M z₀ kTgt t - t ^ parityDeg isEven kTgt.val =
      ∑ j : Fin M, diffParityWeights isEven M z₀ kTgt j * (Real.sigmoid (z₀ +
        ((j.val + 1 : ℕ) : ℝ) * t) + boolSgn isEven * Real.sigmoid (z₀ -
        ((j.val + 1 : ℕ) : ℝ) * t) - (if isEven then 2 * Real.sigmoid z₀ else 0) - tail j) by
      dsimp [diffParityEval]; rw [← hmain, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hsingle j) (abs_nonneg _))

/-- Univariate `k`-th power sigmoid gadget (`1 ≤ k ≤ 4`) approximating `t ↦ t ^ k` near `t = 0`. -/
noncomputable def prodCore (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (k : ℕ) : ℝ → ℝ :=
  if hk : 1 ≤ k ∧ k ≤ 4 then diffParityEval (decide (k % 2 = 0)) M z₀ ⟨(k - 1) / 2, by omega⟩
  else fun _ ↦ 0

/-- Shallow sigmoid product gadget (`1 ≤ k ≤ 4`) approximating `∏ i, y i` via polarization. -/
noncomputable def prodGadget (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (k : ℕ) (y : Fin k → ℝ) : ℝ :=
  if hk0 : k = 0 then 1 else ((2 ^ (k - 1) * (k.factorial : ℝ))⁻¹) *
    ∑ s : Fin (k - 1) → Bool, (∏ i : Fin (k - 1), boolSgn (s i)) *
      prodCore M z₀ hM k (y ⟨0, Nat.pos_of_ne_zero hk0⟩ +
        ∑ i : Fin (k - 1), boolSgn (s i) * y ⟨i.val + 1, by omega⟩)

private lemma sum_fin_succ_bool {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∑ s : Fin (k + 1) → Bool, F s = ∑ s : Fin k → Bool,
      (F (Fin.cons true s) + F (Fin.cons false s)) := by
  have heq : ∑ s : Fin (k + 1) → Bool, F s = ∑ p : Bool × (Fin k → Bool), F (Fin.cons p.1 p.2) :=
    (Fintype.sum_bijective (fun p : Bool × (Fin k → Bool) ↦ Fin.cons p.1 p.2)
      ⟨fun _ _ h ↦ by
         dsimp only at h; exact Prod.ext (congrFun h 0) (funext fun i ↦ congrFun h i.succ),
       fun s ↦ ⟨(s 0, Fin.tail s), Fin.cons_self_tail s⟩⟩ _ F fun _ ↦ rfl).symm
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]

private lemma polarization_identity {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (y : Fin k → ℝ) :
    ((2 ^ (k - 1) * (k.factorial : ℝ))⁻¹) *
      ∑ s : Fin (k - 1) → Bool, (∏ i : Fin (k - 1), boolSgn (s i)) *
        (y ⟨0, by omega⟩ + ∑ i : Fin (k - 1), boolSgn (s i) * y ⟨i.val + 1, by omega⟩) ^ k =
      ∏ i : Fin k, y i := by
  have heq0 : ∀ {m : ℕ} (h : 0 < m + 1), (⟨0, h⟩ : Fin (m + 1)) = 0 := fun _ ↦ rfl
  have heqS : ∀ {m : ℕ} (i : Fin m) (h : i.val + 1 < m + 1),
      (⟨i.val + 1, h⟩ : Fin (m + 1)) = i.succ := fun _ _ ↦ rfl
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
  · simp
  · simp_rw [heq0, heqS, sum_fin_succ_bool, Fintype.sum_unique, Fin.prod_univ_succ,
      Fin.sum_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_zero, Fin.cons_zero, boolSgn]
    norm_num [Nat.factorial]
    ring
  · simp_rw [heq0, heqS, sum_fin_succ_bool, Fintype.sum_unique, Fin.prod_univ_succ,
      Fin.sum_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ,
      boolSgn]
    norm_num [Nat.factorial]
    ring
  · simp_rw [heq0, heqS, sum_fin_succ_bool, Fintype.sum_unique, Fin.prod_univ_succ,
      Fin.sum_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ,
      boolSgn]
    norm_num [Nat.factorial]
    ring

lemma prodGadget_approx_bound (M : ℕ) (hM : 2 ≤ M) :
    ∃ z₀ Cerr : ℝ, 0 ≤ Cerr ∧ ∀ {k : ℕ}, 1 ≤ k → k ≤ 4 → ∀ y : Fin k → ℝ,
      (∑ i : Fin k, |y i|) ≤ 1 →
      |prodGadget M z₀ hM k y - ∏ i : Fin k, y i| ≤ Cerr * (∑ i : Fin k, |y i|) ^ (2 * M + 1) := by
  obtain ⟨z₀, hz₀⟩ := exists_sigmoid_iteratedDeriv_ne_zero 4
  rcases diffParity_taylor_approx false M z₀ ⟨0, by omega⟩ (hz₀ 1 (by omega)) with ⟨C1, hC1, hb1⟩
  rcases diffParity_taylor_approx true M z₀ ⟨0, by omega⟩ (hz₀ 2 (by omega)) with ⟨C2, hC2, hb2⟩
  rcases diffParity_taylor_approx false M z₀ ⟨1, by omega⟩ (hz₀ 3 (by omega)) with ⟨C3, hC3, hb3⟩
  rcases diffParity_taylor_approx true M z₀ ⟨1, by omega⟩ (hz₀ 4 (by omega)) with ⟨C4, hC4, hb4⟩
  let C : ℝ := max (max C1 C2) (max C3 C4)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨z₀, C, hC0, fun {k} hk1 hk4 y hy ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hcore : ∀ t : ℝ, |t| ≤ 1 → |prodCore M z₀ hM k t - t ^ k| ≤ C * |t| ^ (2 * M + 1) := by
    intro t ht
    have hpow : ∀ e : ℕ, 2 * M + 1 ≤ e → |t| ^ e ≤ |t| ^ (2 * M + 1) := fun e he ↦
      pow_le_pow_of_le_one (abs_nonneg t) ht he
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
    · have h : |prodCore M z₀ hM 1 t - t ^ 1| ≤ C1 * |t| ^ (2 * M + 1) := by
        simpa [prodCore, parityDeg] using hb1 t
      exact h.trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (hpow _ (by omega))
        (by positivity) hC0)
    · have h : |prodCore M z₀ hM 2 t - t ^ 2| ≤ C2 * |t| ^ (2 * M + 2) := by
        simpa [prodCore, parityDeg] using hb2 t
      exact h.trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (hpow _ (by omega))
        (by positivity) hC0)
    · have h : |prodCore M z₀ hM 3 t - t ^ 3| ≤ C3 * |t| ^ (2 * M + 1) := by
        simpa [prodCore, parityDeg] using hb3 t
      exact h.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (hpow _ (by omega))
        (by positivity) hC0)
    · have h : |prodCore M z₀ hM 4 t - t ^ 4| ≤ C4 * |t| ^ (2 * M + 2) := by
        simpa [prodCore, parityDeg] using hb4 t
      exact h.trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (hpow _ (by omega))
        (by positivity) hC0)
  rw [prodGadget]; simp only [hk0, ↓reduceDIte]
  rw [← polarization_identity hk1 hk4 y, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  have hterm : ∀ s : Fin (k - 1) → Bool,
      |(∏ i : Fin (k - 1), boolSgn (s i)) * prodCore M z₀ hM k (y ⟨0, by omega⟩ +
          ∑ i : Fin (k - 1), boolSgn (s i) * y ⟨i.val + 1, by omega⟩) -
        (∏ i : Fin (k - 1), boolSgn (s i)) * (y ⟨0, by omega⟩ +
          ∑ i : Fin (k - 1), boolSgn (s i) * y ⟨i.val + 1, by omega⟩) ^ k| ≤
      C * (∑ i : Fin k, |y i|) ^ (2 * M + 1) := fun s ↦ by
    have hprod1 : |∏ i : Fin (k - 1), boolSgn (s i)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ ↦ by cases s i <;> simp [boolSgn]
    have ht_le : |y ⟨0, by omega⟩ + ∑ i : Fin (k - 1), boolSgn (s i) * y ⟨i.val + 1, by omega⟩| ≤
        ∑ i : Fin k, |y i| := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Fin.sum_univ_succ]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      exact Finset.sum_le_sum fun i _ ↦ by
        have hbs : |boolSgn (s i)| = 1 := by cases s i <;> simp [boolSgn]
        rw [abs_mul, hbs, one_mul]; exact le_rfl
    rw [← mul_sub, abs_mul, hprod1, one_mul]
    exact (hcore _ (ht_le.trans hy)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_le _) hC0)
  have hsum_le : |∑ s : Fin (k - 1) → Bool,
      ((∏ i : Fin (k - 1), boolSgn (s i)) * prodCore M z₀ hM k (y ⟨0, by omega⟩ +
          ∑ i : Fin (k - 1), boolSgn (s i) * y ⟨i.val + 1, by omega⟩) -
        (∏ i : Fin (k - 1), boolSgn (s i)) * (y ⟨0, by omega⟩ +
          ∑ i : Fin (k - 1), boolSgn (s i) * y ⟨i.val + 1, by omega⟩) ^ k)| ≤
      (2 : ℝ) ^ (k - 1) * (C * (∑ i : Fin k, |y i|) ^ (2 * M + 1)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq (by simp))
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hden : (2 ^ (k - 1) * (k.factorial : ℝ))⁻¹ * (2 : ℝ) ^ (k - 1) ≤ 1 := by
    rw [inv_mul_eq_div, div_le_one (by positivity)]
    nlinarith [show (0 : ℝ) ≤ 2 ^ (k - 1) by positivity]
  rw [← mul_assoc]
  exact mul_le_of_le_one_left
    (mul_nonneg hC0 (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)) hden

/-- Hidden-neuron index type `(signChoice, VandermondeNode, paritySign)` for `prodGadget`. -/
abbrev ProdAtomIdx (M k : ℕ) : Type := (Fin (k - 1) → Bool) × Fin M × Bool

lemma card_prodAtomIdx (M k : ℕ) : Fintype.card (ProdAtomIdx M k) = 2 ^ (k - 1) * (M * 2) := by
  simp only [ProdAtomIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Output weight of hidden neuron `a : ProdAtomIdx M k` in the shallow product gadget. -/
noncomputable def prodAtomOut (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (k : ℕ)
    (a : ProdAtomIdx M k) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ 4 then
    ((2 ^ (k - 1) * (k.factorial : ℝ))⁻¹) * (∏ i : Fin (k - 1), boolSgn (a.1 i)) *
      diffParityWeights (decide (k % 2 = 0)) M z₀ ⟨(k - 1) / 2, by omega⟩ a.2.1 *
      (if a.2.2 then 1 else boolSgn (decide (k % 2 = 0)))
  else 0

/-- Input weight from coordinate `r : Fin k` to hidden neuron `a : ProdAtomIdx M k`. -/
def prodAtomIn (M k : ℕ) (a : ProdAtomIdx M k) (r : Fin k) : ℝ :=
  (if a.2.2 then (1 : ℝ) else -1) * ((a.2.1.val + 1 : ℕ) : ℝ) *
    (if hr : r.val = 0 then 1 else boolSgn (a.1 ⟨r.val - 1, by omega⟩))

lemma abs_prodAtomIn_le (M k : ℕ) (a : ProdAtomIdx M k) (r : Fin k) :
    |prodAtomIn M k a r| ≤ (M : ℝ) := by
  dsimp [prodAtomIn]
  have h1 : |if a.2.2 then (1 : ℝ) else -1| = 1 := by cases a.2.2 <;> simp
  have h2 : |if hr : r.val = 0 then (1 : ℝ) else boolSgn (a.1 ⟨r.val - 1, by omega⟩)| = 1 := by
    split_ifs <;> [simp; cases a.1 _ <;> simp [boolSgn]]
  rw [abs_mul, abs_mul, h1, one_mul, h2, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.succ_le_of_lt a.2.1.isLt

private lemma sum_boolSgn_prod_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∑ s : Fin m → Bool, ∏ i : Fin m, boolSgn (s i) = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [sum_fin_succ_bool]; exact Finset.sum_eq_zero fun s _ ↦ by simp [Fin.prod_univ_succ, boolSgn]

lemma prodGadget_eq_sum_sigmoid (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) {k : ℕ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (y : Fin k → ℝ) :
    prodGadget M z₀ hM k y = ∑ a : ProdAtomIdx M k,
      prodAtomOut M z₀ hM k a * Real.sigmoid (z₀ + ∑ r : Fin k, prodAtomIn M k a r * y r) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let ev := decide ((k' + 1) % 2 = 0)
  let tS : (Fin k' → Bool) → ℝ := fun s ↦ y 0 + ∑ i : Fin k', boolSgn (s i) * y i.succ
  let wJ : Fin M → ℝ := fun j ↦ diffParityWeights ev M z₀ ⟨k' / 2, by omega⟩ j
  let c0 : ℝ := if ev then 2 * Real.sigmoid z₀ else 0
  have harg : ∀ s j b, z₀ + ∑ r : Fin (k' + 1), prodAtomIn M (k' + 1) (s, j, b) r * y r =
      z₀ + (if b then (1 : ℝ) else -1) * ((j.val + 1 : ℕ) : ℝ) * tS s := fun s j b ↦ by
    rw [Fin.sum_univ_succ]; simp only [prodAtomIn, Fin.val_zero, ↓reduceDIte, mul_one,
      Fin.val_succ, Nat.add_one_ne_zero, Nat.add_sub_cancel, Fin.eta]
    dsimp [tS]; rw [mul_add, Finset.mul_sum]; simp_rw [mul_assoc]
  have hconst0 : ∑ s : Fin k' → Bool, (∏ i, boolSgn (s i)) * ∑ j : Fin M, wJ j * c0 = 0 := by
    rw [← Finset.sum_mul]; rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · simp [c0, ev]
    · rw [sum_boolSgn_prod_eq_zero hk', zero_mul]
  rw [prodGadget]; simp only [Nat.succ_ne_zero k', ↓reduceDIte, prodCore, hk1, hk4, and_self,
    diffParityEval, Nat.add_sub_cancel]
  simp_rw [show ∀ h : 0 < k' + 1, (⟨0, h⟩ : Fin (k' + 1)) = 0 from fun _ ↦ rfl,
    show ∀ (i : Fin k') (h : i.val + 1 < k' + 1), (⟨i.val + 1, h⟩ : Fin (k' + 1)) = i.succ
      from fun _ _ ↦ rfl]
  have hsplit : ∑ s : Fin k' → Bool, (∏ i, boolSgn (s i)) *
      ∑ j : Fin M, wJ j * (Real.sigmoid (z₀ + ((j.val + 1 : ℕ) : ℝ) * tS s) +
        boolSgn ev * Real.sigmoid (z₀ - ((j.val + 1 : ℕ) : ℝ) * tS s) - c0) =
      ∑ s : Fin k' → Bool, ∑ j : Fin M, (∏ i, boolSgn (s i)) * wJ j *
        (Real.sigmoid (z₀ + ((j.val + 1 : ℕ) : ℝ) * tS s) +
          boolSgn ev * Real.sigmoid (z₀ - ((j.val + 1 : ℕ) : ℝ) * tS s)) := by
    simp_rw [fun s ↦ show (∏ i, boolSgn (s i)) * ∑ j : Fin M, wJ j *
        (Real.sigmoid (z₀ + ((j.val + 1 : ℕ) : ℝ) * tS s) + boolSgn ev * Real.sigmoid
          (z₀ - ((j.val + 1 : ℕ) : ℝ) * tS s) - c0) = (∑ j : Fin M, (∏ i, boolSgn (s i)) * wJ j *
          (Real.sigmoid (z₀ + ((j.val + 1 : ℕ) : ℝ) * tS s) + boolSgn ev * Real.sigmoid
            (z₀ - ((j.val + 1 : ℕ) : ℝ) * tS s))) - (∏ i, boolSgn (s i)) * ∑ j : Fin M, wJ j * c0
      by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_sub_distrib, hconst0, sub_zero]
  dsimp [tS, c0] at hsplit; simp only [wJ, ev] at hsplit
  refine (congrArg (((2 ^ k' * ((k' + 1).factorial : ℝ))⁻¹) * ·) hsplit).trans ?_
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fintype.sum_bool]
  simp only [prodAtomOut, hk1, hk4, and_self, ↓reduceDIte, Nat.add_sub_cancel, harg,
    ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, sub_eq_add_neg]; dsimp [wJ, ev, tS]
  by_cases hev : (k' + 1) % 2 = 0 <;> simp only [hev, decide_true, decide_false, boolSgn,
    ↓reduceIte, Bool.false_eq_true] <;> ring

end SigmoidProdGadget

/-! ### 1D Sigmoid Partition of Unity and Multivariate Taylor Remainder -/

section PartitionAndTaylor

/-- Uniform 1D grid point `-αbar + 2 * αbar * m / G` partitioning `[-αbar, αbar]` into `G`
subintervals. -/
noncomputable def gridPt (αbar : ℝ) (G m : ℕ) : ℝ :=
  -αbar + 2 * αbar * (m : ℝ) / (G : ℝ)

lemma gridPt_def (αbar : ℝ) (G m : ℕ) :
    gridPt αbar G m = -αbar + 2 * αbar * (m : ℝ) / (G : ℝ) := rfl

private lemma abs_gridPt_le {αbar : ℝ} (hα : 0 ≤ αbar) {G m : ℕ} (hG : 1 ≤ G) (hm : m ≤ G) :
    |gridPt αbar G m| ≤ αbar := by
  dsimp [gridPt]; have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hm' : (m : ℝ) ≤ G := by exact_mod_cast hm
  rw [abs_le]; exact ⟨by linarith [show 0 ≤ 2 * αbar * (m : ℝ) / (G : ℝ) by positivity],
    by linarith [show 2 * αbar * (m : ℝ) / (G : ℝ) ≤ 2 * αbar by rw [div_le_iff₀ hG0]; nlinarith]⟩

/-- Smooth 1D sigmoid partition-of-unity bump function on the `m`-th grid cell with steepness
`M_scale`. -/
noncomputable def psi1D (αbar : ℝ) (G : ℕ) (M_scale : ℝ) (m : Fin G) (t : ℝ) : ℝ :=
  if m.val = 0 then 1 - Real.sigmoid (M_scale * (t - gridPt αbar G 1))
  else if m.val + 1 = G then Real.sigmoid (M_scale * (t - gridPt αbar G m.val))
  else Real.sigmoid (M_scale * (t - gridPt αbar G m.val)) -
    Real.sigmoid (M_scale * (t - gridPt αbar G (m.val + 1)))

lemma psi1D_nonneg {αbar : ℝ} (hα : 0 ≤ αbar) {G : ℕ} {M_scale : ℝ} (hM : 0 ≤ M_scale)
    (m : Fin G) (t : ℝ) : 0 ≤ psi1D αbar G M_scale m t := by
  dsimp [psi1D]; split_ifs
  · exact sub_nonneg.mpr (Real.sigmoid_le_one _)
  · exact Real.sigmoid_nonneg _
  · refine sub_nonneg.mpr (Real.sigmoid_monotone
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ t) hM))
    dsimp [gridPt]; have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
    have hm1 : (m.val : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m.val
    nlinarith [div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm1 (by linarith : 0 ≤ 2 * αbar)) hG0]

lemma psi1D_le_one {αbar : ℝ} {G : ℕ} {M_scale : ℝ} (m : Fin G) (t : ℝ) :
    psi1D αbar G M_scale m t ≤ 1 := by
  dsimp [psi1D]; split_ifs
  · linarith [Real.sigmoid_nonneg (M_scale * (t - gridPt αbar G 1))]
  · exact Real.sigmoid_le_one _
  · linarith [Real.sigmoid_nonneg (M_scale * (t - gridPt αbar G (m.val + 1))),
      Real.sigmoid_le_one (M_scale * (t - gridPt αbar G m.val))]

lemma sum_psi1D {αbar : ℝ} {G : ℕ} (hG : 2 ≤ G) (M_scale t : ℝ) :
    ∑ m : Fin G, psi1D αbar G M_scale m t = 1 := by
  let F : ℕ → ℝ := fun k ↦
    if k = 0 then 1 else if k = G then 0 else Real.sigmoid (M_scale * (t - gridPt αbar G k))
  have hterm : ∀ m : Fin G, psi1D αbar G M_scale m t = F m.val - F (m.val + 1) := fun m ↦ by
    dsimp [psi1D, F]; by_cases h0 : m.val = 0
    · simp [h0, show (1 : ℕ) ≠ G by omega]
    · by_cases hG1 : m.val + 1 = G <;> simp [h0, hG1, show m.val ≠ G by omega]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ F k - F (k + 1)) G, Finset.sum_range_sub' F G]
  simp [F, show G ≠ 0 by omega]

/-- Outer coefficient `{0, ±1}` of the `a`-th sigmoid neuron representing `psi1D`. -/
noncomputable def psiCoef (G : ℕ) (m : Fin G) (a : Fin 2) : ℝ :=
  if m.val = 0 ∨ m.val + 1 = G then (if a.val = 0 then 1 else 0)
  else (if a.val = 0 then 1 else -1)

/-- Input slope `{0, ±M_scale}` of the `a`-th sigmoid neuron representing `psi1D`. -/
noncomputable def psiSlope (G : ℕ) (M_scale : ℝ) (m : Fin G) (a : Fin 2) : ℝ :=
  if m.val = 0 then (if a.val = 0 then -M_scale else 0)
  else if m.val + 1 = G then (if a.val = 0 then M_scale else 0) else M_scale

/-- Bias of the `a`-th sigmoid neuron representing `psi1D` at grid cell `m`. -/
noncomputable def psiBias (αbar : ℝ) (G : ℕ) (M_scale : ℝ) (m : Fin G) (a : Fin 2) : ℝ :=
  if m.val = 0 then (if a.val = 0 then M_scale * gridPt αbar G 1 else 0)
  else if m.val + 1 = G then (if a.val = 0 then -M_scale * gridPt αbar G m.val else 0)
  else -M_scale * gridPt αbar G (if a.val = 0 then m.val else m.val + 1)

lemma psi1D_eq_sum_two (αbar : ℝ) {G : ℕ} (M_scale : ℝ) (m : Fin G) (t : ℝ) :
    psi1D αbar G M_scale m t = ∑ a : Fin 2,
      psiCoef G m a * Real.sigmoid (psiSlope G M_scale m a * t + psiBias αbar G M_scale m a) := by
  rw [Fin.sum_univ_two]; dsimp [psi1D, psiCoef, psiSlope, psiBias]
  by_cases h0 : m.val = 0
  · simp [h0, ← Real.sigmoid_neg]; ring_nf
  · by_cases hG1 : m.val + 1 = G <;> simp [h0, hG1] <;> ring_nf

lemma abs_psiCoef_le (G : ℕ) (m : Fin G) (a : Fin 2) : |psiCoef G m a| ≤ 1 := by
  dsimp [psiCoef]; split_ifs <;> norm_num

lemma abs_psiSlope_le (G : ℕ) {M_scale : ℝ} (hM : 0 ≤ M_scale) (m : Fin G) (a : Fin 2) :
    |psiSlope G M_scale m a| ≤ M_scale := by
  dsimp [psiSlope]; split_ifs <;> simp [abs_of_nonneg hM, hM]

lemma abs_psiBias_le {αbar : ℝ} (hα : 0 ≤ αbar) {G : ℕ} (hG : 2 ≤ G) {M_scale : ℝ}
    (hM : 0 ≤ M_scale) (m : Fin G) (a : Fin 2) :
    |psiBias αbar G M_scale m a| ≤ αbar * M_scale := by
  dsimp [psiBias]; split_ifs <;> simp only [abs_mul, abs_neg, abs_zero, abs_of_nonneg hM]
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_gridPt_le hα (by omega) (by omega)) hM
  · positivity
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_gridPt_le hα (by omega) m.isLt.le) hM
  · positivity
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_gridPt_le hα (by omega) m.isLt.le) hM
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_gridPt_le hα (by omega) (by omega)) hM

/-- Index `Fin G` of the unique grid cell `[gridPt m, gridPt (m + 1))` containing `t ∈ [-αbar,
αbar)`. -/
noncomputable def gridIdx (αbar : ℝ) {G : ℕ} (hG : 1 ≤ G) (t : ℝ) : Fin G :=
  ⟨min (G - 1) (Nat.floor ((t + αbar) * (G : ℝ) / (2 * αbar))), by omega⟩

lemma mem_gridBox {αbar : ℝ} (hα : 0 < αbar) {G : ℕ} (hG : 1 ≤ G) {t : ℝ}
    (ht : t ∈ Set.Ico (-αbar) αbar) :
    t ∈ Set.Ico (gridPt αbar G (gridIdx αbar hG t).val)
      (gridPt αbar G ((gridIdx αbar hG t).val + 1)) := by
  set u : ℝ := (t + αbar) * (G : ℝ) / (2 * αbar); have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by linarith [ht.1]) hG0.le) (by positivity)
  have hfl_lt : Nat.floor u < G :=
    (Nat.floor_lt hu0).mpr (by rw [div_lt_iff₀ (by positivity)]; nlinarith [ht.2])
  rw [show (gridIdx αbar hG t).val = Nat.floor u by change min (G - 1) (Nat.floor u) = _; omega]
  have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le hu0) (by positivity : 0 ≤ 2 * αbar / G)
  have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one u) (by positivity : 0 < 2 * αbar / G)
  have heq : u * (2 * αbar / (G : ℝ)) = t + αbar := by dsimp [u]; field_simp [hα.ne', hG0.ne']
  have ha : ∀ a : ℝ, a * (2 * αbar / (G : ℝ)) = 2 * αbar * a / (G : ℝ) := fun a ↦ by ring
  rw [heq] at h1 h2; rw [ha] at h1 h2
  dsimp [gridPt]; push_cast at h2 ⊢; exact ⟨by linarith, by linarith⟩

private lemma sigmoid_neg_le_exp_neg (u : ℝ) : Real.sigmoid (-u) ≤ Real.exp (-u) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos u) (by linarith [Real.exp_pos u])

lemma psi1D_tail_le {αbar : ℝ} (hα : 0 < αbar) {G : ℕ} (hG : 2 ≤ G) {M_scale : ℝ}
    (hM : 0 ≤ M_scale) {m mStar : Fin G} {t : ℝ}
    (ht : t ∈ Set.Ico (gridPt αbar G mStar.val) (gridPt αbar G (mStar.val + 1)))
    {N₀ : ℕ} (hfar : N₀ + 1 ≤ Int.natAbs ((m.val : ℤ) - (mStar.val : ℤ))) :
    psi1D αbar G M_scale m t ≤ Real.exp (-(M_scale * (2 * αbar * (N₀ : ℝ) / (G : ℝ)))) := by
  have hG0 : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
  rcases (by omega : mStar.val + N₀ + 1 ≤ m.val ∨ m.val + N₀ + 1 ≤ mStar.val) with hm_hi | hm_lo
  · refine (show psi1D αbar G M_scale m t ≤ Real.sigmoid (M_scale * (t - gridPt αbar G m.val)) by
        dsimp [psi1D]; split_ifs <;> [omega; exact le_rfl;
          linarith [Real.sigmoid_nonneg (M_scale * (t - gridPt αbar G (m.val + 1)))]]).trans
      ((Real.sigmoid_monotone ?_).trans (sigmoid_neg_le_exp_neg _))
    have hle : ((mStar.val + 1 : ℕ) : ℝ) - (m.val : ℝ) ≤ -(N₀ : ℝ) := by
      have : ((mStar.val + N₀ + 1 : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hm_hi
      push_cast at this ⊢; linarith
    have hdiff : t - gridPt αbar G m.val ≤ -(2 * αbar * (N₀ : ℝ) / (G : ℝ)) := by
      calc t - gridPt αbar G m.val ≤ gridPt αbar G (mStar.val + 1) - gridPt αbar G m.val :=
              sub_le_sub_right ht.2.le _
        _ = 2 * αbar * (((mStar.val + 1 : ℕ) : ℝ) - (m.val : ℝ)) / (G : ℝ) := by
              dsimp [gridPt]; ring
        _ ≤ 2 * αbar * (-(N₀ : ℝ)) / (G : ℝ) := by gcongr
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left hdiff hM]
  · refine (show psi1D αbar G M_scale m t ≤
        Real.sigmoid (-(M_scale * (t - gridPt αbar G (m.val + 1)))) by
          rw [Real.sigmoid_neg]; dsimp [psi1D]; split_ifs with h0
          · simp [h0]
          · omega
          · linarith [Real.sigmoid_le_one (M_scale * (t - gridPt αbar G m.val))]).trans
      ((Real.sigmoid_monotone ?_).trans (sigmoid_neg_le_exp_neg _))
    have hle : (N₀ : ℝ) ≤ (mStar.val : ℝ) - ((m.val + 1 : ℕ) : ℝ) := by
      have : ((m.val + N₀ + 1 : ℕ) : ℝ) ≤ (mStar.val : ℝ) := by exact_mod_cast hm_lo
      push_cast at this ⊢; linarith
    have hdiff : 2 * αbar * (N₀ : ℝ) / (G : ℝ) ≤ t - gridPt αbar G (m.val + 1) := by
      calc 2 * αbar * (N₀ : ℝ) / (G : ℝ)
            ≤ 2 * αbar * ((mStar.val : ℝ) - ((m.val + 1 : ℕ) : ℝ)) / (G : ℝ) := by gcongr
        _ = gridPt αbar G mStar.val - gridPt αbar G (m.val + 1) := by dsimp [gridPt]; ring
        _ ≤ t - gridPt αbar G (m.val + 1) := sub_le_sub_right ht.1 _
    nlinarith [mul_le_mul_of_nonneg_left hdiff hM]

/-- Multi-index `(k, α)` of order `k ≤ q` and tuple `α : Fin k → Fin d` for multivariate Taylor
polynomials on `ℝ^d`. -/
abbrev TaylorIdx (d q : ℕ) : Type := Σ k : Fin (q + 1), (Fin k.val → Fin d)

/-- Multivariate Taylor coefficient `(k!)⁻¹ * D^k m(c)[e_{α_1}, ..., e_{α_k}]` at base point `c`.
-/
noncomputable def taylorCoeff {d q : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (idx : TaylorIdx d q) : ℝ :=
  ((idx.1.val.factorial : ℝ)⁻¹) *
    iteratedFDeriv ℝ idx.1.val m c (fun j ↦ EuclideanSpace.single (idx.2 j) (1 : ℝ))

/-- Multivariate Taylor polynomial of degree `q` of `m` around base point `c` evaluated at `x`. -/
noncomputable def taylorPoly {d q : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ idx : TaylorIdx d q, taylorCoeff m c idx * ∏ j : Fin idx.1.val, (x (idx.2 j) - c (idx.2 j))

lemma taylorPoly_def {d q : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) :
    taylorPoly (q := q) m c x =
      ∑ idx : TaylorIdx d q,
        taylorCoeff m c idx * ∏ j : Fin idx.1.val, (x (idx.2 j) - c (idx.2 j)) := rfl

private lemma cmmap_diag_eq_sum_basis {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    T (fun _ ↦ v) = ∑ α : Fin k → Fin d,
      (∏ j : Fin k, v (α j)) * T (fun j ↦ EuclideanSpace.single (α j) (1 : ℝ)) := by
  have hv : v = ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  change T.toMultilinearMap (fun _ ↦ ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ)) = _
  rw [MultilinearMap.map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  change T (fun j ↦ (v (α j)) • EuclideanSpace.single (α j) (1 : ℝ)) = _
  rw [T.map_smul_univ]; simp [smul_eq_mul]

lemma taylorCoeff_bound_on_closedCube {d : ℕ} (p C αbar : ℝ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : IsPSmooth p C m) :
    ∃ B_tay : ℝ, 0 ≤ B_tay ∧ ∀ c ∈ closedCube d αbar,
      ∀ idx : TaylorIdx d (smoothOrder p), |taylorCoeff m c idx| ≤ B_tay := by
  set q := smoothOrder p
  have hbd : ∀ idx : TaylorIdx d q, ∃ M_idx : ℝ, 0 ≤ M_idx ∧
      ∀ c ∈ closedCube d αbar, |taylorCoeff m c idx| ≤ M_idx := fun idx ↦ (by
    have hle : (idx.1.val : WithTop ℕ∞) ≤ (q : ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp idx.1.isLt))
    have hcont : Continuous (fun c ↦ taylorCoeff m c idx) :=
      continuous_const.mul ((continuous_eval_const _).comp (hm.1.continuous_iteratedFDeriv hle))
    by_cases hq0 : (closedCube d αbar).Nonempty
    · obtain ⟨B, hB⟩ :=
        (isCompact_closedCube d αbar).exists_bound_of_continuousOn hcont.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun c hc ↦
        le_trans (by simpa [Real.norm_eq_abs] using hB c hc) (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun c hc ↦ False.elim (hq0 ⟨c, hc⟩)⟩)
  choose M hM0 hM using hbd
  exact ⟨∑ idx : TaylorIdx d q, M idx, Finset.sum_nonneg fun idx _ ↦ hM0 idx, fun c hc idx ↦
    (hM idx c hc).trans (Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_univ idx))⟩

lemma fin_prod_abs_le_pow {k : ℕ} (f : Fin k → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j : Fin k, |f j| ≤ B) : |∏ j : Fin k, f j| ≤ B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, abs_mul, pow_succ']
    exact mul_le_mul (hf 0) (ih _ fun j ↦ hf j.succ) (abs_nonneg _) hB

lemma abs_sub_taylorPoly_le {d : ℕ} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : IsPSmooth p C m) (c x : EuclideanSpace ℝ (Fin d)) :
    |m x - taylorPoly (q := smoothOrder p) m c x| ≤
      ((smoothOrder p).factorial : ℝ)⁻¹ * (d : ℝ) ^ smoothOrder p * C * ‖x - c‖ ^ p := by
  set q := smoothOrder p; set s := smoothFrac p
  have hs0 : 0 < s := smoothFrac_pos hp; have hqs : (q : ℝ) + s = p := smoothOrder_add_smoothFrac p
  by_cases hq0 : q = 0
  · have htp : taylorPoly (q := q) m c x = m c := by
      dsimp [taylorPoly, taylorCoeff]; rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩ (fun k _ hne ↦ False.elim (hne (Fin.ext (by
        have := k.isLt; omega)))) (by simp)]
      simp [iteratedFDeriv_zero_apply]
    rw [htp, hq0, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, one_mul,
      show p = s by linarith [show (q : ℝ) = 0 by exact_mod_cast hq0]]
    have hq0' : smoothOrder p = 0 := hq0
    simpa [iteratedFDeriv_zero_apply] using (hq0' ▸ hm.2) Fin.elim0 x c
  · obtain ⟨n, hqn⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    have hq_cd : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (smoothOrder p : ℕ∞) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := m) (x := c) (y := x - c)
      (n := n) (fun τ _ ↦ (hm.1.of_le hq_cd).contDiffAt)
    rw [add_sub_cancel] at htay
    have hsum_split : taylorPoly (q := q) m c x =
        (∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k m c (fun _ ↦ x - c))
          + (q.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ q m c (fun _ ↦ x - c) := by
      dsimp [taylorPoly]; rw [Fintype.sum_sigma]
      simp_rw [fun k : Fin (q + 1) ↦ show (∑ α : Fin k.val → Fin d,
          taylorCoeff m c ⟨k, α⟩ * ∏ j : Fin k.val, (x (α j) - c (α j))) =
          (k.val.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k.val m c (fun _ ↦ x - c) by
        rw [cmmap_diag_eq_sum_basis _ (x - c), Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by dsimp [taylorCoeff]; ring]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ k m c (fun _ ↦ x - c)) (q + 1), hqn, Finset.sum_range_succ]
    have hint_const : (q.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ q m c (fun _ ↦ x - c) =
        (n.factorial : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..1,
          (1 - τ) ^ n * iteratedFDeriv ℝ q m c (fun _ ↦ x - c) := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_approx n, hqn,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]; ring
    have hcd1 : Continuous fun τ : ℝ ↦ (1 - τ) ^ n *
        (iteratedFDeriv ℝ q m (c + τ • (x - c)) (fun _ ↦ x - c)) :=
      ((continuous_const.sub continuous_id).pow n).mul ((continuous_eval_const _).comp
        ((hm.1.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_rfl)).comp
          (continuous_const.add (continuous_id.smul continuous_const))))
    have hcd2 : Continuous fun τ : ℝ ↦ (1 - τ) ^ n * iteratedFDeriv ℝ q m c (fun _ ↦ x - c) :=
      ((continuous_const.sub continuous_id).pow n).mul continuous_const
    rw [show m x - taylorPoly (q := q) m c x = (n.factorial : ℝ)⁻¹ * ∫ τ in (0 : ℝ)..1,
        (1 - τ) ^ n * (iteratedFDeriv ℝ q m (c + τ • (x - c)) (fun _ ↦ x - c) -
          iteratedFDeriv ℝ q m c (fun _ ↦ x - c)) by
        rw [htay, hsum_split, hint_const, show n + 1 = q from hqn.symm]; simp only [smul_eq_mul]
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub
          (hcd1.intervalIntegrable 0 1) (hcd2.intervalIntegrable 0 1)]
        exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by ring),
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpt_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖(1 - τ) ^ n * (iteratedFDeriv ℝ q m (c + τ • (x - c))
        (fun _ ↦ x - c) - iteratedFDeriv ℝ q m c (fun _ ↦ x - c))‖ ≤
          (1 - τ) ^ n * ((d : ℝ) ^ q * C * ‖x - c‖ ^ p) := fun τ hτ ↦ by
      have h1m : 0 ≤ (1 - τ) ^ n := pow_nonneg (sub_nonneg.mpr hτ.2) n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1m]; refine mul_le_mul_of_nonneg_left ?_ h1m
      rw [cmmap_diag_eq_sum_basis _ (x - c), cmmap_diag_eq_sum_basis _ (x - c),
        ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
      calc |∑ α : Fin q → Fin d, (∏ j : Fin q, (x - c) (α j)) *
              (iteratedFDeriv ℝ q m (c + τ • (x - c)) (fun j ↦ EuclideanSpace.single (α j) 1) -
               iteratedFDeriv ℝ q m c (fun j ↦ EuclideanSpace.single (α j) 1))|
          ≤ ∑ _ : Fin q → Fin d, ‖x - c‖ ^ q * (C * ‖x - c‖ ^ s) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
              rw [abs_mul]
              refine mul_le_mul (fin_prod_abs_le_pow (fun j ↦ (x - c) (α j)) (norm_nonneg _)
                  fun j ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) (α j))
                ((hm.2 α (c + τ • (x - c)) c).trans (by
                  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
                  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
                    (mul_nonneg hτ.1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) hτ.2)
                    hs0.le) hC)) (abs_nonneg _) (pow_nonneg (norm_nonneg _) q))
        _ = (d : ℝ) ^ q * C * ‖x - c‖ ^ p := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            rw [← hqs, Real.rpow_add' (norm_nonneg _) (by positivity), Real.rpow_natCast]; ring
    have hnorm := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one
        ((hcd1.sub hcd2).norm.intervalIntegrable (μ := volume) 0 1)
        ((((continuous_const.sub continuous_id).pow n).mul continuous_const).intervalIntegrable
          (μ := volume) 0 1) fun τ hτ ↦ by simpa [mul_sub] using hpt_bd τ hτ)
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq] at hnorm
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_one_sub_pow_approx n]
      at hnorm
    have hnorm' : |∫ τ in (0 : ℝ)..1, (1 - τ) ^ n * (iteratedFDeriv ℝ q m (c + τ • (x - c))
        (fun _ ↦ x - c) - iteratedFDeriv ℝ q m c (fun _ ↦ x - c))| ≤
        ((n + 1 : ℕ) : ℝ)⁻¹ * ((d : ℝ) ^ q * C * ‖x - c‖ ^ p) := by simpa [mul_sub] using hnorm
    calc (n.factorial : ℝ)⁻¹ * |∫ τ in (0 : ℝ)..1, _|
        ≤ (n.factorial : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ * ((d : ℝ) ^ q * C * ‖x - c‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hnorm' (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (q.factorial : ℝ)⁻¹ * (d : ℝ) ^ q * C * ‖x - c‖ ^ p := by
          rw [hqn, Nat.factorial_succ, Nat.cast_mul, mul_inv]; ring

end PartitionAndTaylor

end Papers.arxiv_2608_25743
