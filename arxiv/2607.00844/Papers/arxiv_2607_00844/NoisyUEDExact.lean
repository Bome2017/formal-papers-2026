module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.Defs

import Mathlib.Analysis.Matrix.PosDef
import Papers.arxiv_2607_00844.MatrixTools
import Papers.arxiv_2607_00844.NoisyUEDOpen
import Papers.arxiv_2607_00844.SingularValueTools
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Universal Experiment Design With Noisy Data: Exact Identification (`arXiv:2607.00844v1`)

This module formalizes Section 4.2 (`UED_noisy.tex:180-322`) and Appendix Section J–L
(`appendix.tex:615-716`) of Shakouri, van Waarde, and Camlibel (`arXiv:2607.00844v1`):

- **Uniform discreteness necessity (`prop:impossible_noisy`) and Footnote 4**:
  `prop_impossible_noisy_of_bounded_pairs`, `prop_impossible_noisy` (under bounded `SigmaPk`),
  `prop_impossible_noisy_of_nonisolated`, and `finite_of_isBounded_of_isUniformlyDiscrete`.
- **Noisy data informativity (`prop:data_best_noisy`, `\eqref{eq:rank_data_generalized_noisy}`)**:
  `prop_data_best_noisy` and `prop_data_best_noisy_singleton`.
- **Example (`ex:UED_noisy_unique`)**: `exUniqueSigmaPk`, `exUnique_gram_sub_225_posDef`,
  `exUnique_sigma3_ge_15`, `exUnique_two_sqrt_three_eps_lt_15`, and `exUnique_informative`.
- **Sufficient and enabling characterizations (`th:GM_noisy_generalized`,
  `th:ctrl_nec_noisy_unique`)**: `th_GM_noisy_generalized` and `th_ctrl_nec_noisy_unique`.
- **Example revisited (`UED_noisy.tex:282-322`)**:
  `exUnique_revisited_universal` (proving `u = [44, 4, 0]` is `exUniqueSigmaPk`-universal
  directly via `prop_data_best_noisy`) and `exUnique_revisited_scaled_satisfies_GM` /
  `exUnique_revisited_scaled_universal` (proving scaled `10 • u = [440, 40, 0]` satisfies
  `\eqref{eq:th:GM_noisy_generalized-1}`).

## Main declarations

- `Papers.«arxiv-2607.00844».prop_impossible_noisy`,
  `Papers.«arxiv-2607.00844».finite_of_isBounded_of_isUniformlyDiscrete`
- `Papers.«arxiv-2607.00844».prop_data_best_noisy`,
  `Papers.«arxiv-2607.00844».prop_data_best_noisy_singleton`
- `Papers.«arxiv-2607.00844».exUniqueSigmaPk`,
  `Papers.«arxiv-2607.00844».exUnique_gram_sub_225_posDef`,
  `Papers.«arxiv-2607.00844».exUnique_sigma3_ge_15`,
  `Papers.«arxiv-2607.00844».exUnique_informative`
- `Papers.«arxiv-2607.00844».th_GM_noisy_generalized`,
  `Papers.«arxiv-2607.00844».th_ctrl_nec_noisy_unique`
- `Papers.«arxiv-2607.00844».exUnique_revisited_universal`,
  `Papers.«arxiv-2607.00844».exUnique_revisited_scaled_satisfies_GM`,
  `Papers.«arxiv-2607.00844».exUnique_revisited_scaled_universal`

## Source correspondence

- `UED_noisy.tex` (`\label{prop:impossible_noisy}`, `\label{prop:data_best_noisy}`,
  `\label{eq:rank_data_generalized_noisy}`, `\label{ex:UED_noisy_unique}`,
  `\label{th:GM_noisy_generalized}`, `\label{eq:th:GM_noisy_generalized-1}`,
  `\label{th:ctrl_nec_noisy_unique}`, and Example revisited): `UED_noisy.tex:180-322` and
  `appendix.tex:615-716`.

## Formalization Notes

- `prop:impossible_noisy` (`UED_noisy.tex:191-194`) requires `SigmaPk` to be bounded (or to have
  an accumulation pair in a bounded subset; unbounded sets need not be uniformly discrete).
- In `ex:UED_noisy_unique` (`UED_noisy.tex:224`), `a_{12}` is a typo for `a_{21}`.
- In `th:GM_noisy_generalized` (`UED_noisy.tex:259-273`), `IsUniformlyDiscrete SigmaPk` is
  redundant given `eq:th:GM_noisy_generalized-1` and is omitted; `k ≤ n` is kept for
  `√(k + 1) ≤ √(n + 1)`.
- In Example revisited (`UED_noisy.tex:284-322`), `eq:th:GM_noisy_generalized-1` fails for
  `u = [44, 4, 0]` (`Errata.lean`), whereas `u` is still `SigmaPk`-universal via
  `prop:data_best_noisy` (`exUnique_revisited_universal`), and scaled `10 • u = [440, 40, 0]`
  satisfies `eq:th:GM_noisy_generalized-1` (`exUnique_revisited_scaled_satisfies_GM`).
-/

public section

open scoped ENNReal Matrix Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2607_00844

section ExactHelpers

private lemma singularValue_ge_of_norm_transpose_mulVec_ge {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Nonempty p] {M : Matrix p q ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : p → ℝ, c * euclidNorm v ≤ euclidNorm (Mᵀ *ᵥ v)) :
    M.rank = Fintype.card p ∧ c ≤ M.singularValue (Fintype.card p - 1) := by
  classical
  have hinj : Function.Injective M.vecMul := by
    intro v₁ v₂ hv
    have h0 : Mᵀ *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_transpose, Matrix.sub_vecMul, show v₁ ᵥ* M = v₂ ᵥ* M from hv, sub_self]
    have hle := hlow (v₁ - v₂)
    rw [h0, euclidNorm_zero] at hle
    exact sub_eq_zero.mp ((euclidNorm_eq_zero_iff _).mp
      (le_antisymm (by nlinarith) (euclidNorm_nonneg _)))
  have hrank : M.rank = Fintype.card p :=
    (Matrix.rank_eq_card_iff_vecMul_injective M).mpr hinj
  have hlin := LinearMap.singularValues_le_mul_of_norm_apply_le
    (A := Mᵀ.toEuclideanLin) (B := LinearMap.id) (c := c⁻¹)
    (fun x ↦ by
      rw [LinearMap.id_apply, ← euclidNorm_eq_norm_toLp]
      have hx : Mᵀ.toEuclideanLin x = WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp) := rfl
      rw [hx, ← euclidNorm_eq_norm_toLp]
      exact (le_inv_mul_iff₀ hc).mpr (by simpa [mul_comm] using hlow x.ofLp))
    (Fintype.card p - 1)
  have hid1 : (LinearMap.id : EuclideanSpace ℝ p →ₗ[ℝ] _).singularValues (Fintype.card p - 1) =
      1 := by
    have hlt : Fintype.card p - 1 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨Fintype.card p - 1, hlt⟩
    have hnorm := LinearMap.norm_apply_rightSingularBasis
      (LinearMap.id : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ p) idx
    rw [LinearMap.id_apply, LinearMap.id.rightSingularBasis.orthonormal.norm_eq_one idx] at hnorm
    exact hnorm.symm
  rw [hid1, ← Matrix.singularValue_def, Matrix.singularValue_transpose] at hlin
  have hmul := mul_le_mul_of_nonneg_left hlin hc.le
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  exact ⟨hrank, hmul⟩

private lemma MAB_transpose_mulVec_sq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) (v : n ⊕ m → ℝ) :
    euclidNorm ((MAB A B k)ᵀ *ᵥ v) ^ 2 =
      (∑ j : Fin k, ∑ a : m, (((A ^ (j : ℕ) * B)ᵀ *ᵥ (v ∘ Sum.inl)) a) ^ 2) +
        euclidNorm (v ∘ Sum.inr) ^ 2 := by
  have hcol0 : ∀ a : m, ((MAB A B k)ᵀ *ᵥ v) (0, a) = v (Sum.inr a) := fun a ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.transpose_apply, MAB_inl, MAB_inr, Matrix.one_apply]
  have hcolS : ∀ (j : Fin k) (a : m),
      ((MAB A B k)ᵀ *ᵥ v) (j.succ, a) = ((A ^ (j : ℕ) * B)ᵀ *ᵥ (v ∘ Sum.inl)) a := fun j a ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.transpose_apply, MAB_inl, MAB_inr, Matrix.mulVec, dotProduct]
  rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have h0 : (∑ a : m, ((MAB A B k)ᵀ *ᵥ v) (0, a) * ((MAB A B k)ᵀ *ᵥ v) (0, a)) =
      euclidNorm (v ∘ Sum.inr) ^ 2 := by
    rw [euclidNorm_sq, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hcol0 a]; rfl
  have htail : (∑ j : Fin k, ∑ a : m,
      ((MAB A B k)ᵀ *ᵥ v) (j.succ, a) * ((MAB A B k)ᵀ *ᵥ v) (j.succ, a)) =
      ∑ j : Fin k, ∑ a : m, (((A ^ (j : ℕ) * B)ᵀ *ᵥ (v ∘ Sum.inl)) a) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hcolS j a, sq]
  rw [h0, htail, add_comm]

private lemma spectralNorm_hankel1_le_of_euclidNorm_le {n : Type*} [Fintype n]
    {T : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {w : Fin T → n → ℝ} (hw : ∀ t, euclidNorm (w t) ≤ ε) :
    Matrix.spectralNorm (hankel1 w) ≤ Real.sqrt T * ε := by
  classical
  rw [spectralNorm_le_iff_euclidNorm (mul_nonneg (Real.sqrt_nonneg _) hε)]
  intro v
  refine (sq_le_sq₀ (euclidNorm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (euclidNorm_nonneg _))).mp ?_
  have hcs : ∀ i : n, ((hankel1 w *ᵥ v) i) ^ 2 ≤
      (∑ t : Fin T, (w t i) ^ 2) * euclidNorm v ^ 2 := fun i ↦ by
    have hmul : (hankel1 w *ᵥ v) i = ∑ t : Fin T, w t i * v t := by
      simp [Matrix.mulVec, dotProduct, hankel1_apply]
    rw [hmul, euclidNorm_sq, dotProduct]
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t ↦ w t i) v
  have hsum_w : (∑ t : Fin T, ∑ i : n, (w t i) ^ 2) ≤ (T : ℝ) * ε ^ 2 := by
    calc ∑ t : Fin T, ∑ i : n, (w t i) ^ 2
        = ∑ t : Fin T, euclidNorm (w t) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [euclidNorm_sq, dotProduct]; simp [sq]
      _ ≤ ∑ _t : Fin T, ε ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (euclidNorm_nonneg _) (hw t) 2
      _ = (T : ℝ) * ε ^ 2 := by simp [Finset.card_univ, Fintype.card_fin]
  calc euclidNorm (hankel1 w *ᵥ v) ^ 2
      = ∑ i : n, ((hankel1 w *ᵥ v) i) ^ 2 := by rw [euclidNorm_sq, dotProduct]; simp [sq]
    _ ≤ ∑ i : n, (∑ t : Fin T, (w t i) ^ 2) * euclidNorm v ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcs i
    _ = (∑ t : Fin T, ∑ i : n, (w t i) ^ 2) * euclidNorm v ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_comm]
    _ ≤ (T : ℝ) * ε ^ 2 * euclidNorm v ^ 2 :=
        mul_le_mul_of_nonneg_right hsum_w (sq_nonneg _)
    _ = (Real.sqrt T * ε * euclidNorm v) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]

private lemma spectralNorm_fromCols_zero_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (F : Matrix n n ℝ) :
    Matrix.spectralNorm (Matrix.fromCols F (0 : Matrix n m ℝ)) ≤ Matrix.spectralNorm F := by
  rw [spectralNorm_le_iff_euclidNorm (Matrix.spectralNorm_nonneg F)]
  intro v
  have hmv : Matrix.fromCols F (0 : Matrix n m ℝ) *ᵥ v = F *ᵥ (v ∘ Sum.inl) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hv_le : euclidNorm (v ∘ Sum.inl) ≤ euclidNorm v := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
    rw [euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  rw [hmv]
  exact (euclidNorm_mulVec_le F (v ∘ Sum.inl)).trans
    (mul_le_mul_of_nonneg_left hv_le (Matrix.spectralNorm_nonneg F))

end ExactHelpers

/-! ### 1. Necessity of Uniform Discreteness (`prop:impossible_noisy`) and Footnote 4 -/

section ImpossibleNoisy

private noncomputable def rolloutAux {n m : Type*} [Fintype n] [Fintype m] {T : ℕ}
    (u : Fin T → m → ℝ) (p : Matrix n n ℝ × Matrix n m ℝ) : ℕ → n → ℝ
  | 0 => 0
  | t + 1 => if h : t < T then p.1 *ᵥ rolloutAux u p t + p.2 *ᵥ u ⟨t, h⟩ else 0

/-- **Bounded-cluster impossibility (`prop:impossible_noisy`)**:
if `0 < ε` and `SigmaPk` contains arbitrarily close distinct pairs inside a spectral-norm ball
of radius `R`, then `SigmaPk` does not enable universal experiment design for exact
identification (`ρ = 0`). -/
theorem prop_impossible_noisy_of_bounded_pairs {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hcluster : ∃ R : ℝ, ∀ δ > 0, ∃ p ∈ SigmaPk, ∃ q ∈ SigmaPk,
      p ≠ q ∧ pairSpectralNorm p ≤ R ∧ pairSpectralNorm (p - q) < δ) :
    ¬ EnablesUniversalDesign SigmaPk ε 0 := by
  intro hen
  rw [enablesUniversalDesign_iff] at hen
  obtain ⟨T, hT, u, hu⟩ := hen
  obtain ⟨R, hcl⟩ := hcluster
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  let Umax : ℝ := ∑ t : Fin T, euclidNorm (u t)
  have hUmax_nn : 0 ≤ Umax := Finset.sum_nonneg fun _ _ ↦ euclidNorm_nonneg _
  have hu_le : ∀ t : Fin T, euclidNorm (u t) ≤ Umax := fun t ↦
    Finset.single_le_sum (fun _ _ ↦ euclidNorm_nonneg _) (Finset.mem_univ t)
  let Xbound : ℕ → ℝ := Nat.rec 0 (fun _ b ↦ R₀ * b + R₀ * Umax)
  have hXb_nn : ∀ t : ℕ, 0 ≤ Xbound t := fun t ↦ by
    induction t with
    | zero => exact le_refl 0
    | succ t ih => exact add_nonneg (mul_nonneg hR₀_nn ih) (mul_nonneg hR₀_nn hUmax_nn)
  have hroll_le : ∀ p : Matrix n n ℝ × Matrix n m ℝ, pairSpectralNorm p ≤ R₀ → ∀ t : ℕ,
      euclidNorm (rolloutAux u p t) ≤ Xbound t := fun p hp t ↦ by
    have hA : Matrix.spectralNorm p.1 ≤ R₀ := (spectralNorm_fst_le_pairSpectralNorm p).trans hp
    have hB : Matrix.spectralNorm p.2 ≤ R₀ := (spectralNorm_snd_le_pairSpectralNorm p).trans hp
    induction t with
    | zero => simp [rolloutAux, Xbound]
    | succ t ih =>
        dsimp only [rolloutAux, Xbound]
        split_ifs with ht
        · calc euclidNorm (p.1 *ᵥ rolloutAux u p t + p.2 *ᵥ u ⟨t, ht⟩)
              ≤ euclidNorm (p.1 *ᵥ rolloutAux u p t) + euclidNorm (p.2 *ᵥ u ⟨t, ht⟩) :=
                euclidNorm_add_le _ _
            _ ≤ Matrix.spectralNorm p.1 * euclidNorm (rolloutAux u p t) +
                  Matrix.spectralNorm p.2 * euclidNorm (u ⟨t, ht⟩) :=
                add_le_add (euclidNorm_mulVec_le p.1 _) (euclidNorm_mulVec_le p.2 _)
            _ ≤ R₀ * Xbound t + R₀ * Umax :=
                add_le_add (mul_le_mul hA ih (euclidNorm_nonneg _) hR₀_nn)
                  (mul_le_mul hB (hu_le ⟨t, ht⟩) (euclidNorm_nonneg _) hR₀_nn)
        · simp only [euclidNorm_zero]
          exact add_nonneg (mul_nonneg hR₀_nn (hXb_nn t)) (mul_nonneg hR₀_nn hUmax_nn)
  let Xmax : ℝ := ∑ t : Fin (T + 1), Xbound t
  have hXmax_nn : 0 ≤ Xmax := Finset.sum_nonneg fun t _ ↦ hXb_nn t
  let D : ℝ := Real.sqrt (Xmax ^ 2 + Umax ^ 2) + 1
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := ε / D
  have hδ_pos : 0 < δ := div_pos hε hD_pos
  obtain ⟨p, hp, q, hq, hne, hpR, hpq_lt⟩ := hcl δ hδ_pos
  have hpR₀ : pairSpectralNorm p ≤ R₀ := hpR.trans (le_max_left R 0)
  let x : Fin (T + 1) → n → ℝ := fun t ↦ rolloutAux u p t
  have hx_p : (u, x) ∈ restrictedBehavior p.1 p.2 ε T := by
    rw [mem_restrictedBehavior_iff hε.le]
    refine ⟨0, fun _ ↦ by simp [hε.le], fun t ↦ ?_⟩
    simp only [x, Fin.val_succ, Fin.val_castSucc, rolloutAux, t.isLt, ↓reduceDIte, Pi.zero_apply,
      add_zero, Fin.eta]
  let w' : Fin T → n → ℝ := fun t ↦
    Matrix.fromCols (p - q).1 (p - q).2 *ᵥ Sum.elim (x t.castSucc) (u t)
  have hx_q : (u, x) ∈ restrictedBehavior q.1 q.2 ε T := by
    rw [mem_restrictedBehavior_iff hε.le]
    refine ⟨w', fun t ↦ ?_, fun t ↦ ?_⟩
    · have hxt : euclidNorm (x t.castSucc) ≤ Xmax :=
        (hroll_le p hpR₀ t.castSucc).trans
          (Finset.single_le_sum (f := fun s : Fin (T + 1) ↦ Xbound s)
            (fun s _ ↦ hXb_nn s) (Finset.mem_univ t.castSucc))
      have hz_sq : euclidNorm (Sum.elim (x t.castSucc) (u t)) ^ 2 ≤ Xmax ^ 2 + Umax ^ 2 := by
        rw [euclidNorm_sq, dotProduct, Fintype.sum_sum_type]
        have h1 : (∑ i : n, x t.castSucc i * x t.castSucc i) = euclidNorm (x t.castSucc) ^ 2 := by
          rw [euclidNorm_sq, dotProduct]
        have h2 : (∑ a : m, u t a * u t a) = euclidNorm (u t) ^ 2 := by
          rw [euclidNorm_sq, dotProduct]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [h1, h2]
        exact add_le_add (pow_le_pow_left₀ (euclidNorm_nonneg _) hxt 2)
          (pow_le_pow_left₀ (euclidNorm_nonneg _) (hu_le t) 2)
      have hz_le : euclidNorm (Sum.elim (x t.castSucc) (u t)) ≤ D := by
        have hsq := (sq_le_sq₀ (euclidNorm_nonneg _) (Real.sqrt_nonneg _)).mp
          (hz_sq.trans_eq (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm)
        linarith
      calc euclidNorm (w' t)
          ≤ Matrix.spectralNorm (Matrix.fromCols (p - q).1 (p - q).2) *
              euclidNorm (Sum.elim (x t.castSucc) (u t)) := euclidNorm_mulVec_le _ _
        _ = pairSpectralNorm (p - q) * euclidNorm (Sum.elim (x t.castSucc) (u t)) := by
            rw [pairSpectralNorm_def]
        _ ≤ δ * D := mul_le_mul hpq_lt.le hz_le (euclidNorm_nonneg _) hδ_pos.le
        _ = ε := div_mul_cancel₀ ε hD_pos.ne'
    · have hpx : x t.succ = p.1 *ᵥ x t.castSucc + p.2 *ᵥ u t := by
        simp only [x, Fin.val_succ, Fin.val_castSucc, rolloutAux, t.isLt, ↓reduceDIte, Fin.eta]
      rw [hpx]
      ext i
      simp [w', Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      ring
  have hinf := (isUniversalInput_iff.mp hu) p hp x hx_p
  rw [isInformativeFor_zero_iff] at hinf
  exact hne (hinf ⟨mem_consistentSystems_iff.mpr hx_p, hp⟩
    ⟨mem_consistentSystems_iff.mpr hx_q, hq⟩)

/-- **Proposition 6 (`prop:impossible_noisy`, `UED_noisy.tex:191-194`)**:
if `0 < ε` and `SigmaPk` is bounded and enables universal experiment design for exact
identification (`ρ = 0`), then `SigmaPk` is uniformly discrete. -/
theorem prop_impossible_noisy {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hbdd : Bornology.IsBounded SigmaPk) :
    EnablesUniversalDesign SigmaPk ε 0 → IsUniformlyDiscrete SigmaPk := by
  intro hen
  by_contra hnot
  rw [isUniformlyDiscrete_iff] at hnot
  push Not at hnot
  obtain ⟨R, hR⟩ := isBounded_pair_iff_pairSpectralNorm.mp hbdd
  refine prop_impossible_noisy_of_bounded_pairs hε ⟨R, fun δ hδ ↦ ?_⟩ hen
  obtain ⟨p, hp, q, hq, hne, hlt⟩ := hnot δ hδ
  exact ⟨p, hp, q, hq, hne, hR p hp, hlt⟩

/-- Unbounded-set specialization of `prop:impossible_noisy`: if `SigmaPk` has a non-isolated point
and `0 < ε`, then `SigmaPk` does not enable universal experiment design for exact identification. -/
theorem prop_impossible_noisy_of_nonisolated {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε : ℝ} (hε : 0 < ε)
    {p : Matrix n n ℝ × Matrix n m ℝ} (hp : p ∈ SigmaPk)
    (hnoniso : ∀ δ > 0, ∃ q ∈ SigmaPk, q ≠ p ∧ pairSpectralNorm (p - q) < δ) :
    ¬ EnablesUniversalDesign SigmaPk ε 0 :=
  prop_impossible_noisy_of_bounded_pairs hε ⟨pairSpectralNorm p, fun δ hδ ↦ by
    obtain ⟨q, hq, hne, hlt⟩ := hnoniso δ hδ
    exact ⟨p, hp, q, hq, hne.symm, le_rfl, hlt⟩⟩

/-- **Footnote 4 (`UED_noisy.tex:279`)**: any bounded and uniformly discrete subset
`SigmaPk ⊆ ℝ^{n × n} × ℝ^{n × m}` is finite. -/
theorem finite_of_isBounded_of_isUniformlyDiscrete {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)}
    (hbdd : Bornology.IsBounded SigmaPk) (hdisc : IsUniformlyDiscrete SigmaPk) :
    SigmaPk.Finite := by
  obtain ⟨δ, hδ_pos, hδ⟩ := isUniformlyDiscrete_iff.mp hdisc
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : Matrix n n ℝ × Matrix n m ℝ)).mp hbdd
  have htb : TotallyBounded (Metric.closedBall (0 : Matrix n n ℝ × Matrix n m ℝ) r) :=
    (isCompact_closedBall _ _).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (δ / 4) (by positivity)
  have hsub : SigmaPk ⊆ ⋃ c ∈ t, (SigmaPk ∩ Metric.ball c (δ / 4)) := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.mp (ht_cov (hr hp))
    exact Set.mem_iUnion₂.mpr ⟨c, hc, hp, hpc⟩
  refine Set.Finite.subset (ht_fin.biUnion fun c _ ↦ Set.Subsingleton.finite ?_) hsub
  rintro p ⟨hp, hpc⟩ q ⟨hq, hqc⟩
  by_contra hne
  have hdist : dist p q < δ / 2 := by
    have h1 : dist p c < δ / 4 := Metric.mem_ball.mp hpc
    have h2 : dist c q < δ / 4 := by rw [dist_comm]; exact Metric.mem_ball.mp hqc
    linarith [dist_triangle p c q]
  have hpair : pairSpectralNorm (p - q) ≤ 2 * dist p q := by
    have h1 : Matrix.spectralNorm (p - q).1 ≤ dist p q := by
      rw [dist_eq_norm]; exact norm_fst_le (p - q)
    have h2 : Matrix.spectralNorm (p - q).2 ≤ dist p q := by
      rw [dist_eq_norm]; exact norm_snd_le (p - q)
    exact (pairSpectralNorm_le_add (p - q)).trans (by linarith)
  linarith [hδ p hp q hq hne]

end ImpossibleNoisy

/-! ### 2. Informative Data Condition (`prop:data_best_noisy`) -/

section DataBestNoisy

/-- **Proposition 7 (`prop:data_best_noisy`, `\eqref{eq:rank_data_generalized_noisy}`,
`UED_noisy.tex:198-211`)**: if `‖[F G] [H₁(x_{[0,T-1]}); H₁(u_{[0,T-1]})]‖ > 2 √T ε` for all
nonzero `(F, G) ∈ SigmaPk - SigmaPk`, then `(u, x)` is `SigmaPk`-informative for exact
identification (`ρ = 0`). -/
theorem prop_data_best_noisy {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    {T : ℕ} {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hsig : ∀ q ∈ SigmaPk - SigmaPk, q ≠ 0 →
      2 * Real.sqrt T * ε < Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix u x)) :
    IsInformativeFor SigmaPk ε 0 T u x := by
  rw [isInformativeFor_zero_iff]
  rintro p₁ ⟨hp₁_cons, hp₁_pk⟩ p₂ ⟨hp₂_cons, hp₂_pk⟩
  by_contra hne
  have hbeh₁ := mem_consistentSystems_iff.mp hp₁_cons
  have hbeh₂ := mem_consistentSystems_iff.mp hp₂_cons
  rw [mem_restrictedBehavior_iff hε] at hbeh₁ hbeh₂
  obtain ⟨w₁, hw₁, hx₁⟩ := hbeh₁
  obtain ⟨w₂, hw₂, hx₂⟩ := hbeh₂
  have hid : Matrix.fromCols (p₁.1 - p₂.1) (p₁.2 - p₂.2) * dataMatrix u x =
      hankel1 w₂ - hankel1 w₁ := by
    ext i t
    have hdiff := congrArg (fun z : n → ℝ ↦ z i) ((hx₁ t).symm.trans (hx₂ t))
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, dataMatrix_def, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, hankel1_apply, statePrefix_apply, Matrix.sub_apply,
      Pi.add_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib] at hdiff ⊢
    linarith
  have hnorm_w₁ := spectralNorm_hankel1_le_of_euclidNorm_le hε hw₁
  have hnorm_w₂ := spectralNorm_hankel1_le_of_euclidNorm_le hε hw₂
  have hupper : Matrix.spectralNorm
      (Matrix.fromCols (p₁.1 - p₂.1) (p₁.2 - p₂.2) * dataMatrix u x) ≤
      2 * Real.sqrt T * ε := by
    rw [hid, sub_eq_add_neg]
    calc Matrix.spectralNorm (hankel1 w₂ + -hankel1 w₁)
        ≤ Matrix.spectralNorm (hankel1 w₂) + Matrix.spectralNorm (-hankel1 w₁) :=
          Matrix.spectralNorm_add_le _ _
      _ = Matrix.spectralNorm (hankel1 w₂) + Matrix.spectralNorm (hankel1 w₁) := by
          rw [Matrix.spectralNorm_neg]
      _ ≤ Real.sqrt T * ε + Real.sqrt T * ε := add_le_add hnorm_w₂ hnorm_w₁
      _ = 2 * Real.sqrt T * ε := by ring
  have hmem : p₁ - p₂ ∈ SigmaPk - SigmaPk := Set.mem_sub.mpr ⟨p₁, hp₁_pk, p₂, hp₂_pk, rfl⟩
  have hne0 : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hs := hsig (p₁ - p₂) hmem hne0
  simp only [Prod.fst_sub, Prod.snd_sub] at hs
  linarith

/-- Singleton-intersection corollary of `prop_data_best_noisy`: when `(A_true, B_true) ∈ SigmaPk`
is consistent with `(u, x)`, the consistent prior-knowledge set equals `{(A_true, B_true)}`. -/
theorem prop_data_best_noisy_singleton {n m : Type*} [Fintype n] [Fintype m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    {T : ℕ} {A_true : Matrix n n ℝ} {B_true : Matrix n m ℝ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (htrue_pk : (A_true, B_true) ∈ SigmaPk)
    (htrue_beh : (u, x) ∈ restrictedBehavior A_true B_true ε T)
    (hsig : ∀ q ∈ SigmaPk - SigmaPk, q ≠ 0 →
      2 * Real.sqrt T * ε < Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix u x)) :
    consistentSystems ε T u x ∩ SigmaPk = {(A_true, B_true)} := by
  classical
  have hinf := prop_data_best_noisy hε hsig
  rw [isInformativeFor_zero_iff] at hinf
  have hmem : (A_true, B_true) ∈ consistentSystems ε T u x ∩ SigmaPk :=
    ⟨mem_consistentSystems_iff.mpr htrue_beh, htrue_pk⟩
  ext p
  exact ⟨fun hp ↦ hinf hp hmem, fun hp ↦ hp ▸ hmem⟩

end DataBestNoisy

/-! ### 3. Example `ex:UED_noisy_unique` (`UED_noisy.tex:215-255`) -/

section ExUnique

/-- State matrix `A(a, b) = [[0, 1], [a, b]]` from `ex:UED_noisy_unique`. -/
def exUniqueA (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then a else b)

@[simp] theorem exUniqueA_apply (a b : ℝ) (i j : Fin 2) :
    exUniqueA a b i j = if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then a else b) := by
  rfl

/-- Input matrix `B = [[0], [1]]` from `ex:UED_noisy_unique`. -/
def exUniqueB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

@[simp] theorem exUniqueB_apply (i : Fin 2) (j : Fin 1) :
    exUniqueB i j = if i = 0 then 0 else 1 := by rfl

/-- Prior knowledge set `Σ_pk` with integer parameters `a, b ∈ [-5, 5]` from
`ex:UED_noisy_unique` (`UED_noisy.tex:219-225`, correcting the typo `a_{12}` to `a_{21}`). -/
def exUniqueSigmaPk : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ) :=
  {p | ∃ a b : ℤ, -5 ≤ a ∧ a ≤ 5 ∧ -5 ≤ b ∧ b ≤ 5 ∧ p = (exUniqueA a b, exUniqueB)}

theorem exUniqueSigmaPk_def :
    exUniqueSigmaPk = {p | ∃ a b : ℤ, -5 ≤ a ∧ a ≤ 5 ∧ -5 ≤ b ∧ b ≤ 5 ∧
      p = (exUniqueA a b, exUniqueB)} := by rfl

@[simp] theorem mem_exUniqueSigmaPk_iff
    {p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ} :
    p ∈ exUniqueSigmaPk ↔
      ∃ a b : ℤ, -5 ≤ a ∧ a ≤ 5 ∧ -5 ≤ b ∧ b ≤ 5 ∧ p = (exUniqueA a b, exUniqueB) :=
  Iff.rfl

/-- True state matrix `A_true = [[0, 1], [2, -3]]` from `ex:UED_noisy_unique`. -/
def exUniqueATrue : Matrix (Fin 2) (Fin 2) ℝ := exUniqueA 2 (-3)

@[simp] theorem exUniqueATrue_def : exUniqueATrue = exUniqueA 2 (-3) := by rfl

/-- True input matrix `B_true = [[0], [1]]` from `ex:UED_noisy_unique`. -/
def exUniqueBTrue : Matrix (Fin 2) (Fin 1) ℝ := exUniqueB

@[simp] theorem exUniqueBTrue_def : exUniqueBTrue = exUniqueB := by rfl

/-- Input signal `u = [44, 4, 0]` (`T = 3`) from `ex:UED_noisy_unique`. -/
def exUniqueU : Fin 3 → Fin 1 → ℝ :=
  fun t _ ↦ if (t : ℕ) = 0 then 44 else if (t : ℕ) = 1 then 4 else 0

@[simp] theorem exUniqueU_apply (t : Fin 3) (a : Fin 1) :
    exUniqueU t a = if (t : ℕ) = 0 then 44 else if (t : ℕ) = 1 then 4 else 0 := by rfl

/-- State trajectory `x = [[0, 10], [10, 14], [14, -18], [-18, 82]]` from
`ex:UED_noisy_unique`. -/
def exUniqueX : Fin 4 → Fin 2 → ℝ :=
  fun t i ↦ match (t : ℕ), (i : ℕ) with
    | 0, 0 => 0
    | 0, 1 => 10
    | 1, 0 => 10
    | 1, 1 => 14
    | 2, 0 => 14
    | 2, 1 => -18
    | 3, 0 => -18
    | 3, 1 => 82
    | _, _ => 0

@[simp] theorem exUniqueX_apply (t : Fin 4) (i : Fin 2) :
    exUniqueX t i = match (t : ℕ), (i : ℕ) with
      | 0, 0 => 0
      | 0, 1 => 10
      | 1, 0 => 10
      | 1, 1 => 14
      | 2, 0 => 14
      | 2, 1 => -18
      | 3, 0 => -18
      | 3, 1 => 82
      | _, _ => 0 := by rfl

theorem exUnique_true_mem : (exUniqueATrue, exUniqueBTrue) ∈ exUniqueSigmaPk :=
  ⟨2, -3, by omega, by omega, by omega, by omega, by simp⟩

theorem exUnique_data_consistent :
    (exUniqueATrue, exUniqueBTrue) ∈ consistentSystems (1 / 100) 3 exUniqueU exUniqueX := by
  rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff (by norm_num)]
  refine ⟨0, fun _ ↦ by simp, fun t ↦ ?_⟩
  fin_cases t <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Every nonzero difference `q ∈ exUniqueSigmaPk - exUniqueSigmaPk` satisfies
`1 ≤ pairSpectralNorm q` (`UED_noisy.tex:240-242`). -/
theorem exUniqueSigmaPk_diff_norm_ge_one
    {q : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ}
    (hq : q ∈ exUniqueSigmaPk - exUniqueSigmaPk) (hq0 : q ≠ 0) :
    1 ≤ pairSpectralNorm q := by
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Set.mem_sub.mp hq
  obtain ⟨a₁, b₁, _, _, _, _, rfl⟩ := hp₁
  obtain ⟨a₂, b₂, _, _, _, _, rfl⟩ := hp₂
  have hab_ne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
    by_contra! h
    apply hq0
    ext i j <;> simp [h.1, h.2]
  by_cases ha : a₁ ≠ a₂
  · let v : Fin 2 ⊕ Fin 1 → ℝ := fun k ↦ if k = Sum.inl 0 then 1 else 0
    have hv : euclidNorm v = 1 := by
      simp [v, euclidNorm_def, dotProduct]
    have hge : 1 ≤ |(a₁ : ℝ) - a₂| := by
      have h1 : (1 : ℤ) ≤ |a₁ - a₂| := Int.one_le_abs (sub_ne_zero.mpr ha)
      exact_mod_cast h1
    have hmul : |(a₁ : ℝ) - a₂| ≤ euclidNorm (Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
        (exUniqueB - exUniqueB) *ᵥ v) := by
      have h1 : (Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
          (exUniqueB - exUniqueB) *ᵥ v) 1 = (a₁ : ℝ) - a₂ := by
        simp [v, Matrix.mulVec, dotProduct]
      rw [← h1]
      refine (sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg _)).mp ?_
      rw [sq_abs, euclidNorm_sq, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg ((Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
        (exUniqueB - exUniqueB) *ᵥ v) 0)]
    calc (1 : ℝ) ≤ |(a₁ : ℝ) - a₂| := hge
      _ ≤ euclidNorm (Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
            (exUniqueB - exUniqueB) *ᵥ v) := hmul
      _ ≤ pairSpectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂, exUniqueB - exUniqueB) *
            euclidNorm v := by
          rw [pairSpectralNorm_def]; exact euclidNorm_mulVec_le _ _
      _ = pairSpectralNorm ((exUniqueA a₁ b₁, exUniqueB) - (exUniqueA a₂ b₂, exUniqueB)) := by
          rw [hv, mul_one]; rfl
  · have hb : b₁ ≠ b₂ := hab_ne.resolve_left ha
    let v : Fin 2 ⊕ Fin 1 → ℝ := fun k ↦ if k = Sum.inl 1 then 1 else 0
    have hv : euclidNorm v = 1 := by
      simp [v, euclidNorm_def, dotProduct]
    have hge : 1 ≤ |(b₁ : ℝ) - b₂| := by
      have h1 : (1 : ℤ) ≤ |b₁ - b₂| := Int.one_le_abs (sub_ne_zero.mpr hb)
      exact_mod_cast h1
    have hmul : |(b₁ : ℝ) - b₂| ≤ euclidNorm (Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
        (exUniqueB - exUniqueB) *ᵥ v) := by
      have h1 : (Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
          (exUniqueB - exUniqueB) *ᵥ v) 1 = (b₁ : ℝ) - b₂ := by
        simp [v, Matrix.mulVec, dotProduct]
      rw [← h1]
      refine (sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg _)).mp ?_
      rw [sq_abs, euclidNorm_sq, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg ((Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
        (exUniqueB - exUniqueB) *ᵥ v) 0)]
    calc (1 : ℝ) ≤ |(b₁ : ℝ) - b₂| := hge
      _ ≤ euclidNorm (Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
            (exUniqueB - exUniqueB) *ᵥ v) := hmul
      _ ≤ pairSpectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂, exUniqueB - exUniqueB) *
            euclidNorm v := by
          rw [pairSpectralNorm_def]; exact euclidNorm_mulVec_le _ _
      _ = pairSpectralNorm ((exUniqueA a₁ b₁, exUniqueB) - (exUniqueA a₂ b₂, exUniqueB)) := by
          rw [hv, mul_one]; rfl

theorem exUniqueSigmaPk_isUniformlyDiscrete : IsUniformlyDiscrete exUniqueSigmaPk := by
  rw [isUniformlyDiscrete_iff]
  refine ⟨1, one_pos, fun p hp q hq hne ↦ ?_⟩
  exact exUniqueSigmaPk_diff_norm_ge_one (Set.mem_sub.mpr ⟨p, hp, q, hq, rfl⟩) (sub_ne_zero.mpr hne)

theorem exUniqueSigmaPk_isBounded : Bornology.IsBounded exUniqueSigmaPk := by
  rw [isBounded_pair_iff_pairSpectralNorm]
  refine ⟨8, ?_⟩
  rintro p ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩
  rw [pairSpectralNorm_def, spectralNorm_le_iff_euclidNorm (by norm_num)]
  intro v
  have ha_sq : (a : ℝ) ^ 2 ≤ 25 := by
    have h1 : |(a : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨ha0, ha1⟩
    calc (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ 5 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 25 := by norm_num
  have hb_sq : (b : ℝ) ^ 2 ≤ 25 := by
    have h1 : |(b : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨hb0, hb1⟩
    calc (b : ℝ) ^ 2 = |(b : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ 5 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 25 := by norm_num
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg (by norm_num) (euclidNorm_nonneg _))).mp ?_
  have hv_sq : euclidNorm v ^ 2 = v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2 + v (Sum.inr 0) ^ 2 := by
    rw [euclidNorm_sq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    ring
  have hmv0 : (Matrix.fromCols (exUniqueA a b) exUniqueB *ᵥ v) 0 = v (Sum.inl 1) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hmv1 : (Matrix.fromCols (exUniqueA a b) exUniqueB *ᵥ v) 1 =
      (a : ℝ) * v (Sum.inl 0) + (b : ℝ) * v (Sum.inl 1) + v (Sum.inr 0) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hcs : ((a : ℝ) * v (Sum.inl 0) + (b : ℝ) * v (Sum.inl 1) + v (Sum.inr 0)) ^ 2 ≤
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 1) *
        (v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2 + v (Sum.inr 0) ^ 2) := by
    nlinarith [sq_nonneg ((a : ℝ) * v (Sum.inl 1) - (b : ℝ) * v (Sum.inl 0)),
      sq_nonneg ((a : ℝ) * v (Sum.inr 0) - v (Sum.inl 0)),
      sq_nonneg ((b : ℝ) * v (Sum.inr 0) - v (Sum.inl 1))]
  rw [mul_pow, euclidNorm_sq, dotProduct, Fin.sum_univ_two, hmv0, hmv1, hv_sq]
  nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]

/-- Exact positive-definiteness certificate `Hᵀ H - 225 I ≻ 0` for
`H = dataMatrix exUniqueU exUniqueX` (`ex:UED_noisy_unique`, `UED_noisy.tex:252`). -/
theorem exUnique_gram_sub_225_posDef :
    ((dataMatrix exUniqueU exUniqueX)ᵀ * dataMatrix exUniqueU exUniqueX -
      (225 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have hH : ((dataMatrix exUniqueU exUniqueX)ᵀ * dataMatrix exUniqueU exUniqueX).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
    exact hH.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  · let H := dataMatrix exUniqueU exUniqueX
    have hv0 : H *ᵥ v = fun r ↦ match r with
        | Sum.inl 0 => 10 * v 1 + 14 * v 2
        | Sum.inl 1 => 10 * v 0 + 14 * v 1 - 18 * v 2
        | Sum.inr 0 => 44 * v 0 + 4 * v 1 := by
      ext (i | a)
      · fin_cases i
        · simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, dataMatrix_def, hankel1_apply,
            statePrefix_apply]
        · simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, dataMatrix_def, hankel1_apply,
            statePrefix_apply]
          ring
      · fin_cases a
        simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, dataMatrix_def, hankel1_apply]
    have hquad : star v ⬝ᵥ (Hᵀ * H - (225 : ℝ) • 1) *ᵥ v =
        (10 * v 1 + 14 * v 2) ^ 2 + (10 * v 0 + 14 * v 1 - 18 * v 2) ^ 2 +
          (44 * v 0 + 4 * v 1) ^ 2 - 225 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      have hdot : v ⬝ᵥ ((Hᵀ * H) *ᵥ v) = (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at *
      rw [hdot, hv0]
      simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    have hchol : (57701 : ℝ) * 1811 * (star v ⬝ᵥ (Hᵀ * H - (225 : ℝ) • 1) *ᵥ v) =
        57701 * (1811 * v 0 + 316 * v 1 - 180 * v 2) ^ 2 +
          (57701 * v 1 - 145952 * v 2) ^ 2 + 7654972041 * v 2 ^ 2 := by
      rw [hquad]; ring
    by_contra! hle
    have hlhs : (57701 : ℝ) * 1811 * (star v ⬝ᵥ (Hᵀ * H - (225 : ℝ) • 1) *ᵥ v) ≤ 0 := by nlinarith
    rw [hchol] at hlhs
    have hsq1 : 57701 * (1811 * v 0 + 316 * v 1 - 180 * v 2) ^ 2 ≥ 0 := by positivity
    have hsq2 : (57701 * v 1 - 145952 * v 2) ^ 2 ≥ 0 := sq_nonneg _
    have hsq3 : 7654972041 * v 2 ^ 2 ≥ 0 := by positivity
    have hv2 : v 2 = 0 := by nlinarith
    have hv1 : v 1 = 0 := by
      have : (57701 * v 1 - 145952 * v 2) ^ 2 = 0 := by linarith
      rw [hv2, mul_zero, sub_zero] at this
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_left (by norm_num)
    have hv0' : v 0 = 0 := by
      have : (1811 * v 0 + 316 * v 1 - 180 * v 2) ^ 2 = 0 := by nlinarith
      rw [hv1, hv2, mul_zero, mul_zero, add_zero, sub_zero] at this
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_left (by norm_num)
    exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0', hv1, hv2])

/-- In `ex:UED_noisy_unique` (`UED_noisy.tex:252`), `H = dataMatrix exUniqueU exUniqueX` has full
row rank `3` and smallest singular value `15 ≤ σ_{n+m}(H)`. -/
theorem exUnique_sigma3_ge_15 :
    (dataMatrix exUniqueU exUniqueX).rank = Fintype.card (Fin 2 ⊕ Fin 1) ∧
      15 ≤ (dataMatrix exUniqueU exUniqueX).singularValue
        (Fintype.card (Fin 2) + Fintype.card (Fin 1) - 1) := by
  let H := dataMatrix exUniqueU exUniqueX
  have hlow : ∀ v : Fin 3 → ℝ, 15 * euclidNorm v ≤ euclidNorm ((Hᵀ)ᵀ *ᵥ v) := by
    intro v
    rw [Matrix.transpose_transpose]
    by_cases hv : v = 0
    · subst hv; simp
    · have hpos := exUnique_gram_sub_225_posDef.dotProduct_mulVec_pos hv
      have hdot : v ⬝ᵥ ((Hᵀ * H) *ᵥ v) = (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpos
      rw [hdot, ← euclidNorm_sq, ← euclidNorm_sq] at hpos
      refine (sq_le_sq₀ (mul_nonneg (by norm_num) (euclidNorm_nonneg _))
        (euclidNorm_nonneg _)).mp ?_
      rw [mul_pow]; linarith
  obtain ⟨hrank, hsing⟩ := singularValue_ge_of_norm_transpose_mulVec_ge (M := Hᵀ) (by norm_num) hlow
  rw [Matrix.rank_transpose] at hrank
  rw [Matrix.singularValue_transpose] at hsing
  exact ⟨by simpa [Fintype.card_sum] using hrank, by simpa [Fintype.card_sum] using hsing⟩

theorem exUnique_two_sqrt_three_eps_lt_15 : 2 * Real.sqrt 3 * (1 / 100) < 15 := by
  have h3 : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

/-- In `ex:UED_noisy_unique` (`UED_noisy.tex:254-255`), the dataset `(exUniqueU, exUniqueX)` is
`exUniqueSigmaPk`-informative for exact identification and identifies
`(exUniqueATrue, exUniqueBTrue)` uniquely. -/
theorem exUnique_informative :
    IsInformativeFor exUniqueSigmaPk (1 / 100) 0 3 exUniqueU exUniqueX ∧
      consistentSystems (1 / 100) 3 exUniqueU exUniqueX ∩ exUniqueSigmaPk =
        {(exUniqueATrue, exUniqueBTrue)} := by
  have hcond : ∀ q ∈ exUniqueSigmaPk - exUniqueSigmaPk, q ≠ 0 →
      2 * Real.sqrt (3 : ℕ) * (1 / 100) <
        Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix exUniqueU exUniqueX) := by
    intro q hq hq0
    obtain ⟨hrank, hsing⟩ := exUnique_sigma3_ge_15
    have hgrcar := singularValue_mul_spectralNorm_le_spectralNorm_mul
      (M := Matrix.fromCols q.1 q.2) (N := dataMatrix exUniqueU exUniqueX) hrank
    have hcard : Fintype.card (Fin 2 ⊕ Fin 1) - 1 =
        Fintype.card (Fin 2) + Fintype.card (Fin 1) - 1 := by simp [Fintype.card_sum]
    rw [hcard] at hgrcar
    have hq_norm := exUniqueSigmaPk_diff_norm_ge_one hq hq0
    rw [pairSpectralNorm_def] at hq_norm
    have h15 : 15 ≤
        Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix exUniqueU exUniqueX) :=
      calc (15 : ℝ) = 15 * 1 := by ring
        _ ≤ (dataMatrix exUniqueU exUniqueX).singularValue
              (Fintype.card (Fin 2) + Fintype.card (Fin 1) - 1) *
              Matrix.spectralNorm (Matrix.fromCols q.1 q.2) :=
            mul_le_mul hsing hq_norm zero_le_one (Matrix.singularValue_nonneg _ _)
        _ ≤ Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix exUniqueU exUniqueX) :=
            hgrcar
    exact (show 2 * Real.sqrt (3 : ℕ) * (1 / 100) < 15 by
      simpa using exUnique_two_sqrt_three_eps_lt_15).trans_le h15
  have hbeh : (exUniqueU, exUniqueX) ∈ restrictedBehavior exUniqueATrue exUniqueBTrue (1 / 100) 3 :=
    mem_consistentSystems_iff.mp exUnique_data_consistent
  exact ⟨prop_data_best_noisy (by norm_num) hcond,
    prop_data_best_noisy_singleton (by norm_num) exUnique_true_mem hbeh hcond⟩

end ExUnique

/-! ### 4. Generalized Gordon–Macready Condition and Necessity/Sufficiency
(`th:GM_noisy_generalized`, `th:ctrl_nec_noisy_unique`) -/

section ExactDesignTheorems

/-- **Theorem 8 (`th:GM_noisy_generalized`, `\eqref{eq:th:GM_noisy_generalized-1}`,
`UED_noisy.tex:259-273`)**:
if `0 ≤ ε`, `k ≤ n`, `SigmaPk ⊆ Σ^{(k)}`, and `\eqref{eq:th:GM_noisy_generalized-1}` holds for
all `(A, B) ∈ SigmaPk` and all nonzero `(F, G) ∈ SigmaPk - SigmaPk`, then `u` is
`SigmaPk`-universal for exact identification (`ρ = 0`). -/
theorem th_GM_noisy_generalized {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    {k T : ℕ} (hkn : k ≤ Fintype.card n) (hsub : SigmaPk ⊆ minPolyDegLe n m k)
    {u : Fin T → m → ℝ}
    (hsig : ∀ p ∈ SigmaPk, ∀ q ∈ SigmaPk - SigmaPk, q ≠ 0 →
      ε * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) *
          (2 + Matrix.spectralNorm (MA p.1 k) * Matrix.spectralNorm q.1 *
            Real.sqrt ((Fintype.card n : ℝ) + 1)) <
        Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * MAB p.1 p.2 k * DA p.1 m k *
          hankelH u (k + 1))) :
    IsUniversalInput SigmaPk ε 0 T u := by
  rw [isUniversalInput_iff]
  intro p hp x hx_beh
  refine prop_data_best_noisy hε fun q hq hq0 ↦ ?_
  have hbeh' := hx_beh
  rw [mem_restrictedBehavior_iff hε] at hbeh'
  obtain ⟨w, hw, hx_eq⟩ := hbeh'
  have hdeg := mem_minPolyDegLe_iff.mp (hsub hp)
  have hid := traj_shiftSelectorQ_identity hdeg hx_eq q.1 q.2
  dsimp only at hid
  have hy_eq : hankel1 (fun t : Fin T ↦ q.1 *ᵥ x t.castSucc + q.2 *ᵥ u t) =
      Matrix.fromCols q.1 q.2 * dataMatrix u x := by
    ext i t
    simp [Matrix.mul_apply, Fintype.sum_sum_type, dataMatrix_def, hankel1_apply, statePrefix_apply,
      Matrix.mulVec, dotProduct]
  rw [hy_eq] at hid
  let S : Matrix (Fin T) (Fin (T + 1 - (k + 1))) ℝ :=
    ∑ i : Fin (k + 1), annihilatingCoeffs p.1 k i • shiftSelectorQ T k i
  let P₁ : Matrix n (Fin (T + 1 - (k + 1))) ℝ :=
    Matrix.fromCols q.1 q.2 * MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)
  let P₂ : Matrix n (Fin (T + 1 - (k + 1))) ℝ :=
    Matrix.fromCols q.1 (0 : Matrix n n ℝ) * MA p.1 k * tildeDA p.1 k * hankelH w (k + 1)
  have hP₁_le : Matrix.spectralNorm P₁ ≤
      Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix u x * S) +
        Matrix.spectralNorm P₂ := by
    have heq : P₁ = Matrix.fromCols q.1 q.2 * dataMatrix u x * S - P₂ :=
      eq_sub_of_add_eq (by simpa [P₁, P₂, S] using hid.symm)
    rw [heq, sub_eq_add_neg]
    exact (Matrix.spectralNorm_add_le _ _).trans_eq (by rw [Matrix.spectralNorm_neg])
  have hlhs_le : Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix u x * S) ≤
      Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix u x) *
        l1Norm (annihilatingCoeffs p.1 k) :=
    (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (spectralNorm_sum_smul_shiftSelectorQ_le_l1Norm T k (annihilatingCoeffs p.1 k))
      (Matrix.spectralNorm_nonneg _))
  have hP₂_le : Matrix.spectralNorm P₂ ≤
      ε * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) *
        (Matrix.spectralNorm (MA p.1 k) * Matrix.spectralNorm q.1 *
          Real.sqrt ((Fintype.card n : ℝ) + 1)) := by
    have hmul1 : Matrix.spectralNorm
        (Matrix.fromCols q.1 (0 : Matrix n n ℝ) * MA p.1 k * tildeDA p.1 k) ≤
        Matrix.spectralNorm q.1 * Matrix.spectralNorm (MA p.1 k) *
          l1Norm (annihilatingCoeffs p.1 k) := by
      have h1 : Matrix.spectralNorm (Matrix.fromCols q.1 (0 : Matrix n n ℝ) * MA p.1 k) ≤
          Matrix.spectralNorm q.1 * Matrix.spectralNorm (MA p.1 k) :=
        (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (spectralNorm_fromCols_zero_le q.1) (Matrix.spectralNorm_nonneg _))
      exact (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul h1 (spectralNorm_tildeDA_le_l1Norm p.1 k)
          (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)))
    have hkn_le : Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) ≤
        Real.sqrt T * Real.sqrt ((Fintype.card n : ℝ) + 1) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg T)]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hkn)) (Real.sqrt_nonneg T)
    calc Matrix.spectralNorm P₂
        ≤ Matrix.spectralNorm (Matrix.fromCols q.1 (0 : Matrix n n ℝ) * MA p.1 k * tildeDA p.1 k) *
            Matrix.spectralNorm (hankelH w (k + 1)) := Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm q.1 * Matrix.spectralNorm (MA p.1 k) *
            l1Norm (annihilatingCoeffs p.1 k)) * (Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) * ε) :=
          mul_le_mul hmul1 (spectralNorm_hankelH_le_of_euclidNorm_le hε hw)
            (Matrix.spectralNorm_nonneg _)
            (mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
              (l1Norm_nonneg _))
      _ ≤ (Matrix.spectralNorm q.1 * Matrix.spectralNorm (MA p.1 k) *
            l1Norm (annihilatingCoeffs p.1 k)) *
            (Real.sqrt T * Real.sqrt ((Fintype.card n : ℝ) + 1) * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkn_le hε)
            (mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
              (l1Norm_nonneg _))
      _ = ε * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) *
            (Matrix.spectralNorm (MA p.1 k) * Matrix.spectralNorm q.1 *
              Real.sqrt ((Fintype.card n : ℝ) + 1)) := by ring
  have hd_pos : 0 < l1Norm (annihilatingCoeffs p.1 k) := by
    linarith [one_le_l1Norm_annihilatingCoeffs hdeg]
  have hs := hsig p hp q hq hq0
  have hmul_lt : 2 * Real.sqrt T * ε * l1Norm (annihilatingCoeffs p.1 k) <
      Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * dataMatrix u x) *
        l1Norm (annihilatingCoeffs p.1 k) := by
    have hsplit : ε * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) *
          (2 + Matrix.spectralNorm (MA p.1 k) * Matrix.spectralNorm q.1 *
            Real.sqrt ((Fintype.card n : ℝ) + 1)) =
        2 * Real.sqrt T * ε * l1Norm (annihilatingCoeffs p.1 k) +
          ε * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) *
            (Matrix.spectralNorm (MA p.1 k) * Matrix.spectralNorm q.1 *
              Real.sqrt ((Fintype.card n : ℝ) + 1)) := by ring
    linarith [hP₁_le, hlhs_le, hP₂_le, hs, hsplit]
  exact lt_of_mul_lt_mul_right hmul_lt hd_pos.le

/-- **Theorem 9 (`th:ctrl_nec_noisy_unique`, `UED_noisy.tex:277-280`)**:
for `0 < ε`, a bounded prior knowledge set `SigmaPk` with `γ_pk > 0` enables universal experiment
design for exact identification (`ρ = 0`) if and only if `SigmaPk` is uniformly discrete. -/
theorem th_ctrl_nec_noisy_unique {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hbdd : Bornology.IsBounded SigmaPk) (hgamma : 0 < gammaPk SigmaPk) :
    EnablesUniversalDesign SigmaPk ε 0 ↔ IsUniformlyDiscrete SigmaPk := by
  constructor
  · exact prop_impossible_noisy hε hbdd
  · intro hdisc
    have hne : SigmaPk.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, gammaPk_def, Set.image_empty, Real.sInf_empty] at hgamma
      exact lt_irrefl 0 hgamma
    obtain ⟨δ, hδ_pos, hδ⟩ := isUniformlyDiscrete_iff.mp hdisc
    obtain ⟨R₀, hR₀⟩ := isBounded_pair_iff_pairSpectralNorm.mp hbdd
    let R : ℝ := max R₀ 0
    have hR_nn : 0 ≤ R := le_max_right R₀ 0
    have hRA : ∀ p ∈ SigmaPk, Matrix.spectralNorm p.1 ≤ R := fun p hp ↦
      (spectralNorm_fst_le_pairSpectralNorm p).trans ((hR₀ p hp).trans (le_max_left R₀ 0))
    let k : ℕ := Fintype.card n
    have hsub : SigmaPk ⊆ minPolyDegLe n m k := fun p _ ↦ by
      have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly p.1)
        (Matrix.charpoly_monic p.1).ne_zero
      rw [Matrix.charpoly_natDegree_eq_dim] at hdiv
      exact mem_minPolyDegLe_iff.mpr hdiv
    obtain ⟨T, hT, hLT, u₀, hrank_u₀, hsing_u₀⟩ := exists_hankelH_fullRowRank_unit (m := m) k
    let M_d : ℝ := (1 + R) ^ k
    have hM_d_nn : 0 ≤ M_d := by positivity
    let γ₀ : ℝ := min (gammaPk SigmaPk) 1
    have hγ₀_pos : 0 < γ₀ := lt_min hgamma one_pos
    let μmax : ℝ := Real.sqrt (1 + ∑ j : Fin k, (R ^ (j : ℕ)) ^ 2)
    let rhsMax : ℝ := ε * Real.sqrt T * M_d *
      (2 + μmax * (2 * R) * Real.sqrt ((Fintype.card n : ℝ) + 1))
    let c₀ : ℝ := δ * γ₀ * (((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹
    have hc₀_pos : 0 < c₀ := by positivity
    let α : ℝ := max ((rhsMax + 1) / c₀) 1
    have hα_pos : 0 < α := lt_of_lt_of_le one_pos (le_max_right _ _)
    let u : Fin T → m → ℝ := α • u₀
    rw [enablesUniversalDesign_iff]
    refine ⟨T, hT, u, th_GM_noisy_generalized hε.le le_rfl hsub fun p hp q hq hq0 ↦ ?_⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Set.mem_sub.mp hq
    have hq_norm : δ ≤ Matrix.spectralNorm (Matrix.fromCols (q₁.1 - q₂.1) (q₁.2 - q₂.2)) := by
      have h := hδ q₁ hq₁ q₂ hq₂ (sub_ne_zero.mp hq0)
      rw [pairSpectralNorm_def] at h
      exact h
    have hq1_le : Matrix.spectralNorm (q₁.1 - q₂.1) ≤ 2 * R := by
      rw [sub_eq_add_neg]
      calc Matrix.spectralNorm (q₁.1 + -q₂.1)
          ≤ Matrix.spectralNorm q₁.1 + Matrix.spectralNorm (-q₂.1) :=
            Matrix.spectralNorm_add_le _ _
        _ = Matrix.spectralNorm q₁.1 + Matrix.spectralNorm q₂.1 := by rw [Matrix.spectralNorm_neg]
        _ ≤ R + R := add_le_add (hRA q₁ hq₁) (hRA q₂ hq₂)
        _ = 2 * R := by ring
    have hdeg : (minpoly ℝ p.1).natDegree ≤ k := mem_minPolyDegLe_iff.mp (hsub hp)
    have hl1_p : l1Norm (annihilatingCoeffs p.1 k) ≤ M_d :=
      l1Norm_annihilatingCoeffs_le hdeg (hRA p hp)
    have hMA_p : Matrix.spectralNorm (MA p.1 k) ≤ μmax := by
      refine (spectralNorm_MA_le p.1 k).trans (Real.sqrt_le_sqrt ?_)
      refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 1
      exact pow_le_pow_left₀ (pow_nonneg (Matrix.spectralNorm_nonneg p.1) _)
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg p.1) (hRA p hp) _) 2
    have hMAB_lb : ∀ v : n ⊕ m → ℝ, γ₀ * euclidNorm v ≤ euclidNorm ((MAB p.1 p.2 k)ᵀ *ᵥ v) := by
      intro v
      let Cmat := Matrix.controllabilityMatrix p.1 p.2
      have hC_ge := gammaPk_le_of_mem hp
      have hC_pos : 0 < Cmat.singularValue (Fintype.card n - 1) := lt_of_lt_of_le hgamma hC_ge
      have hC_rank : Cmat.rank = Fintype.card n := by
        have hr_lt := (Matrix.singularValue_pos_iff Cmat (Fintype.card n - 1)).mp hC_pos
        have hr_le := Matrix.rank_le_card_height Cmat
        omega
      have hinjC : Function.Injective Cmatᵀ.toEuclideanLin := by
        intro x y hxy
        have hv : Cmatᵀ *ᵥ x.ofLp = Cmatᵀ *ᵥ y.ofLp := by
          ext i; exact congrArg (fun z : EuclideanSpace ℝ _ ↦ z.ofLp i) hxy
        have hxy' := (Matrix.rank_eq_card_iff_mulVec_injective Cmatᵀ).mp
          (by rwa [Matrix.rank_transpose]) hv
        ext i; exact congrFun hxy' i
      have hC_min : Cmat.singularValue (Fintype.card n - 1) = Cmatᵀ.minSingularValue := by
        rw [← Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinjC,
          minPosSingularValue_eq_singularValue_of_rank_eq_col (by rwa [Matrix.rank_transpose]),
          Matrix.singularValue_transpose]
      have hC_mul := Matrix.minSingularValue_mul_norm_le Cmatᵀ (WithLp.toLp 2 (v ∘ Sum.inl))
      rw [← hC_min, ← euclidNorm_eq_norm_toLp] at hC_mul
      have hC_vec : euclidNorm (Cmatᵀ *ᵥ (v ∘ Sum.inl)) =
          ‖Cmatᵀ.toEuclideanLin (WithLp.toLp 2 (v ∘ Sum.inl))‖ := by
        rw [← euclidNorm_eq_norm_toLp]; rfl
      rw [← hC_vec] at hC_mul
      have hsum_eq : (∑ j : Fin k, ∑ a : m,
          (((p.1 ^ (j : ℕ) * p.2)ᵀ *ᵥ (v ∘ Sum.inl)) a) ^ 2) =
          euclidNorm (Cmatᵀ *ᵥ (v ∘ Sum.inl)) ^ 2 := by
        rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have heq : (Cmatᵀ *ᵥ (v ∘ Sum.inl)) (j, a) =
            ((p.1 ^ (j : ℕ) * p.2)ᵀ *ᵥ (v ∘ Sum.inl)) a := by
          simp [Cmat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.controllabilityMatrix_apply]
        rw [heq, sq]
      refine (sq_le_sq₀ (mul_nonneg hγ₀_pos.le (euclidNorm_nonneg _)) (euclidNorm_nonneg _)).mp ?_
      rw [mul_pow, MAB_transpose_mulVec_sq, hsum_eq]
      have hv_sq : euclidNorm v ^ 2 =
          euclidNorm (v ∘ Sum.inl) ^ 2 + euclidNorm (v ∘ Sum.inr) ^ 2 := by
        simp [euclidNorm_sq, dotProduct, Fintype.sum_sum_type]
      have hg1 : γ₀ ^ 2 ≤ Cmat.singularValue (Fintype.card n - 1) ^ 2 :=
        pow_le_pow_left₀ hγ₀_pos.le ((min_le_left (gammaPk SigmaPk) 1).trans hC_ge) 2
      have hg2 : γ₀ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hγ₀_pos.le (min_le_right _ 1) 2
      have hC_sq : Cmat.singularValue (Fintype.card n - 1) ^ 2 * euclidNorm (v ∘ Sum.inl) ^ 2 ≤
          euclidNorm (Cmatᵀ *ᵥ (v ∘ Sum.inl)) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀
          (mul_nonneg hC_pos.le (euclidNorm_nonneg _)) hC_mul 2
      rw [hv_sq, mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_right hg1 (sq_nonneg _)).trans hC_sq)
        (by nlinarith [sq_nonneg (euclidNorm (v ∘ Sum.inr))])
    obtain ⟨hMAB_rank, hMAB_sv⟩ := singularValue_ge_of_norm_transpose_mulVec_ge hγ₀_pos hMAB_lb
    rw [Fintype.card_sum] at hMAB_sv
    have hDA_rank : (DA p.1 m k).rank = (k + 1) * Fintype.card m := rank_DA hdeg
    have hDA_sv : (((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ ≤
        (DA p.1 m k).singularValue ((k + 1) * Fintype.card m - 1) := by
      have hmin := minSingularValue_DAOf_ge (m := m) (annihilatingCoeffs_last hdeg) hM_d_nn hl1_p
      rwa [← DA_def, minSingularValue_eq_singularValue, Fintype.card_prod, Fintype.card_fin] at hmin
    have hH_eq : hankelH u (k + 1) = α • hankelH u₀ (k + 1) := by
      ext r c; rw [hankelH_apply u _ r c hLT, Matrix.smul_apply, hankelH_apply u₀ _ r c hLT]; rfl
    have hH_rank : (hankelH u (k + 1)).rank = Fintype.card m * (k + 1) := by
      rw [hH_eq, ← Matrix.rank_transpose, Matrix.transpose_smul]
      have hinj : Function.Injective (α • (hankelH u₀ (k + 1))ᵀ).mulVec := by
        intro v₁ v₂ hv
        have hv0 : (hankelH u₀ (k + 1))ᵀ *ᵥ (v₁ - v₂) = 0 := by
          have hs : α • ((hankelH u₀ (k + 1))ᵀ *ᵥ (v₁ - v₂)) = 0 := by
            rw [← Matrix.smul_mulVec, Matrix.mulVec_sub, hv, sub_self]
          exact (smul_eq_zero.mp hs).resolve_left hα_pos.ne'
        have hinj₀ := (Matrix.rank_eq_card_iff_mulVec_injective (hankelH u₀ (k + 1))ᵀ).mp
          (by rw [Matrix.rank_transpose, hrank_u₀, Fintype.card_prod, Fintype.card_fin, mul_comm])
        exact sub_eq_zero.mp (hinj₀ (hv0.trans (Matrix.mulVec_zero _).symm))
      rw [(Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj, Fintype.card_prod,
        Fintype.card_fin, mul_comm]
    have hH_sv : α ≤ (hankelH u (k + 1)).singularValue (Fintype.card m * (k + 1) - 1) := by
      rw [hH_eq, Matrix.singularValue_def,
        show (α • hankelH u₀ (k + 1)).toEuclideanLin = α • (hankelH u₀ (k + 1)).toEuclideanLin from
          LinearMap.ext fun x ↦ by simp,
        LinearMap.singularValues_smul, Finsupp.coe_smul, Pi.smul_apply, Real.norm_eq_abs,
        abs_of_pos hα_pos, smul_eq_mul, ← Matrix.singularValue_def]
      nlinarith
    have hDA_H_rank : (DA p.1 m k * hankelH u (k + 1)).rank = (k + 1) * Fintype.card m :=
      (rank_mul_eq_left_of_rank_eq_row (by
        rw [hH_rank, Fintype.card_prod, Fintype.card_fin, mul_comm])).trans hDA_rank
    have hgr1 : (DA p.1 m k).singularValue ((k + 1) * Fintype.card m - 1) *
        (hankelH u (k + 1)).singularValue (Fintype.card m * (k + 1) - 1) ≤
        (DA p.1 m k * hankelH u (k + 1)).singularValue ((k + 1) * Fintype.card m - 1) := by
      have h := singularValue_mul_ge_of_rank_eq_row (M := DA p.1 m k) (N := hankelH u (k + 1))
        (by rw [hDA_rank, Fintype.card_prod, Fintype.card_fin])
        (by rw [hH_rank, Fintype.card_prod, Fintype.card_fin, mul_comm])
      simpa only [Fintype.card_prod, Fintype.card_fin, mul_comm] using h
    have hgr2 : (MAB p.1 p.2 k).singularValue (Fintype.card n + Fintype.card m - 1) *
        (DA p.1 m k * hankelH u (k + 1)).singularValue ((k + 1) * Fintype.card m - 1) ≤
        (MAB p.1 p.2 k * (DA p.1 m k * hankelH u (k + 1))).singularValue
          (Fintype.card n + Fintype.card m - 1) := by
      have h := singularValue_mul_ge_of_rank_eq_row
        (M := MAB p.1 p.2 k) (N := DA p.1 m k * hankelH u (k + 1))
        (by rw [hMAB_rank, Fintype.card_sum])
        (by rw [hDA_H_rank, Fintype.card_prod, Fintype.card_fin])
      simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h
    have hP_rank : (MAB p.1 p.2 k * (DA p.1 m k * hankelH u (k + 1))).rank =
        Fintype.card (n ⊕ m) :=
      (rank_mul_eq_left_of_rank_eq_row (by
        rw [hDA_H_rank, Fintype.card_prod, Fintype.card_fin])).trans hMAB_rank
    have hgr3 := singularValue_mul_spectralNorm_le_spectralNorm_mul
      (M := Matrix.fromCols (q₁.1 - q₂.1) (q₁.2 - q₂.2))
      (N := MAB p.1 p.2 k * (DA p.1 m k * hankelH u (k + 1))) hP_rank
    rw [Fintype.card_sum] at hgr3
    have hP_sv : γ₀ * ((((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ * α) ≤
        (MAB p.1 p.2 k * (DA p.1 m k * hankelH u (k + 1))).singularValue
          (Fintype.card n + Fintype.card m - 1) :=
      (mul_le_mul hMAB_sv
        ((mul_le_mul hDA_sv hH_sv hα_pos.le (Matrix.singularValue_nonneg _ _)).trans hgr1)
        (by positivity) (Matrix.singularValue_nonneg _ _)).trans hgr2
    have hlhs_lt : rhsMax <
        Matrix.spectralNorm (Matrix.fromCols (q₁.1 - q₂.1) (q₁.2 - q₂.2) * MAB p.1 p.2 k *
          DA p.1 m k * hankelH u (k + 1)) := by
      have hα_ge : (rhsMax + 1) / c₀ ≤ α := le_max_left _ _
      have hc₀_le : rhsMax + 1 ≤ c₀ * α := by
        rw [mul_comm]; exact (div_le_iff₀ hc₀_pos).mp hα_ge
      calc rhsMax < rhsMax + 1 := by linarith
        _ ≤ c₀ * α := hc₀_le
        _ = δ * (γ₀ * ((((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ * α)) := by dsimp [c₀]; ring
        _ ≤ Matrix.spectralNorm (Matrix.fromCols (q₁.1 - q₂.1) (q₁.2 - q₂.2)) *
              (MAB p.1 p.2 k * (DA p.1 m k * hankelH u (k + 1))).singularValue
                (Fintype.card n + Fintype.card m - 1) :=
            mul_le_mul hq_norm hP_sv (by positivity) (Matrix.spectralNorm_nonneg _)
        _ ≤ Matrix.spectralNorm (Matrix.fromCols (q₁.1 - q₂.1) (q₁.2 - q₂.2) *
              (MAB p.1 p.2 k * (DA p.1 m k * hankelH u (k + 1)))) := by
            rw [mul_comm]; exact hgr3
        _ = _ := by simp only [Matrix.mul_assoc]
    have hrhs_le : ε * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) *
        (2 + Matrix.spectralNorm (MA p.1 k) * Matrix.spectralNorm (q₁.1 - q₂.1) *
          Real.sqrt ((Fintype.card n : ℝ) + 1)) ≤ rhsMax := by
      have hinner : Matrix.spectralNorm (MA p.1 k) * Matrix.spectralNorm (q₁.1 - q₂.1) *
          Real.sqrt ((Fintype.card n : ℝ) + 1) ≤
          μmax * (2 * R) * Real.sqrt ((Fintype.card n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hMA_p hq1_le (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl1_p (mul_nonneg hε.le (Real.sqrt_nonneg T)))
        (add_le_add (le_refl 2) hinner)
        (add_nonneg zero_le_two (mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _)
          (Matrix.spectralNorm_nonneg _)) (Real.sqrt_nonneg _)))
        (mul_nonneg (mul_nonneg hε.le (Real.sqrt_nonneg T)) (by positivity))
    exact hrhs_le.trans_lt hlhs_lt

end ExactDesignTheorems

/-! ### 5. Example Revisited (`UED_noisy.tex:282-322`) -/

section ExampleRevisited

private lemma annihilatingCoeffs_fin2 (a b : ℝ) :
    annihilatingCoeffs (exUniqueA a b) 2 = ![-a, -b, 1] := by
  let A := exUniqueA a b
  have hdeg : (minpoly ℝ A).natDegree ≤ 2 := by
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  have hd2 : annihilatingCoeffs A 2 2 = 1 := annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  rw [Fin.sum_univ_three] at haev
  have h00 := congr_fun (congr_fun haev 0) 0
  have h01 := congr_fun (congr_fun haev 0) 1
  have hA2_00 : (A ^ 2) 0 0 = a := by
    simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hA2_01 : (A ^ 2) 0 1 = b := by
    simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hd2, one_mul, hA2_00, hA2_01] at h00 h01
  have hA00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
  have hA01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have hA_00 : A 0 0 = 0 := by simp [A]
  have hA_01 : A 0 1 = 1 := by simp [A]
  rw [hA00, hA_00, mul_one, mul_zero, add_zero] at h00
  rw [hA01, hA_01, mul_zero, zero_add, mul_one] at h01
  have hd0 : annihilatingCoeffs A 2 0 = -a := eq_neg_of_add_eq_zero_left h00
  have hd1 : annihilatingCoeffs A 2 1 = -b := eq_neg_of_add_eq_zero_left h01
  ext i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- **Example revisited (i) (`UED_noisy.tex:282-322`)**: `exUniqueU = [44, 4, 0]` is
`exUniqueSigmaPk`-universal for exact identification (`ε = 0.01`, `ρ = 0`), proved directly via
`prop:data_best_noisy` (`prop_data_best_noisy`). -/
theorem exUnique_revisited_universal :
    IsUniversalInput exUniqueSigmaPk (1 / 100) 0 3 exUniqueU := by
  rw [isUniversalInput_iff]
  intro p hp x hx_beh
  refine prop_data_best_noisy (by norm_num) fun q hq hq0 ↦ ?_
  obtain ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩ := hp
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Set.mem_sub.mp hq
  obtain ⟨a₁, b₁, _, _, hb₁0, hb₁1, rfl⟩ := hq₁
  obtain ⟨a₂, b₂, _, _, hb₂0, hb₂1, rfl⟩ := hq₂
  have hbeh' := hx_beh
  rw [mem_restrictedBehavior_iff (by norm_num)] at hbeh'
  obtain ⟨w, hw, hx_eq⟩ := hbeh'
  let f₁ : ℤ := a₁ - a₂
  let f₂ : ℤ := b₁ - b₂
  have hf_ne : f₁ ≠ 0 ∨ f₂ ≠ 0 := by
    by_contra! h
    apply hq0
    have haeq : a₁ = a₂ := sub_eq_zero.mp h.1
    have hbeq : b₁ = b₂ := sub_eq_zero.mp h.2
    ext i j <;> simp [haeq, hbeq]
  have ha_abs : |(a : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨ha0, ha1⟩
  have hb_abs : |(b : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨hb0, hb1⟩
  have hw_entry : ∀ (t : Fin 3) (i : Fin 2), |w t i| ≤ 1 / 100 := fun t i ↦ by
    have h1 := hw t
    have h2 : |w t i| ≤ euclidNorm (w t) := by
      refine (sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg _)).mp ?_
      rw [sq_abs, euclidNorm_sq, dotProduct, Fin.sum_univ_two]
      fin_cases i
      · change w t 0 ^ 2 ≤ w t 0 * w t 0 + w t 1 * w t 1; nlinarith [mul_self_nonneg (w t 1)]
      · change w t 1 ^ 2 ≤ w t 0 * w t 0 + w t 1 * w t 1; nlinarith [mul_self_nonneg (w t 0)]
    exact h2.trans h1
  let M := Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) (exUniqueB - exUniqueB) *
    dataMatrix exUniqueU x
  let d : Fin 3 → ℝ := ![-(a : ℝ), -(b : ℝ), 1]
  have hx1_0 : x 1 0 = x 0 1 + w 0 0 := by
    have h := congrArg (fun z ↦ z 0) (hx_eq 0)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one] using h
  have hx1_1 : x 1 1 = (a : ℝ) * x 0 0 + (b : ℝ) * x 0 1 + 44 + w 0 1 := by
    have h := congrArg (fun z ↦ z 1) (hx_eq 0)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linarith
  have hx2_0 : x 2 0 = x 1 1 + w 1 0 := by
    have h := congrArg (fun z ↦ z 0) (hx_eq 1)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one] using h
  have hMv1 : (M *ᵥ d) 1 = 44 * (f₁ : ℝ) + 4 * (f₂ : ℝ) +
      ((a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
        (f₁ : ℝ) * w 0 1 + (f₁ : ℝ) * w 1 0 + (f₂ : ℝ) * w 1 1) := by
    have hrow : ∀ t : Fin 3, M 1 t = (f₁ : ℝ) * x t.castSucc 0 + (f₂ : ℝ) * x t.castSucc 1 :=
      fun t ↦ by
        simp [M, f₁, f₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          dataMatrix_def, hankel1_apply, statePrefix_apply]
    have hx2_1 : x 2 1 = (a : ℝ) * x 1 0 + (b : ℝ) * x 1 1 + 4 + w 1 1 := by
      have h := congrArg (fun z ↦ z 1) (hx_eq 1)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]
    change ((f₁ : ℝ) * x 0 0 + (f₂ : ℝ) * x 0 1) * -(a : ℝ) +
      ((f₁ : ℝ) * x 1 0 + (f₂ : ℝ) * x 1 1) * -(b : ℝ) +
      ((f₁ : ℝ) * x 2 0 + (f₂ : ℝ) * x 2 1) * 1 = _
    rw [hx2_0, hx2_1, hx1_0, hx1_1]
    ring
  have hnoise_abs : |(a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
      (f₁ : ℝ) * w 0 1 + (f₁ : ℝ) * w 1 0 + (f₂ : ℝ) * w 1 1| ≤
      (7 * |(f₁ : ℝ)| + 6 * |(f₂ : ℝ)|) / 100 := by
    have h00 := hw_entry 0 0
    have h01 := hw_entry 0 1
    have h10 := hw_entry 1 0
    have h11 := hw_entry 1 1
    have h1 : |(a : ℝ) * (f₂ : ℝ) * w 0 0| ≤ 5 * |(f₂ : ℝ)| / 100 := by
      rw [abs_mul, abs_mul]
      calc |(a : ℝ)| * |(f₂ : ℝ)| * |w 0 0|
          ≤ 5 * |(f₂ : ℝ)| * (1 / 100) := by gcongr
        _ = 5 * |(f₂ : ℝ)| / 100 := by ring
    have h2 : |(b : ℝ) * (f₁ : ℝ) * w 0 0| ≤ 5 * |(f₁ : ℝ)| / 100 := by
      rw [abs_mul, abs_mul]
      calc |(b : ℝ)| * |(f₁ : ℝ)| * |w 0 0|
          ≤ 5 * |(f₁ : ℝ)| * (1 / 100) := by gcongr
        _ = 5 * |(f₁ : ℝ)| / 100 := by ring
    have h3 : |(f₁ : ℝ) * w 0 1| ≤ |(f₁ : ℝ)| / 100 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left h01 (abs_nonneg (f₁ : ℝ))]
    have h4 : |(f₁ : ℝ) * w 1 0| ≤ |(f₁ : ℝ)| / 100 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left h10 (abs_nonneg (f₁ : ℝ))]
    have h5 : |(f₂ : ℝ) * w 1 1| ≤ |(f₂ : ℝ)| / 100 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left h11 (abs_nonneg (f₂ : ℝ))]
    calc |(a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
          (f₁ : ℝ) * w 0 1 + (f₁ : ℝ) * w 1 0 + (f₂ : ℝ) * w 1 1|
        ≤ |(a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
            (f₁ : ℝ) * w 0 1 + (f₁ : ℝ) * w 1 0| + |(f₂ : ℝ) * w 1 1| := abs_add_le _ _
      _ ≤ |(a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
            (f₁ : ℝ) * w 0 1| + |(f₁ : ℝ) * w 1 0| + |(f₂ : ℝ) * w 1 1| := by
          linarith [abs_add_le ((a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
            (f₁ : ℝ) * w 0 1) ((f₁ : ℝ) * w 1 0)]
      _ ≤ |(a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0| +
            |(f₁ : ℝ) * w 0 1| + |(f₁ : ℝ) * w 1 0| + |(f₂ : ℝ) * w 1 1| := by
          linarith [abs_add_le ((a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0)
            ((f₁ : ℝ) * w 0 1)]
      _ ≤ |(a : ℝ) * (f₂ : ℝ) * w 0 0| + |(b : ℝ) * (f₁ : ℝ) * w 0 0| +
            |(f₁ : ℝ) * w 0 1| + |(f₁ : ℝ) * w 1 0| + |(f₂ : ℝ) * w 1 1| := by
          linarith [abs_sub ((a : ℝ) * (f₂ : ℝ) * w 0 0) ((b : ℝ) * (f₁ : ℝ) * w 0 0)]
      _ ≤ (7 * |(f₁ : ℝ)| + 6 * |(f₂ : ℝ)|) / 100 := by linarith
  have hMv1_lb : (333 / 100 : ℝ) ≤ |(M *ᵥ d) 1| := by
    have htri : |44 * (f₁ : ℝ) + 4 * (f₂ : ℝ)| -
        |(a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
          (f₁ : ℝ) * w 0 1 + (f₁ : ℝ) * w 1 0 + (f₂ : ℝ) * w 1 1| ≤ |(M *ᵥ d) 1| := by
      rw [hMv1]
      have h := abs_add_le (44 * (f₁ : ℝ) + 4 * (f₂ : ℝ) +
        ((a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
          (f₁ : ℝ) * w 0 1 + (f₁ : ℝ) * w 1 0 + (f₂ : ℝ) * w 1 1))
        (-((a : ℝ) * (f₂ : ℝ) * w 0 0 - (b : ℝ) * (f₁ : ℝ) * w 0 0 +
          (f₁ : ℝ) * w 0 1 + (f₁ : ℝ) * w 1 0 + (f₂ : ℝ) * w 1 1))
      rw [add_neg_cancel_right, abs_neg] at h
      linarith
    have hf_main : (333 / 100 : ℝ) ≤ |44 * (f₁ : ℝ) + 4 * (f₂ : ℝ)| -
        (7 * |(f₁ : ℝ)| + 6 * |(f₂ : ℝ)|) / 100 := by
      by_cases hf1 : f₁ = 0
      · have hf2 : f₂ ≠ 0 := hf_ne.resolve_left (not_not.mpr hf1)
        have hf2_ge : (1 : ℝ) ≤ |(f₂ : ℝ)| := by
          have : (1 : ℤ) ≤ |f₂| := Int.one_le_abs hf2
          exact_mod_cast this
        rw [hf1, Int.cast_zero, mul_zero, zero_add, abs_zero, mul_zero, zero_add, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · have hf1_ge : (1 : ℝ) ≤ |(f₁ : ℝ)| := by
          have : (1 : ℤ) ≤ |f₁| := Int.one_le_abs hf1
          exact_mod_cast this
        have hf2_le : |(f₂ : ℝ)| ≤ 10 := by
          have : |b₁ - b₂| ≤ 10 := abs_le.mpr ⟨by omega, by omega⟩
          exact_mod_cast this
        have hmain : 44 * |(f₁ : ℝ)| - 4 * |(f₂ : ℝ)| ≤ |44 * (f₁ : ℝ) + 4 * (f₂ : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (44 * (f₁ : ℝ)) (-4 * (f₂ : ℝ))
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 44), abs_mul,
            abs_of_neg (by norm_num : (-4 : ℝ) < 0), neg_neg] at this
          simpa [sub_eq_add_neg] using this
        linarith
    linarith
  have hd_pos : 0 < euclidNorm d := by
    have h1 : 1 ≤ euclidNorm d := by
      refine (sq_le_sq₀ zero_le_one (euclidNorm_nonneg _)).mp ?_
      rw [one_pow, euclidNorm_sq, dotProduct, Fin.sum_univ_three]
      change 1 ≤ -(a : ℝ) * -(a : ℝ) + -(b : ℝ) * -(b : ℝ) + 1 * 1
      nlinarith [mul_self_nonneg (a : ℝ), mul_self_nonneg (b : ℝ)]
    linarith
  have hd_le : euclidNorm d ≤ 8 := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (by norm_num)).mp ?_
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_three]
    change -(a : ℝ) * -(a : ℝ) + -(b : ℝ) * -(b : ℝ) + 1 * 1 ≤ 8 ^ 2
    rw [neg_mul_neg, neg_mul_neg]
    have ha_mul : (a : ℝ) * a ≤ 25 := by
      calc (a : ℝ) * a = |(a : ℝ)| ^ 2 := by rw [sq_abs, sq]
        _ ≤ 5 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
        _ = 25 := by norm_num
    have hb_mul : (b : ℝ) * b ≤ 25 := by
      calc (b : ℝ) * b = |(b : ℝ)| ^ 2 := by rw [sq_abs, sq]
        _ ≤ 5 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
        _ = 25 := by norm_num
    linarith
  have hsqrt3 : Real.sqrt (3 : ℕ) < 2 := by
    simpa using (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnorm_Mv : |(M *ᵥ d) 1| ≤ Matrix.spectralNorm M * euclidNorm d := by
    have h1 : |(M *ᵥ d) 1| ≤ euclidNorm (M *ᵥ d) := by
      refine (sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg _)).mp ?_
      rw [sq_abs, euclidNorm_sq, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg ((M *ᵥ d) 0)]
    exact h1.trans (euclidNorm_mulVec_le M d)
  have hlt_mul : 2 * Real.sqrt (3 : ℕ) * (1 / 100) * euclidNorm d <
      Matrix.spectralNorm M * euclidNorm d := by
    calc 2 * Real.sqrt (3 : ℕ) * (1 / 100) * euclidNorm d
        < 2 * 2 * (1 / 100) * 8 := by
          have h1 : 2 * Real.sqrt (3 : ℕ) * (1 / 100) < 2 * 2 * (1 / 100) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsqrt3 two_pos) (by norm_num)
          calc 2 * Real.sqrt (3 : ℕ) * (1 / 100) * euclidNorm d
              < 2 * 2 * (1 / 100) * euclidNorm d := mul_lt_mul_of_pos_right h1 hd_pos
            _ ≤ 2 * 2 * (1 / 100) * 8 := mul_le_mul_of_nonneg_left hd_le (by norm_num)
      _ < 333 / 100 := by norm_num
      _ ≤ |(M *ᵥ d) 1| := hMv1_lb
      _ ≤ Matrix.spectralNorm M * euclidNorm d := hnorm_Mv
  exact lt_of_mul_lt_mul_right hlt_mul hd_pos.le

/-- **Example revisited (ii) (`UED_noisy.tex:282-322`)**: scaled input `10 • exUniqueU`
(`[440, 40, 0]`) satisfies `\eqref{eq:th:GM_noisy_generalized-1}` for all `(A, B) ∈ exUniqueSigmaPk`
and all nonzero `(F, G) ∈ exUniqueSigmaPk - exUniqueSigmaPk` (`ε = 0.01, k = 2, T = 3`). -/
theorem exUnique_revisited_scaled_satisfies_GM :
    ∀ p ∈ exUniqueSigmaPk, ∀ q ∈ exUniqueSigmaPk - exUniqueSigmaPk, q ≠ 0 →
      (1 / 100 : ℝ) * Real.sqrt 3 * l1Norm (annihilatingCoeffs p.1 2) *
          (2 + Matrix.spectralNorm (MA p.1 2) * Matrix.spectralNorm q.1 *
            Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 1)) <
        Matrix.spectralNorm (Matrix.fromCols q.1 q.2 * MAB p.1 p.2 2 * DA p.1 (Fin 1) 2 *
          hankelH ((10 : ℝ) • exUniqueU) (2 + 1)) := by
  rintro p ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩ q hq hq0
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Set.mem_sub.mp hq
  obtain ⟨a₁, b₁, ha₁0, ha₁1, hb₁0, hb₁1, rfl⟩ := hq₁
  obtain ⟨a₂, b₂, ha₂0, ha₂1, hb₂0, hb₂1, rfl⟩ := hq₂
  let f₁ : ℤ := a₁ - a₂
  let f₂ : ℤ := b₁ - b₂
  have hf_ne : f₁ ≠ 0 ∨ f₂ ≠ 0 := by
    by_contra! h
    apply hq0
    have haeq : a₁ = a₂ := sub_eq_zero.mp h.1
    have hbeq : b₁ = b₂ := sub_eq_zero.mp h.2
    ext i j <;> simp [haeq, hbeq]
  have hd_le : l1Norm (annihilatingCoeffs (exUniqueA a b) 2) ≤ 11 := by
    rw [l1Norm_def, Fin.sum_univ_three]
    have ha_abs : |(a : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨ha0, ha1⟩
    have hb_abs : |(b : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨hb0, hb1⟩
    have hd0 : annihilatingCoeffs (exUniqueA a b) 2 0 = -(a : ℝ) := by
      rw [annihilatingCoeffs_fin2]; rfl
    have hd1 : annihilatingCoeffs (exUniqueA a b) 2 1 = -(b : ℝ) := by
      rw [annihilatingCoeffs_fin2]; rfl
    have hd2 : annihilatingCoeffs (exUniqueA a b) 2 2 = 1 := by
      rw [annihilatingCoeffs_fin2]; rfl
    rw [hd0, hd1, hd2, abs_neg, abs_neg, abs_one]
    linarith
  have hA_norm : Matrix.spectralNorm (exUniqueA a b) ≤ Real.sqrt 51 := by
    rw [spectralNorm_le_iff_euclidNorm (Real.sqrt_nonneg _)]
    intro v
    refine (sq_le_sq₀ (euclidNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg _))).mp ?_
    have ha_sq : (a : ℝ) ^ 2 ≤ 25 := by
      have h1 : |(a : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨ha0, ha1⟩
      calc (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ 5 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 25 := by norm_num
    have hb_sq : (b : ℝ) ^ 2 ≤ 25 := by
      have h1 : |(b : ℝ)| ≤ 5 := by exact_mod_cast abs_le.mpr ⟨hb0, hb1⟩
      calc (b : ℝ) ^ 2 = |(b : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ 5 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 25 := by norm_num
    have hv_sq : euclidNorm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [euclidNorm_sq, dotProduct, Fin.sum_univ_two]; ring
    have hmv0 : (exUniqueA a b *ᵥ v) 0 = v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmv1 : (exUniqueA a b *ᵥ v) 1 = (a : ℝ) * v 0 + (b : ℝ) * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [mul_pow, Real.sq_sqrt (by norm_num), euclidNorm_sq, dotProduct, Fin.sum_univ_two, hmv0,
      hmv1, hv_sq]
    nlinarith [sq_nonneg ((a : ℝ) * v 1 - (b : ℝ) * v 0), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hMA_le : Matrix.spectralNorm (MA (exUniqueA a b) 2) ≤ Real.sqrt 53 := by
    refine (spectralNorm_MA_le (exUniqueA a b) 2).trans (Real.sqrt_le_sqrt ?_)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_pow, Fin.val_one, pow_one]
    have hsq := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hA_norm 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hF_le : Matrix.spectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) ≤ 10 * Real.sqrt 2 := by
    have heq : 10 * Real.sqrt 2 = Real.sqrt 200 := by
      rw [show (200 : ℝ) = 10 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [heq, spectralNorm_le_iff_euclidNorm (Real.sqrt_nonneg _)]
    intro v
    refine (sq_le_sq₀ (euclidNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg _))).mp ?_
    have hf1_sq : (f₁ : ℝ) ^ 2 ≤ 100 := by
      have h1 : |(f₁ : ℝ)| ≤ 10 := by
        have : |f₁| ≤ 10 := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      calc (f₁ : ℝ) ^ 2 = |(f₁ : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ 10 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 100 := by norm_num
    have hf2_sq : (f₂ : ℝ) ^ 2 ≤ 100 := by
      have h1 : |(f₂ : ℝ)| ≤ 10 := by
        have : |f₂| ≤ 10 := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      calc (f₂ : ℝ) ^ 2 = |(f₂ : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ 10 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 100 := by norm_num
    have hmv0 : ((exUniqueA a₁ b₁ - exUniqueA a₂ b₂) *ᵥ v) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct]
    have hmv1 : ((exUniqueA a₁ b₁ - exUniqueA a₂ b₂) *ᵥ v) 1 = (f₁ : ℝ) * v 0 + (f₂ : ℝ) * v 1 := by
      simp [f₁, f₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv_sq : euclidNorm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [euclidNorm_sq, dotProduct, Fin.sum_univ_two]; ring
    rw [mul_pow, Real.sq_sqrt (by norm_num), euclidNorm_sq, dotProduct, Fin.sum_univ_two, hmv0,
      hmv1, hv_sq]
    nlinarith [sq_nonneg ((f₁ : ℝ) * v 1 - (f₂ : ℝ) * v 0), sq_nonneg (v 0), sq_nonneg (v 1)]
  have hrhs_lt : (1 / 100 : ℝ) * Real.sqrt 3 * l1Norm (annihilatingCoeffs (exUniqueA a b) 2) *
      (2 + Matrix.spectralNorm (MA (exUniqueA a b) 2) *
        Matrix.spectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) *
        Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 1)) < 40 := by
    have hcard3 : Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 1) = Real.sqrt 3 := by norm_num
    rw [hcard3]
    have hsqrt106 : Real.sqrt 53 * (10 * Real.sqrt 2) = 10 * Real.sqrt 106 := by
      rw [show (106 : ℝ) = 53 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; ring
    have h1 : Matrix.spectralNorm (MA (exUniqueA a b) 2) *
        Matrix.spectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) ≤ 10 * Real.sqrt 106 :=
      (mul_le_mul hMA_le hF_le (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        hsqrt106
    have h2 : (1 / 100 : ℝ) * Real.sqrt 3 * l1Norm (annihilatingCoeffs (exUniqueA a b) 2) *
        (2 + Matrix.spectralNorm (MA (exUniqueA a b) 2) *
          Matrix.spectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) * Real.sqrt 3) ≤
        (11 / 100 : ℝ) * (2 * Real.sqrt 3 + 30 * Real.sqrt 106) := by
      have h3_nn : 0 ≤ (1 / 100 : ℝ) * Real.sqrt 3 := by positivity
      have hfac1 : (1 / 100 : ℝ) * Real.sqrt 3 * l1Norm (annihilatingCoeffs (exUniqueA a b) 2) ≤
          (1 / 100 : ℝ) * Real.sqrt 3 * 11 :=
        mul_le_mul_of_nonneg_left hd_le h3_nn
      have hfac2 : 2 + Matrix.spectralNorm (MA (exUniqueA a b) 2) *
            Matrix.spectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) * Real.sqrt 3 ≤
          2 + 10 * Real.sqrt 106 * Real.sqrt 3 :=
        add_le_add (le_refl 2) (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg 3))
      have h1_nn : 0 ≤ Matrix.spectralNorm (MA (exUniqueA a b) 2) *
          Matrix.spectralNorm (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) * Real.sqrt 3 :=
        mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
          (Real.sqrt_nonneg 3)
      have hsub_le := mul_le_mul hfac1 hfac2 (add_nonneg zero_le_two h1_nn) (by positivity)
      calc _ ≤ (1 / 100 : ℝ) * Real.sqrt 3 * 11 * (2 + 10 * Real.sqrt 106 * Real.sqrt 3) := hsub_le
        _ = (11 / 100 : ℝ) * (2 * Real.sqrt 3 + 10 * Real.sqrt 106 * (Real.sqrt 3 * Real.sqrt 3)) :=
            by ring
        _ = (11 / 100 : ℝ) * (2 * Real.sqrt 3 + 30 * Real.sqrt 106) := by
            rw [Real.mul_self_sqrt (by norm_num)]; ring
    have hs3 : Real.sqrt 3 ≤ 174 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs106 : Real.sqrt 106 ≤ 103 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hlhs_ge : (40 : ℝ) ≤ Matrix.spectralNorm (Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂)
      (exUniqueB - exUniqueB) * MAB (exUniqueA a b) exUniqueB 2 * DA (exUniqueA a b) (Fin 1) 2 *
      hankelH ((10 : ℝ) • exUniqueU) (2 + 1)) := by
    let P := Matrix.fromCols (exUniqueA a₁ b₁ - exUniqueA a₂ b₂) (exUniqueB - exUniqueB) *
      MAB (exUniqueA a b) exUniqueB 2 * DA (exUniqueA a b) (Fin 1) 2 *
      hankelH ((10 : ℝ) • exUniqueU) (2 + 1)
    have hP00 : P 0 0 = 0 := by
      simp [P, Matrix.mul_apply, Fintype.sum_sum_type, annihilatingCoeffs_fin2, DA_def,
        hankelH_apply]
    have hP10 : P 1 0 = 40 * (11 * (f₁ : ℝ) + (f₂ : ℝ)) := by
      simp [P, f₁, f₂, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, annihilatingCoeffs_fin2, DA_def, hankelH_apply]
      ring
    have hlin_ge : (1 : ℤ) ≤ |11 * f₁ + f₂| := by
      by_cases hf1 : f₁ = 0
      · have hf2 : f₂ ≠ 0 := hf_ne.resolve_left (not_not.mpr hf1)
        rw [hf1, mul_zero, zero_add]
        exact Int.one_le_abs hf2
      · have hf1_ge : 1 ≤ |f₁| := Int.one_le_abs hf1
        have hf2_le : |f₂| ≤ 10 := abs_le.mpr ⟨by omega, by omega⟩
        have h1 : 11 * |f₁| - |f₂| ≤ |11 * f₁ + f₂| := by
          have := abs_sub_abs_le_abs_sub (11 * f₁) (-f₂)
          simpa [abs_mul, sub_eq_add_neg] using this
        omega
    have hlin_real : (1 : ℝ) ≤ |11 * (f₁ : ℝ) + (f₂ : ℝ)| := by exact_mod_cast hlin_ge
    let v : Fin (3 + 1 - (2 + 1)) → ℝ := fun _ ↦ 1
    have hv : euclidNorm v = 1 := by
      simp [v, euclidNorm_def, dotProduct]
    have hmul_eq : euclidNorm (P *ᵥ v) = |40 * (11 * (f₁ : ℝ) + (f₂ : ℝ))| := by
      have hv0 : (P *ᵥ v) 0 = 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hP00, zero_mul]
      have hv1 : (P *ᵥ v) 1 = 40 * (11 * (f₁ : ℝ) + (f₂ : ℝ)) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hP10]; simp [v]
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_two, hv0, hv1, mul_zero, zero_add,
        Real.sqrt_mul_self_eq_abs]
    have hle := euclidNorm_mulVec_le P v
    rw [hmul_eq, hv, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)] at hle
    exact (by linarith : (40 : ℝ) ≤ 40 * |11 * (f₁ : ℝ) + (f₂ : ℝ)|).trans hle
  exact hrhs_lt.trans_le hlhs_ge

/-- Scaled input `10 • exUniqueU = [440, 40, 0]` is `exUniqueSigmaPk`-universal for exact
identification via `th:GM_noisy_generalized` (`UED_noisy.tex:282-322`). -/
theorem exUnique_revisited_scaled_universal :
    IsUniversalInput exUniqueSigmaPk (1 / 100) 0 3 ((10 : ℝ) • exUniqueU) := by
  have hsub : exUniqueSigmaPk ⊆ minPolyDegLe (Fin 2) (Fin 1) 2 := by
    intro p _
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly p.1)
      (Matrix.charpoly_monic p.1).ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
    exact mem_minPolyDegLe_iff.mpr hdiv
  exact th_GM_noisy_generalized (by norm_num) le_rfl hsub
    exUnique_revisited_scaled_satisfies_GM

end ExampleRevisited

end Papers.arxiv_2607_00844
