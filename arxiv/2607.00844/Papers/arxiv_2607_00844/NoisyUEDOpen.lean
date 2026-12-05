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
import Papers.arxiv_2607_00844.QMITools
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Universal Experiment Design With Noisy Data: `ρ`-Accuracy Identification (`arXiv:2607.00844v1`)

This module formalizes Section 4.1 (`UED_noisy.tex:1-179`) and Appendix Sections G–H
(`appendix.tex:432-614`) of Shakouri, van Waarde, and Camlibel (`arXiv:2607.00844v1`):

- **Open-loop sufficient design condition (`lem:open_design_noisy`, `th:open_design_noisy`)**:
  `lem_open_design_noisy` and `th_open_design_noisy`, proving `rad Σ_D ≤ ρ` and
  `Σ_pk`-universality for `ρ`-accuracy identification from `\eqref{eq:th:open_design_noisy_main}`.
- **Enabling characterization (`th:open_enabling_noisy`)**:
  `th_open_enabling_noisy_a` (`\eqref{eq:th:open_design_noisy_main}` feasibility iff `γ_pk > 0`,
  handling `H_{k+1}(u) = 0` cleanly when `γ_pk = 0`) and `th_open_enabling_noisy_b`
  (`γ_pk > 0 → EnablesUniversalDesign Σ_pk ε ρ`), backed by the shared impulse Hankel generator
  `exists_hankelH_fullRowRank_unit`.
- **Partitioning helper (`th:helping_in_exp`) and TikZ `fig:1` examples (`ex:help0`, `ex:help`)**:
  `th_helping_in_exp`, `help0SigmaPk` (`{(A, B) | |A| ≤ |B| ≤ 1}`), `help0SigmaPkPrime`,
  `help0SigmaPkDoublePrime`, `gammaPk_help0SigmaPk`, `help0SigmaPk_sysChebRadius_eq`
  (`rad Σ_pk = √2`), `help0SigmaPkDoublePrime_sysChebRadius_le` (`rad Σ''_pk ≤ ρ`),
  `help0SigmaPk_enablesUniversalDesign`, and repaired `exHelp_satisfies_openDesign` /
  `exHelp_isUniversalInput` with repaired threshold `|u(1)| ≥ 14 ε` (`ρ = 1, T = 3`).

## Main declarations

- `Papers.«arxiv-2607.00844».exists_hankelH_fullRowRank_unit`
- `Papers.«arxiv-2607.00844».lem_open_design_noisy`,
  `Papers.«arxiv-2607.00844».th_open_design_noisy`
- `Papers.«arxiv-2607.00844».th_open_enabling_noisy_a`,
  `Papers.«arxiv-2607.00844».th_open_enabling_noisy_b`
- `Papers.«arxiv-2607.00844».th_helping_in_exp`,
  `Papers.«arxiv-2607.00844».th_helping_in_exp_of_sysChebRadius`
- `Papers.«arxiv-2607.00844».help0SigmaPk`, `Papers.«arxiv-2607.00844».help0SigmaPkPrime`,
  `Papers.«arxiv-2607.00844».help0SigmaPkDoublePrime`,
  `Papers.«arxiv-2607.00844».gammaPk_help0SigmaPk`,
  `Papers.«arxiv-2607.00844».help0SigmaPk_sysChebRadius_eq`,
  `Papers.«arxiv-2607.00844».help0SigmaPk_enablesUniversalDesign`,
  `Papers.«arxiv-2607.00844».exHelp_satisfies_openDesign`,
  `Papers.«arxiv-2607.00844».exHelp_isUniversalInput`

## Source correspondence

- `UED_noisy.tex` (`\label{lem:open_design_noisy}`, `\label{eq:th:open_design_noisy_main}`,
  `\label{th:open_design_noisy}`, `\label{th:open_enabling_noisy}`, `\label{ex:help0}`,
  `\label{fig:1}`, `\label{th:helping_in_exp}`, `\label{ex:help}`): all results in
  `UED_noisy.tex:51-168` and `appendix.tex:432-614`.

## Formalization Notes

- In `ex:help` (`UED_noisy.tex:143`), the threshold `|u(1)| ≥ 8.86 ε` fails
  `\eqref{eq:th:open_design_noisy_main}` at `A = ±1, B = ±1` (disproved in `Errata.lean`);
  repaired here to `|u(1)| ≥ 14 ε`.
- In `lem:open_design_noisy` and `th:open_design_noisy` (`UED_noisy.tex:60-87`), redundant
  controllability hypotheses follow from `\eqref{eq:th:open_design_noisy_main}` with `0 < T` and
  are omitted for generality. In `th:open_enabling_noisy` (`appendix.tex:563, 588`), the `k < n`
  controllability comparison is repaired via the Cayley–Hamilton power bound and the
  `H_{k+1}(u) = 0` case is handled directly without dividing by zero.
-/

public section

open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_00844

section OpenDesignHelpers

private lemma one_le_natDegree_minpoly {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) : 1 ≤ (minpoly ℝ A).natDegree := by
  by_contra! hlt
  have h0 : (minpoly ℝ A).natDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
  have hm := minpoly.monic (Matrix.isIntegral A)
  have hlc : (minpoly ℝ A).coeff 0 = 1 := by
    have hlc' := hm.leadingCoeff
    rwa [Polynomial.leadingCoeff, h0] at hlc'
  have h1 : minpoly ℝ A = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hlc, map_one]
  have hev := minpoly.aeval ℝ A
  rw [h1, map_one] at hev
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have h01 := congr_fun (congr_fun hev i₀) i₀
  simp at h01

private lemma fromCols_one_zero_spectralNorm_le_one {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] :
    Matrix.spectralNorm
      (Matrix.fromCols (Matrix.fromRows (1 : Matrix n n ℝ) (0 : Matrix m n ℝ))
        (0 : Matrix (n ⊕ m) n ℝ)) ≤ 1 := by
  classical
  rw [spectralNorm_le_iff_euclidNorm zero_le_one]
  intro v
  rw [one_mul, ← sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _), euclidNorm_sq,
    euclidNorm_sq]
  have hmv : ∀ i : n, (Matrix.fromCols (Matrix.fromRows (1 : Matrix n n ℝ) (0 : Matrix m n ℝ))
      (0 : Matrix (n ⊕ m) n ℝ) *ᵥ v) (Sum.inl i) = v (Sum.inl i) := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
      Matrix.one_apply]
  have hmv2 : ∀ a : m, (Matrix.fromCols (Matrix.fromRows (1 : Matrix n n ℝ) (0 : Matrix m n ℝ))
      (0 : Matrix (n ⊕ m) n ℝ) *ᵥ v) (Sum.inr a) = 0 := by
    intro a
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inr]
  simp_rw [dotProduct, Fintype.sum_sum_type, hmv, hmv2, mul_zero, Finset.sum_const_zero, add_zero]
  have hnn : 0 ≤ ∑ j : n, v (Sum.inr j) * v (Sum.inr j) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith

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

private lemma euclidNorm_sum_le {ι n : Type*} [Fintype n] (s : Finset ι) (f : ι → n → ℝ) :
    euclidNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, euclidNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (euclidNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

private lemma pow_expand_annihilating {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : l1Norm (annihilatingCoeffs A k) ≤ M) (r : ℕ) :
    ∃ c : Fin k → ℝ, (∑ j : Fin k, |c j|) ≤ (1 + M) ^ r ∧
      A ^ r = ∑ j : Fin k, c j • A ^ (j : ℕ) := by
  have hk_pos : 0 < k := (one_le_natDegree_minpoly A).trans hdeg
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk_pos).symm⟩
  let d := annihilatingCoeffs A (m + 1)
  have hAk : A ^ (m + 1) = -∑ j : Fin (m + 1), d j.castSucc • A ^ (j : ℕ) := by
    have haev := annihilatingCoeffs_aeval hdeg
    rw [Fin.sum_univ_castSucc,
      show (Fin.last (m + 1) : Fin ((m + 1) + 1)) = ⟨m + 1, Nat.lt_succ_self _⟩ from rfl,
      annihilatingCoeffs_last hdeg, one_smul] at haev
    exact eq_neg_of_add_eq_zero_right haev
  induction r with
  | zero =>
      refine ⟨fun j ↦ if (j : ℕ) = 0 then 1 else 0, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]; simp [Finset.sum_eq_zero]
      · rw [pow_zero, Fin.sum_univ_succ]; simp
  | succ r ih =>
      obtain ⟨c, hc_l1, hc_eq⟩ := ih
      let c' : Fin (m + 1) → ℝ := fun l ↦
        (if h : 0 < (l : ℕ) then c ⟨(l : ℕ) - 1, by omega⟩ else 0) -
          c (Fin.last m) * d l.castSucc
      refine ⟨c', ?_, ?_⟩
      · have hsum1 : (∑ l : Fin (m + 1),
            if h : 0 < (l : ℕ) then |c ⟨(l : ℕ) - 1, by omega⟩| else 0) ≤
            ∑ j : Fin (m + 1), |c j| := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ,
            Nat.succ_pos, Nat.add_one_sub_one, zero_add]
          calc ∑ x : Fin m, |c ⟨(x : ℕ), by omega⟩|
              = ∑ x : Fin m, |c x.castSucc| := rfl
            _ ≤ (∑ x : Fin m, |c x.castSucc|) + |c (Fin.last m)| :=
                le_add_of_nonneg_right (abs_nonneg _)
            _ = ∑ j : Fin (m + 1), |c j| :=
                (Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ |c j|)).symm
        have hd_le : ∑ l : Fin (m + 1), |d l.castSucc| ≤ M := by
          have h1 : (∑ l : Fin (m + 1), |d l.castSucc|) ≤ l1Norm d := by
            rw [l1Norm_def, Fin.sum_univ_castSucc (fun i : Fin ((m + 1) + 1) ↦ |d i|)]
            linarith [abs_nonneg (d (Fin.last (m + 1)))]
          exact h1.trans hM
        have hcLast_le : |c (Fin.last m)| ≤ ∑ j : Fin (m + 1), |c j| :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ |c j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Fin.last m))
        calc ∑ l : Fin (m + 1), |c' l|
            ≤ ∑ l : Fin (m + 1),
                ((if h : 0 < (l : ℕ) then |c ⟨(l : ℕ) - 1, by omega⟩| else 0) +
                  |c (Fin.last m)| * |d l.castSucc|) :=
                Finset.sum_le_sum fun l _ ↦
                  (abs_sub _ _).trans (by rw [abs_mul]; split_ifs <;> simp)
          _ = (∑ l : Fin (m + 1), if h : 0 < (l : ℕ) then |c ⟨(l : ℕ) - 1, by omega⟩| else 0) +
                |c (Fin.last m)| * ∑ l : Fin (m + 1), |d l.castSucc| := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ (∑ j : Fin (m + 1), |c j|) + (∑ j : Fin (m + 1), |c j|) * M := by gcongr
          _ = (1 + M) * ∑ j : Fin (m + 1), |c j| := by ring
          _ ≤ (1 + M) * (1 + M) ^ r := mul_le_mul_of_nonneg_left hc_l1 (by linarith)
          _ = (1 + M) ^ (r + 1) := by rw [pow_succ']
      · rw [pow_succ', hc_eq, Matrix.mul_sum]
        simp_rw [mul_smul_comm, ← pow_succ']
        rw [Fin.sum_univ_castSucc, Fin.val_last, hAk, smul_neg, Finset.smul_sum]
        simp_rw [smul_smul]
        have hshift : (∑ l : Fin (m + 1),
            (if h : 0 < (l : ℕ) then c ⟨(l : ℕ) - 1, by omega⟩ else 0) • A ^ (l : ℕ)) =
            ∑ i : Fin m, c i.castSucc • A ^ ((i.castSucc : ℕ) + 1) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add,
            Fin.val_succ, Nat.succ_pos, Nat.add_one_sub_one]
          rfl
        simp_rw [c', sub_smul, Finset.sum_sub_distrib, hshift]
        abel

private lemma controllability_norm_le_of_minpoly {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {k : ℕ}
    (hdeg : (minpoly ℝ A).natDegree ≤ k) {R : ℝ} (hR : Matrix.spectralNorm A ≤ R) (u : n → ℝ) :
    euclidNorm ((Matrix.controllabilityMatrix A B)ᵀ *ᵥ u) ≤
      Real.sqrt (∑ r : Fin (Fintype.card n), (1 + (1 + R) ^ k) ^ (2 * (r : ℕ))) *
        Real.sqrt (∑ j : Fin k, ∑ a : m, (((A ^ (j : ℕ) * B)ᵀ *ᵥ u) a) ^ 2) := by
  let M : ℝ := (1 + R) ^ k
  have hR0 : 0 ≤ R := (Matrix.spectralNorm_nonneg A).trans hR
  have hM0 : 0 ≤ M := pow_nonneg (by linarith) k
  have hM : l1Norm (annihilatingCoeffs A k) ≤ M := l1Norm_annihilatingCoeffs_le hdeg hR
  let S : ℝ := Real.sqrt (∑ j : Fin k, ∑ a : m, (((A ^ (j : ℕ) * B)ᵀ *ᵥ u) a) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ j : Fin k, ∑ a : m, (((A ^ (j : ℕ) * B)ᵀ *ᵥ u) a) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm : ∀ r : ℕ,
      (∑ a : m, (((A ^ r * B)ᵀ *ᵥ u) a) ^ 2) ≤ ((1 + M) ^ r * S) ^ 2 := by
    intro r
    obtain ⟨c, hc_l1, hc_eq⟩ := pow_expand_annihilating hdeg hM0 hM r
    have hvec : (A ^ r * B)ᵀ *ᵥ u = ∑ j : Fin k, c j • ((A ^ (j : ℕ) * B)ᵀ *ᵥ u) := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hc_eq, Matrix.sum_mul,
        Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
        Pi.smul_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, mul_assoc]
    have hnorm_j : ∀ j : Fin k, euclidNorm ((A ^ (j : ℕ) * B)ᵀ *ᵥ u) ≤ S := fun j ↦ by
      rw [← Real.sqrt_sq (euclidNorm_nonneg _), euclidNorm_sq, dotProduct]
      refine Real.sqrt_le_sqrt ?_
      simpa [sq] using Finset.single_le_sum
        (f := fun j' : Fin k ↦ ∑ a : m, (((A ^ (j' : ℕ) * B)ᵀ *ᵥ u) a) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hle : euclidNorm ((A ^ r * B)ᵀ *ᵥ u) ≤ (1 + M) ^ r * S := by
      calc euclidNorm ((A ^ r * B)ᵀ *ᵥ u)
          = euclidNorm (∑ j : Fin k, c j • ((A ^ (j : ℕ) * B)ᵀ *ᵥ u)) := by rw [hvec]
        _ ≤ ∑ j : Fin k, euclidNorm (c j • ((A ^ (j : ℕ) * B)ᵀ *ᵥ u)) :=
            euclidNorm_sum_le Finset.univ _
        _ = ∑ j : Fin k, |c j| * euclidNorm ((A ^ (j : ℕ) * B)ᵀ *ᵥ u) := by
            simp_rw [euclidNorm_smul]
        _ ≤ ∑ j : Fin k, |c j| * S :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hnorm_j j) (abs_nonneg _)
        _ = (∑ j : Fin k, |c j|) * S := by rw [← Finset.sum_mul]
        _ ≤ (1 + M) ^ r * S := mul_le_mul_of_nonneg_right hc_l1 hS_nn
    rw [← show euclidNorm ((A ^ r * B)ᵀ *ᵥ u) ^ 2 = ∑ a : m, (((A ^ r * B)ᵀ *ᵥ u) a) ^ 2 by
      rw [euclidNorm_sq, dotProduct]; simp [sq]]
    exact pow_le_pow_left₀ (euclidNorm_nonneg _) hle 2
  have hsq : euclidNorm ((Matrix.controllabilityMatrix A B)ᵀ *ᵥ u) ^ 2 ≤
      (∑ r : Fin (Fintype.card n), (1 + M) ^ (2 * (r : ℕ))) * S ^ 2 := by
    rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
    have heq : ∀ (r : Fin (Fintype.card n)) (a : m),
        ((Matrix.controllabilityMatrix A B)ᵀ *ᵥ u) (r, a) = ((A ^ (r : ℕ) * B)ᵀ *ᵥ u) a := by
      intro r a
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.controllabilityMatrix_apply]
    calc ∑ r : Fin (Fintype.card n), ∑ a : m,
          ((Matrix.controllabilityMatrix A B)ᵀ *ᵥ u) (r, a) *
            ((Matrix.controllabilityMatrix A B)ᵀ *ᵥ u) (r, a)
        = ∑ r : Fin (Fintype.card n), ∑ a : m, (((A ^ (r : ℕ) * B)ᵀ *ᵥ u) a) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [heq r a, sq]
      _ ≤ ∑ r : Fin (Fintype.card n), ((1 + M) ^ (r : ℕ) * S) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (∑ r : Fin (Fintype.card n), (1 + M) ^ (2 * (r : ℕ))) * S ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_pow, ← pow_mul, mul_comm (r : ℕ) 2]
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hS_nn)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _), hS_sq]
  simpa only [S, hS_sq] using hsq

end OpenDesignHelpers

/-! ### 1. Impulse Full-Row-Rank Hankel Input Constructor -/

section HankelConstructor

/-- Existence of a positive horizon `T ≥ k + 1` and input `u₀ : Fin T → m → ℝ` whose depth-`k + 1`
Hankel matrix has full row rank `|m| * (k + 1)` and smallest singular value `≥ 1`. -/
theorem exists_hankelH_fullRowRank_unit {m : Type*} [Fintype m] [Nonempty m]
    (k : ℕ) :
    ∃ T : ℕ, 0 < T ∧ k + 1 ≤ T ∧ ∃ u₀ : Fin T → m → ℝ,
      (hankelH u₀ (k + 1)).rank = Fintype.card m * (k + 1) ∧
        1 ≤ (hankelH u₀ (k + 1)).singularValue (Fintype.card m * (k + 1) - 1) := by
  classical
  let M : ℕ := Fintype.card m
  let L : ℕ := k + 1
  let step : ℕ := 2 * L
  let T : ℕ := M * step
  have hM : 0 < M := Fintype.card_pos
  have hL : 0 < L := Nat.succ_pos k
  have hT : 0 < T := Nat.mul_pos hM (by omega)
  have hLT : L ≤ T := calc L ≤ 2 * L := by omega
    _ = 1 * step := by simp [step]
    _ ≤ M * step := Nat.mul_le_mul_right step hM
  let e : m ≃ Fin M := Fintype.equivFin m
  let u₀ : Fin T → m → ℝ := fun t a ↦ if (t : ℕ) = (e a : ℕ) * step + k then 1 else 0
  have hlow : ∀ w : Fin L × m → ℝ, euclidNorm w ≤ euclidNorm ((hankelH u₀ L)ᵀ *ᵥ w) := by
    intro w
    let idx : Fin L × m → Fin (T + 1 - L) := fun p ↦
      ⟨(e p.2 : ℕ) * step + (k - (p.1 : ℕ)), by
        have hp1 : (p.1 : ℕ) < L := p.1.isLt
        have hp2 : (e p.2 : ℕ) < M := (e p.2).isLt
        have h1 : (e p.2 : ℕ) * step + (k - (p.1 : ℕ)) + L ≤ (M - 1) * step + k + L := by
          have hmul := Nat.mul_le_mul_right step (Nat.le_sub_one_of_lt hp2)
          omega
        have hkL : k + L < step := by dsimp only [L, step]; omega
        have hT_eq : T = M * step := rfl
        have h2 : (M - 1) * step + step = T := by
          calc (M - 1) * step + step = (M - 1 + 1) * step := by ring
            _ = M * step := by rw [Nat.sub_add_cancel hM]
        omega⟩
    have hidx_inj : Function.Injective idx := by
      intro p₁ p₂ heq
      have hval : (e p₁.2 : ℕ) * step + (k - (p₁.1 : ℕ)) =
          (e p₂.2 : ℕ) * step + (k - (p₂.1 : ℕ)) := congrArg Fin.val heq
      have hp1 : k - (p₁.1 : ℕ) < step := by have := p₁.1.isLt; omega
      have hp2 : k - (p₂.1 : ℕ) < step := by have := p₂.1.isLt; omega
      have hq1 : ((e p₁.2 : ℕ) * step + (k - (p₁.1 : ℕ))) / step = (e p₁.2 : ℕ) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp1, zero_add]
      have hq2 : ((e p₂.2 : ℕ) * step + (k - (p₂.1 : ℕ))) / step = (e p₂.2 : ℕ) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp2, zero_add]
      have hp2eq : p₁.2 = p₂.2 := e.injective (Fin.ext (by rw [← hq1, ← hq2, hval]))
      have := p₁.1.isLt; have := p₂.1.isLt
      exact Prod.ext (Fin.ext (by rw [hp2eq] at hval; omega)) hp2eq
    have hentry : ∀ p q : Fin L × m, hankelH u₀ L q (idx p) = if q = p then 1 else 0 := by
      intro p q
      rw [hankelH_apply u₀ L q (idx p) hLT]
      dsimp [u₀, idx]
      have := q.1.isLt; have := p.1.isLt
      by_cases hqp : q = p
      · subst hqp
        simp [show (q.1 : ℕ) + ((e q.2 : ℕ) * step + (k - (q.1 : ℕ))) =
          (e q.2 : ℕ) * step + k by omega]
      · simp only [hqp, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
        intro heq
        have hlt1 : (q.1 : ℕ) + (k - (p.1 : ℕ)) < step := by dsimp [L, step] at *; omega
        have hlt2 : k < step := by dsimp [L, step] at *; omega
        have hL1 : ((q.1 : ℕ) + ((e p.2 : ℕ) * step + (k - (p.1 : ℕ)))) / step = (e p.2 : ℕ) := by
          rw [show (q.1 : ℕ) + ((e p.2 : ℕ) * step + (k - (p.1 : ℕ))) =
            ((q.1 : ℕ) + (k - (p.1 : ℕ))) + (e p.2 : ℕ) * step by ring,
            Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt1, zero_add]
        have hR1 : ((e q.2 : ℕ) * step + k) / step = (e q.2 : ℕ) := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt2, zero_add]
        have h2 : p.2 = q.2 := e.injective (Fin.ext (by rw [← hL1, ← hR1, heq]))
        rw [h2] at heq
        exact hqp (Prod.ext (Fin.ext (by dsimp [L] at *; omega)) h2.symm)
    have hmul : ∀ p : Fin L × m, ((hankelH u₀ L)ᵀ *ᵥ w) (idx p) = w p := fun p ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
      · simp [Matrix.transpose_apply, hentry p p]
      · intro q _ hne; simp [Matrix.transpose_apply, hentry p q, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
    rw [euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct]
    have himage : ∑ p : Fin L × m, w p * w p =
        ∑ c ∈ Finset.univ.image idx, ((hankelH u₀ L)ᵀ *ᵥ w) c * ((hankelH u₀ L)ᵀ *ᵥ w) c := by
      rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hidx_inj h)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hmul p]
    rw [himage]
    exact Finset.sum_le_univ_sum_of_nonneg (fun c ↦ mul_self_nonneg _)
  obtain ⟨hrank, hsing⟩ := singularValue_ge_of_norm_transpose_mulVec_ge one_pos
    (fun w ↦ by simpa only [one_mul] using hlow w)
  have hcard : Fintype.card (Fin L × m) = Fintype.card m * (k + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [hcard] at hrank hsing
  exact ⟨T, hT, hLT, u₀, hrank, hsing⟩

end HankelConstructor

/-! ### 2. Open-Loop Sufficient Condition (`lem:open_design_noisy`, `th:open_design_noisy`) -/

section OpenDesign

/-- **Lemma 2 (`lem:open_design_noisy`, `UED_noisy.tex:60-70`)**:
if `u` satisfies `\eqref{eq:th:open_design_noisy_main}` at `(A, B)` with `deg(μ_A) ≤ k`, `0 < ε`,
`0 < ρ`, and `0 < T`, then every dataset `D ∈ 𝔓(A, B, u)` has bounded `Σ_D` and `rad Σ_D ≤ ρ`. -/
theorem lem_open_design_noisy {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {k T : ℕ}
    (hdeg : (minpoly ℝ A).natDegree ≤ k) (hT : 0 < T) {u : Fin T → m → ℝ}
    (hsig : ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
        l1Norm (annihilatingCoeffs A k) * Matrix.spectralNorm (MA A k) +
        (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs A k) ≤
      (MAB A B k * DA A m k * hankelH u (k + 1)).singularValue
        (Fintype.card n + Fintype.card m - 1)) :
    ∀ x : Fin (T + 1) → n → ℝ, (u, x) ∈ restrictedBehavior A B ε T →
      Bornology.IsBounded (consistentSystems ε T u x) ∧
        sysChebRadius (consistentSystems ε T u x) ≤ ρ ∧
        sysChebERadius (consistentSystems ε T u x) ≤ ENNReal.ofReal ρ := by
  intro x hx_beh
  have hbeh' := hx_beh
  rw [mem_restrictedBehavior_iff hε.le] at hbeh'
  obtain ⟨w, hw, hx_eq⟩ := hbeh'
  let C : Matrix (n ⊕ m) n ℝ := Matrix.fromRows (1 : Matrix n n ℝ) (0 : Matrix m n ℝ)
  let D : Matrix (n ⊕ m) m ℝ := Matrix.fromRows (0 : Matrix n m ℝ) (1 : Matrix m m ℝ)
  have hCD : Matrix.fromCols C D = (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by
    ext (i | a) (j | b) <;> simp [C, D, Matrix.one_apply]
  have hy_hankel : hankel1 (fun t : Fin T ↦ C *ᵥ x t.castSucc + D *ᵥ u t) = dataMatrix u x := by
    ext (i | a) t <;>
      simp [C, D, hankel1_apply, dataMatrix_def, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, statePrefix_apply]
  have hid := traj_shiftSelectorQ_identity hdeg hx_eq C D
  dsimp only at hid
  rw [hy_hankel, hCD, Matrix.one_mul] at hid
  let S : Matrix (Fin T) (Fin (T + 1 - (k + 1))) ℝ :=
    ∑ i : Fin (k + 1), annihilatingCoeffs A k i • shiftSelectorQ T k i
  let M₁ : Matrix (n ⊕ m) (Fin (T + 1 - (k + 1))) ℝ := MAB A B k * DA A m k * hankelH u (k + 1)
  let M₂ : Matrix (n ⊕ m) (Fin (T + 1 - (k + 1))) ℝ :=
    Matrix.fromCols C (0 : Matrix (n ⊕ m) n ℝ) * MA A k * tildeDA A k * hankelH w (k + 1)
  have hhorn := horn_singularValue_sub_le_add M₁ M₂ (Fintype.card n + Fintype.card m - 1)
  rw [← show dataMatrix u x * S = M₁ + M₂ from hid] at hhorn
  have hlhs_le : (dataMatrix u x * S).singularValue (Fintype.card n + Fintype.card m - 1) ≤
      sigmaD u x * Matrix.spectralNorm S := by
    simpa only [sigmaD_def] using
      singularValue_mul_le_mul_spectralNorm (dataMatrix u x) S
        (Fintype.card n + Fintype.card m - 1)
  have hlhs_bound : (dataMatrix u x * S).singularValue (Fintype.card n + Fintype.card m - 1) ≤
      sigmaD u x * l1Norm (annihilatingCoeffs A k) :=
    hlhs_le.trans (mul_le_mul_of_nonneg_left
      (spectralNorm_sum_smul_shiftSelectorQ_le_l1Norm T k (annihilatingCoeffs A k))
      (sigmaD_nonneg u x))
  have hM₂_le : Matrix.spectralNorm M₂ ≤
      ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) * l1Norm (annihilatingCoeffs A k) *
        Matrix.spectralNorm (MA A k) := by
    have hmul1 : Matrix.spectralNorm
        (Matrix.fromCols C (0 : Matrix (n ⊕ m) n ℝ) * MA A k * tildeDA A k) ≤
        Matrix.spectralNorm (MA A k) * l1Norm (annihilatingCoeffs A k) := by
      have h1 : Matrix.spectralNorm (Matrix.fromCols C (0 : Matrix (n ⊕ m) n ℝ) * MA A k) ≤
          1 * Matrix.spectralNorm (MA A k) :=
        (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          fromCols_one_zero_spectralNorm_le_one (Matrix.spectralNorm_nonneg _))
      calc Matrix.spectralNorm (Matrix.fromCols C (0 : Matrix (n ⊕ m) n ℝ) * MA A k * tildeDA A k)
          ≤ Matrix.spectralNorm (Matrix.fromCols C (0 : Matrix (n ⊕ m) n ℝ) * MA A k) *
              Matrix.spectralNorm (tildeDA A k) := Matrix.spectralNorm_mul_le _ _
        _ ≤ Matrix.spectralNorm (MA A k) * l1Norm (annihilatingCoeffs A k) :=
            mul_le_mul (by simpa using h1) (spectralNorm_tildeDA_le_l1Norm A k)
              (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
    calc Matrix.spectralNorm M₂
        ≤ Matrix.spectralNorm (Matrix.fromCols C (0 : Matrix (n ⊕ m) n ℝ) * MA A k * tildeDA A k) *
            Matrix.spectralNorm (hankelH w (k + 1)) := Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm (MA A k) * l1Norm (annihilatingCoeffs A k)) *
            (Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) * ε) :=
          mul_le_mul hmul1 (spectralNorm_hankelH_le_of_euclidNorm_le hε.le hw)
            (Matrix.spectralNorm_nonneg _)
            (mul_nonneg (Matrix.spectralNorm_nonneg _) (l1Norm_nonneg _))
      _ = ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) * l1Norm (annihilatingCoeffs A k) *
            Matrix.spectralNorm (MA A k) := by ring
  have hd_pos : 0 < l1Norm (annihilatingCoeffs A k) := by
    linarith [one_le_l1Norm_annihilatingCoeffs hdeg]
  have hsigma_ge : (ε / ρ) * Real.sqrt T ≤ sigmaD u x :=
    le_of_mul_le_mul_right (by linarith [hsig, hhorn, hlhs_bound, hM₂_le]) hd_pos
  have hsigma_pos : 0 < sigmaD u x :=
    lt_of_lt_of_le (mul_pos (div_pos hε hρ) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))) hsigma_ge
  have hrad_div : Real.sqrt T * ε / sigmaD u x ≤ ρ := by
    rw [div_le_iff₀ hsigma_pos]
    have hmul := mul_le_mul_of_nonneg_right hsigma_ge hρ.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hρ.ne'] at hmul
    linarith [mul_comm (Real.sqrt T) ε, mul_comm (sigmaD u x) ρ]
  have hcons : (A, B) ∈ consistentSystems ε T u x := mem_consistentSystems_iff.mpr hx_beh
  have hbdd := (consistentSystems_isBounded_iff_sigmaD_pos hε.le hcons).mpr hsigma_pos
  obtain ⟨hE, hR⟩ := consistentSystems_sysChebRadius_le hε.le hcons hsigma_pos
  exact ⟨hbdd, hR.trans hrad_div, hE.trans (ENNReal.ofReal_le_ofReal hrad_div)⟩

/-- **Theorem 3 (`th:open_design_noisy`, `UED_noisy.tex:84-87`)**:
if `0 < ε`, `0 < ρ`, `0 < T`, `SigmaPk ⊆ Σ^{(k)}`, and `u` satisfies
`\eqref{eq:th:open_design_noisy_main}` for all `(A, B) ∈ SigmaPk`, then `u` is
`SigmaPk`-universal for `ρ`-accuracy identification. -/
theorem th_open_design_noisy {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    {k T : ℕ} (hsub : SigmaPk ⊆ minPolyDegLe n m k) (hT : 0 < T) {u : Fin T → m → ℝ}
    (hsig : ∀ p ∈ SigmaPk,
      ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) +
          (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) ≤
        (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).singularValue
          (Fintype.card n + Fintype.card m - 1)) :
    IsUniversalInput SigmaPk ε ρ T u := by
  rw [isUniversalInput_iff]
  intro p hp x hx_beh
  obtain ⟨_, _, hE⟩ :=
    lem_open_design_noisy hε hρ (mem_minPolyDegLe_iff.mp (hsub hp)) hT (hsig p hp) x hx_beh
  rw [isInformativeFor_iff]
  exact (sysChebERadius_mono Set.inter_subset_left).trans hE

end OpenDesign

/-! ### 3. Enabling Characterization (`th:open_enabling_noisy`) -/

section OpenEnabling

/-- **Theorem 4(a) (`th:open_enabling_noisy(a)`, `UED_noisy.tex:102`)**:
for a nonempty bounded prior knowledge set `SigmaPk ⊆ Σ^{(k)}` with `k ≤ n` and `0 < ε, ρ`,
there exists an input `u` satisfying `\eqref{eq:th:open_design_noisy_main}` on `SigmaPk` if and
only if `γ_pk > 0`. Handles `H_{k+1}(u) = 0` directly without dividing by zero. -/
theorem th_open_enabling_noisy_a {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hne : SigmaPk.Nonempty) (hbdd : Bornology.IsBounded SigmaPk) {k : ℕ}
    (hkn : k ≤ Fintype.card n) (hsub : SigmaPk ⊆ minPolyDegLe n m k) :
    (∃ T : ℕ, 0 < T ∧ ∃ u : Fin T → m → ℝ, ∀ p ∈ SigmaPk,
      ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) +
          (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) ≤
        (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).singularValue
          (Fintype.card n + Fintype.card m - 1)) ↔ 0 < gammaPk SigmaPk := by
  rw [isBounded_pair_iff_pairSpectralNorm] at hbdd
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hRA : ∀ p ∈ SigmaPk, Matrix.spectralNorm p.1 ≤ R := fun p hp ↦
    (spectralNorm_fst_le_pairSpectralNorm p).trans ((hR₀ p hp).trans (le_max_left R₀ 0))
  constructor
  · rintro ⟨T, hT, u, hsig⟩
    by_contra! hle
    have hgamma0 : gammaPk SigmaPk = 0 := le_antisymm hle (gammaPk_nonneg SigmaPk)
    by_cases hH0 : hankelH u (k + 1) = 0
    · obtain ⟨p₀, hp₀⟩ := hne
      have hdeg := mem_minPolyDegLe_iff.mp (hsub hp₀)
      have hs := hsig p₀ hp₀
      rw [hH0, Matrix.mul_zero, Matrix.singularValue_zero] at hs
      have hd1 := one_le_l1Norm_annihilatingCoeffs hdeg
      have hma1 := one_le_spectralNorm_MA p₀.1 k
      have hT_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
      have h1 : 0 ≤ ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p₀.1 k) * Matrix.spectralNorm (MA p₀.1 k) := by positivity
      have h2 : 0 < (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p₀.1 k) :=
        mul_pos (mul_pos (div_pos hε hρ) hT_pos) (by linarith)
      linarith
    · have hHnorm_pos : 0 < Matrix.spectralNorm (hankelH u (k + 1)) :=
        lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
          (fun h ↦ hH0 ((Matrix.spectralNorm_eq_zero_iff _).mp h.symm))
      let Δmax : ℝ := (1 + R) ^ k
      have hΔ_pos : 0 < Δmax := pow_pos (by linarith) k
      have hT_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
      let thr : ℝ := ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) + (ε / ρ) * Real.sqrt T
      have hthr_pos : 0 < thr := by positivity
      let δ : ℝ := thr / (Δmax * Matrix.spectralNorm (hankelH u (k + 1)))
      have hδ_pos : 0 < δ := div_pos hthr_pos (mul_pos hΔ_pos hHnorm_pos)
      have hp_ex : ∃ p ∈ SigmaPk,
          (Matrix.controllabilityMatrix p.1 p.2).singularValue (Fintype.card n - 1) < δ := by
        by_contra! hge
        have hle' : δ ≤ gammaPk SigmaPk := by
          rw [gammaPk_def]
          refine le_csInf (hne.image _) ?_
          rintro _ ⟨p, hp, rfl⟩; exact hge p hp
        linarith
      obtain ⟨p, hp, hp_lt⟩ := hp_ex
      have hdeg : (minpoly ℝ p.1).natDegree ≤ k := mem_minPolyDegLe_iff.mp (hsub hp)
      let Cmat := Matrix.controllabilityMatrix p.1 p.2
      have hlt_n : Fintype.card n - 1 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
        rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
      let idxN : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨Fintype.card n - 1, hlt_n⟩
      let uvec : EuclideanSpace ℝ n := Cmatᵀ.toEuclideanLin.rightSingularBasis idxN
      have hu_euclid : euclidNorm uvec.ofLp = 1 := by
        rw [euclidNorm_eq_norm_toLp]
        exact Cmatᵀ.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one idxN
      have hu_apply : euclidNorm (Cmatᵀ *ᵥ uvec.ofLp) =
          Cmat.singularValue (Fintype.card n - 1) := by
        have hn := Cmatᵀ.toEuclideanLin.norm_apply_rightSingularBasis idxN
        rw [← Matrix.singularValue_def, Matrix.singularValue_transpose] at hn
        rwa [euclidNorm_eq_norm_toLp]
      let v : n ⊕ m → ℝ := Sum.elim uvec.ofLp 0
      have hv_norm : euclidNorm v = 1 := by
        have hv_sq : euclidNorm v ^ 2 = 1 := by
          rw [euclidNorm_sq, dotProduct, Fintype.sum_sum_type]
          have hz : (∑ a : m, v (Sum.inr a) * v (Sum.inr a)) = 0 := by simp [v]
          have hsum : (∑ a : n, v (Sum.inl a) * v (Sum.inl a)) = euclidNorm uvec.ofLp ^ 2 := by
            rw [euclidNorm_sq, dotProduct]; rfl
          rw [hz, add_zero, hsum, hu_euclid, one_pow]
        nlinarith [euclidNorm_nonneg v]
      have hMAB_le_C : (MAB p.1 p.2 k).singularValue (Fintype.card n + Fintype.card m - 1) ≤
          Cmat.singularValue (Fintype.card n - 1) := by
        have hmin := Matrix.minSingularValue_mul_norm_le (MAB p.1 p.2 k)ᵀ (WithLp.toLp 2 v)
        rw [minSingularValue_eq_singularValue, Matrix.singularValue_transpose, Fintype.card_sum,
          ← euclidNorm_eq_norm_toLp, ← euclidNorm_eq_norm_toLp, hv_norm, mul_one] at hmin
        have hMAB_sq : euclidNorm ((MAB p.1 p.2 k)ᵀ *ᵥ v) ^ 2 ≤
            euclidNorm (Cmatᵀ *ᵥ uvec.ofLp) ^ 2 := by
          rw [MAB_transpose_mulVec_sq,
            show euclidNorm (v ∘ Sum.inr) ^ 2 = 0 by simp [v], add_zero,
            euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
          let f : ℕ → ℝ := fun j ↦ ∑ a : m, (((p.1 ^ j * p.2)ᵀ *ᵥ uvec.ofLp) a) ^ 2
          have h1 : (∑ j : Fin k, ∑ a : m,
              (((p.1 ^ (j : ℕ) * p.2)ᵀ *ᵥ (v ∘ Sum.inl)) a) ^ 2) = ∑ j ∈ Finset.range k, f j := by
            rw [← Fin.sum_univ_eq_sum_range f]; rfl
          have h2 : (∑ j : Fin (Fintype.card n), ∑ a : m,
              ((Cmatᵀ *ᵥ uvec.ofLp) (j, a)) * ((Cmatᵀ *ᵥ uvec.ofLp) (j, a))) =
              ∑ j ∈ Finset.range (Fintype.card n), f j := by
            rw [← Fin.sum_univ_eq_sum_range f]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have heq : (Cmatᵀ *ᵥ uvec.ofLp) (j, a) = ((p.1 ^ (j : ℕ) * p.2)ᵀ *ᵥ uvec.ofLp) a := by
              simp [Cmat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                Matrix.controllabilityMatrix_apply]
            rw [heq, sq]
          rw [h1, h2]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
            (fun j _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        exact hmin.trans
          ((sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp hMAB_sq |>.trans hu_apply.le)
      have hMAB_lt := lt_of_le_of_lt hMAB_le_C hp_lt
      have hDA_le : Matrix.spectralNorm (DA p.1 m k) ≤ Δmax :=
        (spectralNorm_DA_le_l1Norm p.1 k).trans (l1Norm_annihilatingCoeffs_le hdeg (hRA p hp))
      have hlhs_lt : (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).singularValue
          (Fintype.card n + Fintype.card m - 1) < thr := by
        have hs1 := singularValue_mul_le_mul_spectralNorm (MAB p.1 p.2 k * DA p.1 m k)
          (hankelH u (k + 1)) (Fintype.card n + Fintype.card m - 1)
        have hs2 := singularValue_mul_le_mul_spectralNorm (MAB p.1 p.2 k) (DA p.1 m k)
          (Fintype.card n + Fintype.card m - 1)
        have hstep1 : (MAB p.1 p.2 k * DA p.1 m k).singularValue
            (Fintype.card n + Fintype.card m - 1) < δ * Δmax :=
          hs2.trans_lt (lt_of_le_of_lt
            (mul_le_mul_of_nonneg_left hDA_le (Matrix.singularValue_nonneg _ _))
            (mul_lt_mul_of_pos_right hMAB_lt hΔ_pos))
        calc (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).singularValue
              (Fintype.card n + Fintype.card m - 1)
            ≤ (MAB p.1 p.2 k * DA p.1 m k).singularValue (Fintype.card n + Fintype.card m - 1) *
                Matrix.spectralNorm (hankelH u (k + 1)) := hs1
          _ < (δ * Δmax) * Matrix.spectralNorm (hankelH u (k + 1)) :=
              mul_lt_mul_of_pos_right hstep1 hHnorm_pos
          _ = thr := by
              dsimp [δ]; rw [mul_assoc, div_mul_cancel₀ _ (mul_pos hΔ_pos hHnorm_pos).ne']
      have hrhs_ge : thr ≤ ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) +
          (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) := by
        have hd1 := one_le_l1Norm_annihilatingCoeffs hdeg
        have hma1 := one_le_spectralNorm_MA p.1 k
        have h1 : ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) ≤
            ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
              l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) := by
          nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg ((T : ℝ) * ((k : ℝ) + 1))),
            mul_le_mul hd1 hma1 zero_le_one (by linarith)]
        have h2 : (ε / ρ) * Real.sqrt T ≤
            (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) :=
          le_mul_of_one_le_right (by positivity) hd1
        linarith
      linarith [hsig p hp, hlhs_lt, hrhs_ge]
  · intro hgamma
    obtain ⟨T, hT, hLT, u₀, hrank_u₀, hsing_u₀⟩ := exists_hankelH_fullRowRank_unit (m := m) k
    let M_d : ℝ := (1 + R) ^ k
    have hM_d_nn : 0 ≤ M_d := by positivity
    let Cfac : ℝ := Real.sqrt (∑ r : Fin (Fintype.card n), (1 + M_d) ^ (2 * (r : ℕ)))
    have hCfac_ge1 : 1 ≤ Cfac := by
      let r0 : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
      have hs := Finset.single_le_sum (f := fun r : Fin (Fintype.card n) ↦
        (1 + M_d) ^ (2 * (r : ℕ))) (fun _ _ ↦ pow_nonneg (by positivity) _) (Finset.mem_univ r0)
      calc (1 : ℝ) = Real.sqrt ((1 + M_d) ^ (2 * (r0 : ℕ))) := by simp [r0]
        _ ≤ Cfac := Real.sqrt_le_sqrt hs
    have hCfac_pos : 0 < Cfac := by linarith
    let γ₀ : ℝ := min (gammaPk SigmaPk / Cfac) 1
    have hγ₀_pos : 0 < γ₀ := lt_min (div_pos hgamma hCfac_pos) one_pos
    let μmax : ℝ := Real.sqrt (1 + ∑ j : Fin k, (R ^ (j : ℕ)) ^ 2)
    let rhsMax : ℝ := ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) * M_d * μmax +
      (ε / ρ) * Real.sqrt T * M_d
    let α : ℝ := max (rhsMax * (((k : ℝ) + 1) * (1 + M_d) ^ k) / γ₀) 1
    have hα_pos : 0 < α := lt_of_lt_of_le one_pos (le_max_right _ _)
    let u : Fin T → m → ℝ := α • u₀
    refine ⟨T, hT, u, fun p hp ↦ ?_⟩
    have hdeg : (minpoly ℝ p.1).natDegree ≤ k := mem_minPolyDegLe_iff.mp (hsub hp)
    have hRA_p : Matrix.spectralNorm p.1 ≤ R := hRA p hp
    have hl1_p : l1Norm (annihilatingCoeffs p.1 k) ≤ M_d := l1Norm_annihilatingCoeffs_le hdeg hRA_p
    have hMA_p : Matrix.spectralNorm (MA p.1 k) ≤ μmax := by
      refine (spectralNorm_MA_le p.1 k).trans (Real.sqrt_le_sqrt ?_)
      refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 1
      exact pow_le_pow_left₀ (pow_nonneg (Matrix.spectralNorm_nonneg p.1) _)
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg p.1) hRA_p _) 2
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
      have h1 : gammaPk SigmaPk * euclidNorm (v ∘ Sum.inl) ≤
          Cfac * Real.sqrt (∑ j : Fin k, ∑ a : m,
            (((p.1 ^ (j : ℕ) * p.2)ᵀ *ᵥ (v ∘ Sum.inl)) a) ^ 2) :=
        (mul_le_mul_of_nonneg_right hC_ge (euclidNorm_nonneg _)).trans
          (hC_mul.trans (controllability_norm_le_of_minpoly hdeg hRA_p (v ∘ Sum.inl)))
      have h1_sq : (gammaPk SigmaPk / Cfac) ^ 2 * euclidNorm (v ∘ Sum.inl) ^ 2 ≤
          ∑ j : Fin k, ∑ a : m, (((p.1 ^ (j : ℕ) * p.2)ᵀ *ᵥ (v ∘ Sum.inl)) a) ^ 2 := by
        have hdiv : (gammaPk SigmaPk / Cfac) * euclidNorm (v ∘ Sum.inl) ≤
            Real.sqrt (∑ j : Fin k, ∑ a : m,
              (((p.1 ^ (j : ℕ) * p.2)ᵀ *ᵥ (v ∘ Sum.inl)) a) ^ 2) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hCfac_pos]; linarith
        have hsq := pow_le_pow_left₀ (mul_nonneg (div_nonneg hgamma.le hCfac_pos.le)
          (euclidNorm_nonneg _)) hdiv 2
        rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _)] at hsq
      refine (sq_le_sq₀ (mul_nonneg hγ₀_pos.le (euclidNorm_nonneg _)) (euclidNorm_nonneg _)).mp ?_
      rw [mul_pow, MAB_transpose_mulVec_sq]
      have hv_sq : euclidNorm v ^ 2 =
          euclidNorm (v ∘ Sum.inl) ^ 2 + euclidNorm (v ∘ Sum.inr) ^ 2 := by
        simp [euclidNorm_sq, dotProduct, Fintype.sum_sum_type]
      have hg1 := pow_le_pow_left₀ hγ₀_pos.le (min_le_left (gammaPk SigmaPk / Cfac) 1) 2
      have hg2 : γ₀ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hγ₀_pos.le (min_le_right (gammaPk SigmaPk / Cfac) 1) 2
      rw [hv_sq, mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_right hg1 (sq_nonneg _)).trans h1_sq)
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
        (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).singularValue
          (Fintype.card n + Fintype.card m - 1) := by
      have h := singularValue_mul_ge_of_rank_eq_row
        (M := MAB p.1 p.2 k) (N := DA p.1 m k * hankelH u (k + 1))
        (by rw [hMAB_rank, Fintype.card_sum])
        (by rw [hDA_H_rank, Fintype.card_prod, Fintype.card_fin])
      rw [← Matrix.mul_assoc] at h
      simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using h
    have h1 : (((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ * α ≤
        (DA p.1 m k * hankelH u (k + 1)).singularValue ((k + 1) * Fintype.card m - 1) :=
      (mul_le_mul hDA_sv hH_sv hα_pos.le (Matrix.singularValue_nonneg _ _)).trans hgr1
    have h2 : γ₀ * ((((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ * α) ≤
        (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).singularValue
          (Fintype.card n + Fintype.card m - 1) :=
      (mul_le_mul hMAB_sv h1 (by positivity) (Matrix.singularValue_nonneg _ _)).trans hgr2
    have hprod_lb : rhsMax ≤
        (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).singularValue
          (Fintype.card n + Fintype.card m - 1) := by
      have hden : ((k : ℝ) + 1) * (1 + M_d) ^ k ≠ 0 := by positivity
      have hrhs_eq : rhsMax = γ₀ * ((((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ *
          (rhsMax * (((k : ℝ) + 1) * (1 + M_d) ^ k) / γ₀)) := by
        field_simp [hγ₀_pos.ne', hden]
      calc rhsMax
          = γ₀ * ((((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ *
              (rhsMax * (((k : ℝ) + 1) * (1 + M_d) ^ k) / γ₀)) := hrhs_eq
        _ ≤ γ₀ * ((((k : ℝ) + 1) * (1 + M_d) ^ k)⁻¹ * α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
              hγ₀_pos.le
        _ ≤ _ := h2
    have hrhs_le : ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
        l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) +
        (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) ≤ rhsMax := by
      have hterm1 : ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) ≤
          ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) * M_d * μmax :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl1_p (by positivity)) hMA_p
          (Matrix.spectralNorm_nonneg _) (by positivity)
      exact add_le_add hterm1 (mul_le_mul_of_nonneg_left hl1_p (by positivity))
    exact hrhs_le.trans hprod_lb

/-- **Theorem 4(b) (`th:open_enabling_noisy(b)`, `UED_noisy.tex:103`)**:
if `SigmaPk ⊆ Σ^{(k)}` is bounded (`k ≤ n`) and `γ_pk > 0`, then `SigmaPk` enables universal
experiment design for `ρ`-accuracy identification. -/
theorem th_open_enabling_noisy_b {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hbdd : Bornology.IsBounded SigmaPk) {k : ℕ} (hkn : k ≤ Fintype.card n)
    (hsub : SigmaPk ⊆ minPolyDegLe n m k) (hgamma : 0 < gammaPk SigmaPk) :
    EnablesUniversalDesign SigmaPk ε ρ := by
  have hne : SigmaPk.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, gammaPk_def, Set.image_empty, Real.sInf_empty] at hgamma
    exact lt_irrefl 0 hgamma
  obtain ⟨T, hT, u, hsig⟩ := (th_open_enabling_noisy_a hε hρ hne hbdd hkn hsub).mpr hgamma
  rw [enablesUniversalDesign_iff]
  exact ⟨T, hT, u, th_open_design_noisy hε hρ hsub hT hsig⟩

end OpenEnabling

/-! ### 4. Partitioning Theorem (`th:helping_in_exp`) -/

section HelpingInExp

/-- **Theorem 5 (`th:helping_in_exp`, `UED_noisy.tex:134-137`)**:
if every dataset generated on `SigmaPk'` under `u` satisfies `rad Σ_D ≤ ρ`, and `SigmaPk''` has
`rad Σ''_pk ≤ ρ`, then `u` is `(SigmaPk' ∪ SigmaPk'')`-universal for `ρ`-accuracy identification. -/
theorem th_helping_in_exp {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaPk' SigmaPk'' : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε ρ : ℝ} {T : ℕ}
    {u : Fin T → m → ℝ}
    (hprime : ∀ p ∈ SigmaPk', ∀ x : Fin (T + 1) → n → ℝ,
      (u, x) ∈ restrictedBehavior p.1 p.2 ε T →
        sysChebERadius (consistentSystems ε T u x) ≤ ENNReal.ofReal ρ)
    (hrad'' : sysChebERadius SigmaPk'' ≤ ENNReal.ofReal ρ) :
    IsUniversalInput (SigmaPk' ∪ SigmaPk'') ε ρ T u := by
  rw [isUniversalInput_iff]
  rintro p (hp' | hp'') x hx_beh
  · rw [isInformativeFor_iff]
    exact (sysChebERadius_mono Set.inter_subset_left).trans (hprime p hp' x hx_beh)
  · rw [isInformativeFor_iff]
    by_cases hinter : (consistentSystems ε T u x ∩ SigmaPk').Nonempty
    · obtain ⟨q, hq_cons, hq'⟩ := hinter
      exact (sysChebERadius_mono Set.inter_subset_left).trans
        (hprime q hq' x (mem_consistentSystems_iff.mp hq_cons))
    · have hsub : consistentSystems ε T u x ∩ (SigmaPk' ∪ SigmaPk'') ⊆ SigmaPk'' := by
        rintro q ⟨hq_cons, hq' | hq''⟩
        · exact absurd ⟨q, hq_cons, hq'⟩ hinter
        · exact hq''
      exact (sysChebERadius_mono hsub).trans hrad''

/-- Real `sysChebRadius` variant of `th_helping_in_exp` (`UED_noisy.tex:134-137`) under explicit
boundedness (`hrad''` automatically implies `0 ≤ ρ`). -/
theorem th_helping_in_exp_of_sysChebRadius {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {SigmaPk' SigmaPk'' : Set (Matrix n n ℝ × Matrix n m ℝ)} {ε ρ : ℝ}
    {T : ℕ} {u : Fin T → m → ℝ}
    (hprime : ∀ p ∈ SigmaPk', ∀ x : Fin (T + 1) → n → ℝ,
      (u, x) ∈ restrictedBehavior p.1 p.2 ε T →
        Bornology.IsBounded (consistentSystems ε T u x) ∧
          sysChebRadius (consistentSystems ε T u x) ≤ ρ)
    (hbdd'' : Bornology.IsBounded SigmaPk'') (hrad'' : sysChebRadius SigmaPk'' ≤ ρ) :
    IsUniversalInput (SigmaPk' ∪ SigmaPk'') ε ρ T u := by
  refine th_helping_in_exp ?_ ?_
  · intro p hp x hx_beh
    obtain ⟨hbdd, hrad⟩ := hprime p hp x hx_beh
    have hcons : p ∈ consistentSystems ε T u x := mem_consistentSystems_iff.mpr hx_beh
    rw [sysChebERadius_eq_ofReal_sysChebRadius ⟨p, hcons⟩ hbdd]
    exact ENNReal.ofReal_le_ofReal hrad
  · by_cases hne'' : SigmaPk''.Nonempty
    · rw [sysChebERadius_eq_ofReal_sysChebRadius hne'' hbdd'']
      exact ENNReal.ofReal_le_ofReal hrad''
    · rw [Set.not_nonempty_iff_eq_empty.mp hne'', sysChebERadius_def, Set.image_empty,
        chebERadius_empty]
      exact bot_le

end HelpingInExp

/-! ### 5. Examples `ex:help0` (`fig:1`) and Repaired `ex:help` (`UED_noisy.tex:109-168`) -/

section HelpExamples

/-- Prior knowledge set `Σ_pk = {(A, B) ∈ ℝ × ℝ | 0 ≤ |A| ≤ |B| ≤ 1}` from Examples `ex:help0`
and `ex:help` (`UED_noisy.tex:114`, TikZ `fig:1`). -/
def help0SigmaPk : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :=
  {p | |p.1 0 0| ≤ |p.2 0 0| ∧ |p.2 0 0| ≤ 1}

theorem help0SigmaPk_def :
    help0SigmaPk = {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ |
      |p.1 0 0| ≤ |p.2 0 0| ∧ |p.2 0 0| ≤ 1} := by rfl

@[simp] theorem mem_help0SigmaPk_iff
    {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ} :
    p ∈ help0SigmaPk ↔ |p.1 0 0| ≤ |p.2 0 0| ∧ |p.2 0 0| ≤ 1 := Iff.rfl

/-- Red partition subset `Σ'_pk = {(A, B) ∈ Σ_pk | (√2 / 2) ρ ≤ |B| ≤ 1}` (`fig:1`). -/
def help0SigmaPkPrime (ρ : ℝ) : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :=
  {p ∈ help0SigmaPk | (Real.sqrt 2 / 2) * ρ ≤ |p.2 0 0|}

theorem help0SigmaPkPrime_def (ρ : ℝ) :
    help0SigmaPkPrime ρ = {p ∈ help0SigmaPk | (Real.sqrt 2 / 2) * ρ ≤ |p.2 0 0|} := by rfl

@[simp] theorem mem_help0SigmaPkPrime_iff {ρ : ℝ}
    {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ} :
    p ∈ help0SigmaPkPrime ρ ↔ p ∈ help0SigmaPk ∧ (Real.sqrt 2 / 2) * ρ ≤ |p.2 0 0| := Iff.rfl

/-- Blue partition subset `Σ''_pk = {(A, B) ∈ Σ_pk | |B| ≤ (√2 / 2) ρ}` (`fig:1`). -/
def help0SigmaPkDoublePrime (ρ : ℝ) :
    Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :=
  {p ∈ help0SigmaPk | |p.2 0 0| ≤ (Real.sqrt 2 / 2) * ρ}

theorem help0SigmaPkDoublePrime_def (ρ : ℝ) :
    help0SigmaPkDoublePrime ρ = {p ∈ help0SigmaPk | |p.2 0 0| ≤ (Real.sqrt 2 / 2) * ρ} := by rfl

@[simp] theorem mem_help0SigmaPkDoublePrime_iff {ρ : ℝ}
    {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ} :
    p ∈ help0SigmaPkDoublePrime ρ ↔ p ∈ help0SigmaPk ∧ |p.2 0 0| ≤ (Real.sqrt 2 / 2) * ρ :=
  Iff.rfl

/-- The partition `Σ'_pk ∪ Σ''_pk` covers `help0SigmaPk` (`UED_noisy.tex:125`). -/
theorem help0SigmaPk_eq_union (ρ : ℝ) :
    help0SigmaPkPrime ρ ∪ help0SigmaPkDoublePrime ρ = help0SigmaPk := by
  ext p
  simp only [Set.mem_union, mem_help0SigmaPkPrime_iff, mem_help0SigmaPkDoublePrime_iff]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro hp
    rcases le_total ((Real.sqrt 2 / 2) * ρ) |p.2 0 0| with h | h
    · left; exact ⟨hp, h⟩
    · right; exact ⟨hp, h⟩

private lemma pairSpectralNorm_fin1_eq (p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) :
    pairSpectralNorm p = Real.sqrt (p.1 0 0 ^ 2 + p.2 0 0 ^ 2) := by
  let r : ℝ := Real.sqrt (p.1 0 0 ^ 2 + p.2 0 0 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  rw [pairSpectralNorm_def]
  refine le_antisymm ?_ ?_
  · rw [spectralNorm_le_iff_euclidNorm hr_nn]
    intro v
    have hmul : euclidNorm (Matrix.fromCols p.1 p.2 *ᵥ v) =
        |p.1 0 0 * v (Sum.inl 0) + p.2 0 0 * v (Sum.inr 0)| := by
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hv : euclidNorm v = Real.sqrt (v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) := by
      simp [euclidNorm_def, dotProduct, Fintype.sum_sum_type, sq]
    rw [hmul, hv, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg (p.1 0 0 * v (Sum.inr 0) - p.2 0 0 * v (Sum.inl 0))])
  · by_cases hr0 : r = 0
    · calc Real.sqrt (p.1 0 0 ^ 2 + p.2 0 0 ^ 2) = r := rfl
        _ = 0 := hr0
        _ ≤ _ := Matrix.spectralNorm_nonneg _
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ p.1 0 0) (fun _ ↦ p.2 0 0)
      have hv : euclidNorm v = r := by
        simp [v, r, euclidNorm_def, dotProduct, Fintype.sum_sum_type, sq]
      have hmv : euclidNorm (Matrix.fromCols p.1 p.2 *ᵥ v) = r ^ 2 := by
        rw [euclidNorm_def, dotProduct, Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]
        have hdot : (Matrix.fromCols p.1 p.2 *ᵥ v) 0 = p.1 0 0 ^ 2 + p.2 0 0 ^ 2 := by
          simp [v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sq]
        rw [hdot, abs_of_nonneg (by positivity)]
        exact (Real.sq_sqrt (by positivity)).symm
      have hle := euclidNorm_mulVec_le (Matrix.fromCols p.1 p.2) v
      rw [hmv, hv, sq] at hle
      exact le_of_mul_le_mul_right hle hr_pos

private lemma controllabilityMatrix_fin1_singularValue (A B : Matrix (Fin 1) (Fin 1) ℝ) :
    (Matrix.controllabilityMatrix A B).singularValue 0 = |B 0 0| := by
  have hzero : ∀ x : Fin (Fintype.card (Fin 1)), x = 0 := fun x ↦
    Fin.ext (by have hlt : (x : ℕ) < 1 := (by simpa using x.isLt); rw [Fin.val_zero]; omega)
  have hsum1 : ∀ f : Fin (Fintype.card (Fin 1)) → ℝ, (∑ x, f x) = f 0 := fun f ↦
    Finset.sum_eq_single 0 (fun x _ hx ↦ absurd (hzero x) hx) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [Matrix.singularValue_zero_eq_spectralNorm]
  refine le_antisymm ?_ ?_
  · rw [spectralNorm_le_iff_euclidNorm (abs_nonneg _)]
    intro v
    have hmv : (Matrix.controllabilityMatrix A B *ᵥ v) 0 = B 0 0 * v (0, 0) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hsum1]
      simp [Matrix.controllabilityMatrix_apply]
    rw [euclidNorm_def, euclidNorm_def, dotProduct, dotProduct, Fin.sum_univ_one,
      Fintype.sum_prod_type, hsum1, Fin.sum_univ_one, hmv,
      Real.sqrt_mul_self_eq_abs, Real.sqrt_mul_self_eq_abs, abs_mul]
  · let v : Fin (Fintype.card (Fin 1)) × Fin 1 → ℝ := fun _ ↦ 1
    have hv : euclidNorm v = 1 := by
      rw [euclidNorm_def, dotProduct, Fintype.sum_prod_type, hsum1]
      simp [v]
    have hle := euclidNorm_mulVec_le (Matrix.controllabilityMatrix A B) v
    have hmv : euclidNorm (Matrix.controllabilityMatrix A B *ᵥ v) = |B 0 0| := by
      rw [euclidNorm_def, dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, hsum1]
      simp [v, Matrix.controllabilityMatrix_apply, Real.sqrt_mul_self_eq_abs]
    rwa [hmv, hv, mul_one] at hle

/-- In `ex:help0` (`UED_noisy.tex:116`), `γ_pk(Σ_pk) = 0` because `(0, 0) ∈ Σ_pk`. -/
theorem gammaPk_help0SigmaPk : gammaPk help0SigmaPk = 0 := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) ∈ help0SigmaPk := by
    simp [help0SigmaPk]
  have hle := gammaPk_le_of_mem h0
  rw [show (Fintype.card (Fin 1) - 1) = 0 from rfl,
    controllabilityMatrix_fin1_singularValue] at hle
  simp only [Prod.snd_zero, Matrix.zero_apply, abs_zero] at hle
  exact le_antisymm hle (gammaPk_nonneg help0SigmaPk)

/-- No input `u` can satisfy `\eqref{eq:th:open_design_noisy_main}` for all `(A, B) ∈ help0SigmaPk`
when `1 ≤ k` (`UED_noisy.tex:116`). Note that `k ∈ [1, n]` in `th:open_design_noisy`. -/
theorem help0SigmaPk_not_forall_openDesign {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    {T k : ℕ} (hT : 0 < T) (hk : 1 ≤ k) (u : Fin T → Fin 1 → ℝ) :
    ¬ ∀ p ∈ help0SigmaPk,
      ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) +
          (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) ≤
        (MAB p.1 p.2 k * DA p.1 (Fin 1) k * hankelH u (k + 1)).singularValue
          (Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1) := by
  intro hall
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) ∈ help0SigmaPk := by
    simp [help0SigmaPk]
  have hs := hall 0 h0
  simp only [Prod.fst_zero, Prod.snd_zero] at hs
  have hMAB0_rank :
      (MAB (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) k).rank ≤ 1 := by
    let r0 : Fin 1 ⊕ Fin 1 := Sum.inr 0
    have hspan : LinearMap.range
        (MAB (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) k).mulVecLin ≤
        Submodule.span ℝ {Pi.single r0 (1 : ℝ)} := by
      rintro y ⟨v, rfl⟩
      have hy : MAB (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) k *ᵥ v =
          ((MAB (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) k *ᵥ v) r0) •
            Pi.single r0 (1 : ℝ) := by
        ext (i | a)
        · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          simp [r0, MAB_inl]
        · fin_cases a; simp [r0]
      rw [Matrix.mulVecLin_apply, hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hv0 : (Pi.single r0 (1 : ℝ) : Fin 1 ⊕ Fin 1 → ℝ) ≠ 0 := by
      intro h; simpa using congr_fun h r0
    have hfin := (Submodule.finrank_mono hspan).trans_eq (finrank_span_singleton hv0)
    exact (by simpa [Matrix.rank] using hfin : _ ≤ 1)
  have hprod_rank : (MAB (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 k *
      DA (0 : Matrix (Fin 1) (Fin 1) ℝ) (Fin 1) k * hankelH u (k + 1)).rank ≤ 1 :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans hMAB0_rank)
  have hsv0 : (MAB (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 k *
      DA (0 : Matrix (Fin 1) (Fin 1) ℝ) (Fin 1) k *
      hankelH u (k + 1)).singularValue (Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1) = 0 :=
    Matrix.singularValue_eq_zero_of_rank_le (by simpa using hprod_rank)
  have hdeg : (minpoly ℝ (0 : Matrix (Fin 1) (Fin 1) ℝ)).natDegree ≤ k := by
    have hdiv := Polynomial.natDegree_le_of_dvd
      (Matrix.minpoly_dvd_charpoly (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.charpoly_monic _).ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
    exact hdiv.trans hk
  have hd1 := one_le_l1Norm_annihilatingCoeffs hdeg
  have hma1 := one_le_spectralNorm_MA (0 : Matrix (Fin 1) (Fin 1) ℝ) k
  have hT_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have h1 : 0 ≤ ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
      l1Norm (annihilatingCoeffs (0 : Matrix (Fin 1) (Fin 1) ℝ) k) *
      Matrix.spectralNorm (MA (0 : Matrix (Fin 1) (Fin 1) ℝ) k) := by positivity
  have h2 : 0 < (ε / ρ) * Real.sqrt T *
      l1Norm (annihilatingCoeffs (0 : Matrix (Fin 1) (Fin 1) ℝ) k) :=
    mul_pos (mul_pos (div_pos hε hρ) hT_pos) (by linarith)
  rw [hsv0] at hs
  linarith

/-- On `Σ''_pk(ρ) = {(A, B) ∈ Σ_pk | |B| ≤ (√2 / 2) ρ}` (`ex:help0`, `UED_noisy.tex:122-125`),
for `0 ≤ ρ`, `Σ''_pk(ρ)` is bounded and `rad Σ''_pk(ρ) ≤ ρ`. -/
theorem help0SigmaPkDoublePrime_sysChebRadius_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Bornology.IsBounded (help0SigmaPkDoublePrime ρ) ∧
      sysChebRadius (help0SigmaPkDoublePrime ρ) ≤ ρ ∧
      sysChebERadius (help0SigmaPkDoublePrime ρ) ≤ ENNReal.ofReal ρ := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) ∈
      help0SigmaPkDoublePrime ρ := by
    simp only [mem_help0SigmaPkDoublePrime_iff, mem_help0SigmaPk_iff, Prod.fst_zero,
      Prod.snd_zero, Matrix.zero_apply, abs_zero, le_refl, zero_le_one, and_self, true_and]
    positivity
  have hball : ∀ p ∈ help0SigmaPkDoublePrime ρ, pairSpectralNorm (0 - p) ≤ ρ := by
    rintro p ⟨⟨hab, _⟩, hbp⟩
    have hfc : Matrix.fromCols (0 - p).1 (0 - p).2 = -Matrix.fromCols p.1 p.2 := by
      ext i (j | j) <;> simp
    rw [pairSpectralNorm_def, hfc, Matrix.spectralNorm_neg, ← pairSpectralNorm_def,
      pairSpectralNorm_fin1_eq]
    have ha2 : p.1 0 0 ^ 2 ≤ ((Real.sqrt 2 / 2) * ρ) ^ 2 :=
      (sq_abs (p.1 0 0)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hab.trans hbp) 2
    have hb2 : p.2 0 0 ^ 2 ≤ ((Real.sqrt 2 / 2) * ρ) ^ 2 :=
      (sq_abs (p.2 0 0)) ▸ pow_le_pow_left₀ (abs_nonneg _) hbp 2
    have hsq2 : ((Real.sqrt 2 / 2) * ρ) ^ 2 * 2 = ρ ^ 2 := by
      calc ((Real.sqrt 2 / 2) * ρ) ^ 2 * 2 = (Real.sqrt 2 ^ 2 / 2) * ρ ^ 2 := by ring
        _ = ρ ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hρ)
  have hbdd : Bornology.IsBounded (help0SigmaPkDoublePrime ρ) := by
    rw [isBounded_pair_iff_pairSpectralNorm]
    refine ⟨ρ, fun p hp ↦ ?_⟩
    have hb := hball p hp
    have hfc : Matrix.fromCols (0 - p).1 (0 - p).2 = -Matrix.fromCols p.1 p.2 := by
      ext i (j | j) <;> simp
    rwa [pairSpectralNorm_def, hfc, Matrix.spectralNorm_neg, ← pairSpectralNorm_def] at hb
  have hrad : sysChebRadius (help0SigmaPkDoublePrime ρ) ≤ ρ := by
    rw [sysChebRadius_def]
    refine chebRadius_le_of_forall (C := 0) (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hfc : (0 : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) - Matrix.fromCols p.1 p.2 =
        Matrix.fromCols (0 - p).1 (0 - p).2 := by ext i (j | j) <;> simp
    rw [hfc]; simpa only [pairSpectralNorm_def] using hball p hp
  exact ⟨hbdd, hrad, sysChebERadius_le_of_forall (C := 0) hball⟩

/-- For `0 < ρ ≤ √2`, `help0SigmaPkPrime ρ` is nonempty and satisfies `γ_pk ≥ (√2 / 2) ρ > 0`. -/
theorem help0SigmaPkPrime_gammaPk_pos {ρ : ℝ} (hρ : 0 < ρ) (hρle : ρ ≤ Real.sqrt 2) :
    (help0SigmaPkPrime ρ).Nonempty ∧
      (Real.sqrt 2 / 2) * ρ ≤ gammaPk (help0SigmaPkPrime ρ) ∧
      0 < gammaPk (help0SigmaPkPrime ρ) := by
  let p₁ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (0, 1)
  have hp₁ : p₁ ∈ help0SigmaPkPrime ρ := by
    refine ⟨⟨by simp [p₁], by simp [p₁]⟩, ?_⟩
    simp only [p₁, Matrix.one_apply_eq, abs_one]
    have hmul : (Real.sqrt 2 / 2) * ρ ≤ (Real.sqrt 2 / 2) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hρle (by positivity)
    calc (Real.sqrt 2 / 2) * ρ ≤ (Real.sqrt 2 / 2) * Real.sqrt 2 := hmul
      _ = Real.sqrt 2 ^ 2 / 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt zero_le_two]; norm_num
  have hne : (help0SigmaPkPrime ρ).Nonempty := ⟨p₁, hp₁⟩
  have hge : (Real.sqrt 2 / 2) * ρ ≤ gammaPk (help0SigmaPkPrime ρ) := by
    rw [gammaPk_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [show Fintype.card (Fin 1) - 1 = 0 from rfl, controllabilityMatrix_fin1_singularValue]
    exact hp.2
  have hpos : 0 < gammaPk (help0SigmaPkPrime ρ) := lt_of_lt_of_le (by positivity) hge
  exact ⟨hne, hge, hpos⟩

/-- In `ex:help` (`UED_noisy.tex:143`), `help0SigmaPk` is bounded with exact Chebyshev radius
`rad Σ_pk = √2`. -/
theorem help0SigmaPk_sysChebRadius_eq :
    Bornology.IsBounded help0SigmaPk ∧
      sysChebRadius help0SigmaPk = Real.sqrt 2 ∧
      sysChebERadius help0SigmaPk = ENNReal.ofReal (Real.sqrt 2) := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) ∈ help0SigmaPk := by
    simp [help0SigmaPk]
  have hupp : ∀ p ∈ help0SigmaPk, pairSpectralNorm p ≤ Real.sqrt 2 := by
    rintro p ⟨hab, hb1⟩
    rw [pairSpectralNorm_fin1_eq]
    have ha2 : p.1 0 0 ^ 2 ≤ 1 := by
      rw [← sq_abs (p.1 0 0)]; nlinarith [abs_nonneg (p.1 0 0), hab.trans hb1]
    have hb2 : p.2 0 0 ^ 2 ≤ 1 := by
      rw [← sq_abs (p.2 0 0)]; nlinarith [abs_nonneg (p.2 0 0), hb1]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbdd : Bornology.IsBounded help0SigmaPk :=
    isBounded_pair_iff_pairSpectralNorm.mpr ⟨Real.sqrt 2, hupp⟩
  have hrad_le : sysChebRadius help0SigmaPk ≤ Real.sqrt 2 := by
    rw [sysChebRadius_def]
    refine chebRadius_le_of_forall (C := 0) (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [zero_sub, Matrix.spectralNorm_neg]
    simpa only [pairSpectralNorm_def] using hupp p hp
  have hrad_ge : Real.sqrt 2 ≤ sysChebRadius help0SigmaPk := by
    let pPos : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (1, 1)
    let pNeg : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (-1, -1)
    have hr_nn : 0 ≤ sysChebRadius help0SigmaPk := by
      rw [sysChebRadius_def, chebRadius_def]; exact Metric.seminormChebyshevRadius_nonneg _ _
    have hE_le := (sysChebERadius_eq_ofReal_sysChebRadius ⟨0, h0⟩ hbdd).le
    rw [sysChebERadius_def] at hE_le
    have hdist := spectralNorm_sub_le_two_mul_of_chebERadius_le hr_nn hE_le
      (Set.mem_image_of_mem _ (by simp [pPos, help0SigmaPk] : pPos ∈ help0SigmaPk))
      (Set.mem_image_of_mem _ (by simp [pNeg, help0SigmaPk] : pNeg ∈ help0SigmaPk))
    have hfc : Matrix.fromCols pPos.1 pPos.2 - Matrix.fromCols pNeg.1 pNeg.2 =
        Matrix.fromCols (pPos - pNeg).1 (pPos - pNeg).2 := by ext i (j | j) <;> simp
    rw [hfc, ← pairSpectralNorm_def, pairSpectralNorm_fin1_eq] at hdist
    have h8 : (pPos - pNeg).1 0 0 ^ 2 + (pPos - pNeg).2 0 0 ^ 2 = 2 ^ 2 * 2 := by
      simp [pPos, pNeg]; norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two] at hdist
    linarith
  have hrad_eq : sysChebRadius help0SigmaPk = Real.sqrt 2 := le_antisymm hrad_le hrad_ge
  exact ⟨hbdd, hrad_eq, by
    rw [sysChebERadius_eq_ofReal_sysChebRadius ⟨0, h0⟩ hbdd, hrad_eq]⟩

/-- In `ex:help` (`UED_noisy.tex:143`), when `√2 ≤ ρ`, every input `u` is `help0SigmaPk`-universal
for `ρ`-accuracy identification because the prior knowledge itself already guarantees
`rad Σ_pk = √2 ≤ ρ`. -/
theorem exHelp_anyInput_universal_of_ge_sqrt_two {ε ρ : ℝ} (hρ : Real.sqrt 2 ≤ ρ)
    {T : ℕ} (u : Fin T → Fin 1 → ℝ) :
    IsUniversalInput help0SigmaPk ε ρ T u := by
  rw [isUniversalInput_iff]
  intro p hp x hx
  rw [isInformativeFor_iff]
  calc sysChebERadius (consistentSystems ε T u x ∩ help0SigmaPk)
      ≤ sysChebERadius help0SigmaPk := sysChebERadius_mono Set.inter_subset_right
    _ = ENNReal.ofReal (Real.sqrt 2) := help0SigmaPk_sysChebRadius_eq.2.2
    _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hρ

/-- In `ex:help` (`UED_noisy.tex:143`), any input `u` satisfying
`\eqref{eq:th:open_design_noisy_main}` on `help0SigmaPkPrime ρ` is `help0SigmaPk`-universal for
`ρ`-accuracy identification. -/
theorem exHelp_universal_of_forall_openDesign_prime {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    {k T : ℕ} (hk : 1 ≤ k) (hT : 0 < T) {u : Fin T → Fin 1 → ℝ}
    (hsig : ∀ p ∈ help0SigmaPkPrime ρ,
      ε * Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 k) * Matrix.spectralNorm (MA p.1 k) +
          (ε / ρ) * Real.sqrt T * l1Norm (annihilatingCoeffs p.1 k) ≤
        (MAB p.1 p.2 k * DA p.1 (Fin 1) k * hankelH u (k + 1)).singularValue
          (Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1)) :
    IsUniversalInput help0SigmaPk ε ρ T u := by
  rw [← help0SigmaPk_eq_union ρ]
  refine th_helping_in_exp (SigmaPk' := help0SigmaPkPrime ρ)
    (SigmaPk'' := help0SigmaPkDoublePrime ρ) ?_ (help0SigmaPkDoublePrime_sysChebRadius_le hρ.le).2.2
  intro p hp x hx_beh
  have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly p.1)
    (Matrix.charpoly_monic _).ne_zero
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  exact (lem_open_design_noisy hε hρ (hdiv.trans hk) hT (hsig p hp) x hx_beh).2.2

/-- In `ex:help0` (`UED_noisy.tex:129`), even though `γ_pk(help0SigmaPk) = 0`, `help0SigmaPk`
enables universal experiment design for `ρ`-accuracy identification for every `ε, ρ > 0`. -/
theorem help0SigmaPk_enablesUniversalDesign {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    EnablesUniversalDesign help0SigmaPk ε ρ := by
  by_cases hle : ρ ≤ Real.sqrt 2
  · obtain ⟨hne', _, hgamma'⟩ := help0SigmaPkPrime_gammaPk_pos hρ hle
    have hbdd' : Bornology.IsBounded (help0SigmaPkPrime ρ) :=
      help0SigmaPk_sysChebRadius_eq.1.subset (fun _ hp ↦ hp.1)
    have hsub' : help0SigmaPkPrime ρ ⊆ minPolyDegLe (Fin 1) (Fin 1) 1 := by
      intro p _
      have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly p.1)
        (Matrix.charpoly_monic _).ne_zero
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
      exact mem_minPolyDegLe_iff.mpr hdiv
    obtain ⟨T, hT, u, hsig⟩ :=
      (th_open_enabling_noisy_a hε hρ hne' hbdd' (le_refl _) hsub').mpr hgamma'
    rw [enablesUniversalDesign_iff]
    exact ⟨T, hT, u, exHelp_universal_of_forall_openDesign_prime hε hρ le_rfl hT hsig⟩
  · rw [enablesUniversalDesign_iff]
    exact ⟨1, one_pos, 0, exHelp_anyInput_universal_of_ge_sqrt_two (le_of_not_ge hle) 0⟩

/-- Impulse input `u(0) = 0, u(1) = u₁, u(2) = 0` of length `T = 3` from `ex:help`
(`UED_noisy.tex:143`). -/
def exHelpU (u₁ : ℝ) : Fin 3 → Fin 1 → ℝ :=
  fun t _ ↦ if (t : ℕ) = 1 then u₁ else 0

@[simp] theorem exHelpU_apply (u₁ : ℝ) (t : Fin 3) (a : Fin 1) :
    exHelpU u₁ t a = if (t : ℕ) = 1 then u₁ else 0 := by rfl

private lemma annihilatingCoeffs_fin1 (A : Matrix (Fin 1) (Fin 1) ℝ) :
    annihilatingCoeffs A 1 = ![-(A 0 0), 1] := by
  have hdeg : (minpoly ℝ A).natDegree ≤ 1 := by
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  have hd1 : annihilatingCoeffs A 1 1 = 1 := annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  rw [Fin.sum_univ_two] at haev
  have h00 := congr_fun (congr_fun haev 0) 0
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply, hd1, one_mul] at h00
  have hd0 : annihilatingCoeffs A 1 0 = -(A 0 0) := eq_neg_of_add_eq_zero_left h00
  ext i
  fin_cases i <;> simp [hd0, hd1]

private lemma spectralNorm_MA_fin1_le_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.spectralNorm (MA A 1) ≤ 1 := by
  rw [spectralNorm_le_iff_euclidNorm zero_le_one]
  intro v
  rw [one_mul, ← sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _), euclidNorm_sq,
    euclidNorm_sq, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (MA A 1 *ᵥ v) (Sum.inl 0) = v (1, 0) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h2 : (MA A 1 *ᵥ v) (Sum.inr 0) = v (0, 0) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, Fin.isValue, h1, h2]
  rw [Fin.sum_univ_two (fun x ↦ v (x, 0) * v (x, 0))]
  linarith

private lemma exHelp_poly_bound {x : ℝ} (hx0 : 7 / 10 ≤ x) (hx1 : x ≤ 1) :
    let c₀ : ℝ := (3 / 10) * (1 + x)
    0 ≤ x ^ 2 - c₀ ^ 2 * (1 + 2 * x ^ 2) + c₀ ^ 4 := by
  intro c₀
  let t : ℝ := x - 17 / 20
  have ht_abs : |t| ≤ 3 / 20 := abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have ht2 : t ^ 2 ≤ 9 / 400 :=
    (sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg _) ht_abs 2).trans_eq (by norm_num)
  have ht3_abs : |t ^ 3| ≤ 27 / 8000 :=
    (abs_pow t 3 ▸ pow_le_pow_left₀ (abs_nonneg _) ht_abs 3).trans_eq (by norm_num)
  have ht4 : t ^ 4 ≤ 81 / 160000 :=
    (show t ^ 4 = (t ^ 2) ^ 2 by ring) ▸
      (pow_le_pow_left₀ (sq_nonneg t) ht2 2).trans_eq (by norm_num)
  have hpoly : x ^ 2 - c₀ ^ 2 * (1 + 2 * x ^ 2) + c₀ ^ 4 =
      -(1719 / 10000) * t ^ 4 - (45603 / 50000) * t ^ 3 - (1603933 / 2000000) * t ^ 2 +
        (873493 / 20000000) * t + 102813241 / 1600000000 := by
    dsimp [c₀]; rw [show x = 17 / 20 + t by dsimp [t]; ring]; ring
  rw [hpoly]
  obtain ⟨ht1l, ht1u⟩ := abs_le.mp ht_abs
  obtain ⟨ht3l, ht3u⟩ := abs_le.mp ht3_abs
  linarith

/-- **Repaired `ex:help` (`UED_noisy.tex:143`)**: for `ρ = 1, T = 3`, `exHelpU u₁` satisfies
`\eqref{eq:th:open_design_noisy_main}` for all `(A, B) ∈ help0SigmaPkPrime 1` whenever
`|u₁| ≥ 14 ε` (`k = 1`). -/
theorem exHelp_satisfies_openDesign {ε u₁ : ℝ} (hε : 0 < ε) (hu₁ : 14 * ε ≤ |u₁|) :
    ∀ p ∈ help0SigmaPkPrime 1,
      ε * Real.sqrt (((3 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) *
          l1Norm (annihilatingCoeffs p.1 1) * Matrix.spectralNorm (MA p.1 1) +
          (ε / 1) * Real.sqrt ((3 : ℕ) : ℝ) * l1Norm (annihilatingCoeffs p.1 1) ≤
        (MAB p.1 p.2 1 * DA p.1 (Fin 1) 1 * hankelH (exHelpU u₁) (1 + 1)).singularValue
          (Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1) := by
  rintro ⟨A, B⟩ ⟨⟨hab, hb1⟩, hb_low⟩
  let a : ℝ := A 0 0
  let b : ℝ := B 0 0
  have hb_70 : (7 : ℝ) / 10 ≤ |b| := by
    have h49 : ((7 : ℝ) / 10) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      simp only [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    exact le_trans ((sq_le_sq₀ (by norm_num) (by positivity)).mp h49) (by simpa using hb_low)
  have hd_l1 : l1Norm (annihilatingCoeffs A 1) = 1 + |a| := by
    rw [l1Norm_def, Fin.sum_univ_two, annihilatingCoeffs_fin1]; simp [a, add_comm]
  let M₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ := Matrix.of fun r c ↦ match r with
    | Sum.inl _ => if (c : ℕ) = 0 then 0 else b
    | Sum.inr _ => if (c : ℕ) = 0 then 1 else -a
  have hprod_eq : MAB A B 1 * DA A (Fin 1) 1 * hankelH (exHelpU u₁) (1 + 1) = u₁ • M₀ := by
    ext (i | i) c <;> fin_cases i <;> fin_cases c <;>
      simp [M₀, a, b, Matrix.mul_apply, Fintype.sum_prod_type, annihilatingCoeffs_fin1, DA_def,
        hankelH_apply] <;> ring
  let c : ℝ := (1 + |a|) * (Real.sqrt 6 + Real.sqrt 3) / 14
  have hc_pos : 0 < c := by positivity
  let c₀ : ℝ := (3 / 10) * (1 + |b|)
  have hc_bound : c ≤ c₀ := by
    have h2 : Real.sqrt 2 ≤ 144 / 100 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsq : (Real.sqrt 6 + Real.sqrt 3) ^ 2 ≤ (42 / 10 : ℝ) ^ 2 := by
      have h63 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 3 = 3 ^ 2 * 2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      calc (Real.sqrt 6 + Real.sqrt 3) ^ 2
          = Real.sqrt 6 ^ 2 + 2 * (Real.sqrt 6 * Real.sqrt 3) + Real.sqrt 3 ^ 2 := by ring
        _ = 9 + 6 * Real.sqrt 2 := by
            rw [Real.sq_sqrt (by norm_num), h63, Real.sq_sqrt (by norm_num)]; ring
        _ ≤ (42 / 10) ^ 2 := by linarith
    have hsqrt : Real.sqrt 6 + Real.sqrt 3 ≤ 42 / 10 :=
      (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
    calc c = (1 + |a|) * (Real.sqrt 6 + Real.sqrt 3) / 14 := rfl
      _ ≤ (1 + |b|) * (42 / 10) / 14 := by gcongr
      _ = c₀ := by dsimp [c₀]; ring
  have hc_sq_le : c ^ 2 ≤ c₀ ^ 2 := pow_le_pow_left₀ hc_pos.le hc_bound 2
  have hc_lt_b2 : c ^ 2 < b ^ 2 := by
    have hc₀2 : c₀ ^ 2 < |b| ^ 2 :=
      (sq_lt_sq₀ (by dsimp [c₀]; positivity) (abs_nonneg b)).mpr (by dsimp [c₀]; linarith)
    rw [sq_abs] at hc₀2; linarith
  have hc₀_sq_le : c₀ ^ 2 ≤ 36 / 100 :=
    (pow_le_pow_left₀ (by dsimp [c₀]; positivity)
      (by dsimp [c₀]; linarith : c₀ ≤ 6 / 10) 2).trans_eq (by norm_num)
  have hdisc : 0 ≤ b ^ 2 - c ^ 2 * (1 + a ^ 2 + b ^ 2) + c ^ 4 := by
    have ha2_le : a ^ 2 ≤ |b| ^ 2 := (sq_abs a) ▸ pow_le_pow_left₀ (abs_nonneg a) hab 2
    rw [← sq_abs b]
    have hstep1 : c ^ 2 * (1 + a ^ 2 + |b| ^ 2) - c ^ 4 ≤
        c₀ ^ 2 * (1 + a ^ 2 + |b| ^ 2) - c₀ ^ 4 := by
      have hfac : (c₀ ^ 2 * (1 + a ^ 2 + |b| ^ 2) - c₀ ^ 4) -
          (c ^ 2 * (1 + a ^ 2 + |b| ^ 2) - c ^ 4) =
          (c₀ ^ 2 - c ^ 2) * (1 + a ^ 2 + |b| ^ 2 - (c ^ 2 + c₀ ^ 2)) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr hc_sq_le)
        (by nlinarith [sq_nonneg a, sq_nonneg |b|] : 0 ≤ 1 + a ^ 2 + |b| ^ 2 - (c ^ 2 + c₀ ^ 2))]
    have hstep2 : c₀ ^ 2 * (1 + a ^ 2 + |b| ^ 2) - c₀ ^ 4 ≤
        c₀ ^ 2 * (1 + 2 * |b| ^ 2) - c₀ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : a ^ 2 + |b| ^ 2 ≤ 2 * |b| ^ 2)
        (sq_nonneg c₀)]
    have hpoly := exHelp_poly_bound hb_70 hb1
    change 0 ≤ |b| ^ 2 - c₀ ^ 2 * (1 + 2 * |b| ^ 2) + c₀ ^ 4 at hpoly
    linarith
  have hM₀_low : ∀ v : Fin 1 ⊕ Fin 1 → ℝ, c * euclidNorm v ≤ euclidNorm (M₀ᵀ *ᵥ v) := by
    intro v
    let v₀ : ℝ := v (Sum.inl 0); let v₁ : ℝ := v (Sum.inr 0)
    have hv_sq : euclidNorm v ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
      rw [euclidNorm_sq, dotProduct, Fintype.sum_sum_type]; simp [v₀, v₁, sq]
    have hmv0 : (M₀ᵀ *ᵥ v) 0 = v₁ := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M₀, v₁]
    have hmv1 : (M₀ᵀ *ᵥ v) 1 = b * v₀ - a * v₁ := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M₀, v₀, v₁]; ring
    have hmv_sq : euclidNorm (M₀ᵀ *ᵥ v) ^ 2 = v₁ ^ 2 + (b * v₀ - a * v₁) ^ 2 := by
      rw [euclidNorm_sq, dotProduct, Fin.sum_univ_two, hmv0, hmv1]; ring
    have hprod_nn :
        0 ≤ (b ^ 2 - c ^ 2) * (euclidNorm (M₀ᵀ *ᵥ v) ^ 2 - c ^ 2 * euclidNorm v ^ 2) := by
      have hid : (b ^ 2 - c ^ 2) * (v₁ ^ 2 + (b * v₀ - a * v₁) ^ 2 - c ^ 2 * (v₀ ^ 2 + v₁ ^ 2)) =
          ((b ^ 2 - c ^ 2) * v₀ - a * b * v₁) ^ 2 +
            (b ^ 2 - c ^ 2 * (1 + a ^ 2 + b ^ 2) + c ^ 4) * v₁ ^ 2 := by ring
      rw [hmv_sq, hv_sq, hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg v₁))
    have hdiff_nn := nonneg_of_mul_nonneg_right hprod_nn (sub_pos.mpr hc_lt_b2)
    refine (sq_le_sq₀ (mul_nonneg hc_pos.le (euclidNorm_nonneg _)) (euclidNorm_nonneg _)).mp ?_
    rw [mul_pow]; linarith
  have hM₀_sv : c ≤ M₀.singularValue 1 := by
    simpa using (singularValue_ge_of_norm_transpose_mulVec_ge hc_pos hM₀_low).2
  have hP_sv : (MAB A B 1 * DA A (Fin 1) 1 * hankelH (exHelpU u₁) (1 + 1)).singularValue
      (Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1) = |u₁| * M₀.singularValue 1 := by
    rw [show Fintype.card (Fin 1) + Fintype.card (Fin 1) - 1 = 1 from rfl, hprod_eq,
      Matrix.singularValue_def,
      show (u₁ • M₀).toEuclideanLin = u₁ • M₀.toEuclideanLin from LinearMap.ext fun x ↦ by simp,
      LinearMap.singularValues_smul]
    simp [Real.norm_eq_abs, Matrix.singularValue_def]
  have h1 : ε * Real.sqrt (((3 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) *
      l1Norm (annihilatingCoeffs A 1) * Matrix.spectralNorm (MA A 1) +
      (ε / 1) * Real.sqrt ((3 : ℕ) : ℝ) * l1Norm (annihilatingCoeffs A 1) ≤ c * (14 * ε) := by
    rw [hd_l1]; norm_num only
    have hMA := mul_le_mul_of_nonneg_left (spectralNorm_MA_fin1_le_one A)
      (by positivity : 0 ≤ ε * Real.sqrt 6 * (1 + |a|))
    linarith [show ε * Real.sqrt 6 * (1 + |a|) * 1 + (ε / 1) * Real.sqrt 3 * (1 + |a|) =
      c * (14 * ε) by dsimp [c]; ring]
  calc _ ≤ c * (14 * ε) := h1
    _ ≤ |u₁| * c := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu₁ hc_pos.le
    _ ≤ |u₁| * M₀.singularValue 1 := mul_le_mul_of_nonneg_left hM₀_sv (abs_nonneg u₁)
    _ = _ := hP_sv.symm

/-- **Repaired `ex:help` universality (`UED_noisy.tex:143`)**: for `ρ = 1, T = 3`,
`exHelpU u₁ = [0, u₁, 0]` is `help0SigmaPk`-universal for `1`-accuracy identification whenever
`14 * ε ≤ |u₁|` and `0 < ε`. -/
theorem exHelp_isUniversalInput {ε u₁ : ℝ} (hε : 0 < ε) (hu₁ : 14 * ε ≤ |u₁|) :
    IsUniversalInput help0SigmaPk ε 1 3 (exHelpU u₁) :=
  exHelp_universal_of_forall_openDesign_prime hε one_pos le_rfl (by decide)
    (exHelp_satisfies_openDesign hε hu₁)

end HelpExamples

end Papers.arxiv_2607_00844
