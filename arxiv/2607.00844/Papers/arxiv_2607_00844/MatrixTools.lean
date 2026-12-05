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

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2607_00844.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Identities and Operator Norm Bounds (`arXiv:2607.00844v1`)

This module provides the shared linear-algebraic and spectral toolkit used across the noiseless
and noisy universal experiment design sections of Shakouri, van Waarde, and Camlibel
(`arXiv:2607.00844v1`):

- **Norm, rank, and invertibility bounds** for `MAB`, `MA`, `DAOf`, `DA`, `tildeDA`,
  `shiftSelectorQ`, and `hankelH`, including uniform spectral/coefficient bounds on bounded subsets
  of `minPolyDegLe` (`Σ^{(k)}`), and controllability-rank equivalence for `MAB`.
- **Trajectory shift-selection identity (`lem:Omega_Gamma_Theta`)** relating
  `hankel1 y * ∑ i, d_i Q_i` to `MAB`, `DA`, `MA`, and `tildeDA`.

## Main declarations

- `Papers.«arxiv-2607.00844».abs_le_l1Norm`,
  `Papers.«arxiv-2607.00844».one_le_l1Norm_annihilatingCoeffs`,
  `Papers.«arxiv-2607.00844».one_le_spectralNorm_MAB`,
  `Papers.«arxiv-2607.00844».one_le_spectralNorm_MA`,
  `Papers.«arxiv-2607.00844».spectralNorm_shiftSelectorQ_le_one`,
  `Papers.«arxiv-2607.00844».spectralNorm_sum_smul_shiftSelectorQ_le_l1Norm`,
  `Papers.«arxiv-2607.00844».spectralNorm_DAOf_le_l1Norm`,
  `Papers.«arxiv-2607.00844».spectralNorm_DA_le_l1Norm`,
  `Papers.«arxiv-2607.00844».spectralNorm_tildeDA_le_l1Norm`,
  `Papers.«arxiv-2607.00844».DAOf_mulVec_injective_of_last_ne_zero`,
  `Papers.«arxiv-2607.00844».isUnit_DAOf_of_last_ne_zero`,
  `Papers.«arxiv-2607.00844».isUnit_DA`,
  `Papers.«arxiv-2607.00844».rank_DA`,
  `Papers.«arxiv-2607.00844».minSingularValue_DAOf_ge`,
  `Papers.«arxiv-2607.00844».l1Norm_annihilatingCoeffs_le`,
  `Papers.«arxiv-2607.00844».spectralNorm_MA_le`,
  `Papers.«arxiv-2607.00844».spectralNorm_hankelH_le_of_euclidNorm_le`,
  `Papers.«arxiv-2607.00844».rank_MAB_eq_iff_isControllable_of_le`,
  `Papers.«arxiv-2607.00844».rank_MAB_eq_of_isControllable_of_minpoly_le`.
- `Papers.«arxiv-2607.00844».traj_shiftSelectorQ_identity`.

## Source correspondence

- `appendix.tex` (`\label{lem:Omega_Gamma_Theta}`, `\label{eq:main_identity}`):
  trajectory shift-selection identity and operator norm/rank bounds from `appendix.tex:499-605`.

## Formalization notes

None.
-/

public section

open scoped ENNReal Kronecker Matrix Pointwise

namespace Papers.arxiv_2607_00844

/-! ### 1. Elementary Norm, Operator, and Uniform Bounds -/

section OperatorBounds

theorem abs_le_l1Norm {q : Type*} [Fintype q] (v : q → ℝ) (i : q) : |v i| ≤ l1Norm v := by
  rw [l1Norm_def]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

theorem one_le_l1Norm_annihilatingCoeffs {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) :
    1 ≤ l1Norm (annihilatingCoeffs A k) := by
  have h := abs_le_l1Norm (annihilatingCoeffs A k) ⟨k, Nat.lt_succ_self k⟩
  rwa [annihilatingCoeffs_last hdeg, abs_one] at h

theorem one_le_spectralNorm_MAB {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    1 ≤ Matrix.spectralNorm (MAB A B k) := by
  obtain ⟨a₀⟩ := ‹Nonempty m›
  let v : Fin (k + 1) × m → ℝ := fun c ↦ if c = (0, a₀) then 1 else 0
  have hv : euclidNorm v = 1 := by
    simp [euclidNorm_def, v, dotProduct]
  have hmul : (MAB A B k *ᵥ v) (Sum.inr a₀) = 1 := by
    simp [Matrix.mulVec, dotProduct, v]
  have h1 : 1 ≤ euclidNorm (MAB A B k *ᵥ v) := by
    have hsq : (1 : ℝ) ≤ euclidNorm (MAB A B k *ᵥ v) ^ 2 := by
      rw [euclidNorm_sq, dotProduct]
      calc (1 : ℝ) = (MAB A B k *ᵥ v) (Sum.inr a₀) * (MAB A B k *ᵥ v) (Sum.inr a₀) := by
            rw [hmul]; ring
        _ ≤ ∑ r : n ⊕ m, (MAB A B k *ᵥ v) r * (MAB A B k *ᵥ v) r :=
            Finset.single_le_sum (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ (Sum.inr a₀))
    nlinarith [euclidNorm_nonneg (MAB A B k *ᵥ v)]
  calc (1 : ℝ) ≤ euclidNorm (MAB A B k *ᵥ v) := h1
    _ ≤ Matrix.spectralNorm (MAB A B k) * euclidNorm v := euclidNorm_mulVec_le _ v
    _ = Matrix.spectralNorm (MAB A B k) := by rw [hv, mul_one]

theorem one_le_spectralNorm_MA {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) (k : ℕ) : 1 ≤ Matrix.spectralNorm (MA A k) := by
  rw [MA_def]
  exact one_le_spectralNorm_MAB A (1 : Matrix n n ℝ) k

private lemma spectralNorm_sum_le {p q ι : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (s : Finset ι) (f : ι → Matrix p q ℝ) :
    Matrix.spectralNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.spectralNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add_right ih _)

theorem spectralNorm_shiftSelectorQ_le_one (T k : ℕ) (i : Fin (k + 1)) :
    Matrix.spectralNorm (shiftSelectorQ T k i) ≤ 1 := by
  rw [spectralNorm_le_iff_euclidNorm zero_le_one]
  intro v
  rw [one_mul]
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
  rw [euclidNorm_sq, euclidNorm_sq]
  have hmul : ∀ r : Fin T, (shiftSelectorQ T k i *ᵥ v) r =
      ∑ c : Fin (T + 1 - (k + 1)), if (r : ℕ) = (i : ℕ) + (c : ℕ) then v c else 0 := fun r ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hsq : ∀ r : Fin T,
      (shiftSelectorQ T k i *ᵥ v) r * (shiftSelectorQ T k i *ᵥ v) r =
        ∑ c : Fin (T + 1 - (k + 1)),
          if (r : ℕ) = (i : ℕ) + (c : ℕ) then v c * v c else 0 := by
    intro r
    rw [hmul r]
    by_cases hr : ∃ c₀ : Fin (T + 1 - (k + 1)), (r : ℕ) = (i : ℕ) + (c₀ : ℕ)
    · obtain ⟨c₀, hc₀⟩ := hr
      have hsingle : (∑ c : Fin (T + 1 - (k + 1)),
          if (r : ℕ) = (i : ℕ) + (c : ℕ) then v c else 0) = v c₀ := by
        rw [Finset.sum_eq_single c₀]
        · simp [hc₀]
        · intro c _ hne
          have : (r : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hne (Fin.ext (by omega))
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hsingle2 : (∑ c : Fin (T + 1 - (k + 1)),
          if (r : ℕ) = (i : ℕ) + (c : ℕ) then v c * v c else 0) = v c₀ * v c₀ := by
        rw [Finset.sum_eq_single c₀]
        · simp [hc₀]
        · intro c _ hne
          have : (r : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hne (Fin.ext (by omega))
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle, hsingle2]
    · have h0 : (∑ c : Fin (T + 1 - (k + 1)),
          if (r : ℕ) = (i : ℕ) + (c : ℕ) then v c else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          have : (r : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hr ⟨c, h⟩
          simp [this]
      have h02 : (∑ c : Fin (T + 1 - (k + 1)),
          if (r : ℕ) = (i : ℕ) + (c : ℕ) then v c * v c else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          have : (r : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hr ⟨c, h⟩
          simp [this]
      rw [h0, h02, mul_zero]
  simp_rw [dotProduct, hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases hc : ∃ r₀ : Fin T, (r₀ : ℕ) = (i : ℕ) + (c : ℕ)
  · obtain ⟨r₀, hr₀⟩ := hc
    rw [Finset.sum_eq_single r₀]
    · simp [hr₀]
    · intro r _ hne
      have : (r : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hne (Fin.ext (by omega))
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have h0 : (∑ r : Fin T, if (r : ℕ) = (i : ℕ) + (c : ℕ) then v c * v c else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have : (r : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hc ⟨r, h⟩
        simp [this]
    rw [h0]
    exact mul_self_nonneg _

theorem spectralNorm_sum_smul_shiftSelectorQ_le_l1Norm (T k : ℕ) (d : Fin (k + 1) → ℝ) :
    Matrix.spectralNorm (∑ i : Fin (k + 1), d i • shiftSelectorQ T k i) ≤ l1Norm d := by
  calc Matrix.spectralNorm (∑ i : Fin (k + 1), d i • shiftSelectorQ T k i)
      ≤ ∑ i : Fin (k + 1), Matrix.spectralNorm (d i • shiftSelectorQ T k i) :=
        spectralNorm_sum_le _ _
    _ = ∑ i : Fin (k + 1), |d i| * Matrix.spectralNorm (shiftSelectorQ T k i) := by
        simp_rw [Matrix.spectralNorm_smul]
    _ ≤ ∑ i : Fin (k + 1), |d i| * 1 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (spectralNorm_shiftSelectorQ_le_one T k i) (abs_nonneg _)
    _ = l1Norm d := by simp [l1Norm_def]

private def antiDiagBlock (m : Type*) [DecidableEq m] (k : ℕ) (s : Fin (k + 1)) :
    Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℝ :=
  Matrix.of fun r c ↦ if (r.1 : ℕ) + (c.1 : ℕ) = (s : ℕ) ∧ r.2 = c.2 then 1 else 0

private lemma DAOf_eq_sum_antiDiagBlock (m : Type*) [DecidableEq m] {k : ℕ}
    (d : Fin (k + 1) → ℝ) :
    DAOf m d = ∑ s : Fin (k + 1), d s • antiDiagBlock m k s := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [DAOf_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, antiDiagBlock,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hle : (i : ℕ) + (j : ℕ) ≤ k
  · let s₀ : Fin (k + 1) := ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le hle⟩
    have hif : (if h : (i : ℕ) + (j : ℕ) ≤ k then
        d ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) = d s₀ := by
      split_ifs; rfl
    rw [hif, Finset.sum_eq_single s₀]
    · by_cases hab : a = b <;> simp [s₀, hab]
    · intro s _ hne
      have hs : (i : ℕ) + (j : ℕ) ≠ (s : ℕ) := fun h ↦ hne (Fin.ext h.symm)
      simp [hs]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hif : (if h : (i : ℕ) + (j : ℕ) ≤ k then
        d ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) = 0 := dite_eq_right hle
    rw [hif, zero_mul]
    refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
    have hs : (i : ℕ) + (j : ℕ) ≠ (s : ℕ) := fun h ↦ hle (h ▸ Nat.le_of_lt_succ s.isLt)
    simp [hs]

private lemma spectralNorm_antiDiagBlock_le_one {m : Type*} [Fintype m] [DecidableEq m]
    (k : ℕ) (s : Fin (k + 1)) : Matrix.spectralNorm (antiDiagBlock m k s) ≤ 1 := by
  rw [spectralNorm_le_iff_euclidNorm zero_le_one]
  intro v
  rw [one_mul]
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp ?_
  rw [euclidNorm_sq, euclidNorm_sq]
  have hmul : ∀ r : Fin (k + 1) × m,
      (antiDiagBlock m k s *ᵥ v) r =
        ∑ c : Fin (k + 1) × m,
          if (r.1 : ℕ) + (c.1 : ℕ) = (s : ℕ) ∧ r.2 = c.2 then v c else 0 := fun r ↦ by
    simp [Matrix.mulVec, dotProduct, antiDiagBlock]
  have hsq : ∀ r : Fin (k + 1) × m,
      (antiDiagBlock m k s *ᵥ v) r * (antiDiagBlock m k s *ᵥ v) r =
        ∑ c : Fin (k + 1) × m,
          if (r.1 : ℕ) + (c.1 : ℕ) = (s : ℕ) ∧ r.2 = c.2 then v c * v c else 0 := by
    intro r
    rw [hmul r]
    by_cases hr : ∃ c₀ : Fin (k + 1) × m, (r.1 : ℕ) + (c₀.1 : ℕ) = (s : ℕ) ∧ r.2 = c₀.2
    · obtain ⟨c₀, hc₀⟩ := hr
      have huniq : ∀ c : Fin (k + 1) × m,
          ((r.1 : ℕ) + (c.1 : ℕ) = (s : ℕ) ∧ r.2 = c.2) → c = c₀ := by
        rintro ⟨j, b⟩ ⟨hj, hb⟩
        exact Prod.ext (Fin.ext (by dsimp at hj ⊢; omega)) (by dsimp; exact hb.symm.trans hc₀.2)
      rw [Finset.sum_eq_single c₀ _ (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single c₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp [hc₀]
      · intro c _ hne
        split_ifs with h
        · exact absurd (huniq c h) hne
        · rfl
      · intro c _ hne
        split_ifs with h
        · exact absurd (huniq c h) hne
        · rfl
    · have h0 : ∀ g : Fin (k + 1) × m → ℝ,
          (∑ c : Fin (k + 1) × m,
            if (r.1 : ℕ) + (c.1 : ℕ) = (s : ℕ) ∧ r.2 = c.2 then g c else 0) = 0 := fun g ↦
        Finset.sum_eq_zero fun c _ ↦ by
          split_ifs with h
          · exact absurd ⟨c, h⟩ hr
          · rfl
      rw [h0, h0, mul_zero]
  simp_rw [dotProduct, hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases hc : ∃ r₀ : Fin (k + 1) × m, (r₀.1 : ℕ) + (c.1 : ℕ) = (s : ℕ) ∧ r₀.2 = c.2
  · obtain ⟨r₀, hr₀⟩ := hc
    rw [Finset.sum_eq_single r₀]
    · simp [hr₀]
    · intro r _ hne
      split_ifs with h
      · exact absurd (Prod.ext (Fin.ext (by omega)) (h.2.trans hr₀.2.symm)) hne
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have h0 : (∑ r : Fin (k + 1) × m,
        if (r.1 : ℕ) + (c.1 : ℕ) = (s : ℕ) ∧ r.2 = c.2 then v c * v c else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        split_ifs with h
        · exact absurd ⟨r, h⟩ hc
        · rfl
    rw [h0]
    exact mul_self_nonneg _

theorem spectralNorm_DAOf_le_l1Norm {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (d : Fin (k + 1) → ℝ) : Matrix.spectralNorm (DAOf m d) ≤ l1Norm d := by
  rw [DAOf_eq_sum_antiDiagBlock]
  calc Matrix.spectralNorm (∑ s : Fin (k + 1), d s • antiDiagBlock m k s)
      ≤ ∑ s : Fin (k + 1), Matrix.spectralNorm (d s • antiDiagBlock m k s) :=
        spectralNorm_sum_le _ _
    _ = ∑ s : Fin (k + 1), |d s| * Matrix.spectralNorm (antiDiagBlock m k s) := by
        simp_rw [Matrix.spectralNorm_smul]
    _ ≤ ∑ s : Fin (k + 1), |d s| * 1 :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (spectralNorm_antiDiagBlock_le_one k s) (abs_nonneg _)
    _ = l1Norm d := by simp [l1Norm_def]

theorem spectralNorm_DA_le_l1Norm {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (k : ℕ) :
    Matrix.spectralNorm (DA A m k) ≤ l1Norm (annihilatingCoeffs A k) := by
  rw [DA_def]
  exact spectralNorm_DAOf_le_l1Norm (annihilatingCoeffs A k)

theorem spectralNorm_tildeDA_le_l1Norm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) :
    Matrix.spectralNorm (tildeDA A k) ≤ l1Norm (annihilatingCoeffs A k) := by
  rw [tildeDA_def]
  exact spectralNorm_DA_le_l1Norm A k

private lemma DAOf_mulVec_coord {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (d : Fin (k + 1) → ℝ) (v : Fin (k + 1) × m → ℝ) (i : Fin (k + 1)) (a : m) :
    (DAOf m d *ᵥ v) (i, a) =
      ∑ j : Fin (k + 1),
        (if h : (i : ℕ) + (j : ℕ) ≤ k then
          d ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j, a) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp [DAOf_apply]
  · intro b _ hba; simp [hba.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem DAOf_mulVec_injective_of_last_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} {d : Fin (k + 1) → ℝ} (hd : d ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    Function.Injective (DAOf m d).mulVec := by
  intro v₁ v₂ hEq
  have hdiff : DAOf m d *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  let w := v₁ - v₂
  have hw0 : ∀ j : ℕ, ∀ hj : j ≤ k, ∀ a : m, w (⟨j, Nat.lt_succ_of_le hj⟩, a) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj a
      have hcoord := congr_fun hdiff (⟨k - j, by omega⟩, a)
      rw [DAOf_mulVec_coord, Pi.zero_apply] at hcoord
      let j₀ : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      have hsum : (∑ j' : Fin (k + 1),
          (if h : k - j + (j' : ℕ) ≤ k then
            d ⟨k - j + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * w (j', a)) =
          d ⟨k, Nat.lt_succ_self k⟩ * w (j₀, a) := by
        rw [Finset.sum_eq_single j₀]
        · have hle : k - j + (j₀ : ℕ) ≤ k := by dsimp [j₀]; omega
          have hif : (if h : k - j + (j₀ : ℕ) ≤ k then
              d ⟨k - j + (j₀ : ℕ), Nat.lt_succ_of_le h⟩ else 0) =
              d ⟨k, Nat.lt_succ_self k⟩ := by
            split_ifs
            congr 1; ext; dsimp [j₀]; omega
          rw [hif]
        · intro j' _ hne
          by_cases hle : k - j + (j' : ℕ) ≤ k
          · have hlt : (j' : ℕ) < j := by
              have hneq : (j' : ℕ) ≠ j := fun h ↦ hne (Fin.ext h)
              omega
            have hj' : w (⟨(j' : ℕ), Nat.lt_succ_of_le (by omega)⟩, a) = 0 := ih j' hlt (by omega) a
            rw [show w (j', a) = w (⟨(j' : ℕ), Nat.lt_succ_of_le (by omega)⟩, a) from rfl, hj',
              mul_zero]
          · simp [hle]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left hd
  have hsub0 : w = 0 := by
    ext ⟨j, a⟩
    exact hw0 j.1 (Nat.le_of_lt_succ j.isLt) a
  exact sub_eq_zero.mp hsub0

theorem isUnit_DAOf_of_last_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} {d : Fin (k + 1) → ℝ} (hd : d ⟨k, Nat.lt_succ_self k⟩ ≠ 0) :
    IsUnit (DAOf m d) := by
  have hinj : Function.Injective (DAOf m d).mulVecLin := DAOf_mulVec_injective_of_last_ne_zero hd
  have hsurj : Function.Surjective (DAOf m d).mulVec :=
    LinearMap.injective_iff_surjective.mp hinj
  choose col hcol using fun j ↦ hsurj (Pi.single j (1 : ℝ))
  let N : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℝ := Matrix.of fun i j ↦ col j i
  have hMN : DAOf m d * N = 1 := by
    ext i j
    have hci := congr_fun (hcol j) i
    rw [Matrix.mulVec, dotProduct, Pi.single_apply] at hci
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [N, eq_comm] using hci.symm
  have hNM : N * DAOf m d = 1 := by
    ext i j
    have hinj_col : DAOf m d *ᵥ ((N * DAOf m d) *ᵥ Pi.single j 1) =
        DAOf m d *ᵥ Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMN, Matrix.one_mul]
    have hcol_eq := hinj hinj_col
    have hci := congr_fun hcol_eq i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hci
  exact ⟨⟨DAOf m d, N, hMN, hNM⟩, rfl⟩

theorem isUnit_DA {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) : IsUnit (DA A m k) := by
  rw [DA_def]
  exact isUnit_DAOf_of_last_ne_zero (by rw [annihilatingCoeffs_last hdeg]; exact one_ne_zero)

theorem rank_DA {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) :
    (DA A m k).rank = (k + 1) * Fintype.card m := by
  have hinj : Function.Injective (DA A m k).mulVec := by
    rw [DA_def]
    exact DAOf_mulVec_injective_of_last_ne_zero
      (by rw [annihilatingCoeffs_last hdeg]; exact one_ne_zero)
  rw [(Matrix.rank_eq_card_iff_mulVec_injective (DA A m k)).mpr hinj, Fintype.card_prod,
    Fintype.card_fin]

private lemma one_add_mul_sum_geom {M : ℝ} (j : ℕ) :
    1 + M * ∑ l ∈ Finset.range j, (1 + M) ^ l = (1 + M) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih]
      ring

private lemma minSingularValue_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : (1 : Matrix ι ι ℝ).minSingularValue = 1 := by
  rw [Matrix.minSingularValue_def]
  have hlt : Fintype.card ι - 1 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]
    exact Nat.sub_lt Fintype.card_pos Nat.one_pos
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) := ⟨Fintype.card ι - 1, hlt⟩
  have hid : (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id := by
    ext x i; simp
  rw [hid]
  have hnorm := LinearMap.norm_apply_rightSingularBasis
    (LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) idx
  rw [LinearMap.id_apply, (LinearMap.id.rightSingularBasis.orthonormal.norm_eq_one idx)] at hnorm
  exact hnorm.symm

theorem minSingularValue_DAOf_ge {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {k : ℕ} {d : Fin (k + 1) → ℝ} (hd : d ⟨k, Nat.lt_succ_self k⟩ = 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : l1Norm d ≤ M) :
    (((k : ℝ) + 1) * (1 + M) ^ k)⁻¹ ≤ (DAOf m d).minSingularValue := by
  have hbound : ∀ v : Fin (k + 1) × m → ℝ,
      euclidNorm v ≤ ((k : ℝ) + 1) * (1 + M) ^ k * euclidNorm (DAOf m d *ᵥ v) := by
    intro v
    set w := DAOf m d *ᵥ v
    have hcoord_abs : ∀ (a : m) (j : ℕ) (hj : j ≤ k),
        |v (⟨j, Nat.lt_succ_of_le hj⟩, a)| ≤
          (1 + M) ^ j * ∑ l : Fin (k + 1), |w (l, a)| := by
      intro a j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj
        let i₀ : Fin (k + 1) := ⟨k - j, by omega⟩
        let j₀ : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
        have hwi := DAOf_mulVec_coord d v i₀ a
        change w (i₀, a) = _ at hwi
        have hsplit : (∑ j' : Fin (k + 1),
            (if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
              d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a)) =
            v (j₀, a) + ∑ j' ∈ Finset.univ.erase j₀,
              (if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
                d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          congr 1
          have hle0 : (i₀ : ℕ) + (j₀ : ℕ) ≤ k := by dsimp [i₀, j₀]; omega
          have hif : (if h : (i₀ : ℕ) + (j₀ : ℕ) ≤ k then
              d ⟨(i₀ : ℕ) + (j₀ : ℕ), Nat.lt_succ_of_le h⟩ else 0) = 1 := by
            split_ifs
            rw [show (⟨(i₀ : ℕ) + (j₀ : ℕ), Nat.lt_succ_of_le hle0⟩ : Fin (k + 1)) =
              ⟨k, Nat.lt_succ_self k⟩ from Fin.ext (by dsimp [i₀, j₀]; omega), hd]
          rw [hif, one_mul]
        rw [hsplit] at hwi
        have hv_eq : v (j₀, a) = w (i₀, a) - ∑ j' ∈ Finset.univ.erase j₀,
            (if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
              d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a) := by linarith
        have hv_abs : |v (j₀, a)| ≤ |w (i₀, a)| + ∑ j' ∈ Finset.univ.erase j₀,
            |(if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
              d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a)| := by
          rw [hv_eq]
          exact (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
        have hwi_le : |w (i₀, a)| ≤ ∑ l : Fin (k + 1), |w (l, a)| :=
          Finset.single_le_sum (fun l _ ↦ abs_nonneg (w (l, a))) (Finset.mem_univ i₀)
        have hsum_le : ∑ j' ∈ Finset.univ.erase j₀,
            |(if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
              d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a)| ≤
            M * (∑ l ∈ Finset.range j, (1 + M) ^ l) * ∑ l : Fin (k + 1), |w (l, a)| := by
          have hsub : ∑ j' ∈ Finset.univ.erase j₀,
              |(if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
                d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a)| ≤
              ∑ j' : Fin (k + 1),
                if (j' : ℕ) < j then
                  M * ((1 + M) ^ (j' : ℕ) * ∑ l : Fin (k + 1), |w (l, a)|)
                else 0 := by
            calc ∑ j' ∈ Finset.univ.erase j₀,
                  |(if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
                    d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a)|
                ≤ ∑ j' : Fin (k + 1),
                    if j' ≠ j₀ then
                      |(if h : (i₀ : ℕ) + (j' : ℕ) ≤ k then
                        d ⟨(i₀ : ℕ) + (j' : ℕ), Nat.lt_succ_of_le h⟩ else 0) * v (j', a)|
                    else 0 := by
                      rw [← Finset.sum_filter]
                      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j' hj' ↦ ?_)
                        (fun _ _ _ ↦ abs_nonneg _)
                      simp [Finset.mem_erase.mp hj']
              _ ≤ ∑ j' : Fin (k + 1),
                    if (j' : ℕ) < j then
                      M * ((1 + M) ^ (j' : ℕ) * ∑ l : Fin (k + 1), |w (l, a)|)
                    else 0 := by
                      refine Finset.sum_le_sum fun j' _ ↦ ?_
                      by_cases hne : j' = j₀
                      · subst hne
                        simp [j₀]
                      · by_cases hle : (i₀ : ℕ) + (j' : ℕ) ≤ k
                        · have hlt : (j' : ℕ) < j := by
                            have : (j' : ℕ) ≠ j := fun h ↦ hne (Fin.ext h)
                            dsimp [i₀] at hle; omega
                          rw [ite_eq_left hne, dite_eq_left hle, ite_eq_left hlt, abs_mul]
                          refine mul_le_mul ?_ ?_ (abs_nonneg _) hM0
                          · exact (abs_le_l1Norm d _).trans hM
                          · exact ih (j' : ℕ) hlt (by omega)
                        · rw [ite_eq_left hne, dite_eq_right hle, zero_mul, abs_zero]
                          split_ifs <;> positivity
          refine hsub.trans_eq ?_
          rw [Fin.sum_univ_eq_sum_range (fun s ↦
            if s < j then M * ((1 + M) ^ s * ∑ l : Fin (k + 1), |w (l, a)|) else 0),
            ← Finset.sum_filter]
          have hfilt : (Finset.range (k + 1)).filter (· < j) = Finset.range j := by
            ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          calc ∑ s ∈ Finset.range j, M * ((1 + M) ^ s * ∑ l : Fin (k + 1), |w (l, a)|)
              = M * ∑ s ∈ Finset.range j,
                  (1 + M) ^ s * ∑ l : Fin (k + 1), |w (l, a)| := by
                rw [Finset.mul_sum]
            _ = M * ((∑ l ∈ Finset.range j, (1 + M) ^ l) * ∑ l : Fin (k + 1), |w (l, a)|) := by
                rw [← Finset.sum_mul]
            _ = M * (∑ l ∈ Finset.range j, (1 + M) ^ l) * ∑ l : Fin (k + 1), |w (l, a)| := by
                rw [mul_assoc]
        calc |v (j₀, a)|
            ≤ (∑ l : Fin (k + 1), |w (l, a)|) +
                M * (∑ l ∈ Finset.range j, (1 + M) ^ l) * ∑ l : Fin (k + 1), |w (l, a)| :=
              hv_abs.trans (add_le_add hwi_le hsum_le)
          _ = (1 + M * ∑ l ∈ Finset.range j, (1 + M) ^ l) * ∑ l : Fin (k + 1), |w (l, a)| := by
              ring
          _ = (1 + M) ^ j * ∑ l : Fin (k + 1), |w (l, a)| := by rw [one_add_mul_sum_geom]
    have hsq_a : ∀ a : m, (∑ j : Fin (k + 1), v (j, a) * v (j, a)) ≤
        (((k : ℝ) + 1) * (1 + M) ^ k) ^ 2 * ∑ l : Fin (k + 1), w (l, a) * w (l, a) := by
      intro a
      have hU_sq : (∑ l : Fin (k + 1), |w (l, a)|) ^ 2 ≤
          ((k : ℝ) + 1) * ∑ l : Fin (k + 1), w (l, a) * w (l, a) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 1)))
          (fun _ ↦ (1 : ℝ)) (fun l ↦ |w (l, a)|)
        simpa [sq, Finset.card_univ, Fintype.card_fin] using hcs
      have hterm : ∀ j : Fin (k + 1), v (j, a) * v (j, a) ≤
          ((1 + M) ^ k * ∑ l : Fin (k + 1), |w (l, a)|) ^ 2 := by
        intro j
        have habs := (hcoord_abs a j.1 (Nat.le_of_lt_succ j.isLt)).trans
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) (Nat.le_of_lt_succ j.isLt))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        rw [← sq (v (j, a)), ← sq_abs (v (j, a))]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ j : Fin (k + 1), v (j, a) * v (j, a)
          ≤ ∑ _j : Fin (k + 1), ((1 + M) ^ k * ∑ l : Fin (k + 1), |w (l, a)|) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((k : ℝ) + 1) * ((1 + M) ^ (2 * k) * (∑ l : Fin (k + 1), |w (l, a)|) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one, mul_pow, ← pow_mul, mul_comm k 2]
        _ ≤ ((k : ℝ) + 1) * ((1 + M) ^ (2 * k) *
              (((k : ℝ) + 1) * ∑ l : Fin (k + 1), w (l, a) * w (l, a))) := by
            gcongr
        _ = (((k : ℝ) + 1) * (1 + M) ^ k) ^ 2 * ∑ l : Fin (k + 1), w (l, a) * w (l, a) := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
    have hnonneg_c : 0 ≤ ((k : ℝ) + 1) * (1 + M) ^ k * euclidNorm (DAOf m d *ᵥ v) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (euclidNorm_nonneg _)
    refine (sq_le_sq₀ (euclidNorm_nonneg _) hnonneg_c).mp ?_
    rw [mul_pow, euclidNorm_sq, euclidNorm_sq, dotProduct, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (k + 1)))) (t := (Finset.univ : Finset m)),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ hsq_a a
  have hlin := LinearMap.singularValues_le_mul_of_norm_apply_le
    (A := (DAOf m d).toEuclideanLin) (B := LinearMap.id)
    (c := ((k : ℝ) + 1) * (1 + M) ^ k)
    (fun x ↦ by
      change ‖x‖ ≤ ((k : ℝ) + 1) * (1 + M) ^ k * ‖(DAOf m d).toEuclideanLin x‖
      rw [← euclidNorm_eq_norm_toLp]
      have hmx : (DAOf m d).toEuclideanLin x = WithLp.toLp 2 (DAOf m d *ᵥ x.ofLp) := rfl
      rw [hmx, ← euclidNorm_eq_norm_toLp]
      exact hbound x.ofLp)
    (Fintype.card (Fin (k + 1) × m) - 1)
  have hid1 : (LinearMap.id : EuclideanSpace ℝ (Fin (k + 1) × m) →ₗ[ℝ] _).singularValues
      (Fintype.card (Fin (k + 1) × m) - 1) = 1 := by
    have h1 := minSingularValue_one_eq_one (ι := Fin (k + 1) × m)
    rw [Matrix.minSingularValue_def] at h1
    have hmat :
        (1 : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℝ).toEuclideanLin = LinearMap.id := by
      ext x i; simp
    rwa [hmat] at h1
  rw [hid1, ← Matrix.minSingularValue_def, mul_comm] at hlin
  exact (inv_le_iff_one_le_mul₀
    (mul_pos (by positivity) (pow_pos (by linarith) _))).mpr hlin

private lemma norm_complex_eigenvalue_le_spectralNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {lam : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v) : ‖lam‖ ≤ Matrix.spectralNorm A := by
  let vr : n → ℝ := fun i ↦ (v i).re
  let vi : n → ℝ := fun i ↦ (v i).im
  have hvr : A *ᵥ vr = lam.re • vr - lam.im • vi := by
    ext i
    have hre := congrArg Complex.re (congr_fun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Pi.sub_apply, vr, vi] at hre ⊢
    have hsum : (∑ x, ((algebraMap ℝ ℂ (A i x)).re * (v x).re -
        (algebraMap ℝ ℂ (A i x)).im * (v x).im)) = ∑ x, A i x * (v x).re := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (A i x : ℂ).re * (v x).re - (A i x : ℂ).im * (v x).im = A i x * (v x).re
      simp
    linarith
  have hvi : A *ᵥ vi = lam.im • vr + lam.re • vi := by
    ext i
    have him := congrArg Complex.im (congr_fun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Pi.add_apply, vr, vi] at him ⊢
    have hsum : (∑ x, ((algebraMap ℝ ℂ (A i x)).re * (v x).im +
        (algebraMap ℝ ℂ (A i x)).im * (v x).re)) = ∑ x, A i x * (v x).im := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (A i x : ℂ).re * (v x).im + (A i x : ℂ).im * (v x).re = A i x * (v x).im
      simp
    linarith
  have hnorm_sum : euclidNorm (A *ᵥ vr) ^ 2 + euclidNorm (A *ᵥ vi) ^ 2 =
      (lam.re ^ 2 + lam.im ^ 2) * (euclidNorm vr ^ 2 + euclidNorm vi ^ 2) := by
    rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq, euclidNorm_sq, hvr, hvi]
    simp only [dotProduct_sub, dotProduct_add, sub_dotProduct, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm vi vr]
    ring
  have hle_sum : euclidNorm (A *ᵥ vr) ^ 2 + euclidNorm (A *ᵥ vi) ^ 2 ≤
      Matrix.spectralNorm A ^ 2 * (euclidNorm vr ^ 2 + euclidNorm vi ^ 2) := by
    have h1 : euclidNorm (A *ᵥ vr) ^ 2 ≤ (Matrix.spectralNorm A * euclidNorm vr) ^ 2 :=
      pow_le_pow_left₀ (euclidNorm_nonneg _) (euclidNorm_mulVec_le A vr) 2
    have h2 : euclidNorm (A *ᵥ vi) ^ 2 ≤ (Matrix.spectralNorm A * euclidNorm vi) ^ 2 :=
      pow_le_pow_left₀ (euclidNorm_nonneg _) (euclidNorm_mulVec_le A vi) 2
    linarith [show (Matrix.spectralNorm A * euclidNorm vr) ^ 2 +
        (Matrix.spectralNorm A * euclidNorm vi) ^ 2 =
      Matrix.spectralNorm A ^ 2 * (euclidNorm vr ^ 2 + euclidNorm vi ^ 2) by ring]
  have hvpos : 0 < euclidNorm vr ^ 2 + euclidNorm vi ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hi : vr i₀ ≠ 0 ∨ vi i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hi₀ (Complex.ext h.1 h.2)
    have hsq0 : 0 ≤ euclidNorm vr ^ 2 ∧ 0 ≤ euclidNorm vi ^ 2 :=
      ⟨sq_nonneg _, sq_nonneg _⟩
    rcases hi with h1 | h2
    · have : 0 < euclidNorm vr ^ 2 := by
        rw [euclidNorm_sq, dotProduct]
        exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr h1⟩
      linarith
    · have : 0 < euclidNorm vi ^ 2 := by
        rw [euclidNorm_sq, dotProduct]
        exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr h2⟩
      linarith
  have hlam_sq : lam.re ^ 2 + lam.im ^ 2 ≤ Matrix.spectralNorm A ^ 2 := by
    nlinarith [hnorm_sum, hle_sum, hvpos]
  rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm] at hlam_sq
  exact (sq_le_sq₀ (norm_nonneg _) (Matrix.spectralNorm_nonneg A)).mp hlam_sq

private lemma sum_norm_coeff_prod_le {R : ℝ} (hR : 0 ≤ R) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ R) :
    ∑ i ∈ Finset.range (s.card + 1),
      ‖((s.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod).coeff i‖ ≤ (1 + R) ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons z s ih =>
      have hz : ‖z‖ ≤ R := hs z (Multiset.mem_cons_self z s)
      have hs' : ∀ w ∈ s, ‖w‖ ≤ R := fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)
      have ih' := ih hs'
      set q : Polynomial ℂ := (s.map (fun w : ℂ ↦ Polynomial.X - Polynomial.C w)).prod
      have hprod : (((z ::ₘ s).map (fun w : ℂ ↦ Polynomial.X - Polynomial.C w)).prod) =
          (Polynomial.X - Polynomial.C z) * q := by
        simp [q]
      have hqdeg : q.natDegree ≤ s.card := by
        simp [q]
      rw [hprod, Multiset.card_cons]
      have hterm0 : ‖((Polynomial.X - Polynomial.C z) * q).coeff 0‖ ≤ ‖z‖ * ‖q.coeff 0‖ := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub, norm_neg,
          Polynomial.coeff_C_mul, norm_mul]
      have hterm_succ : ∀ i : ℕ, ‖((Polynomial.X - Polynomial.C z) * q).coeff (i + 1)‖ ≤
          ‖q.coeff i‖ + ‖z‖ * ‖q.coeff (i + 1)‖ := by
        intro i
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      have hsplit : ∑ i ∈ Finset.range (s.card + 2),
          ‖((Polynomial.X - Polynomial.C z) * q).coeff i‖ ≤
          ‖z‖ * ‖q.coeff 0‖ + ∑ i ∈ Finset.range (s.card + 1),
            (‖q.coeff i‖ + ‖z‖ * ‖q.coeff (i + 1)‖) := by
        rw [Finset.sum_range_succ', add_comm]
        exact add_le_add hterm0 (Finset.sum_le_sum fun i _ ↦ hterm_succ i)
      have hqsum : (‖z‖ * ‖q.coeff 0‖ +
          ∑ i ∈ Finset.range (s.card + 1), ‖z‖ * ‖q.coeff (i + 1)‖) =
          ‖z‖ * ∑ i ∈ Finset.range (s.card + 1), ‖q.coeff i‖ := by
        have h1 : (∑ i ∈ Finset.range (s.card + 2), ‖z‖ * ‖q.coeff i‖) =
            ‖z‖ * ‖q.coeff 0‖ + ∑ i ∈ Finset.range (s.card + 1), ‖z‖ * ‖q.coeff (i + 1)‖ := by
          rw [Finset.sum_range_succ', add_comm]
        have hq0 : q.coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (∑ i ∈ Finset.range (s.card + 2), ‖z‖ * ‖q.coeff i‖) =
            ∑ i ∈ Finset.range (s.card + 1), ‖z‖ * ‖q.coeff i‖ := by
          rw [Finset.sum_range_succ, hq0, norm_zero, mul_zero, add_zero]
        rw [← h1, h2, ← Finset.mul_sum]
      calc ∑ i ∈ Finset.range (s.card + 1 + 1), ‖((Polynomial.X - Polynomial.C z) * q).coeff i‖
          ≤ ‖z‖ * ‖q.coeff 0‖ + ∑ i ∈ Finset.range (s.card + 1),
              (‖q.coeff i‖ + ‖z‖ * ‖q.coeff (i + 1)‖) := hsplit
        _ = (∑ i ∈ Finset.range (s.card + 1), ‖q.coeff i‖) +
              (‖z‖ * ‖q.coeff 0‖ +
                ∑ i ∈ Finset.range (s.card + 1), ‖z‖ * ‖q.coeff (i + 1)‖) := by
            rw [Finset.sum_add_distrib]; ring
        _ = (1 + ‖z‖) * ∑ i ∈ Finset.range (s.card + 1), ‖q.coeff i‖ := by
            rw [hqsum]; ring
        _ ≤ (1 + R) * (1 + R) ^ s.card :=
            mul_le_mul (by linarith) ih' (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (by linarith)
        _ = (1 + R) ^ (s.card + 1) := by rw [pow_succ']

theorem l1Norm_annihilatingCoeffs_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k)
    {R : ℝ} (hR : Matrix.spectralNorm A ≤ R) :
    l1Norm (annihilatingCoeffs A k) ≤ (1 + R) ^ k := by
  have hR0 : 0 ≤ R := (Matrix.spectralNorm_nonneg A).trans hR
  let p : Polynomial ℝ := annihilatingPoly A k
  let pC : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  have hp_monic : p.Monic := annihilatingPoly_monic
  have hpC_monic : pC.Monic := hp_monic.map (algebraMap ℝ ℂ)
  have hp_deg : p.natDegree = k := annihilatingPoly_natDegree hdeg
  have hpC_deg : pC.natDegree = k := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hp_deg]
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hroots_le : ∀ z ∈ pC.roots, ‖z‖ ≤ R := by
    intro z hz
    have hrootC : pC.IsRoot z := (Polynomial.mem_roots hpC_monic.ne_zero).mp hz
    rcases annihilatingPoly_isRoot_map_complex hrootC with rfl | hAroot
    · simpa using hR0
    · have hchar : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z := by
        rw [Matrix.charpoly_map]; exact hAroot
      rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hchar
      obtain ⟨v, hv0, hzv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hchar
      have heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
        ext i
        have hi := congr_fun hzv i
        simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
          Pi.zero_apply, sub_eq_zero] at hi
        exact hi.symm
      exact (norm_complex_eigenvalue_le_spectralNorm hv0 heig).trans hR
  have hcard : pC.roots.card = k := by
    rw [← hsplits.natDegree_eq_card_roots, hpC_deg]
  have hprod : pC = (pC.roots.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod :=
    hsplits.eq_prod_roots_of_monic hpC_monic
  calc l1Norm (annihilatingCoeffs A k)
      = ∑ i : Fin (k + 1), |p.coeff i| := by
        rw [l1Norm_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [annihilatingCoeffs_apply]
    _ = ∑ i ∈ Finset.range (k + 1), ‖pC.coeff i‖ := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ |p.coeff i|)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [pC, Polynomial.coeff_map, Complex.norm_real, Real.norm_eq_abs]
    _ = ∑ i ∈ Finset.range (pC.roots.card + 1),
          ‖((pC.roots.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod).coeff i‖ := by
        rw [← hprod, hcard]
    _ ≤ (1 + R) ^ pC.roots.card := sum_norm_coeff_prod_le hR0 pC.roots hroots_le
    _ = (1 + R) ^ k := by rw [hcard]

theorem spectralNorm_MA_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) :
    Matrix.spectralNorm (MA A k) ≤
      Real.sqrt (1 + ∑ j : Fin k, (Matrix.spectralNorm A ^ (j : ℕ)) ^ 2) := by
  have hnonneg : 0 ≤ Real.sqrt (1 + ∑ j : Fin k, (Matrix.spectralNorm A ^ (j : ℕ)) ^ 2) :=
    Real.sqrt_nonneg _
  rw [spectralNorm_le_iff_euclidNorm hnonneg]
  intro v
  let vBlock : Fin (k + 1) → n → ℝ := fun j c ↦ v (j, c)
  have hv_sq : euclidNorm v ^ 2 = ∑ j : Fin (k + 1), euclidNorm (vBlock j) ^ 2 := by
    rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [euclidNorm_sq, dotProduct]
  have hmul_inl : ∀ i : n, (MA A k *ᵥ v) (Sum.inl i) =
      (∑ j : Fin k, (A ^ (j : ℕ)) *ᵥ vBlock j.succ) i := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have h0 : (∑ c : n, MA A k (Sum.inl i) (0, c) * v (0, c)) = 0 := by simp
    rw [h0, zero_add, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, vBlock]
  have hmul_inr : ∀ b : n, (MA A k *ᵥ v) (Sum.inr b) = vBlock 0 b := by
    intro b
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have htail : (∑ j : Fin k, ∑ c : n, MA A k (Sum.inr b) (j.succ, c) * v (j.succ, c)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      simp
    rw [htail, add_zero, Finset.sum_eq_single b]
    · simp [vBlock]
    · intro c _ hcb; simp [hcb.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hinl_vec : (fun i ↦ (MA A k *ᵥ v) (Sum.inl i)) =
      ∑ j : Fin k, (A ^ (j : ℕ)) *ᵥ vBlock j.succ := funext hmul_inl
  have hinl_norm : euclidNorm (fun i ↦ (MA A k *ᵥ v) (Sum.inl i)) ≤
      ∑ j : Fin k, Matrix.spectralNorm A ^ (j : ℕ) * euclidNorm (vBlock j.succ) := by
    rw [hinl_vec]
    have htri : ∀ s : Finset (Fin k), euclidNorm (∑ j ∈ s, (A ^ (j : ℕ)) *ᵥ vBlock j.succ) ≤
        ∑ j ∈ s, euclidNorm ((A ^ (j : ℕ)) *ᵥ vBlock j.succ) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (euclidNorm_add_le _ _).trans (add_le_add_right ih _)
    refine (htri Finset.univ).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (euclidNorm_mulVec_le (A ^ (j : ℕ)) _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (euclidNorm_nonneg _)
    induction (j : ℕ) with
    | zero =>
        rw [pow_zero]
        by_cases hn : Nonempty n
        · have h1 : Matrix.spectralNorm (1 : Matrix n n ℝ) ≤ 1 := by
            rw [spectralNorm_le_iff_euclidNorm zero_le_one]
            intro z; simp
          exact h1
        · have : IsEmpty n := not_nonempty_iff.mp hn
          rw [show (1 : Matrix n n ℝ) = 0 from Subsingleton.elim _ _, Matrix.spectralNorm_zero]
          exact zero_le_one
    | succ m ihm =>
        rw [pow_succ]
        exact (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ihm
          (Matrix.spectralNorm_nonneg A))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j ↦ Matrix.spectralNorm A ^ (j : ℕ)) (fun j ↦ euclidNorm (vBlock j.succ))
  have hsq : euclidNorm (MA A k *ᵥ v) ^ 2 ≤
      (1 + ∑ j : Fin k, (Matrix.spectralNorm A ^ (j : ℕ)) ^ 2) * euclidNorm v ^ 2 := by
    rw [euclidNorm_sq, dotProduct, Fintype.sum_sum_type,
      show (∑ i : n, (MA A k *ᵥ v) (Sum.inl i) * (MA A k *ᵥ v) (Sum.inl i)) =
        euclidNorm (fun i ↦ (MA A k *ᵥ v) (Sum.inl i)) ^ 2 by rw [euclidNorm_sq, dotProduct],
      show (∑ b : n, (MA A k *ᵥ v) (Sum.inr b) * (MA A k *ᵥ v) (Sum.inr b)) =
        euclidNorm (vBlock 0) ^ 2 by
          rw [euclidNorm_sq, dotProduct]
          refine Finset.sum_congr rfl fun b _ ↦ by rw [hmul_inr b]]
    have h1 : euclidNorm (fun i ↦ (MA A k *ᵥ v) (Sum.inl i)) ^ 2 ≤
        (∑ j : Fin k, (Matrix.spectralNorm A ^ (j : ℕ)) ^ 2) *
          ∑ j : Fin k, euclidNorm (vBlock j.succ) ^ 2 := by
      refine (pow_le_pow_left₀ (euclidNorm_nonneg _) hinl_norm 2).trans ?_
      simpa [sq] using hcs
    have h2 : ∑ j : Fin k, euclidNorm (vBlock j.succ) ^ 2 ≤ euclidNorm v ^ 2 := by
      rw [hv_sq, Fin.sum_univ_succ]
      linarith [sq_nonneg (euclidNorm (vBlock 0))]
    have h3 : euclidNorm (vBlock 0) ^ 2 ≤ euclidNorm v ^ 2 := by
      rw [hv_sq, Fin.sum_univ_succ]
      have hsum_nn : 0 ≤ ∑ j : Fin k, euclidNorm (vBlock j.succ) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (euclidNorm (vBlock j.succ))
      linarith
    have h1' : euclidNorm (fun i ↦ (MA A k *ᵥ v) (Sum.inl i)) ^ 2 ≤
        (∑ j : Fin k, (Matrix.spectralNorm A ^ (j : ℕ)) ^ 2) * euclidNorm v ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    linarith [h1', h3]
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg hnonneg (euclidNorm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

open scoped Matrix.Norms.Frobenius in
theorem spectralNorm_hankelH_le_of_euclidNorm_le {n : Type*} [Fintype n]
    {T k : ℕ} {w : Fin T → n → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ t : Fin T, euclidNorm (w t) ≤ ε) :
    Matrix.spectralNorm (hankelH w (k + 1)) ≤ Real.sqrt ((T : ℝ) * ((k : ℝ) + 1)) * ε := by
  by_cases hk : k + 1 ≤ T
  · have hle := Matrix.spectralNorm_le_frobenius_norm (hankelH w (k + 1))
    have hfrob : ‖hankelH w (k + 1)‖ ^ 2 ≤ ((T : ℝ) * ((k : ℝ) + 1)) * ε ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc ∑ r : Fin (k + 1) × n, ∑ c : Fin (T + 1 - (k + 1)), ‖hankelH w (k + 1) r c‖ ^ 2
          = ∑ i : Fin (k + 1), ∑ c : Fin (T + 1 - (k + 1)),
              ∑ a : n, (w ⟨(i : ℕ) + (c : ℕ), by omega⟩ a) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hankelH_apply w (k + 1) (i, a) c hk, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _i : Fin (k + 1), ∑ _c : Fin (T + 1 - (k + 1)), ε ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
            have hsq : ∑ a : n, (w ⟨(i : ℕ) + (c : ℕ), by omega⟩ a) ^ 2 =
                euclidNorm (w ⟨(i : ℕ) + (c : ℕ), by omega⟩) ^ 2 := by
              rw [euclidNorm_sq, dotProduct]; simp [sq]
            rw [hsq]
            exact pow_le_pow_left₀ (euclidNorm_nonneg _) (hw _) 2
        _ = ((k : ℝ) + 1) * ((T + 1 - (k + 1) : ℕ) : ℝ) * ε ^ 2 := by
            simp [Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ ((k : ℝ) + 1) * (T : ℝ) * ε ^ 2 := by
            have hsub : ((T + 1 - (k + 1) : ℕ) : ℝ) ≤ (T : ℝ) := by
              exact_mod_cast (by omega : T + 1 - (k + 1) ≤ T)
            gcongr
        _ = ((T : ℝ) * ((k : ℝ) + 1)) * ε ^ 2 := by ring
    refine hle.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hfrob
  · have hT0 : T + 1 - (k + 1) = 0 := by omega
    have hzero : hankelH w (k + 1) = 0 := by
      ext r c; exact absurd c.isLt (by omega)
    rw [hzero, Matrix.spectralNorm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hε

private lemma pow_mem_span_of_annihilating {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {k : ℕ} (hdeg : (minpoly ℝ A).natDegree ≤ k) (r : ℕ) :
    A ^ r ∈ Submodule.span ℝ ((fun j : Fin k ↦ A ^ (j : ℕ)) '' Set.univ) := by
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hn : Nonempty n
    · obtain ⟨a₀⟩ := hn
      exfalso
      have hm := minpoly.monic (Matrix.isIntegral A)
      have h0 : (minpoly ℝ A).natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hlc : (minpoly ℝ A).coeff 0 = 1 := by
        have hlc' := hm.leadingCoeff
        rwa [Polynomial.leadingCoeff, h0] at hlc'
      have h1 : minpoly ℝ A = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hlc, map_one]
      have hev := minpoly.aeval ℝ A
      rw [h1, map_one] at hev
      have h01 := congr_fun (congr_fun hev a₀) a₀
      simp at h01
    · have : IsEmpty n := not_nonempty_iff.mp hn
      have hz : A ^ r = 0 := Subsingleton.elim _ _
      rw [hz]; exact Submodule.zero_mem _
  · have hlast := annihilatingCoeffs_last hdeg
    have haev := annihilatingCoeffs_aeval hdeg
    have hAk : A ^ k = -∑ j : Fin k, annihilatingCoeffs A k j.castSucc • A ^ (j : ℕ) := by
      rw [Fin.sum_univ_castSucc,
        show (Fin.last k : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from rfl, hlast, one_smul] at haev
      exact eq_neg_of_add_eq_zero_right haev
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr : r < k
      · exact Submodule.subset_span ⟨⟨r, hr⟩, Set.mem_univ _, rfl⟩
      · rw [show A ^ r = A ^ (r - k) * A ^ k by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          hAk, mul_neg, Finset.mul_sum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
        rw [mul_smul_comm, ← pow_add]
        exact Submodule.smul_mem _ _ (ih (r - k + (j : ℕ)) (by omega))

theorem rank_MAB_eq_iff_isControllable_of_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {k : ℕ}
    (hk : Fintype.card n ≤ k) :
    (MAB A B k).rank = Fintype.card n + Fintype.card m ↔ Matrix.IsControllable A B := by
  classical
  rw [← Fintype.card_sum (α := n) (β := m), Matrix.rank_eq_card_iff_vecMul_injective,
    Matrix.isControllable_iff, ← Matrix.reachableSubmoduleUpTo_eq_of_card_le hk]
  constructor
  · intro hinj
    refine eq_top_iff.mpr fun x _ ↦ ?_
    by_contra hx
    have hne : Matrix.reachableSubmoduleUpTo A B k ≠ ⊤ := fun htop ↦ hx (htop ▸ Submodule.mem_top)
    obtain ⟨φ, hφ0, hφ⟩ :=
      Submodule.exists_le_ker_of_lt_top (Matrix.reachableSubmoduleUpTo A B k)
        (lt_top_iff_ne_top.mpr hne)
    let ξ : n → ℝ := fun i ↦ φ (Pi.single i 1)
    have hξ0 : ξ ≠ 0 := by
      intro hz
      have hxi : ∀ i : n, φ (Pi.single i 1) = 0 := fun i ↦ congr_fun hz i
      apply hφ0
      apply LinearMap.ext
      intro v
      have hv : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [hxi]
    have hdot : ∀ y ∈ Matrix.reachableSubmoduleUpTo A B k, ξ ⬝ᵥ y = 0 := by
      intro y hy
      have hy' : y = ∑ i : n, y i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc ξ ⬝ᵥ y = φ y := by
            conv_rhs => rw [hy', map_sum]
            simp [dotProduct, ξ, mul_comm]
        _ = 0 := hφ hy
    have hvec : (Sum.elim ξ (0 : m → ℝ)) ᵥ* MAB A B k = 0 := by
      ext ⟨j, a⟩
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply]
      by_cases hj : 0 < (j : ℕ)
      · have hzero_r : (∑ b : m, (0 : ℝ) * MAB A B k (Sum.inr b) (j, a)) = 0 := by simp
        rw [hzero_r, add_zero]
        have hcol : (fun i ↦ MAB A B k (Sum.inl i) (j, a)) =
            (A ^ ((j : ℕ) - 1) * B) *ᵥ Pi.single a (1 : ℝ) := by
          ext i; simp [hj, Matrix.mulVec_single]
        simp_rw [show ∀ i : n, ξ i * MAB A B k (Sum.inl i) (j, a) =
            ξ i * ((A ^ ((j : ℕ) - 1) * B) *ᵥ Pi.single a (1 : ℝ)) i from fun i ↦
            congrArg (ξ i * ·) (congrFun hcol i)]
        exact hdot _ (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) _)
      · have hzero_l : (∑ i : n, ξ i * MAB A B k (Sum.inl i) (j, a)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hj]
        have hzero_r : (∑ b : m, (0 : ℝ) * MAB A B k (Sum.inr b) (j, a)) = 0 := by simp
        rw [hzero_l, hzero_r, add_zero]
    have h0 := hinj (hvec.trans (Matrix.zero_vecMul _).symm)
    exact hξ0 (funext fun i ↦ congr_fun h0 (Sum.inl i))
  · intro htop
    change Function.Injective (MAB A B k).vecMulLinear
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv
    let ξ : n → ℝ := fun i ↦ v (Sum.inl i)
    let η : m → ℝ := fun b ↦ v (Sum.inr b)
    have hη : η = 0 := by
      ext a
      have h0 := congr_fun hv (0, a)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at h0
      have hl : (∑ i : n, v (Sum.inl i) * MAB A B k (Sum.inl i) (0, a)) = 0 := by simp
      rw [hl, zero_add, Finset.sum_eq_single a] at h0
      · simpa [η] using h0
      · intro b _ hba; simp [hba]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hξ_pow : ∀ j < k, ∀ w : m → ℝ, ξ ⬝ᵥ ((A ^ j * B) *ᵥ w) = 0 := by
      intro j hj w
      have hdot_col : ∀ a : m, ξ ⬝ᵥ ((A ^ j * B) *ᵥ Pi.single a (1 : ℝ)) = 0 := by
        intro a
        have hc := congr_fun hv (⟨j + 1, by omega⟩, a)
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hc
        have hr : (∑ b : m, v (Sum.inr b) * MAB A B k (Sum.inr b) (⟨j + 1, by omega⟩, a)) = 0 := by
          simp
        rw [hr, add_zero] at hc
        simpa [ξ, Matrix.mulVec_single, dotProduct] using hc
      have hw : w = ∑ a : m, w a • Pi.single a (1 : ℝ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hdot_col a, mul_zero]
    have hξ_reach : ∀ y ∈ Matrix.reachableSubmoduleUpTo A B k, ξ ⬝ᵥ y = 0 := by
      intro y hy
      rw [Matrix.reachableSubmoduleUpTo_def] at hy
      refine Submodule.iSup_induction (motive := fun y ↦ ξ ⬝ᵥ y = 0)
        (fun j ↦ ⨆ (_ : j ∈ Finset.range k), LinearMap.range ((A ^ j * B).mulVecLin))
        hy (fun j z hz ↦ ?_) (dotProduct_zero ξ)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
      refine Submodule.iSup_induction (motive := fun z ↦ ξ ⬝ᵥ z = 0)
        (fun (_ : j ∈ Finset.range k) ↦ LinearMap.range ((A ^ j * B).mulVecLin))
        hz (fun hj' u hu ↦ ?_) (dotProduct_zero ξ)
        (fun u₁ u₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
      rcases hu with ⟨w, rfl⟩
      exact hξ_pow j (Finset.mem_range.mp hj') w
    have hξ : ξ = 0 := by
      ext i
      have hi := hξ_reach (Pi.single i (1 : ℝ)) (htop ▸ Submodule.mem_top)
      simpa using hi
    ext (i | b)
    · exact congr_fun hξ i
    · exact congr_fun hη b

theorem rank_MAB_eq_of_isControllable_of_minpoly_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {k : ℕ}
    (hctrl : Matrix.IsControllable A B) (hdeg : (minpoly ℝ A).natDegree ≤ k) :
    (MAB A B k).rank = Fintype.card n + Fintype.card m := by
  classical
  have hreach : Matrix.reachableSubmoduleUpTo A B k = ⊤ := by
    rw [← Matrix.isControllable_iff.mp hctrl]
    refine le_antisymm (Matrix.reachableSubmoduleUpTo_le_reachableSubmodule A B k)
      (iSup_le fun r ↦ ?_)
    rintro y ⟨w, rfl⟩
    refine Submodule.span_induction
      (p := fun M _ ↦ (M * B) *ᵥ w ∈ Matrix.reachableSubmoduleUpTo A B k)
      (fun _ hM ↦ by
        rcases hM with ⟨j, _, rfl⟩
        exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo j.isLt w)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mul, Matrix.add_mulVec]; exact add_mem h₁ h₂)
      (fun c _ _ hM ↦ by rw [Matrix.smul_mul, Matrix.smul_mulVec]; exact Submodule.smul_mem _ c hM)
      (pow_mem_span_of_annihilating hdeg r)
  have hinj : Function.Injective (MAB A B k).vecMul := by
    change Function.Injective (MAB A B k).vecMulLinear
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv
    let ξ : n → ℝ := fun i ↦ v (Sum.inl i)
    let η : m → ℝ := fun b ↦ v (Sum.inr b)
    have hη : η = 0 := by
      ext a
      have h0 := congr_fun hv (0, a)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at h0
      have hl : (∑ i : n, v (Sum.inl i) * MAB A B k (Sum.inl i) (0, a)) = 0 := by simp
      rw [hl, zero_add, Finset.sum_eq_single a] at h0
      · simpa [η] using h0
      · intro b _ hba; simp [hba]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hξ_pow : ∀ j < k, ∀ w : m → ℝ, ξ ⬝ᵥ ((A ^ j * B) *ᵥ w) = 0 := by
      intro j hj w
      have hdot_col : ∀ a : m, ξ ⬝ᵥ ((A ^ j * B) *ᵥ Pi.single a (1 : ℝ)) = 0 := by
        intro a
        have hc := congr_fun hv (⟨j + 1, by omega⟩, a)
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hc
        have hr : (∑ b : m, v (Sum.inr b) * MAB A B k (Sum.inr b) (⟨j + 1, by omega⟩, a)) = 0 := by
          simp
        rw [hr, add_zero] at hc
        simpa [ξ, Matrix.mulVec_single, dotProduct] using hc
      have hw : w = ∑ a : m, w a • Pi.single a (1 : ℝ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hdot_col a, mul_zero]
    have hξ_reach : ∀ y ∈ Matrix.reachableSubmoduleUpTo A B k, ξ ⬝ᵥ y = 0 := by
      intro y hy
      rw [Matrix.reachableSubmoduleUpTo_def] at hy
      refine Submodule.iSup_induction (motive := fun y ↦ ξ ⬝ᵥ y = 0)
        (fun j ↦ ⨆ (_ : j ∈ Finset.range k), LinearMap.range ((A ^ j * B).mulVecLin))
        hy (fun j z hz ↦ ?_) (dotProduct_zero ξ)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
      refine Submodule.iSup_induction (motive := fun z ↦ ξ ⬝ᵥ z = 0)
        (fun (_ : j ∈ Finset.range k) ↦ LinearMap.range ((A ^ j * B).mulVecLin))
        hz (fun hj' u hu ↦ ?_) (dotProduct_zero ξ)
        (fun u₁ u₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
      rcases hu with ⟨w, rfl⟩
      exact hξ_pow j (Finset.mem_range.mp hj') w
    have hξ : ξ = 0 := by
      ext i
      have hi := hξ_reach (Pi.single i (1 : ℝ)) (hreach ▸ Submodule.mem_top)
      simpa using hi
    ext (i | b)
    · exact congr_fun hξ i
    · exact congr_fun hη b
  rw [(Matrix.rank_eq_card_iff_vecMul_injective (MAB A B k)).mpr hinj, Fintype.card_sum]

end OperatorBounds

/-! ### 2. Trajectory Shift-Selection Identity (`lem:Omega_Gamma_Theta`) -/

section OmegaGammaTheta

private lemma trajectory_unroll {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ} {w : Fin T → n → ℝ}
    (hx : ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t + w t)
    (c i : ℕ) (hci : c + i ≤ T) :
    x ⟨c + i, Nat.lt_succ_of_le hci⟩ =
      A ^ i *ᵥ x ⟨c, Nat.lt_succ_of_le (by omega)⟩ +
        ∑ s : Fin i, (A ^ (i - 1 - (s : ℕ)) * B) *ᵥ u ⟨c + (s : ℕ), by omega⟩ +
        ∑ s : Fin i, A ^ (i - 1 - (s : ℕ)) *ᵥ w ⟨c + (s : ℕ), by omega⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hstep := hx ⟨c + i, by omega⟩
      have hsucc : x ⟨c + (i + 1), Nat.lt_succ_of_le hci⟩ =
          x (Fin.succ ⟨c + i, by omega⟩) := rfl
      have hcast : x ⟨c + i, Nat.lt_succ_of_le (by omega)⟩ =
          x (Fin.castSucc ⟨c + i, by omega⟩) := rfl
      rw [hsucc, hstep, ← hcast, ih (by omega), Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        Matrix.one_mul, Matrix.one_mulVec]
      have hcongr1 :
          (∑ s : Fin i, (A ^ (i - 1 - (s : ℕ) + 1) * B) *ᵥ u ⟨c + (s : ℕ), by omega⟩) =
          ∑ s : Fin i, (A ^ (i - (s : ℕ)) * B) *ᵥ u ⟨c + (s : ℕ), by omega⟩ :=
        Finset.sum_congr rfl fun s _ ↦ by
          have hs' : (s : ℕ) < i := s.isLt
          rw [show i - 1 - (s : ℕ) + 1 = i - (s : ℕ) by omega]
      have hcongr2 :
          (∑ s : Fin i, A ^ (i - 1 - (s : ℕ) + 1) *ᵥ w ⟨c + (s : ℕ), by omega⟩) =
          ∑ s : Fin i, A ^ (i - (s : ℕ)) *ᵥ w ⟨c + (s : ℕ), by omega⟩ :=
        Finset.sum_congr rfl fun s _ ↦ by
          have hs' : (s : ℕ) < i := s.isLt
          rw [show i - 1 - (s : ℕ) + 1 = i - (s : ℕ) by omega]
      rw [hcongr1, hcongr2]
      abel

private lemma sum_fin_if_lt {k : ℕ} (i : Fin (k + 1)) (f : ℕ → ℝ) :
    (∑ s : Fin (k + 1), if (s : ℕ) < (i : ℕ) then f (s : ℕ) else 0) =
      ∑ s : Fin (i : ℕ), f (s : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ if t < (i : ℕ) then f t else 0), ← Finset.sum_filter]
  have hfilt : (Finset.range (k + 1)).filter (· < (i : ℕ)) = Finset.range (i : ℕ) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]; have hi := i.isLt; omega
  rw [hfilt, ← Fin.sum_univ_eq_sum_range f]

private lemma mul_MAB_mul_DA_mul_hankelH_apply {n p m' : Type*} [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] {A : Matrix n n ℝ} {T k : ℕ} (hkT1 : k + 1 ≤ T)
    (C : Matrix p n ℝ) (B' : Matrix n m' ℝ) (D' : Matrix p m' ℝ) (v : Fin T → m' → ℝ)
    (r : p) (c : Fin (T + 1 - (k + 1))) :
    let d : Fin (k + 1) → ℝ := annihilatingCoeffs A k
    (Matrix.fromCols C D' * MAB A B' k * DA A m' k * hankelH v (k + 1)) r c =
      ∑ i : Fin (k + 1), d i *
        ((∑ s : Fin (i : ℕ),
            (C * A ^ ((i : ℕ) - 1 - (s : ℕ)) * B') *ᵥ v ⟨(c : ℕ) + (s : ℕ), by omega⟩) r +
          (D' *ᵥ v ⟨(c : ℕ) + (i : ℕ), by omega⟩) r) := by
  intro d
  let coeff : Fin (k + 1) → Fin (k + 1) → ℝ := fun j s ↦
    if hj : 0 < (j : ℕ) ∧ (j : ℕ) + (s : ℕ) ≤ k then
      d ⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le hj.2⟩
    else 0
  have h1 : ∀ q : Fin (k + 1) × m',
      (Matrix.fromCols C D' * (MAB A B' k * DA A m' k)) r q =
        (∑ j : Fin (k + 1), coeff j q.1 * (C * A ^ ((j : ℕ) - 1) * B') r q.2) +
          d q.1 * D' r q.2 := by
    intro ⟨s, a⟩
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    conv_lhs => tactic => simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hleft : (∑ i : n, Matrix.fromCols C D' r (Sum.inl i) *
        ∑ j : Fin (k + 1), ∑ b : m',
          MAB A B' k (Sum.inl i) (j, b) * DA A m' k (j, b) (s, a)) =
        ∑ j : Fin (k + 1), coeff j s * (C * A ^ ((j : ℕ) - 1) * B') r a := by
      simp_rw [Matrix.fromCols_apply_inl, MAB_inl, DA_def, DAOf_apply]
      have hterm : ∀ i : n, ∀ j : Fin (k + 1),
          C r i * (∑ b : m', (if 0 < (j : ℕ) then (A ^ ((j : ℕ) - 1) * B') i b else 0) *
            ((if h : (j : ℕ) + (s : ℕ) ≤ k then
              d ⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
              (1 : Matrix m' m' ℝ) b a)) =
          coeff j s * (C r i * (A ^ ((j : ℕ) - 1) * B') i a) := by
        intro i j
        rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · by_cases hj : 0 < (j : ℕ) ∧ (j : ℕ) + (s : ℕ) ≤ k
          · dsimp only [coeff]
            rw [dite_eq_left hj, ite_eq_left hj.1, dite_eq_left hj.2]
            simp only [Matrix.one_apply_eq, mul_one]
            ring
          · dsimp only [coeff]
            rw [dite_eq_right hj]
            by_cases hj0 : 0 < (j : ℕ)
            · have hnot : ¬ (j : ℕ) + (s : ℕ) ≤ k := fun h ↦ hj ⟨hj0, h⟩
              rw [ite_eq_left hj0, dite_eq_right hnot]
              simp only [mul_zero, zero_mul]
            · rw [ite_eq_right hj0]
              simp only [mul_zero, zero_mul]
        · intro b _ hba; simp [hba]
      have hsum_l : (∑ i : n, C r i * ∑ j : Fin (k + 1), ∑ b : m',
          (if 0 < (j : ℕ) then (A ^ ((j : ℕ) - 1) * B') i b else 0) *
            ((if h : (j : ℕ) + (s : ℕ) ≤ k then
              d ⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
              (1 : Matrix m' m' ℝ) b a)) =
          ∑ i : n, ∑ j : Fin (k + 1),
            coeff j s * (C r i * (A ^ ((j : ℕ) - 1) * B') i a) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hterm i j
      rw [hsum_l, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, Matrix.mul_assoc, Matrix.mul_apply]
    have hright : (∑ b0 : m', Matrix.fromCols C D' r (Sum.inr b0) *
        ∑ j : Fin (k + 1), ∑ b : m',
          MAB A B' k (Sum.inr b0) (j, b) * DA A m' k (j, b) (s, a)) =
        d s * D' r a := by
      simp_rw [Matrix.fromCols_apply_inr, MAB_inr, DA_def, DAOf_apply]
      have hinner : ∀ b0 : m', (∑ j : Fin (k + 1), ∑ b : m',
          (if (j : ℕ) = 0 then (1 : Matrix m' m' ℝ) b0 b else 0) *
            ((if h : (j : ℕ) + (s : ℕ) ≤ k then
              d ⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
              (1 : Matrix m' m' ℝ) b a)) =
          d s * (1 : Matrix m' m' ℝ) b0 a := by
        intro b0
        rw [Fin.sum_univ_succ]
        have htail : (∑ j : Fin k, ∑ b : m',
            (if (j.succ : ℕ) = 0 then (1 : Matrix m' m' ℝ) b0 b else 0) *
              ((if h : (j.succ : ℕ) + (s : ℕ) ≤ k then
                d ⟨(j.succ : ℕ) + (s : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
                (1 : Matrix m' m' ℝ) b a)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          simp
        have hs_le : (s : ℕ) ≤ k := Nat.le_of_lt_succ s.isLt
        rw [htail, add_zero, Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · simp [hs_le, mul_comm]
        · intro b _ hba; simp [hba]
      have hsum_r : (∑ b0 : m', D' r b0 * ∑ j : Fin (k + 1), ∑ b : m',
          (if (j : ℕ) = 0 then (1 : Matrix m' m' ℝ) b0 b else 0) *
            ((if h : (j : ℕ) + (s : ℕ) ≤ k then
              d ⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
              (1 : Matrix m' m' ℝ) b a)) =
          ∑ b0 : m', D' r b0 * (d s * (1 : Matrix m' m' ℝ) b0 a) :=
        Finset.sum_congr rfl fun b0 _ ↦ congrArg (D' r b0 * ·) (hinner b0)
      rw [hsum_r, Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp [mul_comm]
      · intro b0 _ hba; simp [hba]
    rw [hleft, hright]
  rw [Matrix.mul_assoc (Matrix.fromCols C D') (MAB A B' k) (DA A m' k),
    Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [h1, hankelH_apply v (k + 1) _ c hkT1, add_mul, Finset.sum_add_distrib]
  have hD : (∑ s : Fin (k + 1), ∑ a : m', d s * D' r a * v ⟨(s : ℕ) + (c : ℕ), by omega⟩ a) =
      ∑ i : Fin (k + 1), d i * (D' *ᵥ v ⟨(c : ℕ) + (i : ℕ), by omega⟩) r := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact congrArg (D' r a * v · a) (Fin.ext (by dsimp; omega))
  have hB : (∑ s : Fin (k + 1), ∑ a : m',
      (∑ j : Fin (k + 1), coeff j s * (C * A ^ ((j : ℕ) - 1) * B') r a) *
        v ⟨(s : ℕ) + (c : ℕ), by omega⟩ a) =
      ∑ i : Fin (k + 1), d i *
        (∑ s : Fin (i : ℕ),
          (C * A ^ ((i : ℕ) - 1 - (s : ℕ)) * B') *ᵥ v ⟨(c : ℕ) + (s : ℕ), by omega⟩) r := by
    simp_rw [Finset.sum_mul]
    have hswap_a : ∀ s : Fin (k + 1),
        (∑ a : m', ∑ j : Fin (k + 1),
          coeff j s * (C * A ^ ((j : ℕ) - 1) * B') r a *
            v ⟨(s : ℕ) + (c : ℕ), by omega⟩ a) =
        ∑ j : Fin (k + 1),
          coeff j s * ((C * A ^ ((j : ℕ) - 1) * B') *ᵥ v ⟨(s : ℕ) + (c : ℕ), by omega⟩) r := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
    simp_rw [hswap_a]
    have hsplit_i : ∀ s j : Fin (k + 1),
        coeff j s * ((C * A ^ ((j : ℕ) - 1) * B') *ᵥ v ⟨(s : ℕ) + (c : ℕ), by omega⟩) r =
        ∑ i : Fin (k + 1),
          if (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ) then
            d i * ((C * A ^ ((j : ℕ) - 1) * B') *ᵥ v ⟨(s : ℕ) + (c : ℕ), by omega⟩) r
          else 0 := by
      intro s j
      by_cases hj : 0 < (j : ℕ) ∧ (j : ℕ) + (s : ℕ) ≤ k
      · dsimp only [coeff]
        rw [dite_eq_left hj]
        let i₀ : Fin (k + 1) := ⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le hj.2⟩
        rw [Finset.sum_eq_single i₀]
        · simp [i₀, hj.1]
        · intro i _ hne
          exact ite_eq_right (c := (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ))
            fun h ↦ hne (Fin.ext h.1.symm)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · dsimp only [coeff]
        rw [dite_eq_right hj, zero_mul]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        exact ite_eq_right (c := (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ))
          fun h ↦ hj ⟨h.2, h.1 ▸ Nat.le_of_lt_succ i.isLt⟩
    simp_rw [hsplit_i]
    calc ∑ s : Fin (k + 1), ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
          (if (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ) then
            d i * ((C * A ^ ((j : ℕ) - 1) * B') *ᵥ v ⟨(s : ℕ) + (c : ℕ), by omega⟩) r
          else 0)
        = ∑ s : Fin (k + 1), ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            (if (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ) then
              d i * ((C * A ^ ((j : ℕ) - 1) * B') *ᵥ v ⟨(s : ℕ) + (c : ℕ), by omega⟩) r
            else 0) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin (k + 1), ∑ s : Fin (k + 1), ∑ j : Fin (k + 1),
            (if (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ) then
              d i * ((C * A ^ ((j : ℕ) - 1) * B') *ᵥ v ⟨(s : ℕ) + (c : ℕ), by omega⟩) r
            else 0) := Finset.sum_comm
      _ = ∑ i : Fin (k + 1), d i * (∑ s : Fin (i : ℕ),
            (C * A ^ ((i : ℕ) - 1 - (s : ℕ)) * B') *ᵥ v ⟨(c : ℕ) + (s : ℕ), by omega⟩) r := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hs_step : ∀ s : Fin (k + 1),
              (∑ j : Fin (k + 1),
                if (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ) then
                  d i * ((C * A ^ ((j : ℕ) - 1) * B') *ᵥ v ⟨(s : ℕ) + (c : ℕ), by omega⟩) r
                else 0) =
              d i * (if hsi : (s : ℕ) < (i : ℕ) then
                ((C * A ^ ((i : ℕ) - 1 - (s : ℕ)) * B') *ᵥ
                  v ⟨(c : ℕ) + (s : ℕ), by have := i.isLt; omega⟩) r
              else 0) := by
            intro s
            by_cases hsi : (s : ℕ) < (i : ℕ)
            · let j₀ : Fin (k + 1) := ⟨(i : ℕ) - (s : ℕ), by omega⟩
              have hj₀ : (j₀ : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j₀ : ℕ) := by
                dsimp [j₀]; omega
              rw [dite_eq_left hsi, Finset.sum_eq_single j₀]
              · rw [ite_eq_left hj₀]
                have he1 : (j₀ : ℕ) - 1 = (i : ℕ) - 1 - (s : ℕ) := by dsimp [j₀]; omega
                have he2 : (⟨(s : ℕ) + (c : ℕ), by omega⟩ : Fin T) =
                    ⟨(c : ℕ) + (s : ℕ), by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
                rw [he1, he2]
              · intro j _ hne
                exact ite_eq_right (c := (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ))
                  fun h ↦ hne (Fin.ext (by dsimp [j₀]; omega))
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · rw [dite_eq_right hsi, mul_zero]
              exact Finset.sum_eq_zero fun j _ ↦
                ite_eq_right (c := (j : ℕ) + (s : ℕ) = (i : ℕ) ∧ 0 < (j : ℕ))
                  fun h ↦ hsi (by omega)
          simp_rw [hs_step, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_apply]
          have hfin := sum_fin_if_lt i (fun n_s ↦
            if hns : n_s < (i : ℕ) then
              ((C * A ^ ((i : ℕ) - 1 - n_s) * B') *ᵥ
                v ⟨(c : ℕ) + n_s, by have := i.isLt; omega⟩) r
            else 0)
          refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (hfin.trans ?_)
          · by_cases hsi : (s : ℕ) < (i : ℕ) <;> simp [hsi]
          · exact Finset.sum_congr rfl fun s _ ↦ by simp [s.isLt]
  rw [hB, hD, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Trajectory shift-selection identity (`lem:Omega_Gamma_Theta`, `appendix.tex:95-114`)**:
for any `(u, x)` driven by `A, B` and noise `w`, and any `k` with `deg(μ_A) ≤ k` and output
matrices `C, D`, `H_1(y_{[0,T-1]}) ∑_i d_i Q_i` decomposes into the exact input and noise blocks. -/
theorem traj_shiftSelectorQ_identity {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {T k : ℕ}
    (hdeg : (minpoly ℝ A).natDegree ≤ k)
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ} {w : Fin T → n → ℝ}
    (hx : ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t + w t)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    let y : Fin T → p → ℝ := fun t ↦ C *ᵥ x t.castSucc + D *ᵥ u t
    let d : Fin (k + 1) → ℝ := annihilatingCoeffs A k
    hankel1 y * (∑ i : Fin (k + 1), d i • shiftSelectorQ T k i) =
      Matrix.fromCols C D * MAB A B k * DA A m k * hankelH u (k + 1) +
        Matrix.fromCols C (0 : Matrix p n ℝ) * MA A k * tildeDA A k * hankelH w (k + 1) := by
  intro y d
  ext r c
  have hkT : k < T := by have hc := c.isLt; omega
  have hkT1 : k + 1 ≤ T := hkT
  rw [Matrix.add_apply,
    mul_MAB_mul_DA_mul_hankelH_apply hkT1 C B D u r c,
    MA_def, tildeDA_def,
    mul_MAB_mul_DA_mul_hankelH_apply hkT1 C (1 : Matrix n n ℝ) (0 : Matrix p n ℝ) w r c]
  have hlhs : (hankel1 y * ∑ i : Fin (k + 1), d i • shiftSelectorQ T k i) r c =
      ∑ i : Fin (k + 1), d i * y ⟨(c : ℕ) + (i : ℕ), by omega⟩ r := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      hankel1_apply, shiftSelectorQ_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let t₀ : Fin T := ⟨(c : ℕ) + (i : ℕ), by omega⟩
    rw [Finset.sum_eq_single t₀]
    · have ht : (c : ℕ) + (i : ℕ) = (i : ℕ) + (c : ℕ) := Nat.add_comm _ _
      simp [t₀, ht, mul_comm]
    · intro t _ hne
      have hne' : (t : ℕ) ≠ (i : ℕ) + (c : ℕ) := fun h ↦ hne (Fin.ext (by dsimp [t₀]; omega))
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hlhs]
  have hx0 :
      ∑ i : Fin (k + 1), d i * (C *ᵥ (A ^ (i : ℕ) *ᵥ x ⟨c, Nat.lt_succ_of_le (by omega)⟩)) r =
        0 := by
    have hmul0 :
        (∑ i : Fin (k + 1), d i • (A ^ (i : ℕ) *ᵥ x ⟨c, Nat.lt_succ_of_le (by omega)⟩)) = 0 := by
      simp_rw [← Matrix.smul_mulVec]
      rw [← Matrix.sum_mulVec, annihilatingCoeffs_aeval hdeg, Matrix.zero_mulVec]
    have hcmul := congr_fun (congrArg (C *ᵥ ·) hmul0) r
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum, Finset.sum_apply] at hcmul
    simpa [Matrix.mulVec_smul] using hcmul
  calc ∑ i : Fin (k + 1), d i * y ⟨(c : ℕ) + (i : ℕ), by omega⟩ r
      = ∑ i : Fin (k + 1), d i * (C *ᵥ (A ^ (i : ℕ) *ᵥ x ⟨c, Nat.lt_succ_of_le (by omega)⟩) +
          C *ᵥ (∑ s : Fin (i : ℕ),
            (A ^ ((i : ℕ) - 1 - (s : ℕ)) * B) *ᵥ u ⟨(c : ℕ) + (s : ℕ), by omega⟩) +
          C *ᵥ (∑ s : Fin (i : ℕ),
            A ^ ((i : ℕ) - 1 - (s : ℕ)) *ᵥ w ⟨(c : ℕ) + (s : ℕ), by omega⟩) +
          D *ᵥ u ⟨(c : ℕ) + (i : ℕ), by omega⟩) r := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [y]
          rw [trajectory_unroll hx c i (by omega), Matrix.mulVec_add, Matrix.mulVec_add]
          congr 1
    _ = _ := by
          simp only [Pi.add_apply, Matrix.mulVec_sum, ← Matrix.mulVec_mulVec, Matrix.mul_one,
            Matrix.zero_mulVec, Pi.zero_apply, add_zero, Finset.sum_apply, mul_add,
            Finset.sum_add_distrib, hx0, zero_add]
          dsimp [d]
          rw [add_right_comm]

end OmegaGammaTheta

end Papers.arxiv_2607_00844
