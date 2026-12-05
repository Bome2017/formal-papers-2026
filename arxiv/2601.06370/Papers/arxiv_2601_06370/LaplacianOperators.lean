module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hogancamp, Reuben Demirdjian, Daniel
   Gunlycke, "A Linear Combination of Unitaries Decomposition for the Laplace Operator",
   arXiv:2601.06370 (v1), https://arxiv.org/abs/2601.06370. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06370.Defs

import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Discrete Laplacian Invertibility, Singularity, and Finite-Difference Stencils

Invertibility and singularity results for the 1D Dirichlet, periodic, and Neumann/Robin discrete
Laplacians from Section 3 of Hogancamp, Demirdjian, and Gunlycke (`arXiv:2601.06370v1`), together
with explicit finite-difference stencil and boundary-vector identities.
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups

theorem hDir_pos (n : ℕ) : 0 < hDir n := by rw [hDir_def]; positivity
theorem hDir_ne_zero (n : ℕ) : hDir n ≠ 0 := (hDir_pos n).ne'

theorem hPer_pos (n : ℕ) : 0 < hPer n := by rw [hPer_def]; positivity
theorem hPer_ne_zero (n : ℕ) : hPer n ≠ 0 := (hPer_pos n).ne'

theorem hNR_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hNR n := by
  rw [hNR_def]
  have h : (1 : ℝ) < (2 : ℝ) ^ n := by
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ n := by gcongr; norm_num
  positivity

theorem hNR_ne_zero {n : ℕ} (hn : 1 ≤ n) : hNR n ≠ 0 := (hNR_pos hn).ne'

theorem L_dir_eq_smul_A_dir (n : ℕ) : L_dir n = ((1 / hDir n ^ 2 : ℝ) : ℂ) • A_dir n := by
  ext i j
  simp only [L_dir_apply, Matrix.smul_apply, A_dir_apply, smul_eq_mul,
    Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  split_ifs <;> push_cast <;> ring

private lemma isUnit_smul_matrix {N : ℕ} {c : ℂ} (hc : c ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsUnit M) : IsUnit (c • M) := by
  rw [Algebra.smul_def]
  exact (RingHom.isUnit_map (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ)) (Ne.isUnit hc)).mul hM

/-- Invertibility of the normalized 1D Dirichlet Laplacian $A_{n,1}$ (Section 3.1). -/
theorem isUnit_A_dir (n : ℕ) : IsUnit (A_dir n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, A_dir_def]
  have hpos := (Matrix.posDef_poissonTridiag (2 ^ n)).det_pos
  have hneg : (-(Matrix.poissonTridiag (2 ^ n))).det ≠ 0 := by
    rw [Matrix.det_neg]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hpos.ne'
  have hmap : -(Matrix.poissonTridiag (2 ^ n)).map Complex.ofReal =
      Complex.ofRealHom.mapMatrix (-(Matrix.poissonTridiag (2 ^ n))) := by ext i j; simp
  rw [hmap, ← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr hneg

/-- Invertibility of the scaled 1D Dirichlet Laplacian $L_{n,1}$ (Section 3.1). -/
theorem isUnit_L_dir (n : ℕ) : IsUnit (L_dir n) := by
  rw [L_dir_eq_smul_A_dir]
  have hc : ((1 / hDir n ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 (hDir_ne_zero n)))
  exact isUnit_smul_matrix hc (isUnit_A_dir n)

@[simp, grind =] theorem A_per_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    A_per n i j =
      (if j = i + 1 then (1 : ℂ) else 0) + (if i = j + 1 then 1 else 0) -
        (if i = j then 2 else 0) := by
  let _hnz : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
  rw [A_per_def, Matrix.neg_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  change -(Complex.ofReal (Matrix.periodicLaplacian (2 ^ n)
    (ZMod.finEquiv (2 ^ n) i) (ZMod.finEquiv (2 ^ n) j))) = _
  rw [Matrix.periodicLaplacian_apply]
  have h1 : (ZMod.finEquiv (2 ^ n) j = ZMod.finEquiv (2 ^ n) i) ↔ i = j := by
    rw [EquivLike.apply_eq_iff_eq, eq_comm]
  have h2 : (ZMod.finEquiv (2 ^ n) j = ZMod.finEquiv (2 ^ n) i + 1) ↔ j = i + 1 := by
    rw [← map_one (ZMod.finEquiv (2 ^ n)), ← map_add, EquivLike.apply_eq_iff_eq]
  have h3 : (ZMod.finEquiv (2 ^ n) j = ZMod.finEquiv (2 ^ n) i - 1) ↔ i = j + 1 := by
    rw [← map_one (ZMod.finEquiv (2 ^ n)), ← map_sub, EquivLike.apply_eq_iff_eq]
    exact ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩
  simp only [h1, h2, h3]; split_ifs <;> norm_num

theorem L_per_eq_smul_A_per (n : ℕ) : L_per n = ((1 / hPer n ^ 2 : ℝ) : ℂ) • A_per n :=
  L_per_def n

/-- Singularity of the normalized 1D periodic Laplacian $A_{n,2}$ (Section 3.2). -/
theorem not_isUnit_A_per (n : ℕ) : ¬ IsUnit (A_per n) := by
  let _hnz : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
  have hmul : A_per n *ᵥ (fun _ : Fin (2 ^ n) ↦ (1 : ℂ)) = 0 := by
    ext i
    have hconst := congrFun (Matrix.periodicLaplacian_mulVec_const (2 ^ n) (1 : ℝ))
      (ZMod.finEquiv (2 ^ n) i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hconst ⊢
    rw [A_per_def]
    have hsum : (∑ j : Fin (2 ^ n), (-(Matrix.reindex (ZMod.finEquiv (2 ^ n)).symm
        (ZMod.finEquiv (2 ^ n)).symm (Matrix.periodicLaplacian (2 ^ n))).map Complex.ofReal) i j *
        (1 : ℂ)) =
        -(Complex.ofReal (∑ j : ZMod (2 ^ n), Matrix.periodicLaplacian (2 ^ n)
          (ZMod.finEquiv (2 ^ n) i) j * 1)) := by
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine (Fintype.sum_equiv (ZMod.finEquiv (2 ^ n)).toEquiv _ _ fun j ↦ ?_)
      simp only [Matrix.neg_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        mul_one]
      rfl
    rw [hsum, hconst, Complex.ofReal_zero, neg_zero]
  intro hunit; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit
  have hv0 : (fun _ : Fin (2 ^ n) ↦ (1 : ℂ)) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h ⟨0, Nat.two_pow_pos n⟩)
  exact hunit (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv0, hmul⟩)

/-- Singularity of the scaled 1D periodic Laplacian $L_{n,2}$ (Section 3.2). -/
theorem not_isUnit_L_per (n : ℕ) : ¬ IsUnit (L_per n) := by
  intro hu; apply not_isUnit_A_per n
  have hc : ((1 / hPer n ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 (hPer_ne_zero n)))
  have hsmul : A_per n = ((1 / hPer n ^ 2 : ℝ) : ℂ)⁻¹ • L_per n := by
    rw [L_per_eq_smul_A_per, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hsmul]
  exact isUnit_smul_matrix (inv_ne_zero hc) hu

private lemma A_nr_mulVec {n : ℕ} (hn : 1 ≤ n) (a₀ a₁ : ℝ) (v : Fin (2 ^ n) → ℂ)
    (i : Fin (2 ^ n)) :
    (A_nr n a₀ a₁ *ᵥ v) i =
      if i.1 = 0 then
        (-2 + 2 * a₀ * hNR n : ℂ) * v ⟨0, Nat.two_pow_pos n⟩ +
          2 * v ⟨1, Nat.one_lt_two_pow (by omega)⟩
      else if i.1 + 1 = 2 ^ n then
        2 * v ⟨2 ^ n - 2, Nat.sub_lt (Nat.two_pow_pos n) (by decide)⟩ +
          (-2 - 2 * a₁ * hNR n : ℂ) * v ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) (by decide)⟩
      else v ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ - 2 * v i +
          v ⟨(i.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
  have hpow := Nat.two_pow_pos n
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hi_lt := i.isLt
  rw [Matrix.mulVec, dotProduct]
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0, ← Finset.sum_add_sum_compl {⟨0, hpow⟩, ⟨1, h2⟩}]
    have hc : ∑ j ∈ ({⟨0, hpow⟩, ⟨1, h2⟩} : Finset (Fin (2 ^ n)))ᶜ,
        A_nr n a₀ a₁ i j * v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj_lt := j.isLt
      have h0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have h1 : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
      simp only [A_nr_apply, hi0, h0, h1, show ¬(0 + 1 = 2 ^ n) by omega, true_and, false_and,
        ite_false, A_dir_apply, Matrix.poissonTridiag_apply]
      rw [ite_eq_right (fun h ↦ absurd h (by omega)),
        ite_eq_right (fun h ↦ absurd h (by omega))]
      simp
    rw [hc, add_zero, Finset.sum_pair (by simp [Fin.ext_iff])]
    simp only [A_nr_apply, hi0, show ¬(0 + 1 = 2 ^ n) by omega, true_and, false_and, ite_true,
      ite_false, one_ne_zero]
  · rw [ite_eq_right hi0]
    by_cases hil : i.1 + 1 = 2 ^ n
    · have hp1 : 2 ^ n - 2 < 2 ^ n := Nat.sub_lt hpow (by decide)
      have hp2 : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt hpow (by decide)
      rw [ite_eq_left hil,
        ← Finset.sum_add_sum_compl {⟨2 ^ n - 2, hp1⟩, ⟨2 ^ n - 1, hp2⟩}]
      have hc : ∑ j ∈ ({⟨2 ^ n - 2, hp1⟩, ⟨2 ^ n - 1, hp2⟩} : Finset (Fin (2 ^ n)))ᶜ,
          A_nr n a₀ a₁ i j * v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj_lt := j.isLt
        have h1 : j.1 + 2 ≠ 2 ^ n := fun h ↦ hj.1 (Fin.ext (by dsimp; omega))
        have h2' : j.1 + 1 ≠ 2 ^ n := fun h ↦ hj.2 (Fin.ext (by dsimp; omega))
        simp only [A_nr_apply, hi0, hil, h1, h2', false_and, true_and, ite_false, A_dir_apply,
          Matrix.poissonTridiag_apply]
        rw [ite_eq_right (fun h ↦ absurd h (by omega)),
          ite_eq_right (fun h ↦ absurd h (by omega))]
        simp
      rw [hc, add_zero, Finset.sum_pair (by simp [Fin.ext_iff]; omega)]
      simp only [A_nr_apply, hi0, hil, false_and, true_and, ite_false,
        show 2 ^ n - 2 + 2 = 2 ^ n by omega, show 2 ^ n - 1 + 1 = 2 ^ n by omega,
        show 2 ^ n - 1 + 2 ≠ 2 ^ n by omega, ite_true]
    · have hm1_lt : i.1 - 1 < 2 ^ n := by omega
      have hp1_lt : (i.1 + 1) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpow
      have hmod_eq : (i.1 + 1) % 2 ^ n = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right hil,
        ← Finset.sum_add_sum_compl {⟨i.1 - 1, hm1_lt⟩, i, ⟨(i.1 + 1) % 2 ^ n, hp1_lt⟩}]
      have hc : ∑ j ∈ ({⟨i.1 - 1, hm1_lt⟩, i, ⟨(i.1 + 1) % 2 ^ n, hp1_lt⟩} :
          Finset (Fin (2 ^ n)))ᶜ, A_nr n a₀ a₁ i j * v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have ha : j.1 ≠ i.1 - 1 := fun h ↦ hj.1 (Fin.ext h)
        have hb : j.1 ≠ i.1 := fun h ↦ hj.2.1 (Fin.ext h)
        have hd : j.1 ≠ i.1 + 1 := fun h ↦ hj.2.2 (Fin.ext (h.trans hmod_eq.symm))
        simp only [A_nr_apply, hi0, hil, false_and, ite_false, A_dir_apply,
          Matrix.poissonTridiag_apply]
        rw [ite_eq_right (fun h ↦ absurd h (by omega)),
          ite_eq_right (fun h ↦ absurd h (by omega))]
        simp
      rw [hc, add_zero]
      have hm1 : (⟨i.1 - 1, hm1_lt⟩ : Fin (2 ^ n)) ∉
          ({i, ⟨(i.1 + 1) % 2 ^ n, hp1_lt⟩} : Finset (Fin (2 ^ n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [Finset.sum_insert hm1,
        Finset.sum_pair (show i ≠ ⟨(i.1 + 1) % 2 ^ n, hp1_lt⟩ by simp [Fin.ext_iff]; omega)]
      have h1 : A_nr n a₀ a₁ i ⟨i.1 - 1, hm1_lt⟩ = 1 := by
        simp only [A_nr_apply, hi0, hil, false_and, ite_false, A_dir_apply,
          Matrix.poissonTridiag_apply]
        have hne : i.1 ≠ i.1 - 1 := by omega
        rw [ite_eq_right hne, ite_eq_left (Or.inr (by omega))]
        norm_num
      have h2' : A_nr n a₀ a₁ i i = -2 := by
        simp [A_nr_apply, hi0, hil, Matrix.poissonTridiag_apply]
      have h3 : A_nr n a₀ a₁ i ⟨(i.1 + 1) % 2 ^ n, hp1_lt⟩ = 1 := by
        simp only [A_nr_apply, hi0, hil, false_and, ite_false, A_dir_apply,
          Matrix.poissonTridiag_apply]
        have hne : i.1 ≠ (i.1 + 1) % 2 ^ n := by omega
        rw [ite_eq_right hne, ite_eq_left (Or.inl hmod_eq.symm)]
        norm_num
      rw [h1, h2', h3]; ring

/-- Singularity of $A_{n,3}$ for pure Neumann boundary conditions $a_0 = a_1 = 0$ (Section 3.3). -/
theorem not_isUnit_A_nr_zero {n : ℕ} (hn : 1 ≤ n) : ¬ IsUnit (A_nr n 0 0) := by
  have hmul : A_nr n 0 0 *ᵥ (fun _ : Fin (2 ^ n) ↦ (1 : ℂ)) = 0 := by
    ext i; rw [A_nr_mulVec hn]; split_ifs <;> simp; ring
  intro hunit; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit
  have hv0 : (fun _ : Fin (2 ^ n) ↦ (1 : ℂ)) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h ⟨0, Nat.two_pow_pos n⟩)
  exact hunit (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv0, hmul⟩)

/-- Invertibility of $A_{n,3}$ for Robin parameters $a_0 = a_1 = -1/h_3$ (Section 3.3). -/
theorem isUnit_A_nr_neg_inv {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (A_nr n (-1 / hNR n) (-1 / hNR n)) := by
  have hpow := Nat.two_pow_pos n
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hne : hNR n ≠ 0 := hNR_ne_zero hn
  have hmul_h : (-1 / hNR n) * hNR n = -1 := by field_simp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet; obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have row0 : -4 * v ⟨0, hpow⟩ + 2 * v ⟨1, h2⟩ = 0 := by
    have h0 := congrFun hMv ⟨0, hpow⟩
    rw [A_nr_mulVec hn, ite_eq_left rfl] at h0
    have hcoeff : (-2 : ℂ) + (2 : ℂ) * ((-1 / hNR n : ℝ) : ℂ) * (hNR n : ℂ) = -4 := by
      have hc2 : ((-1 / hNR n : ℝ) : ℂ) * (hNR n : ℂ) = (-1 : ℂ) := by
        rw [← Complex.ofReal_mul, hmul_h]; push_cast; rfl
      rw [mul_assoc, hc2]; ring
    rw [hcoeff] at h0; exact h0
  have row_mid : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 < 2 ^ n) →
      v ⟨k - 1, by omega⟩ - 2 * v ⟨k, by omega⟩ + v ⟨k + 1, hk⟩ = 0 := fun k hk1 hk2 ↦ by
    have hk := congrFun hMv ⟨k, by omega⟩
    rw [A_nr_mulVec hn, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at hk
    have hmod : (⟨(k + 1) % 2 ^ n, Nat.mod_lt _ hpow⟩ : Fin (2 ^ n)) = ⟨k + 1, hk2⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk2)
    rwa [hmod] at hk
  have hall : ∀ k : ℕ, (hk : k < 2 ^ n) → v ⟨k, hk⟩ = ((k + 1 : ℕ) : ℂ) * v ⟨0, hpow⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk; rcases k with _ | _ | k
      · simp
      · linear_combination (1 / 2 : ℂ) * row0
      · have h1 := ih k (by omega) (by omega); have h2' := ih (k + 1) (by omega) (by omega)
        have hm := row_mid (k + 1) (by omega) hk
        have hsub : (⟨k + 1 - 1, by omega⟩ : Fin (2 ^ n)) = ⟨k, by omega⟩ := Fin.ext rfl
        rw [hsub] at hm
        push_cast at h1 h2' ⊢; linear_combination hm + 2 * h2' - h1
  have hp1 : 2 ^ n - 2 < 2 ^ n := Nat.sub_lt hpow (by decide)
  have hp2 : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt hpow (by decide)
  have row_last : 2 * v ⟨2 ^ n - 2, hp1⟩ = 0 := by
    have hl := congrFun hMv ⟨2 ^ n - 1, hp2⟩
    rw [A_nr_mulVec hn, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)] at hl
    have hcoeff : (-2 : ℂ) - (2 : ℂ) * ((-1 / hNR n : ℝ) : ℂ) * (hNR n : ℂ) = 0 := by
      have hc2 : ((-1 / hNR n : ℝ) : ℂ) * (hNR n : ℂ) = (-1 : ℂ) := by
        rw [← Complex.ofReal_mul, hmul_h]; push_cast; rfl
      rw [mul_assoc, hc2]; ring
    rw [hcoeff, zero_mul, add_zero] at hl; exact hl
  rw [hall (2 ^ n - 2) hp1] at row_last
  have hsub1 : (2 ^ n - 2 + 1 : ℕ) = 2 ^ n - 1 := by omega
  rw [hsub1] at row_last
  have hne_nz : 2 ^ n - 1 ≠ 0 := by omega
  have hprod : ((2 : ℂ) * ((2 ^ n - 1 : ℕ) : ℂ)) * v ⟨0, hpow⟩ = 0 := by
    linear_combination row_last
  have hc0 : v ⟨0, hpow⟩ = 0 :=
    (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hne_nz))
  exact hv0 (funext fun ⟨k, hk⟩ ↦ by rw [hall k hk, hc0, mul_zero]; rfl)

/-- Dirichlet boundary forcing vector $B_1$ (Section 3.1). -/
noncomputable def dirichletBoundaryVec (n : ℕ) (a b : ℝ) : Fin (2 ^ n) → ℂ :=
  fun i ↦
    -(if i.1 = 0 then ((a / hDir n ^ 2 : ℝ) : ℂ) else 0) -
      (if i.1 + 1 = 2 ^ n then ((b / hDir n ^ 2 : ℝ) : ℂ) else 0)
theorem dirichletBoundaryVec_def (n : ℕ) (a b : ℝ) :
    dirichletBoundaryVec n a b = fun i ↦
      -(if i.1 = 0 then ((a / hDir n ^ 2 : ℝ) : ℂ) else 0) -
        (if i.1 + 1 = 2 ^ n then ((b / hDir n ^ 2 : ℝ) : ℂ) else 0) := by rfl
@[simp, grind =] theorem dirichletBoundaryVec_apply (n : ℕ) (a b : ℝ) (i : Fin (2 ^ n)) :
    dirichletBoundaryVec n a b i =
      -(if i.1 = 0 then ((a / hDir n ^ 2 : ℝ) : ℂ) else 0) -
        (if i.1 + 1 = 2 ^ n then ((b / hDir n ^ 2 : ℝ) : ℂ) else 0) := by rfl

/-- Second-order central finite-difference stencil identity for $L_{n,1} \mathbf{u} - B_1$
(Eq. `disc_Dir_sys`). -/
theorem L_dir_mulVec_sub_boundary {n : ℕ} (hn : 1 ≤ n) (u : ℝ → ℝ) (i : Fin (2 ^ n)) :
    let uVec : Fin (2 ^ n) → ℂ := fun j ↦ Complex.ofReal (u (((j.1 + 1 : ℕ) : ℝ) * hDir n))
    ((L_dir n *ᵥ uVec) i - dirichletBoundaryVec n (u 0) (u 1) i) =
      Complex.ofReal ((u (((i.1 : ℕ) : ℝ) * hDir n) -
        2 * u (((i.1 + 1 : ℕ) : ℝ) * hDir n) +
        u (((i.1 + 2 : ℕ) : ℝ) * hDir n)) / hDir n ^ 2) := by
  intro uVec
  have hpow := Nat.two_pow_pos n
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hi := i.isLt
  have hh1 : ((2 ^ n + 1 : ℕ) : ℝ) * hDir n = 1 := by
    rw [hDir_def]; push_cast; have : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
    field_simp
  rw [L_dir_eq_smul_A_dir, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    dirichletBoundaryVec_apply, Matrix.mulVec, dotProduct]
  have hrow : ∀ (s : Finset (Fin (2 ^ n))),
      (∑ j ∈ s, A_dir n i j * uVec j) =
      ∑ j ∈ s, (if i = j then -2 * uVec j
        else if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then uVec j else 0) := fun s ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [A_dir_apply, Matrix.poissonTridiag_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        rw [ite_eq_right hij, ite_eq_right hij']
        by_cases hadj : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1
        · have hadj' : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by omega
          rw [ite_eq_left hadj', ite_eq_left hadj]; norm_num
        · have hadj' : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
          rw [ite_eq_right hadj', ite_eq_right hadj]; norm_num
  rw [hrow Finset.univ]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, hpow⟩ := Fin.ext hi0
    clear hi; subst hi_eq
    rw [← Finset.sum_add_sum_compl {⟨0, hpow⟩, ⟨1, h2⟩}]
    have hc : ∑ j ∈ ({⟨0, hpow⟩, ⟨1, h2⟩} : Finset (Fin (2 ^ n)))ᶜ,
        (if (⟨0, hpow⟩ : Fin (2 ^ n)) = j then -2 * uVec j
          else if j.1 = (⟨0, hpow⟩ : Fin (2 ^ n)).1 + 1 ∨
              (⟨0, hpow⟩ : Fin (2 ^ n)).1 = j.1 + 1 then uVec j else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        split_ifs with h1 h2'
        · exact False.elim (hj.1 h1.symm)
        · exact False.elim (by
            dsimp at h2'
            rcases h2' with h2' | h2'
            · exact hj.2 (Fin.ext (by dsimp; omega))
            · omega)
        · rfl
    rw [hc, add_zero, Finset.sum_pair (by simp [Fin.ext_iff])]
    have h01 : (⟨0, hpow⟩ : Fin (2 ^ n)) ≠ ⟨1, h2⟩ := by simp [Fin.ext_iff]
    rw [ite_eq_left rfl, ite_eq_right h01, ite_eq_left (Or.inl rfl), ite_eq_left rfl,
      ite_eq_right (by omega : ¬(0 + 1 = 2 ^ n))]
    have heq0 : ((0 : ℕ) : ℝ) * hDir n = 0 := by simp
    dsimp [uVec]; rw [heq0]; push_cast; ring
  · by_cases hil : i.1 + 1 = 2 ^ n
    · have hp1 : 2 ^ n - 2 < 2 ^ n := Nat.sub_lt hpow (by decide)
      have hp2 : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt hpow (by decide)
      have hi_eq : i = ⟨2 ^ n - 1, hp2⟩ := Fin.ext (by dsimp; omega)
      clear hi; subst hi_eq
      rw [← Finset.sum_add_sum_compl {⟨2 ^ n - 2, hp1⟩, ⟨2 ^ n - 1, hp2⟩}]
      have hc : ∑ j ∈ ({⟨2 ^ n - 2, hp1⟩, ⟨2 ^ n - 1, hp2⟩} : Finset (Fin (2 ^ n)))ᶜ,
          (if (⟨2 ^ n - 1, hp2⟩ : Fin (2 ^ n)) = j then -2 * uVec j
            else if j.1 = (⟨2 ^ n - 1, hp2⟩ : Fin (2 ^ n)).1 + 1 ∨
                (⟨2 ^ n - 1, hp2⟩ : Fin (2 ^ n)).1 = j.1 + 1 then uVec j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj_lt := j.isLt
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          split_ifs with h1 h2'
          · exact False.elim (hj.2 h1.symm)
          · exact False.elim (by
              change j.1 = 2 ^ n - 1 + 1 ∨ 2 ^ n - 1 = j.1 + 1 at h2'
              rcases h2' with h2' | h2'
              · exact absurd h2' (by omega)
              · exact hj.1 (Fin.ext (by dsimp; omega)))
          · rfl
      rw [hc, add_zero, Finset.sum_pair (Fin.ne_of_val_ne (by dsimp; omega))]
      have hne : (⟨2 ^ n - 1, hp2⟩ : Fin (2 ^ n)) ≠ ⟨2 ^ n - 2, hp1⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [ite_eq_right hne, ite_eq_left (Or.inr (by dsimp; omega)), ite_eq_left rfl,
        ite_eq_right (by dsimp; omega : ¬((⟨2 ^ n - 1, hp2⟩ : Fin (2 ^ n)).1 = 0)),
        ite_eq_left (by dsimp; omega : (⟨2 ^ n - 1, hp2⟩ : Fin (2 ^ n)).1 + 1 = 2 ^ n)]
      have heq2 : ((2 ^ n - 1 + 2 : ℕ) : ℝ) * hDir n = 1 := by
        rw [show 2 ^ n - 1 + 2 = 2 ^ n + 1 by omega]; exact hh1
      have hid1 : (2 ^ n - 1 : ℕ) + 1 = (2 ^ n - 2 : ℕ) + 2 := by omega
      have hid2 : (2 ^ n - 1 : ℕ) = (2 ^ n - 2 : ℕ) + 1 := by omega
      dsimp [uVec]
      rw [show ((⟨2 ^ n - 1, hp2⟩ : Fin (2 ^ n)).1 + 2 : ℕ) = 2 ^ n - 1 + 2 from rfl, heq2,
        hid1, hid2]
      push_cast; ring
    · have hm1_lt : i.1 - 1 < 2 ^ n := by omega
      have hp1_lt : i.1 + 1 < 2 ^ n := by omega
      rw [← Finset.sum_add_sum_compl {⟨i.1 - 1, hm1_lt⟩, i, ⟨i.1 + 1, hp1_lt⟩}]
      have hc : ∑ j ∈ ({⟨i.1 - 1, hm1_lt⟩, i, ⟨i.1 + 1, hp1_lt⟩} : Finset (Fin (2 ^ n)))ᶜ,
          (if i = j then -2 * uVec j
            else if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then uVec j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          split_ifs with h1 h2'
          · exact False.elim (hj.2.1 h1.symm)
          · exact False.elim (by
              rcases h2' with h2' | h2'
              · exact hj.2.2 (Fin.ext (by dsimp; omega))
              · exact hj.1 (Fin.ext (by dsimp; omega)))
          · rfl
      rw [hc, add_zero]
      have hm1 : (⟨i.1 - 1, hm1_lt⟩ : Fin (2 ^ n)) ∉ ({i, ⟨i.1 + 1, hp1_lt⟩} :
          Finset (Fin (2 ^ n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [Finset.sum_insert hm1,
        Finset.sum_pair (show i ≠ ⟨i.1 + 1, hp1_lt⟩ by simp [Fin.ext_iff])]
      have hne1 : i ≠ ⟨i.1 - 1, hm1_lt⟩ := by simp [Fin.ext_iff]; omega
      have hne2 : i ≠ ⟨i.1 + 1, hp1_lt⟩ := by simp [Fin.ext_iff]
      rw [ite_eq_right hne1, ite_eq_left (Or.inr (by dsimp; omega)), ite_eq_left rfl,
        ite_eq_right hne2, ite_eq_left (Or.inl rfl), ite_eq_right hi0, ite_eq_right hil]
      have hid : ((i.1 - 1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) := by
        rw [show i.1 - 1 + 1 = i.1 by omega]
      dsimp [uVec]; rw [hid]; push_cast; ring

end Papers.arxiv_2601_06370
