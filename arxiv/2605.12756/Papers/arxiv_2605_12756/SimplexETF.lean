module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Papers.arxiv_2605_12756.Defs

import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Standard and General Simplex Equiangular Tight Frames

Definitions and equivalence bridges between general rotated/rescaled simplex ETFs
`IsGeneralSimplexETF` and canonical upstream `Matrix.IsRegularSimplexETF`.

## Main declarations

- `stdSimplexETF`, `stdSimplexETF_mul_transpose`, `IsGeneralSimplexETF`,
  `IsGeneralSimplexETF.le_dim`, `IsGeneralSimplexETF.mul_transpose_eq`,
  `IsGeneralSimplexETF.exists_isRegularSimplexETF`,
  `isGeneralSimplexETF_of_isRegularSimplexETF`,
  `isGeneralSimplexETF_iff_exists_isRegularSimplexETF`, `simplexETF_witnesses`.

## Source correspondence

From `main.tex`:
- Simplex ETF Def., `\label{eq:simplex-etf-mstar}`: `stdSimplexETF`, `IsGeneralSimplexETF`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix InnerProductSpace Fin.NatCast Matrix.Norms.Frobenius

/-! ### 4. Standard and general simplex ETFs -/

section SimplexETF

/-- Standard simplex ETF matrix
$M^* = \sqrt{\frac{m}{m - 1}}\bigl(I_m - \frac{1}{m}\boldsymbol{1}_m \boldsymbol{1}_m^\top\bigr)$
for `m : ℕ` (intended for `2 ≤ m`). -/
noncomputable def stdSimplexETF (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) •
    ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m))
lemma stdSimplexETF_def (m : ℕ) :
    stdSimplexETF m = Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) •
      ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := rfl
@[simp, grind =] lemma stdSimplexETF_apply (m : ℕ) (i j : Fin m) :
    stdSimplexETF m i j =
      Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * ((if i = j then 1 else 0) - (m : ℝ)⁻¹) := by
  simp [stdSimplexETF_def, Matrix.one_apply]

theorem stdSimplexETF_transpose (m : ℕ) : (stdSimplexETF m)ᵀ = stdSimplexETF m := by
  ext i j; simp [eq_comm]

/-- Gram matrix of the rows of `stdSimplexETF m` for `2 ≤ m`. -/
theorem stdSimplexETF_mul_transpose {m : ℕ} (hm : 2 ≤ m) :
    stdSimplexETF m * (stdSimplexETF m)ᵀ =
      ((m : ℝ) / ((m : ℝ) - 1)) •
        ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hJ : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.allOnesMatrix (Fin m) (Fin m) =
      (m : ℝ) • Matrix.allOnesMatrix (Fin m) (Fin m) := by ext i j; simp [Matrix.mul_apply]
  have hidem :
      ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) *
        ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) =
        (1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hs1 : (∑ k : Fin m, if i = k then (1 : ℝ) else 0) = 1 := by simp
    have hs2 : (∑ k : Fin m, (if i = k then (1 : ℝ) else 0) * (m : ℝ)⁻¹) = (m : ℝ)⁻¹ := by simp
    have hs3 : (∑ k : Fin m, (m : ℝ)⁻¹ * if k = j then (1 : ℝ) else 0) = (m : ℝ)⁻¹ := by simp
    have hs4 : (∑ _k : Fin m, (m : ℝ)⁻¹ * (m : ℝ)⁻¹) = (m : ℝ)⁻¹ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
    rw [hs2, hs3, hs4]
    have hs0 : (∑ k : Fin m, (if i = k then (1 : ℝ) else 0) * if k = j then 1 else 0) =
        if i = j then 1 else 0 := by simp
    rw [hs0]; ring
  rw [stdSimplexETF_transpose, stdSimplexETF_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg m) hm1_pos.le), hidem]

/-- A matrix `M : Matrix (Fin m) (Fin d) ℝ` is a general simplex ETF if
`M = c • stdSimplexETF m * Uᵀ` for some `c > 0` and partial orthogonal `U` (`Uᵀ * U = 1`). -/
def IsGeneralSimplexETF {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∃ (c : ℝ) (U : Matrix (Fin d) (Fin m) ℝ), 0 < c ∧ Uᵀ * U = 1 ∧ M = c • stdSimplexETF m * Uᵀ
lemma isGeneralSimplexETF_def {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    IsGeneralSimplexETF M = (∃ (c : ℝ) (U : Matrix (Fin d) (Fin m) ℝ),
      0 < c ∧ Uᵀ * U = 1 ∧ M = c • stdSimplexETF m * Uᵀ) := rfl
@[simp, grind =] lemma isGeneralSimplexETF_iff {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℝ} :
    IsGeneralSimplexETF M ↔ ∃ (c : ℝ) (U : Matrix (Fin d) (Fin m) ℝ),
      0 < c ∧ Uᵀ * U = 1 ∧ M = c • stdSimplexETF m * Uᵀ := Iff.rfl

/-- A general simplex ETF in `Matrix (Fin m) (Fin d) ℝ` forces `m ≤ d`. -/
theorem IsGeneralSimplexETF.le_dim {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : IsGeneralSimplexETF M) : m ≤ d := by
  obtain ⟨_, U, _, hU, _⟩ := hM
  let u : Fin m → (Fin d → ℝ) := fun j i ↦ U i j
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro a ha j
    have hdot : ∑ k : Fin m, a k * (∑ i : Fin d, u k i * u j i) = 0 := by
      have h0 : ∑ i : Fin d, (∑ k : Fin m, a k • u k) i * u j i = 0 := by
        rw [ha]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc] at h0
      rwa [Finset.sum_comm, ← Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _] at h0
    have horth (k : Fin m) : ∑ i : Fin d, u k i * u j i = if k = j then 1 else 0 := by
      simpa [u, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU k) j
    simp_rw [horth] at hdot; simpa using hdot
  simpa only [Fintype.card_fin, Module.finrank_pi] using hli.fintype_card_le_finrank

theorem isGeneralSimplexETF_stdSimplexETF (m : ℕ) : IsGeneralSimplexETF (stdSimplexETF m) :=
  ⟨1, 1, zero_lt_one, by simp, by simp⟩

/-- The row Gram matrix `M * Mᵀ` of a general simplex ETF `M` with `2 ≤ m` is a positive
multiple of `I_m - (1/m) 1_m 1_mᵀ`. -/
theorem IsGeneralSimplexETF.mul_transpose_eq {m d : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin d) ℝ} (hM : IsGeneralSimplexETF M) :
    ∃ c : ℝ, 0 < c ∧ M * Mᵀ = (c ^ 2 * ((m : ℝ) / ((m : ℝ) - 1))) •
      ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
  obtain ⟨c, U, hc, hU, rfl⟩ := hM
  refine ⟨c, hc, ?_⟩
  calc (c • stdSimplexETF m * Uᵀ) * (c • stdSimplexETF m * Uᵀ)ᵀ
      = c ^ 2 • (stdSimplexETF m * (Uᵀ * U) * (stdSimplexETF m)ᵀ) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.transpose_smul, smul_smul, Matrix.mul_assoc, sq]
    _ = (c ^ 2 * ((m : ℝ) / ((m : ℝ) - 1))) •
        ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
      rw [hU, Matrix.mul_one, stdSimplexETF_mul_transpose hm, smul_smul]

private theorem exists_ortho_proj_complement_ones {m : ℕ} (hm : 2 ≤ m) :
    ∃ V : Matrix (Fin m) (Fin (m - 1)) ℝ, Vᵀ * V = 1 ∧
      V * Vᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) -
        (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let R₁ : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ _ ↦ (√(m : ℝ))⁻¹
  have hR₁ : R₁ * R₁ᴴ = 1 := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [R₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq]
    rw [← mul_inv, Real.mul_self_sqrt hm_pos.le, mul_inv_cancel₀ hm_pos.ne']
  obtain ⟨Q, hQ, hQR⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq R₁
    (e := fun (_ : Fin 1) ↦ ⟨m - 1, by omega⟩) (fun _ _ _ ↦ Subsingleton.elim _ _) hR₁
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  let V : Matrix (Fin m) (Fin (m - 1)) ℝ := (Q.submatrix (Fin.castLE (by omega : m - 1 ≤ m)) id)ᵀ
  refine ⟨V, ?_, ?_⟩
  · ext j k; simpa [V, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrFun (congrFun hQ (Fin.castLE (by omega) j)) (Fin.castLE (by omega) k)
  · ext i j
    have hsum : ∑ r : Fin m, Q r i * Q r j =
        (∑ k : Fin (m - 1), V i k * V j k) + Q ⟨m - 1, by omega⟩ i * Q ⟨m - 1, by omega⟩ j := by
      let e_m : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
      have h1 : ∑ k : Fin (m - 1), Q (e_m (Fin.castSucc k)) i * Q (e_m (Fin.castSucc k)) j =
          ∑ k : Fin (m - 1), V i k * V j k := Finset.sum_congr rfl fun k _ ↦ by
        simp [V, show e_m (Fin.castSucc k) = Fin.castLE (by omega) k from Fin.ext rfl]
      have h2 : Q (e_m (Fin.last (m - 1))) i * Q (e_m (Fin.last (m - 1))) j =
          Q ⟨m - 1, by omega⟩ i * Q ⟨m - 1, by omega⟩ j := by
        simp [show e_m (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ from Fin.ext rfl]
      rw [← e_m.sum_comp, Fin.sum_univ_castSucc, h1, h2]
    have hrow (a : Fin m) : Q ⟨m - 1, by omega⟩ a = (√(m : ℝ))⁻¹ :=
      congrFun (congrFun hQR 0) a
    have hij' : (V * Vᵀ) i j + (m : ℝ)⁻¹ = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      rw [Matrix.mul_apply]
      calc (∑ k : Fin (m - 1), V i k * (Vᵀ) k j) + (m : ℝ)⁻¹
          = (∑ k : Fin (m - 1), V i k * V j k) + Q ⟨m - 1, by omega⟩ i * Q ⟨m - 1, by omega⟩ j :=
            by rw [hrow i, hrow j, ← mul_inv, Real.mul_self_sqrt hm_pos.le]; rfl
        _ = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
            simpa [Matrix.mul_apply] using hsum.symm.trans (congrFun (congrFun hQtQ i) j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul,
      mul_one]; linarith

/-- Forward bridge to `Matrix.IsRegularSimplexETF`: every general simplex ETF `M` with `2 ≤ m`
factors as `M = Φᵀ * Qᵀ` for a regular simplex ETF `Φ` and partial orthogonal `Q`. -/
theorem IsGeneralSimplexETF.exists_isRegularSimplexETF {m d : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin d) ℝ} (hM : IsGeneralSimplexETF M) :
    ∃ (c : ℝ) (Φ : Matrix (Fin (m - 1)) (Fin m) ℝ) (Q : Matrix (Fin d) (Fin (m - 1)) ℝ),
      0 < c ∧ Qᵀ * Q = 1 ∧ M = Φᵀ * Qᵀ ∧ Φᵀ * Φ = M * Mᵀ ∧
        Matrix.IsRegularSimplexETF Φ (c ^ 2 * (m : ℝ) / ((m : ℝ) - 1)) (c ^ 2)
          (c ^ 2 / ((m : ℝ) - 1)) := by
  obtain ⟨c, U, hc, hU, rfl⟩ := hM
  obtain ⟨V, hVV, hVVt⟩ := exists_ortho_proj_complement_ones hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  let s : ℝ := √((m : ℝ) / ((m : ℝ) - 1))
  have hs_sq : s ^ 2 = (m : ℝ) / ((m : ℝ) - 1) := Real.sq_sqrt (div_nonneg hm_pos.le hm1_pos.le)
  let Φ : Matrix (Fin (m - 1)) (Fin m) ℝ := (c * s) • Vᵀ
  have hΦtΦ : Φᵀ * Φ = (c ^ 2 * ((m : ℝ) / ((m : ℝ) - 1))) •
      ((1 : Matrix (Fin m) (Fin m) ℝ) - (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
    simp only [Φ, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq, mul_pow, hs_sq, hVVt]
  refine ⟨c, Φ, U * V, hc, ?_, ?_, ?_, ?_⟩
  · calc (U * V)ᵀ * (U * V) = Vᵀ * (Uᵀ * U) * V := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hVV]
  · calc c • stdSimplexETF m * Uᵀ = (c • (s • (V * Vᵀ))) * Uᵀ := by
          rw [stdSimplexETF_def, ← hVVt]
      _ = Φᵀ * (U * V)ᵀ := by
          simp only [Φ, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_mul,
            Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  · calc Φᵀ * Φ = c ^ 2 • (stdSimplexETF m * (stdSimplexETF m)ᵀ) := by
          rw [hΦtΦ, stdSimplexETF_mul_transpose hm, smul_smul]
      _ = c ^ 2 • (stdSimplexETF m * (Uᵀ * U) * (stdSimplexETF m)ᵀ) := by rw [hU, Matrix.mul_one]
      _ = (c • stdSimplexETF m * Uᵀ) * (c • stdSimplexETF m * Uᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.transpose_smul, smul_smul, Matrix.mul_assoc, sq]
  · have hA_pos : 0 < c ^ 2 * (m : ℝ) / ((m : ℝ) - 1) :=
      div_pos (mul_pos (sq_pos_of_pos hc) hm_pos) hm1_pos
    have hb_pos : 0 < c ^ 2 := sq_pos_of_pos hc
    have ha_nn : 0 ≤ c ^ 2 / ((m : ℝ) - 1) := div_nonneg hb_pos.le hm1_pos.le
    have htight : Φ * Φᴴ = (c ^ 2 * (m : ℝ) / ((m : ℝ) - 1)) •
        (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Φ, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← sq, mul_pow, hs_sq, hVV]; congr 1; ring
    have hinner (j k : Fin m) : ⟪Matrix.frameCol Φ j, Matrix.frameCol Φ k⟫_ℝ =
        if j = k then c ^ 2 else -(c ^ 2 / ((m : ℝ) - 1)) := by
      rw [Matrix.inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        hΦtΦ]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.allOnesMatrix_apply, smul_eq_mul]
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte]; field_simp
      · simp only [hjk, ↓reduceIte]; field_simp; ring
    refine ⟨⟨⟨⟨hA_pos, htight⟩, ⟨hb_pos, ha_nn, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩, ?_⟩,
      fun j k hjk ↦ ?_⟩
    · rw [← real_inner_self_eq_norm_sq, hinner j j, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · rw [hinner j k, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg ha_nn]
    · simp only [Fintype.card_fin]; omega
    · rw [hinner j k, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]; simp

/-- Backward bridge from `Matrix.IsRegularSimplexETF`: when `2 ≤ m ≤ d`, `Φ` is a regular
simplex ETF in `Matrix (Fin (m - 1)) (Fin m) ℝ`, and `Qᵀ * Q = 1`, `Φᵀ * Qᵀ` is a general
simplex ETF. -/
theorem isGeneralSimplexETF_of_isRegularSimplexETF {m d : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    {A b a : ℝ} {Φ : Matrix (Fin (m - 1)) (Fin m) ℝ}
    (hΦ : Matrix.IsRegularSimplexETF Φ A b a)
    {Q : Matrix (Fin d) (Fin (m - 1)) ℝ} (hQ : Qᵀ * Q = 1) : IsGeneralSimplexETF (Φᵀ * Qᵀ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have : Nonempty (Fin (m - 1)) := ⟨⟨0, by omega⟩⟩
  have hsum_col : ∑ j : Fin m, Matrix.frameCol Φ j = 0 := hΦ.sum_frameCol_eq_zero
  have ha_eq : a = b / ((m : ℝ) - 1) := by
    have hsq := hΦ.1.1.coherence_sq_eq (by simp; omega)
    simp only [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hsq
    have hsq' : a ^ 2 = (b / ((m : ℝ) - 1)) ^ 2 := by rw [hsq]; field_simp; ring
    exact (sq_eq_sq₀ hΦ.1.1.2.coherence_nonneg
      (div_nonneg hΦ.1.1.2.sq_norm_pos.le hm1_pos.le)).mp hsq'
  have htr := hΦ.1.1.card_mul_bound_eq_card_mul_sq_norm
  simp only [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at htr
  have hA_pos : 0 < A := hΦ.1.1.1.1
  have hb_pos : 0 < b := hΦ.1.1.2.sq_norm_pos
  have hAb : A = b * ((m : ℝ) / ((m : ℝ) - 1)) := by
    rw [eq_div_of_mul_eq hm1_ne (by linarith : A * ((m : ℝ) - 1) = m * b)]; ring
  let V₀ : Matrix (Fin m) (Fin (m - 1)) ℝ := (√A)⁻¹ • Φᵀ
  have hV₀_gram : V₀ᵀ * V₀ = 1 := by
    have htight : Φ * Φᵀ = A • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΦ.1.1.1.2
    simp only [V₀, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, htight]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hA_pos.le, inv_mul_cancel₀ hA_pos.ne', one_smul]
  have hV₀_proj : V₀ * V₀ᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) -
      (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m) := by
    have hgram : Φᵀ * Φ = A • ((1 : Matrix (Fin m) (Fin m) ℝ) -
        (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m)) := by
      ext j k
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial Φ,
        ← Matrix.inner_frameCol_eq_conjTranspose_mul]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.allOnesMatrix_apply, smul_eq_mul]
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte]; rw [real_inner_self_eq_norm_sq, hΦ.1.1.2.norm_frameCol_sq k,
          hAb]; field_simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, hΦ.inner_frameCol_of_ne hjk]
        simp only [RCLike.ofReal_real_eq_id, id_eq, ha_eq, hAb]; field_simp; ring
    simp only [V₀, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hgram]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hA_pos.le, inv_mul_cancel₀ hA_pos.ne', one_smul]
  have hV₀_ones : V₀ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext j
    have hj : (Φ *ᵥ (fun _ ↦ (1 : ℝ))) j = 0 := by
      have hsum_j := congrArg (fun v : EuclideanSpace ℝ (Fin (m - 1)) ↦ v j) hsum_col
      simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.frameCol_apply] at hsum_j
      simpa [Matrix.mulVec, dotProduct] using hsum_j
    simp only [V₀, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, hj, mul_zero, Pi.zero_apply]
  have hQt_H : Qᵀ * Qᵀᴴ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  obtain ⟨Q_ext, hQ_ext, hQ_sub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq
    Qᵀ (Fin.castLE_injective (by omega : m - 1 ≤ d)) hQt_H
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQ_ext
  let Q_m : Matrix (Fin d) (Fin m) ℝ := (Q_ext.submatrix (Fin.castLE hmd) id)ᵀ
  have hQ_m : Q_mᵀ * Q_m = 1 := by
    ext j k; simpa [Q_m, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrFun (congrFun hQ_ext (Fin.castLE hmd j)) (Fin.castLE hmd k)
  let V_full : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i k ↦ if hk : k.1 < m - 1 then V₀ i ⟨k.1, hk⟩ else (√(m : ℝ))⁻¹
  have hV_full : V_fullᵀ * V_full = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha : a.1 < m - 1 <;> by_cases hb : b.1 < m - 1
    · simpa [V_full, ha, hb, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
        congrFun (congrFun hV₀_gram ⟨a.1, ha⟩) ⟨b.1, hb⟩
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp only [V_full, Matrix.transpose_apply, Matrix.of_apply, ha, ↓reduceDIte, hb, hne,
        ↓reduceIte, ← Finset.sum_mul]
      have h0 : ∑ i : Fin m, V₀ i ⟨a.1, ha⟩ = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hV₀_ones ⟨a.1, ha⟩
      simp [h0]
    · have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
      simp only [V_full, Matrix.transpose_apply, Matrix.of_apply, ha, ↓reduceDIte, hb, hne,
        ↓reduceIte, ← Finset.mul_sum]
      have h0 : ∑ i : Fin m, V₀ i ⟨b.1, hb⟩ = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hV₀_ones ⟨b.1, hb⟩
      simp [h0]
    · have heq : a = b := Fin.ext (by omega)
      simp only [V_full, Matrix.transpose_apply, Matrix.of_apply, ↓reduceDIte, hb, heq, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_inv, Real.mul_self_sqrt hm_pos.le, mul_inv_cancel₀ hm_ne]
  let U : Matrix (Fin d) (Fin m) ℝ := Q_m * V_fullᵀ
  refine ⟨√b, U, Real.sqrt_pos.mpr hb_pos, ?_, ?_⟩
  · calc Uᵀ * U = V_full * (Q_mᵀ * Q_m) * V_fullᵀ := by simp [U, Matrix.mul_assoc]
      _ = 1 := by rw [hQ_m, Matrix.mul_one, mul_eq_one_comm.mp hV_full]
  · have hV₀_Vfull : V₀ᵀ * V_full * Q_mᵀ = Qᵀ := by
      ext j r
      have hrow (k : Fin m) : (V₀ᵀ * V_full) j k =
          if hk : k.1 < m - 1 then (if j = ⟨k.1, hk⟩ then 1 else 0) else 0 := by
        rw [Matrix.mul_apply]; by_cases hk : k.1 < m - 1
        · simpa [V_full, hk, Matrix.mul_apply, Matrix.one_apply] using
            congrFun (congrFun hV₀_gram j) ⟨k.1, hk⟩
        · simp only [V_full, Matrix.transpose_apply, Matrix.of_apply, hk, ↓reduceDIte,
            ← Finset.sum_mul]
          have h0 : ∑ i : Fin m, V₀ i j = 0 := by
            simpa [Matrix.mulVec, dotProduct] using congrFun hV₀_ones j
          simp [h0]
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, by omega⟩]
      · have hcol : Q_m r ⟨j.1, by omega⟩ = Q r j := by
          simpa [Q_m, Fin.castLE] using congrFun (congrFun hQ_sub j) r
        simp [hrow ⟨j.1, by omega⟩, j.2, hcol]
      · intro k _ hk; rw [hrow k]; by_cases hlt : k.1 < m - 1
        · have hne : j ≠ ⟨k.1, hlt⟩ := fun h ↦ hk (Fin.ext (congrArg Fin.val h).symm)
          simp [hlt, hne]
        · simp [hlt]
      · simp
    have hsc : √b * √((m : ℝ) / ((m : ℝ) - 1)) = √A := by rw [← Real.sqrt_mul hb_pos.le, ← hAb]
    calc Φᵀ * Qᵀ = √A • (V₀ * Qᵀ) := by
          simp [V₀, smul_smul, (Real.sqrt_pos.mpr hA_pos).ne']
      _ = √A • (V₀ * (V₀ᵀ * V_full * Q_mᵀ)) := by rw [hV₀_Vfull]
      _ = √b • stdSimplexETF m * Uᵀ := by
        simp only [stdSimplexETF_def, U, Matrix.transpose_mul, Matrix.transpose_transpose,
          ← hV₀_proj, Matrix.smul_mul, smul_smul, hsc, Matrix.mul_assoc]

/-- Equivalence between `IsGeneralSimplexETF` and factorization through
`Matrix.IsRegularSimplexETF` when `2 ≤ m ≤ d`. -/
theorem isGeneralSimplexETF_iff_exists_isRegularSimplexETF {m d : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    {M : Matrix (Fin m) (Fin d) ℝ} :
    IsGeneralSimplexETF M ↔
      ∃ (A b a : ℝ) (Φ : Matrix (Fin (m - 1)) (Fin m) ℝ) (Q : Matrix (Fin d) (Fin (m - 1)) ℝ),
        Qᵀ * Q = 1 ∧ M = Φᵀ * Qᵀ ∧ Matrix.IsRegularSimplexETF Φ A b a := by
  refine ⟨fun hM ↦ ?_, fun ⟨_, _, _, Φ, Q, hQ, hMQ, hΦ⟩ ↦ ?_⟩
  · obtain ⟨_, Φ, Q, _, hQ, hMQ, _, hΦ⟩ := hM.exists_isRegularSimplexETF hm
    exact ⟨_, _, _, Φ, Q, hQ, hMQ, hΦ⟩
  · exact hMQ ▸ isGeneralSimplexETF_of_isRegularSimplexETF hm hmd hΦ hQ

end SimplexETF

section Witnesses

/-- Non-vacuity witnesses for `stdSimplexETF 3` and `stdSimplexETF 2`, plus regular ETF
realization and zero-matrix separation. -/
theorem simplexETF_witnesses :
    IsGeneralSimplexETF (stdSimplexETF 3) ∧ IsGeneralSimplexETF (stdSimplexETF 2) ∧
      stdSimplexETF 3 * (stdSimplexETF 3)ᵀ = (3 / 2 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (3 : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin 3) (Fin 3)) ∧
      (∃ Φ : Matrix (Fin 2) (Fin 3) ℝ, Matrix.IsRegularSimplexETF Φ (3 / 2) 1 (1 / 2) ∧
        Φᵀ * Φ = stdSimplexETF 3 * (stdSimplexETF 3)ᵀ) ∧
      ¬ IsGeneralSimplexETF (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨isGeneralSimplexETF_stdSimplexETF 3, isGeneralSimplexETF_stdSimplexETF 2, ?_, ?_, ?_⟩
  · have h := stdSimplexETF_mul_transpose (m := 3) (by omega); norm_num at h ⊢; exact h
  · obtain ⟨c, Φ, _, hc, _, _, hgram, hreg⟩ :=
      (isGeneralSimplexETF_stdSimplexETF 3).exists_isRegularSimplexETF (m := 3) (by omega)
    have hc_one : c = 1 := by
      have h1 := congrFun (congrFun hgram 0) 0
      have h2 : (stdSimplexETF 3 * (stdSimplexETF 3)ᵀ) 0 0 = 1 := by
        rw [stdSimplexETF_mul_transpose (by omega)]; simp; norm_num
      have h3 : (Φᵀ * Φ) 0 0 = c ^ 2 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial Φ,
          ← Matrix.inner_frameCol_eq_conjTranspose_mul, real_inner_self_eq_norm_sq,
          hreg.1.1.2.norm_frameCol_sq 0]
      nlinarith
    subst hc_one; refine ⟨Φ, ?_, hgram⟩
    convert hreg using 1 <;> norm_num
  · intro h; obtain ⟨c, hc, hgram⟩ := h.mul_transpose_eq (by omega)
    have h00 := congrFun (congrFun hgram 0) 0; norm_num at h00; nlinarith [sq_pos_of_pos hc]


end Witnesses

end Papers.arxiv_2605_12756
