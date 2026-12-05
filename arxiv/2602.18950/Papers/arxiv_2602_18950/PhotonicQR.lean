module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Maly, Korbinian Neuner, Samarth
   Vadia, "Efficient computation of the singular value decomposition with linear photonic
   circuits", arXiv:2602.18950 (v2), https://arxiv.org/abs/2602.18950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18950.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import TauCeti.Analysis.Matrix.Triangular

/-!
# Reck-Diagonal Givens and Photonics-Optimized QR Decompositions

This module formalizes the general-angle Reck-diagonal Givens QR decomposition of Section 2.1,
Reck's orthogonal matrix decomposition and MZI stage count bridge from Section 1, and the
tangent-parameterized photonics-optimized QR decomposition (Algorithm 5) of Maly, Neuner, and
Vadia (`arXiv:2602.18950v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18950.givensAngleAnnihilate`,
  `Papers.arxiv_2602_18950.givensQRDecomposition`,
  `Papers.arxiv_2602_18950.givensQRDecomposition_spec`: unconditional general-angle
  Reck-diagonal Givens QR decomposition using `givensRot` and `ocPassTranspose`.
* `Papers.arxiv_2602_18950.eq_one_of_mem_orthogonalGroup_of_isUpperTriangular`,
  `Papers.arxiv_2602_18950.givensQRDecomposition_of_mem_orthogonalGroup`,
  `Papers.arxiv_2602_18950.reckGivensStageCount_eq`: Reck's orthogonal matrix decomposition
  (`R = 1` and `Q = U` for `U ∈ O(m)`) and total planar Givens rotation count
  `∑ k < m - 1, (m - 1 - k) = reckClementsMZICount m = m(m - 1)/2`.
* `Papers.arxiv_2602_18950.photonicBottomUpD`, `Papers.arxiv_2602_18950.photonicRatio`,
  `Papers.arxiv_2602_18950.PhotonicValidPivotsVec`,
  `Papers.arxiv_2602_18950.ocDescendingDiag_mulVec_photonicRatio`: reusable single-diagonal
  optical-chip tangent-ratio elimination API.
* `Papers.arxiv_2602_18950.algPhotonicQR`, `Papers.arxiv_2602_18950.PhotonicQRValidPivots`,
  `Papers.arxiv_2602_18950.algPhotonicQR_Q_mem_orthogonalGroup`,
  `Papers.arxiv_2602_18950.algPhotonicQR_mul`,
  `Papers.arxiv_2602_18950.algPhotonicQR_R_isUpperTrapezoidal`,
  `Papers.arxiv_2602_18950.photonicQRValidPivots_fin_two_example`: photonics-optimized
  tangent-ratio QR decomposition and its non-vacuous verification on a concrete non-diagonal matrix.

## Source correspondence

* `main.tex` (`arXiv:2602.18950v2`):
  - Section 1 & Section 1.2 (lines 236, 272–276):
    `eq_one_of_mem_orthogonalGroup_of_isUpperTriangular`,
    `givensQRDecomposition_of_mem_orthogonalGroup`, `reckGivensStageCount_eq`.
  - Section 2.1 (lines 396–407): `givensAngleAnnihilate`, `givensQRDecomposition`,
    `givensQRDecomposition_spec`.
  - Appendix B, Algorithm 5 (lines 948–975): `photonicBottomUpD`, `photonicRatio`,
    `PhotonicValidPivotsVec`, `ocDescendingDiag_mulVec_photonicRatio`, `algPhotonicQR`,
    `PhotonicQRValidPivots`, `algPhotonicQR_Q_mem_orthogonalGroup`, `algPhotonicQR_mul`,
    `algPhotonicQR_R_isUpperTrapezoidal`, `photonicQRValidPivots_fin_two_example`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2602_18950

/-! ### 1. General-Angle Reck-Diagonal Givens QR Decomposition -/

/-- Exact rotation angle `θ : ℝ` such that `givensRot n i j θ` annihilates coordinate `j` (`b`)
into nonnegative `√(a² + b²)` at coordinate `i` (`a`). -/
noncomputable def givensAngleAnnihilate (a b : ℝ) : ℝ :=
  if 0 ≤ -Matrix.givensSin a b then Real.arccos (Matrix.givensCos a b)
  else -Real.arccos (Matrix.givensCos a b)

private lemma cos_sin_givensAngleAnnihilate (a b : ℝ) :
    Real.cos (givensAngleAnnihilate a b) = Matrix.givensCos a b ∧
      -Real.sin (givensAngleAnnihilate a b) = Matrix.givensSin a b := by
  set c := Matrix.givensCos a b
  set s := Matrix.givensSin a b
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using Matrix.norm_sq_givensCos_add_norm_sq_givensSin a b
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg (c + 1), sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg s]
  have hsin : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  unfold givensAngleAnnihilate
  split_ifs with hs
  · refine ⟨Real.cos_arccos hc1 hc2, ?_⟩
    rw [hsin, abs_of_nonpos (by linarith), neg_neg]
  · refine ⟨by rw [Real.cos_neg, Real.cos_arccos hc1 hc2], ?_⟩
    rw [Real.sin_neg, neg_neg, hsin, abs_of_nonneg (by linarith)]

/-- Planar Givens rotation `givensRot m i j (givensAngleAnnihilate a b)` equals
`Matrix.givensMatrix i j (Matrix.givensCos a b) (Matrix.givensSin a b)`. -/
theorem givensRot_givensAngleAnnihilate_eq (m : ℕ) (i j : Fin m) (a b : ℝ) :
    givensRot m i j (givensAngleAnnihilate a b) =
      Matrix.givensMatrix i j (Matrix.givensCos a b) (Matrix.givensSin a b) := by
  rcases cos_sin_givensAngleAnnihilate a b with ⟨hc, hs⟩
  rw [givensRot_def, hc, hs]

private lemma givensRot_annihilate_apply {m : ℕ} {i j : Fin m} (hij : i ≠ j) (x : Fin m → ℝ)
    (l : Fin m) :
    (givensRot m i j (givensAngleAnnihilate (x i) (x j)) *ᵥ x) l =
      if l = i then Real.sqrt (x i ^ 2 + x j ^ 2)
      else if l = j then 0
      else x l := by
  rw [givensRot_givensAngleAnnihilate_eq, Matrix.mulVec, dotProduct]
  have hnsq : ‖x i‖ ^ 2 + ‖x j‖ ^ 2 = x i ^ 2 + x j ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  by_cases hli : l = i
  · subst hli
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ p ∈ (Finset.univ.erase l).erase j,
        Matrix.givensMatrix l j (Matrix.givensCos (x l) (x j))
          (Matrix.givensSin (x l) (x j)) l p * x p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpj : p ≠ j := (Finset.mem_erase.mp hp).1
      have hpl : p ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      rw [Matrix.givensMatrix_apply_of_ne_col hpl hpj,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpl, zero_mul]
    rw [hrest, add_zero, Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hij,
      Matrix.givensCos_mul_add_givensSin_mul, hnsq]
    simp
  · by_cases hlj : l = j
    · subst hlj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ l⟩)]
      have hrest : ∑ p ∈ (Finset.univ.erase i).erase l,
          Matrix.givensMatrix i l (Matrix.givensCos (x i) (x l))
            (Matrix.givensSin (x i) (x l)) l p * x p = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpl : p ≠ l := (Finset.mem_erase.mp hp).1
        have hpi : p ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        rw [Matrix.givensMatrix_apply_of_ne_col hpi hpl,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpl, zero_mul]
      rw [hrest, add_zero, Matrix.givensMatrix_apply_qp hij, Matrix.givensMatrix_apply_qq hij]
      have hann := Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (x i) (x l)
      simpa [hli] using hann
    · rw [Finset.sum_eq_single l]
      · rw [Matrix.givensMatrix_apply_of_ne_row hli hlj,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
        simp [hli, hlj]
      · intro p _ hpl
        rw [Matrix.givensMatrix_apply_of_ne_row hli hlj,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpl, zero_mul]
      · intro h; exact absurd (Finset.mem_univ l) h

/-- Bottom-up cascade of `cnt` adjacent Givens rotations
`G_{k, k+1}(θ_{k+1}) ⋯ G_{k+cnt-1, k+cnt}(θ_{k+cnt})` zeroing entries `k + 1 .. k + cnt` in
column `c`. -/
private noncomputable def givensBottomUpCol {m n : ℕ} (k : ℕ) (c : Fin n) :
    ℕ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ
  | 0, B => (1, B)
  | cnt + 1, B =>
      if h : k + cnt + 1 < m then
        let i : Fin m := ⟨k + cnt, Nat.lt_of_succ_lt h⟩
        let j : Fin m := ⟨k + cnt + 1, h⟩
        let G := givensRot m i j (givensAngleAnnihilate (B i c) (B j c))
        let rest := givensBottomUpCol k c cnt (G * B)
        (rest.1 * G, rest.2)
      else givensBottomUpCol k c cnt B

private lemma givensBottomUpCol_props {m n : ℕ} (k : ℕ) (c : Fin n) (cnt : ℕ) (hkm : k + cnt < m)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (hbelow : ∀ i : Fin m, k + cnt < (i : ℕ) → B i c = 0)
    (hprev_cols : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (j : ℕ) < (i : ℕ) → B i j = 0)
    (hprev_diag : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (i : ℕ) = (j : ℕ) → 0 ≤ B i j) :
    let res := givensBottomUpCol k c cnt B
    res.1 ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      res.2 = res.1 * B ∧
      (∀ i : Fin m, k < (i : ℕ) → res.2 i c = 0) ∧
      (0 < cnt → 0 ≤ res.2 ⟨k, lt_of_le_of_lt (Nat.le_add_right k cnt) hkm⟩ c) ∧
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (j : ℕ) < (i : ℕ) → res.2 i j = 0) ∧
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (i : ℕ) = (j : ℕ) → 0 ≤ res.2 i j) := by
  induction cnt generalizing B with
  | zero =>
    refine ⟨Submonoid.one_mem _, (Matrix.one_mul B).symm, fun i hi ↦ hbelow i (by omega),
      fun h ↦ absurd h (lt_irrefl 0), hprev_cols, hprev_diag⟩
  | succ cnt ih =>
    have hkm' : k + cnt + 1 < m := by omega
    have hstep_eq : givensBottomUpCol k c (cnt + 1) B =
        let i₀ : Fin m := ⟨k + cnt, Nat.lt_of_succ_lt hkm'⟩
        let j₀ : Fin m := ⟨k + cnt + 1, hkm'⟩
        let G := givensRot m i₀ j₀ (givensAngleAnnihilate (B i₀ c) (B j₀ c))
        let rest := givensBottomUpCol k c cnt (G * B)
        (rest.1 * G, rest.2) := by
      simp [givensBottomUpCol, hkm']
    rw [hstep_eq]
    dsimp only
    set i₀ : Fin m := ⟨k + cnt, Nat.lt_of_succ_lt hkm'⟩
    set j₀ : Fin m := ⟨k + cnt + 1, hkm'⟩
    have hij₀ : i₀ ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀, j₀] at this; omega
    set G := givensRot m i₀ j₀ (givensAngleAnnihilate (B i₀ c) (B j₀ c))
    have hG_orth : G ∈ Matrix.orthogonalGroup (Fin m) ℝ := givensRot_mem_orthogonalGroup hij₀ _
    have hGB_col : ∀ l : Fin m, (G * B) l c =
        if l = i₀ then Real.sqrt (B i₀ c ^ 2 + B j₀ c ^ 2)
        else if l = j₀ then 0 else B l c := fun l ↦
      givensRot_annihilate_apply hij₀ (fun p ↦ B p c) l
    have hbelow' : ∀ i : Fin m, k + cnt < (i : ℕ) → (G * B) i c = 0 := by
      intro i hi
      rw [hGB_col i]
      have hne_i₀ : i ≠ i₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀] at this; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_i₀]
      split_ifs with hij
      · rfl
      · have hgt : k + (cnt + 1) < (i : ℕ) := by
          have hne_val : (i : ℕ) ≠ k + cnt + 1 := fun hv ↦ hij (Fin.ext hv)
          omega
        exact hbelow i hgt
    have hprev_unchanged : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < k →
        ((j : ℕ) < (i : ℕ) → (G * B) i j = 0) ∧
        ((i : ℕ) = (j : ℕ) → 0 ≤ (G * B) i j) := by
      intro i j hj
      refine ⟨fun hji ↦ ?_, fun hij ↦ ?_⟩
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : (j : ℕ) < (p : ℕ)
        · rw [hprev_cols p j hj hp, mul_zero]
        · have hpi₀ : p ≠ i₀ := by intro h; subst h; dsimp [i₀] at hp; omega
          have hpj₀ : p ≠ j₀ := by intro h; subst h; dsimp [j₀] at hp; omega
          have hip : i ≠ p := by intro h; subst h; omega
          dsimp only [G]
          rw [givensRot_apply_of_ne_col hpi₀ hpj₀, ite_eq_right_iff.mpr fun h ↦ absurd h hip,
            zero_mul]
      · have hii₀ : i ≠ i₀ := by intro h; subst h; dsimp [i₀] at hij; omega
        have hij₀' : i ≠ j₀ := by intro h; subst h; dsimp [j₀] at hij; omega
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · dsimp only [G]
          rw [givensRot_apply_of_ne_row hii₀ hij₀', ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            one_mul]
          exact hprev_diag i j hj hij
        · intro p _ hpi
          dsimp only [G]
          rw [givensRot_apply_of_ne_row hii₀ hij₀',
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpi, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
    rcases ih (Nat.lt_of_succ_lt hkm') (G * B) hbelow'
        (fun i j hj ↦ (hprev_unchanged i j hj).1)
        (fun i j hj ↦ (hprev_unchanged i j hj).2) with
      ⟨hR_orth, hR_mul, hR_zero, hR_nonneg, hR_cols, hR_diag⟩
    refine ⟨Submonoid.mul_mem _ hR_orth hG_orth, ?_, hR_zero, fun _ ↦ ?_, hR_cols, hR_diag⟩
    · rw [hR_mul, Matrix.mul_assoc]
    · by_cases hcnt : cnt = 0
      · subst hcnt
        change 0 ≤ (G * B) ⟨k, lt_of_le_of_lt (Nat.le_add_right k 1) hkm⟩ c
        have hi_eq : (⟨k, lt_of_le_of_lt (Nat.le_add_right k 1) hkm⟩ : Fin m) = i₀ :=
          Fin.ext (Nat.add_zero k).symm
        rw [hi_eq, hGB_col i₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact Real.sqrt_nonneg _
      · exact hR_nonneg (Nat.pos_of_ne_zero hcnt)

/-- Intermediate pair `(A^{(k)}, Q^{(k)})` of general-angle Reck-diagonal Givens QR, updating
`Q^{(k+1)} = ((C_k * (Q^{(k)})ᵀ))ᵀ` via `ocPassTranspose`. -/
noncomputable def givensQRState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ
  | 0 => (A, 1)
  | k + 1 =>
      let st := givensQRState A k
      if hk : k < min m n then
        if _hm : k + 1 < m then
          let step := givensBottomUpCol k ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩
            (m - 1 - k) st.1
          (step.2, (step.1 * st.2ᵀ)ᵀ)
        else
          if st.1 ⟨k, lt_of_lt_of_le hk (min_le_left m n)⟩
              ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩ < 0 then
            let D : Matrix (Fin m) (Fin m) ℝ :=
              Matrix.diagonal fun i : Fin m ↦ if (i : ℕ) = k then -1 else 1
            (D * st.1, (D * st.2ᵀ)ᵀ)
          else st
      else st

/-- General-angle Reck-diagonal Givens QR decomposition `(Q, R)` of `A`. -/
noncomputable def givensQRDecomposition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let st := givensQRState A (min m n)
  (st.2, st.1)

/-- Definitional formula for `givensQRDecomposition`. -/
theorem givensQRDecomposition_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    givensQRDecomposition A = ((givensQRState A (min m n)).2, (givensQRState A (min m n)).1) := by
  rfl

/-- Unconditional correctness of the general-angle Reck-diagonal Givens QR decomposition: for every
`A : Matrix (Fin m) (Fin n) ℝ`, `Q ∈ O(m)`, `R` is upper trapezoidal with nonnegative diagonal, and
`Q * R = A`. -/
theorem givensQRDecomposition_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (givensQRDecomposition A).1 ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (givensQRDecomposition A).2.IsUpperTrapezoidal ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ (givensQRDecomposition A).2 i j) ∧
      (givensQRDecomposition A).1 * (givensQRDecomposition A).2 = A := by
  suffices hinv : ∀ k ≤ min m n,
      let st := givensQRState A k
      st.2 ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
        st.2 * st.1 = A ∧
        (∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (j : ℕ) < (i : ℕ) → st.1 i j = 0) ∧
        (∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (i : ℕ) = (j : ℕ) → 0 ≤ st.1 i j) by
    rcases hinv (min m n) (le_refl _) with ⟨hQ, hmul, htrap, hdiag⟩
    refine ⟨hQ, Matrix.isUpperTrapezoidal_iff.mpr fun i j hji ↦
      htrap i j (lt_min (lt_trans hji i.2) j.2) hji,
      fun i j hij ↦ hdiag i j (lt_min (hij ▸ i.2) j.2) hij, hmul⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨Submonoid.one_mem _, Matrix.one_mul A, ?_, ?_⟩ <;> intro i j hj <;> omega
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hQ, hmul, htrap, hdiag⟩
    have hklt : k < min m n := hk
    simp only [givensQRState, hklt, ↓reduceDIte]
    by_cases hm : k + 1 < m
    · simp only [hm, ↓reduceDIte]
      set B := (givensQRState A k).1
      set Q := (givensQRState A k).2
      have hcnt_lt : k + (m - 1 - k) < m := by omega
      have hbelow : ∀ i : Fin m, k + (m - 1 - k) < (i : ℕ) →
          B i ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩ = 0 := fun i hi ↦ by omega
      rcases givensBottomUpCol_props k ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩
          (m - 1 - k) hcnt_lt B hbelow htrap hdiag with
        ⟨hC_orth, hC_mul, hC_zero, hC_nonneg, hC_cols, hC_diag⟩
      set C := (givensBottomUpCol k ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩ (m - 1 - k) B).1
      rw [ocPassTranspose C Q]
      have hCt_orth : Cᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC_orth
      have hCtC : Cᵀ * C = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC_orth
      refine ⟨Submonoid.mul_mem _ hQ hCt_orth, ?_, ?_, ?_⟩
      · rw [hC_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ, hCtC, Matrix.one_mul, hmul]
      · intro i j hj hji
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
        · exact hC_cols i j hjlt hji
        · have hj_fin : j = ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩ := Fin.ext hjeq
          subst hj_fin; exact hC_zero i (by omega)
      · intro i j hj hij
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
        · exact hC_diag i j hjlt hij
        · have hj_fin : j = ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩ := Fin.ext hjeq
          have hi_fin : i = ⟨k, lt_of_le_of_lt (Nat.le_add_right k (m - 1 - k)) hcnt_lt⟩ :=
            Fin.ext (hij.trans hjeq)
          subst hj_fin; subst hi_fin
          exact hC_nonneg (by omega)
    · simp only [hm, ↓reduceDIte]
      set B := (givensQRState A k).1
      set Q := (givensQRState A k).2
      have hkm_eq : m = k + 1 := by omega
      split_ifs with hneg
      · set D : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.diagonal fun i : Fin m ↦ if (i : ℕ) = k then -1 else 1
        have hDT : Dᵀ = D := Matrix.diagonal_transpose _
        have hDD : D * D = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one (n := Fin m) (α := ℝ) with i
          split_ifs <;> norm_num
        have hD_orth : D ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, hDT, hDD]
        rw [ocPassTranspose D Q, hDT]
        refine ⟨Submonoid.mul_mem _ hQ hD_orth, ?_, ?_, ?_⟩
        · dsimp only
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD, Matrix.one_mul, hmul]
        · intro i j hj hji
          dsimp only
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
          · rw [Matrix.diagonal_mul]
            simp [htrap i j hjlt hji]
          · omega
        · intro i j hj hij
          dsimp only
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
          · rw [Matrix.diagonal_mul]
            have hik : (i : ℕ) ≠ k := by omega
            simp [hik, hdiag i j hjlt hij]
          · rw [Matrix.diagonal_mul]
            have hi_eq : i = ⟨k, lt_of_lt_of_le hklt (min_le_left m n)⟩ :=
              Fin.ext (hij.trans hjeq)
            have hj_eq : j = ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩ := Fin.ext hjeq
            subst hi_eq; subst hj_eq
            simp; linarith
      · refine ⟨hQ, hmul, ?_, ?_⟩
        · intro i j hj hji
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
          · exact htrap i j hjlt hji
          · omega
        · intro i j hj hij
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
          · exact hdiag i j hjlt hij
          · have hi_eq : i = ⟨k, lt_of_lt_of_le hklt (min_le_left m n)⟩ :=
              Fin.ext (hij.trans hjeq)
            have hj_eq : j = ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩ := Fin.ext hjeq
            subst hi_eq; subst hj_eq
            linarith

/-- Any real orthogonal upper-trapezoidal square matrix with nonnegative diagonal entries is the
identity matrix. -/
theorem eq_one_of_mem_orthogonalGroup_of_isUpperTriangular {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hR_tri : R.IsUpperTrapezoidal)
    (hR_diag : ∀ i : Fin m, 0 ≤ R i i) : R = 1 := by
  have hR_ut : R.IsUpperTriangular :=
    Matrix.isUpperTrapezoidal_iff_isUpperTriangular.mp hR_tri
  have hRRt : R * Rᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hR
  have hdet_sq : R.det * R.det = 1 := by
    calc R.det * R.det = R.det * Rᵀ.det := by rw [Matrix.det_transpose]
      _ = (R * Rᵀ).det := (Matrix.det_mul R Rᵀ).symm
      _ = 1 := by rw [hRRt, Matrix.det_one]
  have hdet_ne : R.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_sq
    exact zero_ne_one hdet_sq
  rw [Matrix.det_of_isUpperTriangular hR_ut] at hdet_ne
  have hR_pos : ∀ i : Fin m, 0 < R i i := fun i ↦
    lt_of_le_of_ne (hR_diag i)
      ((Finset.prod_ne_zero_iff.mp hdet_ne) i (Finset.mem_univ i)).symm
  exact hR_ut.eq_one_of_mem_unitaryGroup hR hR_pos

/-- For any orthogonal matrix `U ∈ Matrix.orthogonalGroup (Fin m) ℝ`, the general-angle
Reck-diagonal Givens QR decomposition produces `R = 1` and `Q = U`. -/
theorem givensQRDecomposition_of_mem_orthogonalGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (givensQRDecomposition U).2 = 1 ∧ (givensQRDecomposition U).1 = U := by
  rcases givensQRDecomposition_spec U with ⟨hQ, hR_tri, hR_diag, hmul⟩
  set Q := (givensQRDecomposition U).1
  set R := (givensQRDecomposition U).2
  have hQt_orth : Qᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hR_eq : R = Qᵀ * U := by
    rw [← hmul, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    hR_eq ▸ Submonoid.mul_mem _ hQt_orth hU
  have hR_one : R = 1 :=
    eq_one_of_mem_orthogonalGroup_of_isUpperTriangular hR_orth hR_tri fun i ↦ hR_diag i i rfl
  refine ⟨hR_one, ?_⟩
  rw [← hmul, hR_one, Matrix.mul_one]

/-- Total number of planar Givens rotations applied across columns `k = 0 .. m - 2` in
`givensQRDecomposition` equals `reckClementsMZICount m` and `m * (m - 1) / 2`. -/
theorem reckGivensStageCount_eq (m : ℕ) :
    (∑ k ∈ Finset.range (m - 1), (m - 1 - k)) = reckClementsMZICount m ∧
      (∑ k ∈ Finset.range (m - 1), (m - 1 - k)) = m * (m - 1) / 2 := by
  have hcount : ∀ n : ℕ, (∑ k ∈ Finset.range n, (n - k)) = reckClementsMZICount (n + 1) := by
    intro n
    rw [reckClementsMZICount_def]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.reduceSubDiff, tsub_zero, ih]
      rw [Finset.sum_range_succ (fun k ↦ k) (n + 1)]
  have hmain : (∑ k ∈ Finset.range (m - 1), (m - 1 - k)) = reckClementsMZICount m := by
    cases m with
    | zero => simp
    | succ n => simpa using hcount n
  exact ⟨hmain, hmain.trans (reckClementsMZICount_eq m)⟩

/-! ### 2. Photonics-Optimized Tangent-Ratio QR Decomposition -/

/-- Running bottom-up scalar `d` after `s` iterations from the bottom index `m - 1` on a vector
`x : Fin m → ℝ`. -/
noncomputable def photonicBottomUpD {m : ℕ} (x : Fin m → ℝ) : ℕ → ℝ
  | 0 => if hm : 0 < m then x ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ else 0
  | s + 1 =>
      if h : s + 1 < m then
        let d := photonicBottomUpD x s
        let piv := x ⟨m - 2 - s, by omega⟩
        let r := -d / piv
        (piv - r * d) / Real.sqrt (1 + r ^ 2)
      else photonicBottomUpD x s

/-- Tangent parameter `r_p = -d / x_p` programmed on adjacent optical channels `(p, p + 1)`
during the bottom-up photonic elimination of `x : Fin m → ℝ`. -/
noncomputable def photonicRatio {m : ℕ} (x : Fin m → ℝ) (p : ℕ) : ℝ :=
  if hp : p + 1 < m then
    -photonicBottomUpD x (m - 2 - p) / x ⟨p, Nat.lt_of_succ_lt hp⟩
  else 0

/-- Nonvanishing-pivot condition for bottom-up tangent-ratio elimination of `x : Fin m → ℝ` down
to index `k`: at every step `p ∈ [k, m - 2]`, if the running entry `d` at `p + 1` is nonzero,
then the pivot `x p` is nonzero. -/
def PhotonicValidPivotsVec {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : Prop :=
  ∀ p : ℕ, k ≤ p → (hp : p + 1 < m) →
    photonicBottomUpD x (m - 2 - p) ≠ 0 → x ⟨p, Nat.lt_of_succ_lt hp⟩ ≠ 0

theorem photonicValidPivotsVec_iff {m : ℕ} {x : Fin m → ℝ} {k : ℕ} :
    PhotonicValidPivotsVec x k ↔
      ∀ p : ℕ, k ≤ p → (hp : p + 1 < m) →
        photonicBottomUpD x (m - 2 - p) ≠ 0 → x ⟨p, Nat.lt_of_succ_lt hp⟩ ≠ 0 := by rfl

/-- Key optical-chip elimination theorem for `ocDescendingDiag` with `photonicRatio`: when
`PhotonicValidPivotsVec x k` holds (`k < m`), the single-diagonal Reck cascade
`ocDescendingDiag m k (fun t ↦ photonicRatio x (k + t)) (m - 1 - k)` leaves coordinates `< k`
unchanged, compresses coordinate `k` to `photonicBottomUpD x (m - 1 - k)`, and annihilates all
coordinates `> k`. -/
theorem ocDescendingDiag_mulVec_photonicRatio {m : ℕ} (x : Fin m → ℝ) {k : ℕ} (hkm : k < m)
    (hpiv : PhotonicValidPivotsVec x k) :
    let C := ocDescendingDiag m k (fun t ↦ photonicRatio x (k + t)) (m - 1 - k)
    (∀ i : Fin m, (i : ℕ) < k → (C *ᵥ x) i = x i) ∧
      (C *ᵥ x) ⟨k, hkm⟩ = photonicBottomUpD x (m - 1 - k) ∧
      (∀ i : Fin m, k < (i : ℕ) → (C *ᵥ x) i = 0) := by
  suffices htail : ∀ s : ℕ, (hs : s ≤ m - 1 - k) →
      let p0 := m - 1 - s
      let C_s := ocDescendingDiag m p0 (fun t ↦ photonicRatio x (p0 + t)) s
      (∀ i : Fin m, (i : ℕ) < p0 → (C_s *ᵥ x) i = x i) ∧
        (C_s *ᵥ x) ⟨p0, by omega⟩ = photonicBottomUpD x s ∧
        (∀ i : Fin m, p0 < (i : ℕ) → (C_s *ᵥ x) i = 0) by
    have hmain := htail (m - 1 - k) (le_refl _)
    have hp0 : m - 1 - (m - 1 - k) = k := by omega
    simpa only [hp0] using hmain
  have hshift : ∀ (p0 s : ℕ) (r : ℕ → ℝ) (hlt : p0 + s + 1 < m),
      ocDescendingDiag m p0 r (s + 1) =
        givensHat m ⟨p0, by omega⟩ ⟨p0 + 1, by omega⟩ (r 0) *
          ocDescendingDiag m (p0 + 1) (fun t ↦ r (t + 1)) s := by
    intro p0 s r hlt
    induction s with
    | zero =>
      have hlt0 : p0 + 0 + 1 < m := by omega
      rw [ocDescendingDiag_succ_of_lt hlt0, ocDescendingDiag_zero, Matrix.one_mul,
        ocDescendingDiag_zero, Matrix.mul_one]
      rfl
    | succ s ihs =>
      rw [ocDescendingDiag_succ_of_lt hlt, ihs (by omega), Matrix.mul_assoc]
      congr 1
      rw [ocDescendingDiag_succ_of_lt (by omega)]
      congr 2 <;> (apply Fin.ext; dsimp; omega)
  intro s hs
  induction s with
  | zero =>
    refine ⟨fun i _ ↦ by simp, ?_, fun i hi ↦ by omega⟩
    have hm : 0 < m := by omega
    simp only [ocDescendingDiag_zero, Matrix.one_mulVec, photonicBottomUpD, hm, ↓reduceDIte]
    rfl
  | succ s ih =>
    rcases ih (by omega) with ⟨hlt_prev, heq_prev, hgt_prev⟩
    dsimp at hlt_prev heq_prev hgt_prev ⊢
    set p0 := m - 1 - (s + 1)
    have hp0_succ_lt : p0 + 1 < m := by omega
    have hshift_inst := hshift p0 s (fun t ↦ photonicRatio x (p0 + t)) (by omega)
    have hp1 : p0 + 1 = m - 1 - s := by omega
    have hfun_eq : (fun t ↦ photonicRatio x (p0 + (t + 1))) =
        (fun t ↦ photonicRatio x (m - 1 - s + t)) := by
      ext t; congr 1; omega
    have hoc_eq : ocDescendingDiag m (p0 + 1) (fun t ↦ photonicRatio x (p0 + (t + 1))) s =
        ocDescendingDiag m (m - 1 - s) (fun t ↦ photonicRatio x (m - 1 - s + t)) s := by
      rw [hp1, hfun_eq]
    rw [hshift_inst, hoc_eq]
    set y := ocDescendingDiag m (m - 1 - s) (fun t ↦ photonicRatio x (m - 1 - s + t)) s *ᵥ x
    have hmulv : ∀ z : Fin m,
        ((givensHat m ⟨p0, by omega⟩ ⟨p0 + 1, by omega⟩ (photonicRatio x (p0 + 0)) *
          ocDescendingDiag m (m - 1 - s) (fun t ↦ photonicRatio x (m - 1 - s + t)) s) *ᵥ x) z =
        (givensHat m ⟨p0, by omega⟩ ⟨p0 + 1, by omega⟩ (photonicRatio x (p0 + 0)) *ᵥ y) z :=
      fun z ↦ by rw [← Matrix.mulVec_mulVec]
    set i₀ : Fin m := ⟨p0, by omega⟩
    set j₀ : Fin m := ⟨p0 + 1, hp0_succ_lt⟩
    have hij₀ : i₀ ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀, j₀] at this; omega
    have hy_i₀ : y i₀ = x i₀ := hlt_prev i₀ (by dsimp [i₀]; omega)
    have hy_j₀ : y j₀ = photonicBottomUpD x s := by
      have hj_eq : j₀ = ⟨m - 1 - s, by omega⟩ := Fin.ext (by dsimp [j₀]; omega)
      rw [hj_eq, heq_prev]
    have hr_eq : photonicRatio x (p0 + 0) = -y j₀ / y i₀ := by
      simp only [Nat.add_zero, photonicRatio, hp0_succ_lt, ↓reduceDIte, hy_j₀, hy_i₀]
      have hidx : m - 2 - p0 = s := by omega
      rw [hidx]
    have hd_next : photonicBottomUpD x (s + 1) =
        (y i₀ - (-y j₀ / y i₀) * y j₀) / Real.sqrt (1 + (-y j₀ / y i₀) ^ 2) := by
      have hs1 : s + 1 < m := by omega
      simp only [photonicBottomUpD, hs1, ↓reduceDIte, hy_j₀, hy_i₀]
      have hidx : i₀ = ⟨m - 2 - s, by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      rw [hidx]
    refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · rw [hmulv]
      have hii₀ : i ≠ i₀ := by intro h; subst h; dsimp [i₀] at hi; omega
      have hij₀' : i ≠ j₀ := by intro h; subst h; dsimp [j₀] at hi; omega
      rw [givensHat_mulVec_apply hij₀, ite_eq_right_iff.mpr fun h ↦ absurd h hii₀,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij₀']
      exact hlt_prev i (by omega)
    · rw [hmulv, hr_eq, givensHat_mulVec_apply hij₀,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hd_next]
    · rw [hmulv]
      by_cases hij : i = j₀
      · subst hij
        rw [hr_eq]
        by_cases hyj0 : y j₀ = 0
        · rw [hyj0, neg_zero, zero_div, givensHat_zero hij₀, Matrix.one_mulVec, hyj0]
        · have hyi_nz : y i₀ ≠ 0 := by
            rw [hy_i₀]
            have hkp : k ≤ p0 := by omega
            have hds : photonicBottomUpD x (m - 2 - p0) ≠ 0 := by
              have hidx : m - 2 - p0 = s := by omega
              rwa [hidx, ← hy_j₀]
            exact hpiv p0 hkp hp0_succ_lt hds
          exact (givensHat_mulVec_annihilate hij₀ hyi_nz).1
      · have hii₀ : i ≠ i₀ := by intro h; subst h; dsimp [i₀] at hi; omega
        rw [givensHat_mulVec_apply hij₀, ite_eq_right_iff.mpr fun h ↦ absurd h hii₀,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        have hgt : m - 1 - s < (i : ℕ) := by
          have hne_val : (i : ℕ) ≠ p0 + 1 := fun hv ↦ hij (Fin.ext hv)
          omega
        exact hgt_prev i hgt

/-- Rows `< k` of `ocDescendingDiag m k r len * B` equal those of `B`. -/
theorem ocDescendingDiag_mul_apply_lt {m n k : ℕ} (r : ℕ → ℝ) (len : ℕ)
    (B : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} (hi : (i : ℕ) < k) (j : Fin n) :
    (ocDescendingDiag m k r len * B) i j = B i j := by
  induction len generalizing B with
  | zero => simp
  | succ len ih =>
    rw [ocDescendingDiag_succ]
    split_ifs with h
    · rw [Matrix.mul_assoc, ih]
      change (givensHat m ⟨k + len, Nat.lt_of_succ_lt h⟩ ⟨k + len + 1, h⟩ (r len) *ᵥ
        fun p ↦ B p j) i = B i j
      have hij : (⟨k + len, Nat.lt_of_succ_lt h⟩ : Fin m) ≠ ⟨k + len + 1, h⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hii₀ : i ≠ ⟨k + len, Nat.lt_of_succ_lt h⟩ := by
        intro heq; subst heq; dsimp at hi; omega
      have hij₀ : i ≠ ⟨k + len + 1, h⟩ := by
        intro heq; subst heq; dsimp at hi; omega
      rw [givensHat_mulVec_apply hij, ite_eq_right_iff.mpr fun hc ↦ absurd hc hii₀,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hij₀]
    · exact ih B

/-- Intermediate pair `(A^{(k)}, Q^{(k)})` after `k` outer-loop steps of photonics-optimized
tangent-ratio QR decomposition. -/
noncomputable def algPhotonicQRState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ
  | 0 => (A, 1)
  | k + 1 =>
      let st := algPhotonicQRState A k
      if hk : k < min m n then
        let c : Fin n := ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩
        let x : Fin m → ℝ := fun i ↦ st.1 i c
        let C := ocDescendingDiag m k (fun t ↦ photonicRatio x (k + t)) (m - 1 - k)
        (C * st.1, (C * st.2ᵀ)ᵀ)
      else st

/-- Photonics-optimized tangent-ratio QR decomposition `(Q, R)` of `A`. -/
noncomputable def algPhotonicQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let st := algPhotonicQRState A (min m n)
  (st.2, st.1)

/-- Definitional formula for `algPhotonicQR`. -/
theorem algPhotonicQR_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    algPhotonicQR A =
      ((algPhotonicQRState A (min m n)).2, (algPhotonicQRState A (min m n)).1) := by rfl

/-- Explicit nonvanishing-pivot condition for `algPhotonicQR` across all steps `k < min m n`. -/
def PhotonicQRValidPivots {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ k : ℕ, (hk : k < min m n) →
    PhotonicValidPivotsVec
      (fun i : Fin m ↦ (algPhotonicQRState A k).1 i ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩) k

theorem photonicQRValidPivots_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    PhotonicQRValidPivots A ↔
      ∀ k : ℕ, (hk : k < min m n) →
        PhotonicValidPivotsVec
          (fun i : Fin m ↦ (algPhotonicQRState A k).1 i
            ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩) k := by rfl

private lemma algPhotonicQRState_orth_and_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (algPhotonicQRState A k).2 ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (algPhotonicQRState A k).2 * (algPhotonicQRState A k).1 = A := by
  induction k with
  | zero => exact ⟨Submonoid.one_mem _, Matrix.one_mul A⟩
  | succ k ih =>
    rcases ih with ⟨hQ, hmul⟩
    simp only [algPhotonicQRState]
    split_ifs with hk
    · set B := (algPhotonicQRState A k).1
      set Q := (algPhotonicQRState A k).2
      set c : Fin n := ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩
      set C := ocDescendingDiag m k (fun t ↦ photonicRatio (fun i ↦ B i c) (k + t)) (m - 1 - k)
      have hC : C ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
        ocDescendingDiag_mem_orthogonalGroup m k _ _
      have hCt : Cᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC
      have hCtC : Cᵀ * C = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hC
      rw [ocPassTranspose C Q]
      refine ⟨Submonoid.mul_mem _ hQ hCt, ?_⟩
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ, hCtC, Matrix.one_mul, hmul]
    · exact ⟨hQ, hmul⟩

/-- Unconditional orthogonality `(algPhotonicQR A).1 ∈ O(m)`. -/
theorem algPhotonicQR_Q_mem_orthogonalGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algPhotonicQR A).1 ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  (algPhotonicQRState_orth_and_mul A (min m n)).1

/-- Unconditional exact reconstruction `Q * R = A` for `algPhotonicQR`. -/
@[simp]
theorem algPhotonicQR_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algPhotonicQR A).1 * (algPhotonicQR A).2 = A :=
  (algPhotonicQRState_orth_and_mul A (min m n)).2

/-- Under `PhotonicQRValidPivots A`, `algPhotonicQR` produces an upper-trapezoidal factor `R`. -/
theorem algPhotonicQR_R_isUpperTrapezoidal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hpiv : PhotonicQRValidPivots A) :
    (algPhotonicQR A).2.IsUpperTrapezoidal := by
  suffices hstep : ∀ k ≤ min m n,
      ∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (j : ℕ) < (i : ℕ) →
        (algPhotonicQRState A k).1 i j = 0 by
    rw [Matrix.isUpperTrapezoidal_iff]
    intro i j hji
    exact hstep (min m n) (le_refl _) i j (lt_min (lt_trans hji i.2) j.2) hji
  intro k hk
  induction k with
  | zero => intro i j hj; omega
  | succ k ih =>
    have hklt : k < min m n := hk
    have hprev := ih (Nat.le_of_succ_le hk)
    intro i j hj hji
    simp only [algPhotonicQRState, hklt, ↓reduceDIte]
    set B := (algPhotonicQRState A k).1
    set c : Fin n := ⟨k, lt_of_lt_of_le hklt (min_le_right m n)⟩
    set x : Fin m → ℝ := fun p ↦ B p c
    set C := ocDescendingDiag m k (fun t ↦ photonicRatio x (k + t)) (m - 1 - k)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
    · by_cases hik : (i : ℕ) < k
      · rw [ocDescendingDiag_mul_apply_lt _ _ B hik j]
        exact hprev i j hjlt hji
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hpj : (j : ℕ) < (p : ℕ)
        · rw [hprev p j hjlt hpj, mul_zero]
        · have hpk : (p : ℕ) < k := by omega
          have hCip : C i p = 0 := by
            have hrow : C p = Pi.single p 1 := by
              ext q
              simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using
                ocDescendingDiag_mul_apply_lt (fun t ↦ photonicRatio x (k + t)) (m - 1 - k)
                  (1 : Matrix (Fin m) (Fin m) ℝ) hpk q
            have hC_orth := ocDescendingDiag_mem_orthogonalGroup m k
              (fun t ↦ photonicRatio x (k + t)) (m - 1 - k)
            have hCCt : C * Cᵀ = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC_orth
            have hip_ne : i ≠ p := by intro h; subst h; omega
            have h0 : (C * Cᵀ) i p = 0 := by simp [hCCt, hip_ne]
            rw [Matrix.mul_apply] at h0
            simpa [hrow, Pi.single_apply] using h0
          rw [hCip, zero_mul]
    · have hj_eq : j = c := Fin.ext hjeq
      subst hj_eq
      have hkm : k < m := lt_of_lt_of_le hklt (min_le_left m n)
      have hcol : (C * B) i c = (C *ᵥ x) i := rfl
      rw [hcol]
      exact (ocDescendingDiag_mulVec_photonicRatio x hkm (hpiv k hklt)).2.2 i (by omega)

/-- Concrete non-vacuity witness for `PhotonicQRValidPivots` and `algPhotonicQR` on the
non-diagonal matrix `!![3, 1; 4, 2]`. -/
theorem photonicQRValidPivots_fin_two_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 4, 2]
    PhotonicQRValidPivots A ∧
      (algPhotonicQR A).1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (algPhotonicQR A).2.IsUpperTrapezoidal ∧
      (algPhotonicQR A).1 * (algPhotonicQR A).2 = A := by
  intro A
  have hpiv : PhotonicQRValidPivots A := by
    rw [photonicQRValidPivots_iff]
    intro k hk p hkp hp_lt _
    have hk0 : k = 0 ∧ p = 0 := by omega
    rcases hk0 with ⟨rfl, rfl⟩
    change A 0 0 ≠ 0
    norm_num [A]
  exact ⟨hpiv, algPhotonicQR_Q_mem_orthogonalGroup A, algPhotonicQR_R_isUpperTrapezoidal hpiv,
    algPhotonicQR_mul A⟩

end Papers.arxiv_2602_18950
