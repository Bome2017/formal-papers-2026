module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.MicroRomAlgorithm

/-!
# General Solvability and Well-Posedness of the Online Micro-ROM Linear System

Operator-norm bounds, invertibility criteria for `microRomImplicitMat`, and general one-step and
multi-step existence and uniqueness theorems for the exact-field-map and Chebyshev-surrogate online
Micro-ROM schemes of Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for the High-Field
Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).

All results hold under standard Lean axioms without new axioms or megatheorems.
-/

public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Matrix

/-! ### 1. Operator-Norm Bound and General Invertibility of `microRomImplicitMat` -/

section OperatorBoundAndInvertibility

/-- Explicit operator-norm upper bound for `fpCollisionMatrix G E` when `|E p| ≤ EBound`. -/
noncomputable def fpCollisionOpBound (G : PhaseSpaceGrid) (EBound : ℝ) : ℝ :=
  (4 / G.dv ^ 2) * Real.exp ((G.dv / 2) * (max |G.vmin| |G.vmax| + EBound))

/-- Definitional formula for `fpCollisionOpBound`. -/
theorem fpCollisionOpBound_def (G : PhaseSpaceGrid) (EBound : ℝ) :
    fpCollisionOpBound G EBound =
      (4 / G.dv ^ 2) * Real.exp ((G.dv / 2) * (max |G.vmin| |G.vmax| + EBound)) := by
  rfl

/-- Strict positivity of `fpCollisionOpBound`. -/
theorem fpCollisionOpBound_pos (G : PhaseSpaceGrid) (EBound : ℝ) :
    0 < fpCollisionOpBound G EBound :=
  mul_pos (div_pos (by norm_num) (sq_pos_of_pos G.dv_pos)) (Real.exp_pos _)

/-- Parseval identity for a discretely orthonormal basis: `‖Φ a‖_{ΔxΔv}² = ∑ i, (a i)²`. -/
theorem xvNormSq_mulVec_of_isDiscreteOrthonormal (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    (a : Fin r → ℝ) :
    xvNormSq G (Φ *ᵥ a) = ∑ i : Fin r, (a i) ^ 2 := by
  have horth : Φᵀ * xvWeightMatrix G * Φ = 1 := by
    rwa [isDiscreteOrthonormal_def, Matrix.isQOrthonormal_def] at hΦ
  have hquad : dotProduct (Φ *ᵥ a) (xvWeightMatrix G *ᵥ (Φ *ᵥ a)) =
      dotProduct a ((Φᵀ * xvWeightMatrix G * Φ) *ᵥ a) := by
    conv_lhs =>
      arg 1
      rw [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  rw [xvNormSq_eq_qNormSq, Matrix.qNormSq_def, Matrix.qInner_def, hquad, horth,
    Matrix.one_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (a i)).symm

/-- Bessel's inequality for a discretely orthonormal basis in `xvInner`. -/
theorem sum_sq_xvInner_le_xvNormSq (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    (w : Fin G.nx × Fin G.nv → ℝ) :
    ∑ i : Fin r, (xvInner G (fun pq ↦ Φ pq i) w) ^ 2 ≤ xvNormSq G w := by
  let a : Fin r → ℝ := fun i ↦ xvInner G (fun pq ↦ Φ pq i) w
  have hnonneg : 0 ≤ xvNormSq G (w - Φ *ᵥ a) := by
    rw [xvNormSq_apply, dotProduct]
    exact mul_nonneg (mul_pos G.dx_pos G.dv_pos).le (Finset.sum_nonneg fun pq _ ↦ mul_self_nonneg _)
  have hcross : xvInner G (Φ *ᵥ a) w = ∑ i : Fin r, (a i) ^ 2 := by
    rw [xvInner_apply, dotProduct]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : a i = (G.dx * G.dv) * ∑ pq : Fin G.nx × Fin G.nv, Φ pq i * w pq := rfl
    rw [sq, hi, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun pq _ ↦ by ring
  have hexpand : xvNormSq G (w - Φ *ᵥ a) =
      xvNormSq G w - 2 * xvInner G (Φ *ᵥ a) w + xvNormSq G (Φ *ᵥ a) := by
    rw [xvNormSq_apply, xvNormSq_apply, xvNormSq_apply, xvInner_apply, dotProduct, dotProduct,
      dotProduct, dotProduct]
    simp only [Pi.sub_apply]
    have hsum : ∑ pq : Fin G.nx × Fin G.nv, (w pq - (Φ *ᵥ a) pq) * (w pq - (Φ *ᵥ a) pq) =
        (∑ pq : Fin G.nx × Fin G.nv, w pq * w pq) -
          2 * (∑ pq : Fin G.nx × Fin G.nv, (Φ *ᵥ a) pq * w pq) +
          ∑ pq : Fin G.nx × Fin G.nv, (Φ *ᵥ a) pq * (Φ *ᵥ a) pq := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun pq _ ↦ by ring
    rw [hsum]; ring
  rw [hexpand, hcross, xvNormSq_mulVec_of_isDiscreteOrthonormal G hΦ a] at hnonneg; linarith

private lemma alphaInterface_bounds (G : PhaseSpaceGrid) {i : ℕ} (hi : i ≤ G.nv) :
    alphaInterface G i ≤ Real.exp ((G.dv / 2) * max |G.vmin| |G.vmax|) ∧
      (alphaInterface G i)⁻¹ ≤ Real.exp ((G.dv / 2) * max |G.vmin| |G.vmax|) := by
  have habs : |G.vmin + (i : ℝ) * G.dv| ≤ max |G.vmin| |G.vmax| := by
    have hlo : G.vmin ≤ G.vmin + (i : ℝ) * G.dv :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) G.dv_pos.le)
    have hhi : G.vmin + (i : ℝ) * G.dv ≤ G.vmax := by
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) G.dv_pos.le
      have h2 : (G.nv : ℝ) * G.dv = G.vmax - G.vmin := by
        rw [PhaseSpaceGrid.dv_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr G.hnv_pos.ne')]
      linarith
    rw [abs_le]; exact ⟨by linarith [neg_abs_le G.vmin, le_max_left |G.vmin| |G.vmax|],
      by linarith [le_abs_self G.vmax, le_max_right |G.vmin| |G.vmax|]⟩
  have hdv : 0 ≤ G.dv / 2 := (half_pos G.dv_pos).le
  refine ⟨?_, ?_⟩
  · rw [alphaInterface_apply]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) hdv)
  · rw [alphaInterface_apply, ← Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs) hdv
    exact Real.exp_le_exp.mpr (by linarith)

private lemma sum_ite_unique_le {n : ℕ} {A : ℝ} (hA : 0 ≤ A) (p : Fin n → Prop) [DecidablePred p]
    (huniq : ∀ i j : Fin n, p i → p j → i = j) (f : Fin n → ℝ) (hf : ∀ i : Fin n, p i → f i ≤ A) :
    ∑ i : Fin n, (if p i then f i else 0) ≤ A := by
  by_cases hex : ∃ i : Fin n, p i
  · obtain ⟨i0, hi0⟩ := hex; rw [Finset.sum_eq_single i0]
    · simpa [hi0] using hf i0 hi0
    · intro i _ hne; have hnp : ¬p i := fun hi ↦ hne (huniq i i0 hi hi0); simp [hnp]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · push Not at hex; simpa [hex] using hA

private lemma bidiagonal_row_col_abs_sum_le {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (M : Matrix (Fin n) (Fin n) ℝ) (pOff pDiag : Fin n → Fin n → Prop)
    [∀ i j, Decidable (pOff i j)] [∀ i j, Decidable (pDiag i j)]
    (hOffRow : ∀ i j1 j2 : Fin n, pOff i j1 → pOff i j2 → j1 = j2)
    (hOffCol : ∀ i1 i2 j : Fin n, pOff i1 j → pOff i2 j → i1 = i2)
    (hDiagRow : ∀ i j1 j2 : Fin n, pDiag i j1 → pDiag i j2 → j1 = j2)
    (hDiagCol : ∀ i1 i2 j : Fin n, pDiag i1 j → pDiag i2 j → i1 = i2)
    (hle : ∀ i j : Fin n, |M i j| ≤ (if pOff i j then A else 0) + (if pDiag i j then A else 0)) :
    (∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ 2 * A) ∧ (∀ j : Fin n, ∑ i : Fin n, |M i j| ≤ 2 * A) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · refine (Finset.sum_le_sum fun j _ ↦ hle i j).trans ?_; rw [Finset.sum_add_distrib]
    have h1 := sum_ite_unique_le hA (pOff i) (hOffRow i) (fun _ ↦ A) (fun _ _ ↦ le_rfl)
    have h2 := sum_ite_unique_le hA (pDiag i) (hDiagRow i) (fun _ ↦ A) (fun _ _ ↦ le_rfl)
    linarith
  · refine (Finset.sum_le_sum fun i _ ↦ hle i j).trans ?_; rw [Finset.sum_add_distrib]
    have h1 := sum_ite_unique_le hA (fun i ↦ pOff i j) (fun i1 i2 h1 h2 ↦ hOffCol i1 i2 j h1 h2)
      (fun _ ↦ A) (fun _ _ ↦ le_rfl)
    have h2 := sum_ite_unique_le hA (fun i ↦ pDiag i j) (fun i1 i2 h1 h2 ↦ hDiagCol i1 i2 j h1 h2)
      (fun _ ↦ A) (fun _ _ ↦ le_rfl)
    linarith

private lemma velMat1_velMat2_row_col_abs_sum_le (G : PhaseSpaceGrid) :
    let B := 2 * (Real.exp ((G.dv / 2) * max |G.vmin| |G.vmax|) / G.dv ^ 2)
    ((∀ q : Fin G.nv, ∑ q' : Fin G.nv, |velMat1 G q q'| ≤ B) ∧
      (∀ q' : Fin G.nv, ∑ q : Fin G.nv, |velMat1 G q q'| ≤ B)) ∧
    ((∀ q : Fin G.nv, ∑ q' : Fin G.nv, |velMat2 G q q'| ≤ B) ∧
      (∀ q' : Fin G.nv, ∑ q : Fin G.nv, |velMat2 G q q'| ≤ B)) := by
  let A : ℝ := Real.exp ((G.dv / 2) * max |G.vmin| |G.vmax|) / G.dv ^ 2
  have hA : 0 ≤ A := div_nonneg (Real.exp_pos _).le (sq_nonneg G.dv)
  have hdiv1 : ∀ {i : ℕ}, i ≤ G.nv → alphaInterface G i / G.dv ^ 2 ≤ A := fun hi ↦
    div_le_div_of_nonneg_right (alphaInterface_bounds G hi).1 (sq_nonneg G.dv)
  have hdiv2 : ∀ {i : ℕ}, i ≤ G.nv → (alphaInterface G i)⁻¹ / G.dv ^ 2 ≤ A := fun hi ↦
    div_le_div_of_nonneg_right (alphaInterface_bounds G hi).2 (sq_nonneg G.dv)
  refine ⟨bidiagonal_row_col_abs_sum_le hA (velMat1 G)
    (fun q q' : Fin G.nv ↦ q'.val = q.val + 1) (fun q q' : Fin G.nv ↦ q' = q)
    (fun _ _ _ ha hb ↦ Fin.ext (ha.trans hb.symm)) (fun _ _ _ ha hb ↦ Fin.ext (by omega))
    (fun _ _ _ ha hb ↦ ha.trans hb.symm) (fun _ _ _ ha hb ↦ ha.symm.trans hb) fun q q' ↦ ?_,
    bidiagonal_row_col_abs_sum_le hA (velMat2 G)
    (fun q q' : Fin G.nv ↦ q'.val + 1 = q.val) (fun q q' : Fin G.nv ↦ q' = q)
    (fun _ _ _ ha hb ↦ Fin.ext (by omega)) (fun _ _ _ ha hb ↦ Fin.ext (ha.symm.trans hb))
    (fun _ _ _ ha hb ↦ ha.trans hb.symm) (fun _ _ _ ha hb ↦ ha.symm.trans hb) fun q q' ↦ ?_⟩
  · rw [velMat1_apply]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs with h
      · rw [abs_of_pos (div_pos (alphaInterface_pos G _) (sq_pos_of_pos G.dv_pos)), ← h]
        exact hdiv1 q'.isLt.le
      · rw [abs_zero]
    · split_ifs
      · rw [abs_neg, abs_of_pos (div_pos (alphaInterface_pos G _) (sq_pos_of_pos G.dv_pos))]
        exact hdiv1 q.isLt.le
      · rw [abs_zero]; exact hA
      · rw [abs_zero]
  · rw [velMat2_apply]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs
      · rw [abs_of_pos (div_pos (inv_pos.mpr (alphaInterface_pos G _)) (sq_pos_of_pos G.dv_pos))]
        exact hdiv2 q.isLt.le
      · rw [abs_zero]
    · split_ifs with _ h
      · rw [abs_neg,
          abs_of_pos (div_pos (inv_pos.mpr (alphaInterface_pos G _)) (sq_pos_of_pos G.dv_pos))]
        exact hdiv2 h.le
      · rw [abs_zero]; exact hA
      · rw [abs_zero]

private lemma schur_test_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ C) (hcol : ∀ j : Fin n, ∑ i : Fin n, |M i j| ≤ C)
    (w : Fin n → ℝ) : ∑ i : Fin n, ((M *ᵥ w) i) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (w j) ^ 2 := by
  have hterm : ∀ i : Fin n, ((M *ᵥ w) i) ^ 2 ≤ C * ∑ j : Fin n, |M i j| * (w j) ^ 2 := by
    intro i
    have habs : |(M *ᵥ w) i| ≤ ∑ j : Fin n, Real.sqrt |M i j| * (Real.sqrt |M i j| * |w j|) := by
      rw [Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)])
    have hsq1 : ((M *ᵥ w) i) ^ 2 ≤
        (∑ j : Fin n, Real.sqrt |M i j| * (Real.sqrt |M i j| * |w j|)) ^ 2 := by
      rw [← sq_abs ((M *ᵥ w) i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ Real.sqrt |M i j|) (fun j ↦ Real.sqrt |M i j| * |w j|)
    have hleft : ∑ j : Fin n, (Real.sqrt |M i j|) ^ 2 = ∑ j : Fin n, |M i j| :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hright : ∑ j : Fin n, (Real.sqrt |M i j| * |w j|) ^ 2 = ∑ j : Fin n, |M i j| * (w j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hleft, hright] at hcs
    exact (hsq1.trans hcs).trans (mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc ∑ i : Fin n, ((M *ᵥ w) i) ^ 2
      ≤ C * ∑ i : Fin n, ∑ j : Fin n, |M i j| * (w j) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
    _ = C * ∑ j : Fin n, (∑ i : Fin n, |M i j|) * (w j) ^ 2 := by
        congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ ≤ C * ∑ j : Fin n, C * (w j) ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hC
    _ = C ^ 2 * ∑ j : Fin n, (w j) ^ 2 := by rw [← Finset.mul_sum, ← mul_assoc, sq]

private lemma cellCollisionMat_row_col_le (G : PhaseSpaceGrid) {e EBound : ℝ} (he : |e| ≤ EBound) :
    let M : Matrix (Fin G.nv) (Fin G.nv) ℝ :=
      betaFactor G e • velMat1 G + (betaFactor G e)⁻¹ • velMat2 G
    (∀ q : Fin G.nv, ∑ q' : Fin G.nv, |M q q'| ≤ fpCollisionOpBound G EBound) ∧
      (∀ q' : Fin G.nv, ∑ q : Fin G.nv, |M q q'| ≤ fpCollisionOpBound G EBound) := by
  intro M
  have hdv : 0 ≤ G.dv / 2 := (half_pos G.dv_pos).le
  have hb1 : betaFactor G e ≤ Real.exp ((G.dv / 2) * EBound) := by
    rw [betaFactor_apply]
    exact Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left ((neg_le_abs e).trans he) hdv])
  have hb2 : (betaFactor G e)⁻¹ ≤ Real.exp ((G.dv / 2) * EBound) := by
    rw [betaFactor_apply, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left ((le_abs_self e).trans he) hdv])
  have ⟨⟨hv1r, hv1c⟩, ⟨hv2r, hv2c⟩⟩ := velMat1_velMat2_row_col_abs_sum_le G
  have hpt : ∀ q q' : Fin G.nv, |M q q'| ≤
      Real.exp ((G.dv / 2) * EBound) * (|velMat1 G q q'| + |velMat2 G q q'|) := by
    intro q q'; simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (betaFactor_pos G e),
      abs_of_pos (inv_pos.mpr (betaFactor_pos G e)), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))
  have hbeq : Real.exp ((G.dv / 2) * EBound) *
      (2 * (Real.exp ((G.dv / 2) * max |G.vmin| |G.vmax|) / G.dv ^ 2) +
        2 * (Real.exp ((G.dv / 2) * max |G.vmin| |G.vmax|) / G.dv ^ 2)) =
      fpCollisionOpBound G EBound := by
    rw [fpCollisionOpBound_def, mul_add (G.dv / 2), Real.exp_add]; ring
  refine ⟨fun q ↦ ?_, fun q' ↦ ?_⟩
  · calc ∑ q' : Fin G.nv, |M q q'|
        ≤ Real.exp ((G.dv / 2) * EBound) *
            ((∑ q' : Fin G.nv, |velMat1 G q q'|) + ∑ q' : Fin G.nv, |velMat2 G q q'|) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun q' _ ↦ hpt q q'
      _ ≤ fpCollisionOpBound G EBound := by
          rw [← hbeq]; exact mul_le_mul_of_nonneg_left (add_le_add (hv1r q) (hv2r q))
            (Real.exp_pos _).le
  · calc ∑ q : Fin G.nv, |M q q'|
        ≤ Real.exp ((G.dv / 2) * EBound) *
            ((∑ q : Fin G.nv, |velMat1 G q q'|) + ∑ q : Fin G.nv, |velMat2 G q q'|) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ hpt q q'
      _ ≤ fpCollisionOpBound G EBound := by
          rw [← hbeq]; exact mul_le_mul_of_nonneg_left (add_le_add (hv1c q') (hv2c q'))
            (Real.exp_pos _).le

/-- Weighted $L^2$ operator-norm bound for `fpCollisionMatrix G E` when `|E p| ≤ EBound`. -/
theorem xvNormSq_fpCollisionMatrix_mulVec_le (G : PhaseSpaceGrid) {E : Fin G.nx → ℝ}
    {EBound : ℝ} (hE : ∀ p : Fin G.nx, |E p| ≤ EBound) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNormSq G (fpCollisionMatrix G E *ᵥ z) ≤ (fpCollisionOpBound G EBound) ^ 2 * xvNormSq G z := by
  rw [xvNormSq_apply, xvNormSq_apply, dotProduct, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hcell : ∀ p : Fin G.nx,
      ∑ q : Fin G.nv, (fpCollisionMatrix G E *ᵥ z) (p, q) * (fpCollisionMatrix G E *ᵥ z) (p, q) ≤
        (fpCollisionOpBound G EBound) ^ 2 * ∑ q : Fin G.nv, z (p, q) * z (p, q) := by
    intro p; have ⟨hrow, hcol⟩ := cellCollisionMat_row_col_le G (hE p)
    have hschur := schur_test_sq
      (betaFactor G (E p) • velMat1 G + (betaFactor G (E p))⁻¹ • velMat2 G)
      (fpCollisionOpBound_pos G EBound).le hrow hcol (fun q' ↦ z (p, q'))
    refine (le_of_eq ?_).trans (hschur.trans (le_of_eq ?_))
    · exact Finset.sum_congr rfl fun q _ ↦ by rw [fpCollisionMatrix_mulVec_block, sq]
    · congr 1; exact Finset.sum_congr rfl fun q _ ↦ sq (z (p, q))
  have hsum : ∑ p : Fin G.nx, ∑ q : Fin G.nv,
      (fpCollisionMatrix G E *ᵥ z) (p, q) * (fpCollisionMatrix G E *ᵥ z) (p, q) ≤
      (fpCollisionOpBound G EBound) ^ 2 * ∑ p : Fin G.nx, ∑ q : Fin G.nv, z (p, q) * z (p, q) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ hcell p
  linarith [mul_le_mul_of_nonneg_left hsum (mul_pos G.dx_pos G.dv_pos).le]

/-- Euclidean operator-norm bound for `reducedCollisionMatrix G Φ E` on an orthonormal basis `Φ`. -/
theorem sum_sq_reducedCollisionMatrix_mulVec_le (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    {E : Fin G.nx → ℝ} {EBound : ℝ} (hE : ∀ p : Fin G.nx, |E p| ≤ EBound) (a : Fin r → ℝ) :
    ∑ i : Fin r, ((reducedCollisionMatrix G Φ E *ᵥ a) i) ^ 2 ≤
      (fpCollisionOpBound G EBound) ^ 2 * ∑ i : Fin r, (a i) ^ 2 := by
  have hcomp : ∀ i : Fin r, (reducedCollisionMatrix G Φ E *ᵥ a) i =
      xvInner G (fun pq ↦ Φ pq i) (fpCollisionMatrix G E *ᵥ (Φ *ᵥ a)) := by
    intro i; rw [reducedCollisionMatrix_eq_matrix_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, xvInner_eq_qInner, Matrix.qInner_def]; rfl
  simp_rw [hcomp]
  calc ∑ i : Fin r, (xvInner G (fun pq ↦ Φ pq i) (fpCollisionMatrix G E *ᵥ (Φ *ᵥ a))) ^ 2
      ≤ xvNormSq G (fpCollisionMatrix G E *ᵥ (Φ *ᵥ a)) := sum_sq_xvInner_le_xvNormSq G hΦ _
    _ ≤ (fpCollisionOpBound G EBound) ^ 2 * xvNormSq G (Φ *ᵥ a) :=
      xvNormSq_fpCollisionMatrix_mulVec_le G hE (Φ *ᵥ a)
    _ = (fpCollisionOpBound G EBound) ^ 2 * ∑ i : Fin r, (a i) ^ 2 := by
      rw [xvNormSq_mulVec_of_isDiscreteOrthonormal G hΦ a]

private lemma isUnit_of_mulVec_eq_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (hker : ∀ a : Fin r → ℝ, M *ᵥ a = 0 → a = 0) : IsUnit M := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun a b hab ↦ sub_eq_zero.mp (hker (a - b) ?_)
  rw [Matrix.mulVec_sub, hab, sub_self]

/-- Unconditional invertibility of `microRomImplicitMat G Φ dt ε E` when `0 ≤ dt`, `0 < ε`, and
`reducedCollisionMatrix G Φ E` is dissipative (`aᵀ L_r[E] a ≤ 0`). -/
theorem isUnit_microRomImplicitMat_of_nonpos_quadForm (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε)
    (E : Fin G.nx → ℝ) (hquad : ∀ a : Fin r →
      ℝ, dotProduct a (reducedCollisionMatrix G Φ E *ᵥ a) ≤ 0) :
    IsUnit (microRomImplicitMat G Φ dt ε E) := by
  refine isUnit_of_mulVec_eq_zero _ fun a ha ↦ ?_
  have hdot : dotProduct a (microRomImplicitMat G Φ dt ε E *ᵥ a) = 0 := by rw [ha, dotProduct_zero]
  rw [microRomImplicitMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hdt hε.le) (hquad a)
  have hle : dotProduct a a ≤ 0 := by linarith
  have hsum_eq : ∑ i : Fin r, a i * a i = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (a i))
  ext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (a j)).mp hsum_eq i
      (Finset.mem_univ i))

/-- Strict diagonal-dominance invertibility of `microRomImplicitMat G Φ dt ε E`. -/
theorem isUnit_microRomImplicitMat_of_rowSum_lt_one (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt ε : ℝ} (E : Fin G.nx → ℝ)
    (hdom : ∀ i : Fin r, |dt / ε| * ∑ j : Fin r, |reducedCollisionMatrix G Φ E i j| < 1) :
    IsUnit (microRomImplicitMat G Φ dt ε E) := by
  refine isUnit_of_mulVec_eq_zero _ fun a ha ↦ ?_; by_contra hne
  have hex : ∃ i : Fin r, a i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i1, hi1⟩ := hex
  obtain ⟨i0, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin r ↦ |a i|) ⟨i1, Finset.mem_univ i1⟩
  have hpos : 0 < |a i0| := lt_of_lt_of_le (abs_pos.mpr hi1) (hmax i1 (Finset.mem_univ i1))
  have hrow : a i0 = (dt / ε) * (reducedCollisionMatrix G Φ E *ᵥ a) i0 := by
    have h0 := congrFun ha i0
    rw [microRomImplicitMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0; linarith
  have hbound : |a i0| ≤ (|dt / ε| * ∑ j : Fin r, |reducedCollisionMatrix G Φ E i0 j|) * |a i0| :=
    calc |a i0| = |dt / ε| * |(reducedCollisionMatrix G Φ E *ᵥ a) i0| := by rw [hrow, abs_mul]
      _ ≤ |dt / ε| * ∑ j : Fin r, |reducedCollisionMatrix G Φ E i0 j| * |a i0| := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (abs_nonneg _))
      _ = (|dt / ε| * ∑ j : Fin r, |reducedCollisionMatrix G Φ E i0 j|) * |a i0| := by
        rw [← Finset.sum_mul, mul_assoc]
  linarith [mul_lt_mul_of_pos_right (hdom i0) hpos]

/-- Small-step Neumann-series invertibility of `microRomImplicitMat G Φ dt ε E` for any discretely
orthonormal basis `Φ` when `|E p| ≤ EBound` and `|dt / ε| * fpCollisionOpBound G EBound < 1`. -/
theorem isUnit_microRomImplicitMat_of_orthonormal_small_dt (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    {dt ε EBound : ℝ} {E : Fin G.nx → ℝ} (hE : ∀ p : Fin G.nx, |E p| ≤ EBound)
    (hsmall : |dt / ε| * fpCollisionOpBound G EBound < 1) :
    IsUnit (microRomImplicitMat G Φ dt ε E) := by
  refine isUnit_of_mulVec_eq_zero _ fun a ha ↦ ?_
  have heq : a = (dt / ε) • (reducedCollisionMatrix G Φ E *ᵥ a) := by
    rw [microRomImplicitMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at ha
    exact sub_eq_zero.mp ha
  have h1 : ∑ i : Fin r, (a i) ^ 2 =
      (dt / ε) ^ 2 * ∑ i : Fin r, ((reducedCollisionMatrix G Φ E *ᵥ a) i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [congrFun heq i, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hnorm : ∑ i : Fin r, (a i) ^ 2 ≤
      (|dt / ε| * fpCollisionOpBound G EBound) ^ 2 * ∑ i : Fin r, (a i) ^ 2 :=
    calc ∑ i : Fin r, (a i) ^ 2
        = (dt / ε) ^ 2 * ∑ i : Fin r, ((reducedCollisionMatrix G Φ E *ᵥ a) i) ^ 2 := h1
      _ ≤ (dt / ε) ^ 2 * ((fpCollisionOpBound G EBound) ^ 2 * ∑ i : Fin r, (a i) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_reducedCollisionMatrix_mulVec_le G hΦ hE a) (sq_nonneg _)
      _ = (|dt / ε| * fpCollisionOpBound G EBound) ^ 2 * ∑ i : Fin r, (a i) ^ 2 := by
        rw [mul_pow, sq_abs, mul_assoc]
  have hfac_lt : (|dt / ε| * fpCollisionOpBound G EBound) ^ 2 < 1 := by
    have hnn := mul_nonneg (abs_nonneg (dt / ε)) (fpCollisionOpBound_pos G EBound).le; nlinarith
  have hsum_eq : ∑ i : Fin r, (a i) ^ 2 = 0 := by
    by_contra hne; have hpos : 0 < ∑ i : Fin r, (a i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)) (Ne.symm hne); nlinarith
  ext i
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp hsum_eq i (Finset.mem_univ i))

/-- Field-adaptive specialization of `isUnit_microRomImplicitMat_of_orthonormal_small_dt` using
`max_p |E p|` as the field bound. -/
theorem isUnit_microRomImplicitMat_of_orthonormal_small_dt_field (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    {dt ε : ℝ} {E : Fin G.nx → ℝ}
    (hsmall : |dt / ε| * fpCollisionOpBound G (Finset.univ.sup' ⟨⟨0, G.hnx_pos⟩,
      Finset.mem_univ _⟩ fun p ↦ |E p|) < 1) :
    IsUnit (microRomImplicitMat G Φ dt ε E) :=
  isUnit_microRomImplicitMat_of_orthonormal_small_dt G hΦ
    (fun p ↦ Finset.le_sup' (fun p' ↦ |E p'|) (Finset.mem_univ p)) hsmall

end OperatorBoundAndInvertibility

/-! ### 2. General One-Step Existence and Uniqueness (Exact and Chebyshev) -/

section OneStepSolvability

private noncomputable def linearStepMap (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η ρCurr : Fin G.nx → ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) (rhs : Fin r → ℝ) (fluxDiv : Fin G.nx → ℝ) :
    (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ) :=
  let aNext : Fin r → ℝ := M⁻¹ *ᵥ rhs
  let ρNext : Fin G.nx → ℝ :=
    fun p ↦ ρCurr p - dt * (fluxDiv p + ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p)
  (ρNext, discretePoisson G (ρNext - η), aNext)

private lemma existsUnique_linear_microRom_step (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η ρCurr : Fin G.nx → ℝ) (M : Matrix (Fin r) (Fin r) ℝ) (rhs : Fin r → ℝ)
    (fluxDiv : Fin G.nx → ℝ) (hunit : IsUnit M) :
    let sol := linearStepMap G Φ dt ε η ρCurr M rhs fluxDiv
    (M *ᵥ sol.2.2 = rhs ∧
      (∀ p : Fin G.nx, (sol.1 p - ρCurr p) / dt + fluxDiv p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ sol.2.2) p = 0) ∧
      sol.2.1 = discretePoisson G (sol.1 - η)) ∧
    ∀ next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ),
      (M *ᵥ next.2.2 = rhs ∧
        (∀ p : Fin G.nx, (next.1 p - ρCurr p) / dt + fluxDiv p +
          ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ next.2.2) p = 0) ∧
        next.2.1 = discretePoisson G (next.1 - η)) → next = sol := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  refine ⟨⟨?_, ?_, rfl⟩, ?_⟩
  · dsimp only [linearStepMap]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mulVec]
  · intro p; dsimp only [linearStepMap]; field_simp [hdt]; ring
  · rintro ⟨ρ', E', a'⟩ ⟨hmicro', hmacro', hE'⟩
    have ha' : a' = M⁻¹ *ᵥ rhs := by
      have hinv := congrArg (M⁻¹ *ᵥ ·) hmicro'
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at hinv
    have hρ' : ρ' =
      fun p ↦ ρCurr p - dt * (fluxDiv p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ (M⁻¹ *ᵥ rhs)) p) := by
      ext p; have hmul := congrArg (dt * ·) (hmacro' p)
      rw [ha', mul_add, mul_add, mul_div_cancel₀ _ hdt, mul_zero] at hmul; linarith
    have hE_eq : E' = discretePoisson G
        ((fun p ↦ ρCurr p - dt * (fluxDiv p +
          ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ (M⁻¹ *ᵥ rhs)) p)) - η) := by
      rw [← hρ']; exact hE'
    exact Prod.ext hρ' (Prod.ext hE_eq ha')

/-- Explicit one-step update map `(ρNext, ENext, aNext)` for `IsDiscreteMicroRomStep`. -/
noncomputable def discreteMicroRomStepMap (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) :
    (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ) :=
  linearStepMap G Φ dt ε η ρCurr (microRomImplicitMat G Φ dt ε ECurr)
    (microRomRhs G Φ dt ε ρCurr ECurr aCurr)
    (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr))

/-- Definitional formula for `discreteMicroRomStepMap`. -/
theorem discreteMicroRomStepMap_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) :
    discreteMicroRomStepMap G Φ dt ε η ρCurr ECurr aCurr =
      let aNext : Fin r → ℝ :=
        (microRomImplicitMat G Φ dt ε ECurr)⁻¹ *ᵥ microRomRhs G Φ dt ε ρCurr ECurr aCurr
      let ρNext : Fin G.nx → ℝ :=
        fun p ↦ ρCurr p - dt * (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p)
      (ρNext, discretePoisson G (ρNext - η), aNext) := by
  rfl

/-- Explicit one-step update map `(ρNext, ENext, aNext)` for `IsMicroRomChebyshevStep`. -/
noncomputable def microRomChebyshevStepMap (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) :
    (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ) :=
  linearStepMap G Φ dt ε η ρCurr (microRomImplicitMat G Φ dt ε ECurr)
    (microRomChebyshevRhs G Φ eMin eMax he K dt ε ρCurr ECurr aCurr)
    (macroFluxDivApprox G eMin eMax he K ρCurr ECurr)

/-- Definitional formula for `microRomChebyshevStepMap`. -/
theorem microRomChebyshevStepMap_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) :
    microRomChebyshevStepMap G Φ eMin eMax he K dt ε η ρCurr ECurr aCurr =
      let aNext : Fin r → ℝ := (microRomImplicitMat G Φ dt ε ECurr)⁻¹ *ᵥ
        microRomChebyshevRhs G Φ eMin eMax he K dt ε ρCurr ECurr aCurr
      let ρNext : Fin G.nx → ℝ :=
        fun p ↦ ρCurr p - dt * (macroFluxDivApprox G eMin eMax he K ρCurr ECurr p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p)
      (ρNext, discretePoisson G (ρNext - η), aNext) := by
  rfl

/-- General one-step existence and uniqueness for `IsDiscreteMicroRomStep`. -/
theorem existsUnique_discreteMicroRomStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ)
    (hunit : IsUnit (microRomImplicitMat G Φ dt ε ECurr)) :
    ∃! next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ),
      IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr next.1 next.2.1 aCurr next.2.2 := by
  have hlin := existsUnique_linear_microRom_step G Φ hdt ε η ρCurr
    (microRomImplicitMat G Φ dt ε ECurr) (microRomRhs G Φ dt ε ρCurr ECurr aCurr)
    (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) hunit
  refine ⟨discreteMicroRomStepMap G Φ dt ε η ρCurr ECurr aCurr, ?_, fun next hnext ↦ ?_⟩
  · dsimp only; rw [isDiscreteMicroRomStep_iff, isDiscreteMicroRomMicroEq_iff_linear_system G Φ hdt,
      isDiscreteMicroRomMacroEq_iff]; exact hlin.1
  · dsimp only at hnext; rw [isDiscreteMicroRomStep_iff,
    isDiscreteMicroRomMicroEq_iff_linear_system G Φ hdt,
      isDiscreteMicroRomMacroEq_iff] at hnext; exact hlin.2 next hnext

/-- General one-step existence and uniqueness for `IsMicroRomOnlineExactStep`. -/
theorem existsUnique_microRomOnlineExactStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ)
    (hunit : IsUnit (microRomImplicitMat G Φ dt ε ECurr)) :
    ∃! next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ),
      IsMicroRomOnlineExactStep G Φ dt ε η ρCurr ECurr next.1 next.2.1 aCurr next.2.2 := by
  simpa only [isMicroRomOnlineExactStep_iff_isDiscreteMicroRomStep] using
    existsUnique_discreteMicroRomStep G Φ hdt ε η ρCurr ECurr aCurr hunit

/-- General one-step existence and uniqueness for `IsMicroRomChebyshevStep`. -/
theorem existsUnique_microRomChebyshevStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ) (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ)
    (hunit : IsUnit (microRomImplicitMat G Φ dt ε ECurr)) :
    ∃! next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ),
      IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε η ρCurr ECurr
        next.1 next.2.1 aCurr next.2.2 := by
  have hlin := existsUnique_linear_microRom_step G Φ hdt ε η ρCurr
    (microRomImplicitMat G Φ dt ε ECurr)
      (microRomChebyshevRhs G Φ eMin eMax he K dt ε ρCurr ECurr aCurr)
    (macroFluxDivApprox G eMin eMax he K ρCurr ECurr) hunit
  refine ⟨microRomChebyshevStepMap G Φ eMin eMax he K dt ε η ρCurr ECurr aCurr, ?_,
    fun next hnext ↦ ?_⟩
  · dsimp only; rw [isMicroRomChebyshevStep_iff,
      isMicroRomChebyshevMicroEq_iff_linear_system G Φ eMin eMax he K hdt,
      isMicroRomChebyshevMacroEq_iff]; exact hlin.1
  · dsimp only at hnext; rw [isMicroRomChebyshevStep_iff,
      isMicroRomChebyshevMicroEq_iff_linear_system G Φ eMin eMax he K hdt,
      isMicroRomChebyshevMacroEq_iff] at hnext; exact hlin.2 next hnext

/-- One-step existence and uniqueness for `IsDiscreteMicroRomStep` under orthonormality and
`|dt / ε| * fpCollisionOpBound G EBound < 1`. -/
theorem existsUnique_discreteMicroRomStep_of_orthonormal_small_dt (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    {dt : ℝ} (hdt : dt ≠ 0) {ε EBound : ℝ} (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ)
    (hE : ∀ p : Fin G.nx, |ECurr p| ≤
      EBound) (hsmall : |dt / ε| * fpCollisionOpBound G EBound < 1) :
    ∃! next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ),
      IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr next.1 next.2.1 aCurr next.2.2 :=
  existsUnique_discreteMicroRomStep G Φ hdt ε η ρCurr ECurr aCurr
    (isUnit_microRomImplicitMat_of_orthonormal_small_dt G hΦ hE hsmall)

/-- One-step existence and uniqueness for `IsMicroRomChebyshevStep` under orthonormality and
`|dt / ε| * fpCollisionOpBound G EBound < 1`. -/
theorem existsUnique_microRomChebyshevStep_of_orthonormal_small_dt (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) {dt : ℝ} (hdt : dt ≠ 0) {ε EBound : ℝ}
    (η ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ)
    (hE : ∀ p : Fin G.nx, |ECurr p| ≤
      EBound) (hsmall : |dt / ε| * fpCollisionOpBound G EBound < 1) :
    ∃! next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ),
      IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε η ρCurr ECurr
        next.1 next.2.1 aCurr next.2.2 :=
  existsUnique_microRomChebyshevStep G Φ eMin eMax he K hdt ε η ρCurr ECurr aCurr
    (isUnit_microRomImplicitMat_of_orthonormal_small_dt G hΦ hE hsmall)

end OneStepSolvability

/-! ### 3. General Multi-Step Trajectory Existence and Uniqueness (Exact and Chebyshev) -/

section MultiStepTrajectorySolvability

/-- Recursive discrete Micro-ROM state sequence `n ↦ (ρ n, E n, a n)` built from
`discreteMicroRomStepMap`. -/
noncomputable def discreteMicroRomSeq (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ) :
    ℕ → (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ) :=
  Nat.rec (ρ0, discretePoisson G (ρ0 - η), a0) fun _ prev ↦
    discreteMicroRomStepMap G Φ dt ε η prev.1 prev.2.1 prev.2.2

/-- Initial value of `discreteMicroRomSeq`. -/
@[simp, grind =]
theorem discreteMicroRomSeq_zero (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ) :
    discreteMicroRomSeq G Φ dt ε η ρ0 a0 0 = (ρ0, discretePoisson G (ρ0 - η), a0) := by rfl

/-- Step recurrence for `discreteMicroRomSeq`. -/
@[simp, grind =]
theorem discreteMicroRomSeq_succ (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ) (n : ℕ) :
    discreteMicroRomSeq G Φ dt ε η ρ0 a0 (n + 1) =
      discreteMicroRomStepMap G Φ dt ε η (discreteMicroRomSeq G Φ dt ε η ρ0 a0 n).1
        (discreteMicroRomSeq G Φ dt ε η ρ0 a0 n).2.1
        (discreteMicroRomSeq G Φ dt ε η ρ0 a0 n).2.2 := by rfl

/-- Recursive Chebyshev-surrogate Micro-ROM state sequence `n ↦ (ρ n, E n, a n)` built from
`microRomChebyshevStepMap`. -/
noncomputable def microRomChebyshevSeq (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ) :
    ℕ → (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ) :=
  Nat.rec (ρ0, discretePoisson G (ρ0 - η), a0) fun _ prev ↦
    microRomChebyshevStepMap G Φ eMin eMax he K dt ε η prev.1 prev.2.1 prev.2.2

/-- Initial value of `microRomChebyshevSeq`. -/
@[simp, grind =]
theorem microRomChebyshevSeq_zero (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ) :
    microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0 0 =
      (ρ0, discretePoisson G (ρ0 - η), a0) := by rfl

/-- Step recurrence for `microRomChebyshevSeq`. -/
@[simp, grind =]
theorem microRomChebyshevSeq_succ (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ) (n : ℕ) :
    microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0 (n + 1) =
      microRomChebyshevStepMap G Φ eMin eMax he K dt ε η
        (microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0 n).1
        (microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0 n).2.1
        (microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0 n).2.2 := by rfl

private lemma existsUnique_trajectory_of_step {G : PhaseSpaceGrid} {r : ℕ}
    (Step : (Fin G.nx → ℝ) → (Fin G.nx → ℝ) → (Fin G.nx → ℝ) → (Fin G.nx → ℝ) →
      (Fin r → ℝ) → (Fin r → ℝ) → Prop)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (seq : ℕ → (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ))
    (h0 : seq 0 = (ρ0, discretePoisson G (ρ0 - η), a0))
    (hstep : ∀ n : ℕ, Step (seq n).1 (seq n).2.1 (seq (n + 1)).1 (seq (n + 1)).2.1
      (seq n).2.2 (seq (n + 1)).2.2)
    (huniq : ∀ n : ℕ, ∀ next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin r → ℝ),
      Step (seq n).1 (seq n).2.1 next.1 next.2.1 (seq n).2.2 next.2.2 → next = seq (n + 1)) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        (traj.2.1 0 = discretePoisson G (traj.1 0 - η) ∧
          ∀ n : ℕ, Step (traj.1 n) (traj.2.1 n) (traj.1 (n + 1)) (traj.2.1 (n + 1))
            (traj.2.2 n) (traj.2.2 (n + 1))) := by
  refine ⟨(fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2),
    ⟨by dsimp only; rw [h0], by dsimp only; rw [h0], ⟨by dsimp only; rw [h0], hstep⟩⟩, ?_⟩
  rintro ⟨ρ', E', a'⟩ ⟨hρ0, ha0, hE0, hstep'⟩
  dsimp only at hρ0 ha0 hE0 hstep'
  have heq : ∀ n : ℕ, (ρ' n, E' n, a' n) = seq n := by
    intro n; induction n with
    | zero => rw [h0]; exact Prod.ext hρ0 (Prod.ext (by rw [hE0, hρ0]) ha0)
    | succ k ih =>
      have hk' := hstep' k
      have hρk : ρ' k = (seq k).1 := congrArg Prod.fst ih
      have hEk : E' k = (seq k).2.1 := congrArg (fun t ↦ t.2.1) ih
      have hak : a' k = (seq k).2.2 := congrArg (fun t ↦ t.2.2) ih
      rw [hρk, hEk, hak] at hk'; exact huniq k _ hk'
  exact Prod.ext (funext fun n ↦ congrArg Prod.fst (heq n))
    (Prod.ext (funext fun n ↦ congrArg (fun t ↦ t.2.1) (heq n))
      (funext fun n ↦ congrArg (fun t ↦ t.2.2) (heq n)))

/-- General multi-step trajectory existence and uniqueness for `IsDiscreteMicroRomTrajectory`
when `microRomImplicitMat` is invertible along `discreteMicroRomSeq`. -/
theorem existsUnique_discreteMicroRomTrajectory_of_seq_isUnit (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hunit : ∀ n : ℕ,
      IsUnit (microRomImplicitMat G Φ dt ε (discreteMicroRomSeq G Φ dt ε η ρ0 a0 n).2.1)) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsDiscreteMicroRomTrajectory G Φ dt ε η traj.1 traj.2.1 traj.2.2 := by
  let seq := discreteMicroRomSeq G Φ dt ε η ρ0 a0
  have hstep : ∀ n : ℕ,
      IsDiscreteMicroRomStep G Φ dt ε η (seq n).1 (seq n).2.1 (seq (n + 1)).1 (seq (n + 1)).2.1
        (seq n).2.2 (seq (n + 1)).2.2 := fun n ↦ by
    rw [isDiscreteMicroRomStep_iff, isDiscreteMicroRomMicroEq_iff_linear_system G Φ hdt,
      isDiscreteMicroRomMacroEq_iff]
    exact (existsUnique_linear_microRom_step G Φ hdt ε η (seq n).1
      (microRomImplicitMat G Φ dt ε (seq n).2.1)
      (microRomRhs G Φ dt ε (seq n).1 (seq n).2.1 (seq n).2.2)
      (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G (seq n).1 (seq n).2.1)) (hunit n)).1
  exact existsUnique_trajectory_of_step (IsDiscreteMicroRomStep G Φ dt ε η) η ρ0 a0 seq rfl
    hstep fun n next hnext ↦
      (existsUnique_discreteMicroRomStep G Φ hdt ε η (seq n).1 (seq n).2.1 (seq n).2.2
        (hunit n)).unique hnext (hstep n)

/-- Multi-step trajectory existence and uniqueness for `IsDiscreteMicroRomTrajectory` when
`microRomImplicitMat G Φ dt ε E` is invertible for every electric field `E`. -/
theorem existsUnique_discreteMicroRomTrajectory (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hunit : ∀ E : Fin G.nx → ℝ, IsUnit (microRomImplicitMat G Φ dt ε E)) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsDiscreteMicroRomTrajectory G Φ dt ε η traj.1 traj.2.1 traj.2.2 :=
  existsUnique_discreteMicroRomTrajectory_of_seq_isUnit G Φ hdt ε η ρ0 a0 fun _ ↦ hunit _

/-- Multi-step trajectory existence and uniqueness for `IsDiscreteMicroRomTrajectory` under
global dissipativity of `reducedCollisionMatrix G Φ E`. -/
theorem existsUnique_discreteMicroRomTrajectory_of_nonpos_quadForm (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hquad : ∀ (E : Fin G.nx → ℝ) (a : Fin r → ℝ),
      dotProduct a (reducedCollisionMatrix G Φ E *ᵥ a) ≤ 0) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsDiscreteMicroRomTrajectory G Φ dt ε η traj.1 traj.2.1 traj.2.2 :=
  existsUnique_discreteMicroRomTrajectory G Φ hdt.ne' ε η ρ0 a0 fun E ↦
    isUnit_microRomImplicitMat_of_nonpos_quadForm G Φ hdt.le hε E (hquad E)

/-- Multi-step trajectory existence and uniqueness for `IsDiscreteMicroRomTrajectory` under
orthonormality, small-step bound, and uniform electric-field bound along `discreteMicroRomSeq`. -/
theorem existsUnique_discreteMicroRomTrajectory_of_orthonormal_small_dt (G : PhaseSpaceGrid)
    {r : ℕ} {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    {dt : ℝ} (hdt : dt ≠ 0) {ε EBound : ℝ} (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hsmall : |dt / ε| * fpCollisionOpBound G EBound < 1)
    (hE : ∀ (n : ℕ) (p : Fin G.nx),
      |(discreteMicroRomSeq G Φ dt ε η ρ0 a0 n).2.1 p| ≤ EBound) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsDiscreteMicroRomTrajectory G Φ dt ε η traj.1 traj.2.1 traj.2.2 :=
  existsUnique_discreteMicroRomTrajectory_of_seq_isUnit G Φ hdt ε η ρ0 a0 fun n ↦
    isUnit_microRomImplicitMat_of_orthonormal_small_dt G hΦ (hE n) hsmall

/-- General multi-step trajectory existence and uniqueness for `IsMicroRomChebyshevTrajectory`
when `microRomImplicitMat` is invertible along `microRomChebyshevSeq`. -/
theorem existsUnique_microRomChebyshevTrajectory_of_seq_isUnit (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ) (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hunit : ∀ n : ℕ,
      IsUnit (microRomImplicitMat G Φ dt ε
        (microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0 n).2.1)) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η traj.1 traj.2.1 traj.2.2 := by
  let seq := microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0
  have hstep : ∀ n : ℕ,
      IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε η (seq n).1 (seq n).2.1
        (seq (n + 1)).1 (seq (n + 1)).2.1 (seq n).2.2 (seq (n + 1)).2.2 := fun n ↦ by
    rw [isMicroRomChebyshevStep_iff,
      isMicroRomChebyshevMicroEq_iff_linear_system G Φ eMin eMax he K hdt,
      isMicroRomChebyshevMacroEq_iff]
    exact (existsUnique_linear_microRom_step G Φ hdt ε η (seq n).1
      (microRomImplicitMat G Φ dt ε (seq n).2.1)
      (microRomChebyshevRhs G Φ eMin eMax he K dt ε (seq n).1 (seq n).2.1 (seq n).2.2)
      (macroFluxDivApprox G eMin eMax he K (seq n).1 (seq n).2.1) (hunit n)).1
  simpa only [isMicroRomChebyshevTrajectory_iff] using
    existsUnique_trajectory_of_step (IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε η)
      η ρ0 a0 seq rfl hstep fun n next hnext ↦
        (existsUnique_microRomChebyshevStep G Φ eMin eMax he K hdt ε η
          (seq n).1 (seq n).2.1 (seq n).2.2 (hunit n)).unique hnext (hstep n)

/-- Multi-step trajectory existence and uniqueness for `IsMicroRomChebyshevTrajectory` when
`microRomImplicitMat G Φ dt ε E` is invertible for every electric field `E`. -/
theorem existsUnique_microRomChebyshevTrajectory (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ) (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hunit : ∀ E : Fin G.nx → ℝ, IsUnit (microRomImplicitMat G Φ dt ε E)) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η traj.1 traj.2.1 traj.2.2 :=
  existsUnique_microRomChebyshevTrajectory_of_seq_isUnit G Φ eMin eMax he K hdt ε η ρ0 a0
    fun _ ↦ hunit _

/-- Multi-step trajectory existence and uniqueness for `IsMicroRomChebyshevTrajectory` under
global dissipativity of `reducedCollisionMatrix G Φ E`. -/
theorem existsUnique_microRomChebyshevTrajectory_of_nonpos_quadForm (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε) (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hquad : ∀ (E : Fin G.nx → ℝ) (a : Fin r → ℝ),
      dotProduct a (reducedCollisionMatrix G Φ E *ᵥ a) ≤ 0) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η traj.1 traj.2.1 traj.2.2 :=
  existsUnique_microRomChebyshevTrajectory G Φ eMin eMax he K hdt.ne' ε η ρ0 a0 fun E ↦
    isUnit_microRomImplicitMat_of_nonpos_quadForm G Φ hdt.le hε E (hquad E)

/-- Multi-step trajectory existence and uniqueness for `IsMicroRomChebyshevTrajectory` under
orthonormality, small-step bound, and uniform field bound along `microRomChebyshevSeq`. -/
theorem existsUnique_microRomChebyshevTrajectory_of_orthonormal_small_dt (G : PhaseSpaceGrid)
    {r : ℕ} {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) {dt : ℝ} (hdt : dt ≠ 0) {ε EBound : ℝ}
    (η ρ0 : Fin G.nx → ℝ) (a0 : Fin r → ℝ)
    (hsmall : |dt / ε| * fpCollisionOpBound G EBound < 1)
    (hE : ∀ (n : ℕ) (p : Fin G.nx),
      |(microRomChebyshevSeq G Φ eMin eMax he K dt ε η ρ0 a0 n).2.1 p| ≤ EBound) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin r → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = a0 ∧
        IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η traj.1 traj.2.1 traj.2.2 :=
  existsUnique_microRomChebyshevTrajectory_of_seq_isUnit G Φ eMin eMax he K hdt ε η ρ0 a0 fun n ↦
    isUnit_microRomImplicitMat_of_orthonormal_small_dt G hΦ (hE n) hsmall

end MultiStepTrajectorySolvability

end Papers.arxiv_2610_25569
