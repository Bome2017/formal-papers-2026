module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Citro, Davide Palitta, "Residual
   Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of
   BoostConv", arXiv:2603.20749 (v2), https://arxiv.org/abs/2603.20749. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Defs
public import Papers.arxiv_2603_20749.BroydenEquivalence

/-!
# Anderson Acceleration, Preconditioning, Periodic Activation, and Linear Systems

This module formalizes Section 3 (`sec:broyden`, Anderson acceleration and preconditioning),
periodic activation (`sec:boostconv`), and linear-system specializations (`subsec:linear`) of
`arXiv:2603.20749v2`:

1. **Anderson acceleration and stabilized variants (`main.tex:329--338, 487--490`)**:
   `andersonAccelStep_eq_andersonStep`, `stabilizedAndersonStep`, `stabilizedAndersonStep_def`,
   `stabilizedAndersonStep_eq_normal_of_injective`, `boostConv_step_eq_andersonAccelStep`,
   `boostConvRun_eq_andersonAccelStep_of_neg_smul_one`,
   `boostConvRun_eq_andersonStep_of_neg_smul_one`.
2. **Preconditioning equivalence and separation (`main.tex:491--495`)**:
   `basicStep_eq_preconditioned`,
   `transpose_mul_self_eq_pos_smul_one_iff_exists_nonzero_smul_unitaryGroup`,
   `isLeastSquaresSol_mul_iff_of_transpose_mul_eq_smul`,
   `boostConv_ne_preconditioned_anderson_counterexample`,
   `exists_boostConv_ne_preconditioned_anderson`,
   `boostConv_ne_preconditioned_anderson_iterates_counterexample`,
   `preconditioned_problem_not_equiv_of_not_isUnit`.
3. **Periodic activation (`main.tex:404--411`)**:
   `boostConvPeriodicStep`, `boostConvPeriodicStep_def`, `boostConvPeriodicRun`,
   `boostConvPeriodicRun_zero`, `boostConvPeriodicRun_succ`, `boostConvPeriodicStep_step`,
   `boostConvPeriodicRun_step`, `boostConvPeriodicRun_x_succ`, `boostConvPeriodicRun_active`,
   `boostConvPeriodicRun_inactive`, `boostConvPeriodicRun_one_eq_boostConvRun`,
   `boostConvPeriodicRun_period_two_witness`.
4. **Linear systems and Richardson specialization (`subsec:linear`, `main.tex:849--865`)**:
   `basicStep_linear`, `boostConvRun_richardson_eq_andersonAccelStep`.
-/

public section

namespace Papers.arxiv_2603_20749

open Matrix
open scoped ComplexOrder InnerProductSpace

private lemma toEuclideanLin_sub_apply {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v :=
  WithLp.ofLp_injective 2 (by ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])

private lemma toEuclideanLin_smul_apply {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v :=
  WithLp.ofLp_injective 2 (by ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])

private lemma toEuclideanLin_mul_apply {l n m : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec])

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (by ext i; simp [Matrix.toEuclideanLin])

private lemma boostConvStep_eq_of_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : N ≠ 0)
    {s : BoostConvState n} (hlt : s.colCount < N) :
    let xNext := s.x + B.toEuclideanLin s.xi
    let rCur := residual F s.x
    let rNext := residual F xNext
    let WNext := appendCol s.W (s.xi + rNext - rCur)
    let VNext := appendCol s.V (rCur - rNext)
    boostConvStep F B N s =
      { step := s.step + 1
        colCount := s.colCount + 1
        x := xNext
        W := WNext
        V := VNext
        xi := rNext + WNext.toEuclideanLin (VNext.pinv.toEuclideanLin rNext) } := by
  change (if N = 0 then _ else if s.colCount < N then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hN h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]

/-! ### Anderson acceleration, preconditioning, periodic activation & linear systems -/

section AndersonPrecondPeriodicLinear

private def diffWeight {m : ℕ} (γ : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases (motive := fun _ ↦ ℝ) (γ (Fin.last m))
    (fun p : Fin m ↦ γ p.castSucc - γ p.succ)

private lemma diffWeight_zero_eq {γ : Fin 1 → ℝ} : diffWeight γ 0 = γ 0 := by
  dsimp [diffWeight]; rw [← Fin.last_zero, Fin.lastCases_last]

private lemma diffWeight_succ {m : ℕ} (γ : Fin (m + 2) → ℝ) (i : Fin (m + 1)) :
    diffWeight γ i.succ = diffWeight (fun j : Fin (m + 1) ↦ γ j.succ) i := by
  cases i using Fin.lastCases with
  | last => dsimp [diffWeight]; rw [Fin.lastCases_last, Fin.lastCases_last]
  | cast p =>
    dsimp [diffWeight]
    have hs : p.castSucc.succ = p.succ.castSucc := rfl
    rw [hs, Fin.lastCases_castSucc, Fin.lastCases_castSucc, hs]

private lemma diffWeight_castZero {m : ℕ} (γ : Fin (m + 2) → ℝ) :
    diffWeight γ 0 = γ 0 - γ 1 := by
  dsimp [diffWeight]
  rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, Fin.lastCases_castSucc]
  rfl

private lemma sum_diff_telescope {m : ℕ} (γ : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), diffWeight γ i = γ 0 := by
  induction m with
  | zero => rw [Fin.sum_univ_one, diffWeight_zero_eq]
  | succ k ih =>
    rw [Fin.sum_univ_succ]; simp_rw [diffWeight_succ]; rw [ih, diffWeight_castZero]
    change γ 0 - γ 1 + γ 1 = γ 0; ring

/-- Bridge from `andersonAccelStep` (with `F x = x - G x` and `ΔX, ΔF` from a window `u` of
`m + 2` iterates `u 0 = x, ..., u (m + 1)`) to `andersonStep` in
`PaperLib.Analysis.FixedPoint.Defs` (`main.tex:329--331`). -/
theorem andersonAccelStep_eq_andersonStep {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (u : Fin (m + 2) → EuclideanSpace ℝ (Fin n))
    (γ : EuclideanSpace ℝ (Fin (m + 1))) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - G z
    let ΔX := ofCols fun j : Fin (m + 1) ↦ u j.castSucc - u j.succ
    let ΔF := ofCols fun j : Fin (m + 1) ↦ F (u j.castSucc) - F (u j.succ)
    let α : Fin (m + 2) → ℝ :=
      fun j ↦ Fin.cases (1 - γ 0)
        (fun i ↦ Fin.lastCases (γ (Fin.last m))
          (fun p ↦ γ p.castSucc - γ p.succ) i) j
    u 0 + β • F (u 0) - (ΔX + β • ΔF).toEuclideanLin γ =
      andersonStep G u α (-β) := by
  intro F ΔX ΔF α
  have hα : IsAffineWeight α := by
    rw [isAffineWeight_iff, Fin.sum_univ_succ]
    change (1 - γ 0) + ∑ i : Fin (m + 1), diffWeight γ i = 1
    rw [sum_diff_telescope]; ring
  rw [eq_comm, eq_add_of_sub_eq' (andersonStep_sub_zero G u hα (-β))]
  have hF0 : -β • andersonResidual G (u 0) = β • F (u 0) := by
    simp only [andersonResidual_apply, F, smul_sub]; module
  have hdiff : ∀ i : Fin (m + 1),
      ((-β) • (G (u 0) - G (u i.succ)) + (1 - (-β)) • (u 0 - u i.succ)) =
        (u 0 - u i.succ) + β • (F (u 0) - F (u i.succ)) := fun i ↦ by
    simp only [F]; module
  rw [hF0]
  simp_rw [hdiff]
  have hΔ : (ΔX + β • ΔF).toEuclideanLin γ =
      ∑ j : Fin (m + 1), γ j • ((u j.castSucc - u j.succ) +
        β • (F (u j.castSucc) - F (u j.succ))) := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      ofCols_toEuclideanLin, ofCols_toEuclideanLin, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_add, smul_comm β (γ j)]
  rw [hΔ, sub_eq_add_neg, sub_eq_add_neg]
  conv_rhs => rw [add_assoc]
  congr 1
  rw [add_left_cancel_iff, neg_inj]
  have htel : ∀ g : Fin (m + 2) → EuclideanSpace ℝ (Fin n),
      ∑ i : Fin (m + 1), α i.succ • (g 0 - g i.succ) =
        ∑ j : Fin (m + 1), γ j • (g j.castSucc - g j.succ) := fun g ↦ by
    clear F ΔX ΔF hα hF0 hdiff hΔ
    have hgen : ∀ (k : ℕ) (γ' : Fin (k + 1) → ℝ) (g' : Fin (k + 2) → EuclideanSpace ℝ (Fin n)),
        ∑ i : Fin (k + 1), diffWeight γ' i • (g' 0 - g' i.succ) =
          ∑ j : Fin (k + 1), γ' j • (g' j.castSucc - g' j.succ) := by
      intro k
      induction k with
      | zero => intro γ' g'; simp [diffWeight_zero_eq]
      | succ k ih =>
        intro γ' g'
        conv_lhs => rw [Fin.sum_univ_succ]
        conv_rhs => rw [Fin.sum_univ_succ]
        have ih' := ih (fun j : Fin (k + 1) ↦ γ' j.succ) (fun j ↦ g' j.succ)
        have hrewrite :
            ∑ x : Fin (k + 1), diffWeight γ' x.succ • (g' 0 - g' x.succ.succ) =
              ∑ x : Fin (k + 1),
                diffWeight γ' x.succ • ((g' 0 - g' 1) + (g' 1 - g' x.succ.succ)) :=
          Finset.sum_congr rfl fun x _ ↦ by congr 1; abel
        rw [hrewrite]
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, diffWeight_succ]
        have ih'' :
            ∑ i : Fin (k + 1), diffWeight (fun j ↦ γ' j.succ) i • (g' 1 - g' i.succ.succ) =
              ∑ j : Fin (k + 1), γ' j.succ • (g' j.succ.castSucc - g' j.succ.succ) := ih'
        rw [sum_diff_telescope, ih'', diffWeight_castZero]
        change (γ' 0 - γ' 1) • (g' 0 - g' 1) + (γ' 1 • (g' 0 - g' 1) +
            ∑ j : Fin (k + 1), γ' j.succ • (g' j.succ.castSucc - g' j.succ.succ)) =
          γ' 0 • (g' 0 - g' 1) +
            ∑ j : Fin (k + 1), γ' j.succ • (g' j.succ.castSucc - g' j.succ.succ)
        rw [← add_assoc, ← add_smul, sub_add_cancel]
    exact hgen m γ g
  have h1 := htel u
  have h2 := htel (fun j ↦ F (u j))
  simp_rw [smul_add, Finset.sum_add_distrib]
  have h2_pull : ∑ x : Fin (m + 1), α x.succ • (β • (F (u 0) - F (u x.succ))) =
      β • ∑ x : Fin (m + 1), α x.succ • (F (u 0) - F (u x.succ)) := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ ↦ smul_comm _ _ _
  rw [h2_pull, h1, h2, Finset.smul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- Stabilized Anderson acceleration step on an active column index family `idx : Fin d → ℕ`
(`main.tex:336--338`). -/
@[expose] noncomputable def stabilizedAndersonStep {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : Fin d → ℕ)
    (xCur : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  andersonAccelStep F β (deltaXIndexed x idx) (deltaFIndexed F x idx) xCur

/-- Definitional unfolding of `stabilizedAndersonStep`. -/
theorem stabilizedAndersonStep_def {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : Fin d → ℕ)
    (xCur : EuclideanSpace ℝ (Fin n)) :
    stabilizedAndersonStep F β x idx xCur =
      andersonAccelStep F β (deltaXIndexed x idx) (deltaFIndexed F x idx) xCur := rfl

/-- Normal-equation form of `stabilizedAndersonStep` when the retained columns `ΔF^{ℐ}` have
full column rank (`main.tex:336--338`). -/
theorem stabilizedAndersonStep_eq_normal_of_injective {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : Fin d → ℕ)
    (xCur : EuclideanSpace ℝ (Fin n))
    (hΔF : Function.Injective (deltaFIndexed F x idx).mulVec) :
    let ΔX := deltaXIndexed x idx
    let ΔF := deltaFIndexed F x idx
    stabilizedAndersonStep F β x idx xCur =
      xCur + β • F xCur -
        ((ΔX + β • ΔF) * ((ΔFᵀ * ΔF)⁻¹ * ΔFᵀ)).toEuclideanLin (F xCur) := by
  intro ΔX ΔF
  rw [stabilizedAndersonStep_def, andersonAccelStep_def,
    andersonGamma_eq_normal_of_injective hΔF, ← toEuclideanLin_mul_apply]

/-- Equivalence between Broyden-form `BoostConv` and Anderson acceleration when `B = -β I`
(`main.tex:487--488`). -/
theorem boostConv_step_eq_andersonAccelStep {n d : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (ΔX ΔF : Matrix (Fin n) (Fin d) ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    let B : Matrix (Fin n) (Fin n) ℝ := (-β) • 1
    xk - B.toEuclideanLin (F xk) -
        (ΔX - B * ΔF).toEuclideanLin (ΔF.pinv.toEuclideanLin (F xk)) =
      andersonAccelStep F β ΔX ΔF xk := by
  intro B
  have hB1 : B.toEuclideanLin (F xk) = (-β) • F xk := by
    dsimp [B]
    rw [toEuclideanLin_smul_apply, toEuclideanLin_one_apply]
  have hB2 : ΔX - B * ΔF = ΔX + β • ΔF := by
    dsimp [B]
    rw [Matrix.smul_mul, Matrix.one_mul, neg_smul, sub_neg_eq_add]
  rw [andersonAccelStep_def, andersonGamma_def, hB1, hB2, neg_smul, sub_neg_eq_add]

/-- Trajectory equivalence between plain `BoostConv` with `B = -β I` and `andersonAccelStep`. -/
theorem boostConvRun_eq_andersonAccelStep_of_neg_smul_one {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    {N : ℕ} (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let B : Matrix (Fin n) (Fin n) ℝ := (-β) • 1
    let x := fun j ↦ (boostConvRun F B N x₀ j).x
    let d := min N k
    (boostConvRun F B N x₀ (k + 1)).x =
      andersonAccelStep F β (deltaX x (k - d) d) (deltaF F x (k - d) d) (x k) := by
  intro B x d
  rw [boostConv_step_eq_broyden F B hN x₀ k]
  exact boostConv_step_eq_andersonAccelStep F β
    (deltaX x (k - d) d) (deltaF F x (k - d) d) (x k)

private def revPermMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i = Fin.rev j then 1 else 0

private lemma revPermMat_transpose (d : ℕ) : (revPermMat d)ᵀ = revPermMat d := by
  ext i j
  simp only [Matrix.transpose_apply, revPermMat, Matrix.of_apply]
  congr 1
  exact propext ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩

private lemma revPermMat_mul_self (d : ℕ) : revPermMat d * revPermMat d = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revPermMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp [Fin.rev_rev]
  · intro k _ hk
    simp [hk]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma ofCols_mul_revPermMat {n d : ℕ} (cols : Fin d → EuclideanSpace ℝ (Fin n)) :
    ofCols cols * revPermMat d = ofCols fun j ↦ cols (Fin.rev j) := by
  ext i j
  simp only [Matrix.mul_apply, ofCols_apply, revPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma pinv_mul_revPermMat {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    (A * revPermMat d).pinv = (revPermMat d)ᵀ * A.pinv := by
  set P := revPermMat d
  have hPPT : P * Pᵀ = 1 := by rw [revPermMat_transpose d, revPermMat_mul_self d]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (A * P) * (Pᵀ * A.pinv) * (A * P)
        = A * (P * Pᵀ) * (A.pinv * A) * P := by simp only [Matrix.mul_assoc]
      _ = (A * A.pinv * A) * P := by rw [hPPT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A * P := by rw [Matrix.mul_pinv_mul_self]
  · calc (Pᵀ * A.pinv) * (A * P) * (Pᵀ * A.pinv)
        = Pᵀ * A.pinv * A * (P * Pᵀ) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (A.pinv * A * A.pinv) := by rw [hPPT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pᵀ * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have hmul : (A * P) * (Pᵀ * A.pinv) = A * A.pinv := by
      calc (A * P) * (Pᵀ * A.pinv)
          = A * (P * Pᵀ) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = A * A.pinv := by rw [hPPT, Matrix.mul_one]
    rw [hmul]
    exact Matrix.isHermitian_mul_pinv A
  · have hmul : (Pᵀ * A.pinv) * (A * P) = Pᵀ * (A.pinv * A) * P := by simp only [Matrix.mul_assoc]
    rw [hmul]
    change (Pᵀ * (A.pinv * A) * P)ᴴ = Pᵀ * (A.pinv * A) * P
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    have hH : (A.pinv * A)ᵀ = A.pinv * A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul A).eq
    simp only [Matrix.mul_assoc, hH]

private lemma andersonAccelStep_castCols {n d₁ d₂ : ℕ} (h : d₁ = d₂)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (ΔX ΔF : Matrix (Fin n) (Fin d₁) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    andersonAccelStep F β (castCols h ΔX) (castCols h ΔF) x =
      andersonAccelStep F β ΔX ΔF x := by
  subst h
  simp

/-- End-to-end equivalence between plain `BoostConv` with `B = -β I` (`0 < N`, `1 ≤ k`) and
canonical `andersonStep` on the reversed sliding history window
`u j = (boostConvRun F B N x₀ (k - j.1)).x` (`main.tex:487--490`). -/
theorem boostConvRun_eq_andersonStep_of_neg_smul_one {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    {N : ℕ} (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ z - G z
    let B : Matrix (Fin n) (Fin n) ℝ := (-β) • 1
    let d := min N k
    let m := d - 1
    let u : Fin (m + 2) → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ (boostConvRun F B N x₀ (k - j.1)).x
    let ΔF := ofCols fun j : Fin (m + 1) ↦ F (u j.castSucc) - F (u j.succ)
    let γ := andersonGamma ΔF (F (u 0))
    let α : Fin (m + 2) → ℝ :=
      fun j ↦ Fin.cases (1 - γ 0)
        (fun i ↦ Fin.lastCases (γ (Fin.last m))
          (fun p ↦ γ p.castSucc - γ p.succ) i) j
    (boostConvRun F B N x₀ (k + 1)).x = andersonStep G u α (-β) := by
  intro F B d m u ΔF γ α
  set x : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (boostConvRun F B N x₀ j).x
  have hd : d = m + 1 := by dsimp [m, d]; omega
  have hdk : d ≤ k := Nat.min_le_right N k
  have hacc := boostConvRun_eq_andersonAccelStep_of_neg_smul_one F β hN x₀ k
  dsimp only at hacc
  set ΔX₀ : Matrix (Fin n) (Fin (m + 1)) ℝ := castCols hd (deltaX x (k - d) d)
  set ΔF₀ : Matrix (Fin n) (Fin (m + 1)) ℝ := castCols hd (deltaF F x (k - d) d)
  have hcast :
      andersonAccelStep F β (deltaX x (k - d) d) (deltaF F x (k - d) d) (x k) =
        andersonAccelStep F β ΔX₀ ΔF₀ (x k) := by
    simpa [ΔX₀, ΔF₀] using (andersonAccelStep_castCols hd F β
      (deltaX x (k - d) d) (deltaF F x (k - d) d) (x k)).symm
  have hidx : ∀ j : Fin (m + 1),
      k - d + (Fin.rev j).1 + 1 = k - j.1 ∧ k - d + (Fin.rev j).1 = k - (j.1 + 1) := by
    intro j; have hj := Fin.val_rev j; have hjm := Nat.lt_succ_iff.mp j.isLt; rw [hj]; omega
  set P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := revPermMat (m + 1)
  set ΔXrev : Matrix (Fin n) (Fin (m + 1)) ℝ :=
    ofCols fun j : Fin (m + 1) ↦ u j.castSucc - u j.succ
  have hΔX₀ : ΔX₀ * P = ΔXrev := by
    dsimp [ΔX₀, deltaX_def, P, ΔXrev]; rw [castCols_ofCols, ofCols_mul_revPermMat]
    ext i j; simp only [ofCols_apply]
    change (x (k - d + (Fin.rev j).1 + 1) - x (k - d + (Fin.rev j).1)) i = _
    rw [(hidx j).1, (hidx j).2]; rfl
  have hΔF₀ : ΔF₀ * P = ΔF := by
    dsimp [ΔF₀, deltaF_def, P, ΔF]; rw [castCols_ofCols, ofCols_mul_revPermMat]
    ext i j; simp only [ofCols_apply]
    change (F (x (k - d + (Fin.rev j).1 + 1)) - F (x (k - d + (Fin.rev j).1))) i = _
    rw [(hidx j).1, (hidx j).2]; rfl
  have hPPT : P * Pᵀ = 1 := by dsimp [P]; rw [revPermMat_transpose, revPermMat_mul_self]
  have hpinv : ΔF.pinv = Pᵀ * ΔF₀.pinv := by rw [← hΔF₀]; exact pinv_mul_revPermMat ΔF₀
  have hmat : (ΔX₀ + β • ΔF₀) * ΔF₀.pinv = (ΔXrev + β • ΔF) * ΔF.pinv := by
    calc (ΔX₀ + β • ΔF₀) * ΔF₀.pinv
        = (ΔX₀ + β • ΔF₀) * (P * Pᵀ) * ΔF₀.pinv := by rw [hPPT, Matrix.mul_one]
      _ = ((ΔX₀ + β • ΔF₀) * P) * (Pᵀ * ΔF₀.pinv) := by simp only [Matrix.mul_assoc]
      _ = (ΔX₀ * P + β • (ΔF₀ * P)) * (Pᵀ * ΔF₀.pinv) := by rw [Matrix.add_mul, Matrix.smul_mul]
      _ = (ΔXrev + β • ΔF) * ΔF.pinv := by rw [hΔX₀, hΔF₀, ← hpinv]
  have hu0 : u 0 = x k := by change x (k - 0) = x k; simp
  have hlin : (ΔX₀ + β • ΔF₀).toEuclideanLin (ΔF₀.pinv.toEuclideanLin (F (x k))) =
      (ΔXrev + β • ΔF).toEuclideanLin γ := by
    dsimp [γ]
    rw [andersonGamma_def, hu0, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hmat]
  rw [hacc, hcast, andersonAccelStep_def, andersonGamma_def, hlin, ← hu0]
  exact andersonAccelStep_eq_andersonStep G β u γ

/-- Preconditioned reformulation of the basic iteration (`main.tex:491--495`): for `β ≠ 0`,
`basicStep F B x = x + β (- (1 / β) B F(x))`. -/
theorem basicStep_eq_preconditioned {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    basicStep F B x = x + β • (-((1 / β) • B.toEuclideanLin (F x))) := by
  rw [basicStep_def, smul_neg, smul_smul, mul_one_div_cancel hβ, one_smul, sub_eq_add_neg]

/-- Characterization of scalar-multiple orthogonal matrices (`main.tex:495`): `Bᵀ * B = α • 1`
for some `α > 0` if and only if `B = c • U` for some `c ≠ 0` and orthogonal matrix
`U ∈ unitaryGroup (Fin n) ℝ`. -/
theorem transpose_mul_self_eq_pos_smul_one_iff_exists_nonzero_smul_unitaryGroup {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (∃ α : ℝ, 0 < α ∧ Bᵀ * B = α • (1 : Matrix (Fin n) (Fin n) ℝ)) ↔
      (∃ (c : ℝ) (U : Matrix (Fin n) (Fin n) ℝ),
        c ≠ 0 ∧ U ∈ unitaryGroup (Fin n) ℝ ∧ B = c • U) := by
  constructor
  · rintro ⟨α, hα, hB⟩
    refine ⟨Real.sqrt α, (Real.sqrt α)⁻¹ • B, (Real.sqrt_pos.mpr hα).ne', ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB, smul_smul,
        ← _root_.mul_inv_rev, Real.mul_self_sqrt hα.le, inv_mul_cancel₀ hα.ne', one_smul]
    · rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_smul]
  · rintro ⟨c, U, hc, hU, rfl⟩
    refine ⟨c ^ 2, sq_pos_of_ne_zero hc, ?_⟩
    have hUTU : Uᵀ * U = 1 := by
      rw [Matrix.mem_unitaryGroup_iff'] at hU
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hUTU]

/-- Preconditioned least-squares equivalence (`main.tex:491--495`): if `Bᵀ * B = α • 1` with
`0 < α` (so `B` is a positive scalar multiple of an orthogonal matrix), then preconditioning the
least-squares problem by `B` preserves all minimizers as well as the minimum-norm Moore–Penrose
coefficient vector. -/
theorem isLeastSquaresSol_mul_iff_of_transpose_mul_eq_smul {n d : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    (hB : Bᵀ * B = α • (1 : Matrix (Fin n) (Fin n) ℝ)) (hα : 0 < α)
    (ΔF : Matrix (Fin n) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin n))
    (γ : EuclideanSpace ℝ (Fin d)) :
    ((B * ΔF).IsLeastSquaresSol (B.toEuclideanLin f) γ ↔ ΔF.IsLeastSquaresSol f γ) ∧
      (B * ΔF).pinv.toEuclideanLin (B.toEuclideanLin f) = ΔF.pinv.toEuclideanLin f := by
  have hiff : ∀ γ' : EuclideanSpace ℝ (Fin d),
      (B * ΔF).IsLeastSquaresSol (B.toEuclideanLin f) γ' ↔ ΔF.IsLeastSquaresSol f γ' := by
    intro γ'
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hgram : (B * ΔF)ᵀ * (B * ΔF) = α • (ΔFᵀ * ΔF) := by
      calc (B * ΔF)ᵀ * (B * ΔF)
          = ΔFᵀ * (Bᵀ * B) * ΔF := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = ΔFᵀ * (α • (1 : Matrix (Fin n) (Fin n) ℝ)) * ΔF := by rw [hB]
        _ = α • (ΔFᵀ * ΔF) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hrhs : (B * ΔF)ᵀ *ᵥ (B.toEuclideanLin f).ofLp = α • (ΔFᵀ *ᵥ f.ofLp) := by
      have hBf : (B.toEuclideanLin f).ofLp = B *ᵥ f.ofLp := rfl
      rw [hBf, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc ΔFᵀ Bᵀ B, hB,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    rw [hgram, hrhs, Matrix.smul_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg (α • ·) h⟩
    simpa [smul_smul, hα.ne'] using congrArg (α⁻¹ • ·) h
  refine ⟨hiff γ, ?_⟩
  have hu1 : ΔF.IsLeastSquaresSol f ((B * ΔF).pinv.toEuclideanLin (B.toEuclideanLin f)) :=
    (hiff _).mp (Matrix.isLeastSquaresSol_pinv (B * ΔF) (B.toEuclideanLin f))
  have hu2 : (B * ΔF).IsLeastSquaresSol (B.toEuclideanLin f) (ΔF.pinv.toEuclideanLin f) :=
    (hiff _).mpr (Matrix.isLeastSquaresSol_pinv ΔF f)
  exact (Matrix.norm_eq_norm_pinv_iff_eq hu1).mp
    (le_antisymm (Matrix.norm_pinv_toEuclideanLin_le hu2) (Matrix.norm_pinv_toEuclideanLin_le hu1))

/-- Concrete separation between `BoostConv` and preconditioned Anderson acceleration for a general
invertible `B` (`main.tex:491--495`): for `B = diag(1, 2)`, `ΔF = (1, 1)ᵀ`, and `f = (1, 0)`,
`B` is invertible (`IsUnit B`), yet `ΔF† f ≠ (B ΔF)† (B f)`. -/
theorem boostConv_ne_preconditioned_anderson_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then 0 else 2)
    let ΔF : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    IsUnit B ∧
      ΔF.pinv.toEuclideanLin f ≠ (B * ΔF).pinv.toEuclideanLin (B.toEuclideanLin f) := by
  intro B ΔF f
  refine ⟨?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, show B.det = 2 by simp [B, Matrix.det_fin_two]]; norm_num
  · intro heq
    set γ : EuclideanSpace ℝ (Fin 1) := ΔF.pinv.toEuclideanLin f
    have h1 : ΔF.IsLeastSquaresSol f γ := Matrix.isLeastSquaresSol_pinv ΔF f
    have h2 : (B * ΔF).IsLeastSquaresSol (B.toEuclideanLin f) γ := by
      rw [heq]; exact Matrix.isLeastSquaresSol_pinv (B * ΔF) (B.toEuclideanLin f)
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at h1 h2
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
    have h10 := congrFun h1 0
    have h20 := congrFun h2 0
    have hBf : (B.toEuclideanLin f).ofLp = B *ᵥ f.ofLp := rfl
    rw [hBf] at h20
    simp only [B, ΔF, f, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h20
    linarith

/-- Existential separation between `BoostConv` and preconditioned Anderson acceleration for
invertible `B` (`main.tex:491--495`). -/
theorem exists_boostConv_ne_preconditioned_anderson :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (ΔF : Matrix (Fin 2) (Fin 1) ℝ)
      (f : EuclideanSpace ℝ (Fin 2)),
      IsUnit B ∧
        ΔF.pinv.toEuclideanLin f ≠ (B * ΔF).pinv.toEuclideanLin (B.toEuclideanLin f) :=
  ⟨_, _, _, boostConv_ne_preconditioned_anderson_counterexample⟩

/-- Concrete separation of both least-squares coefficients and resulting iterates between
`BoostConv` and preconditioned Anderson acceleration for a general invertible `B`
(`main.tex:491--495`). -/
theorem boostConv_ne_preconditioned_anderson_iterates_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then 0 else 2)
    let ΔX : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let ΔF : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let xk : EuclideanSpace ℝ (Fin 2) := 0
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ z + WithLp.toLp 2 ![(1 : ℝ), 0]
    IsUnit B ∧
      ΔF.pinv.toEuclideanLin (F xk) ≠ (B * ΔF).pinv.toEuclideanLin (B.toEuclideanLin (F xk)) ∧
      xk - B.toEuclideanLin (F xk) -
          (ΔX - B * ΔF).toEuclideanLin (ΔF.pinv.toEuclideanLin (F xk)) ≠
        xk - B.toEuclideanLin (F xk) -
          (ΔX - B * ΔF).toEuclideanLin
            ((B * ΔF).pinv.toEuclideanLin (B.toEuclideanLin (F xk))) := by
  intro B ΔX ΔF xk F
  have hunit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, show B.det = 2 by simp [B, Matrix.det_fin_two]]
    norm_num
  have hFxk : F xk = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    simp [F, xk]
  set γ₁ : EuclideanSpace ℝ (Fin 1) := ΔF.pinv.toEuclideanLin (F xk)
  set γ₂ : EuclideanSpace ℝ (Fin 1) := (B * ΔF).pinv.toEuclideanLin (B.toEuclideanLin (F xk))
  have h1 : ΔF.IsLeastSquaresSol (F xk) γ₁ := Matrix.isLeastSquaresSol_pinv ΔF (F xk)
  have h2 : (B * ΔF).IsLeastSquaresSol (B.toEuclideanLin (F xk)) γ₂ :=
    Matrix.isLeastSquaresSol_pinv (B * ΔF) (B.toEuclideanLin (F xk))
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at h1 h2
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  have h10 := congrFun h1 0
  have h20 := congrFun h2 0
  have hBf : (B.toEuclideanLin (F xk)).ofLp = B *ᵥ (F xk).ofLp := rfl
  rw [hBf, hFxk] at h20
  rw [hFxk] at h10
  simp only [B, ΔF, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h20
  refine ⟨hunit, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    linarith
  · intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    change (xk - B.toEuclideanLin (F xk) - (ΔX - B * ΔF).toEuclideanLin γ₁).ofLp 1 =
      (xk - B.toEuclideanLin (F xk) - (ΔX - B * ΔF).toEuclideanLin γ₂).ofLp 1 at hcoord
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at hcoord
    have heval : ∀ γ : EuclideanSpace ℝ (Fin 1),
        ((ΔX - B * ΔF).toEuclideanLin γ).ofLp 1 = (-2 : ℝ) * γ 0 := by
      intro γ
      change ((ΔX - B * ΔF) *ᵥ γ.ofLp) 1 = (-2 : ℝ) * γ 0
      simp only [ΔX, B, ΔF, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      ring
    rw [heval γ₁, heval γ₂] at hcoord
    linarith

/-- Equivalence and non-equivalence of the preconditioned problem `(1 / β) B F(x) = 0`
(`main.tex:491--495`): for invertible `B` and `β ≠ 0`, `(1 / β) B F(x) = 0 ↔ F(x) = 0`, whereas
for singular `B` and surjective `F` there exists `x` with `(1 / β) B F(x) = 0` and `F(x) ≠ 0`. -/
theorem preconditioned_problem_not_equiv_of_not_isUnit {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (IsUnit B →
      ∀ (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
        ((1 / β) • B).toEuclideanLin (F x) = 0 ↔ F x = 0) ∧
    (¬ IsUnit B →
      ∀ {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        Function.Surjective F →
        ∃ x : EuclideanSpace ℝ (Fin n),
          ((1 / β) • B).toEuclideanLin (F x) = 0 ∧ F x ≠ 0) := by
  refine ⟨fun hB F x ↦ ?_, fun hB F hF ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hB
    refine ⟨fun h ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
    rw [toEuclideanLin_smul_apply] at h
    have h0 : (u : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (F x) = 0 :=
      (smul_eq_zero.mp h).resolve_left (one_div_ne_zero hβ)
    let Binv : Matrix (Fin n) (Fin n) ℝ := ↑u⁻¹
    have hinv : Binv * (u : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      change (↑(u⁻¹ * u) : Matrix (Fin n) (Fin n) ℝ) = 1
      simp
    have h1 := congrArg Binv.toEuclideanLin h0
    rw [← toEuclideanLin_mul_apply, hinv, toEuclideanLin_one_apply, map_zero] at h1
    exact h1
  · have hdet : B.det = 0 := by
      by_contra hne
      exact hB ((Matrix.isUnit_iff_isUnit_det B).mpr (Ne.isUnit hne))
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := by
      intro hw
      exact hv_ne (congrArg (WithLp.ofLp (p := 2)) hw)
    have hw_mul : B.toEuclideanLin w = 0 := by
      apply WithLp.ofLp_injective 2
      change B *ᵥ v = 0
      exact hv_mul
    obtain ⟨x, hx⟩ := hF w
    refine ⟨x, ?_, ?_⟩
    · rw [hx, toEuclideanLin_smul_apply, hw_mul, smul_zero]
    · rw [hx]
      exact hw_ne

/-- One step of periodic `BoostConv` with period `p` (`main.tex:404--411`): activates
`boostConvStep` when `0 < p ∧ p ∣ (s.step + 1)`, and otherwise advances `x` via
`s.x + B.toEuclideanLin s.xi` while preserving `W`, `V` and resetting `xi` to
`residual F xNext`. -/
@[expose] noncomputable def boostConvPeriodicStep {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (s : BoostConvState n) : BoostConvState n :=
  if 0 < p ∧ p ∣ (s.step + 1) then
    boostConvStep F B N s
  else
    let xNext := s.x + B.toEuclideanLin s.xi
    { step := s.step + 1
      colCount := s.colCount
      x := xNext
      W := s.W
      V := s.V
      xi := residual F xNext }

/-- Definitional unfolding of `boostConvPeriodicStep`. -/
theorem boostConvPeriodicStep_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (s : BoostConvState n) :
    boostConvPeriodicStep F B N p s =
      if 0 < p ∧ p ∣ (s.step + 1) then
        boostConvStep F B N s
      else
        let xNext := s.x + B.toEuclideanLin s.xi
        { step := s.step + 1
          colCount := s.colCount
          x := xNext
          W := s.W
          V := s.V
          xi := residual F xNext } := rfl

/-- Run `k` steps of periodic `BoostConv` with period `p` starting from `x₀`. -/
@[expose] noncomputable def boostConvPeriodicRun {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → BoostConvState n
  | 0 => boostConvInit F x₀
  | k + 1 => boostConvPeriodicStep F B N p (boostConvPeriodicRun F B N p x₀ k)

theorem boostConvPeriodicRun_zero {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    boostConvPeriodicRun F B N p x₀ 0 = boostConvInit F x₀ := rfl

theorem boostConvPeriodicRun_succ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    boostConvPeriodicRun F B N p x₀ (k + 1) =
      boostConvPeriodicStep F B N p (boostConvPeriodicRun F B N p x₀ k) := rfl

@[simp, grind =]
theorem boostConvPeriodicStep_step {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (s : BoostConvState n) :
    (boostConvPeriodicStep F B N p s).step = s.step + 1 := by
  rw [boostConvPeriodicStep_def]
  split_ifs <;> simp

@[simp, grind =]
theorem boostConvPeriodicRun_step {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (boostConvPeriodicRun F B N p x₀ k).step = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [boostConvPeriodicRun_succ, boostConvPeriodicStep_step, ih]

/-- Iterate transition identity for `boostConvPeriodicRun`: every step uses `s_k.xi`. -/
theorem boostConvPeriodicRun_x_succ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (boostConvPeriodicRun F B N p x₀ (k + 1)).x =
      (boostConvPeriodicRun F B N p x₀ k).x +
        B.toEuclideanLin (boostConvPeriodicRun F B N p x₀ k).xi := by
  rw [boostConvPeriodicRun_succ, boostConvPeriodicStep_def]
  split_ifs
  · set sk := boostConvPeriodicRun F B N p x₀ k
    change BoostConvState.x (if N = 0 then _ else if sk.colCount < N then _ else _) = _
    split_ifs <;> rfl
  · rfl

/-- At active iterations (`0 < p ∧ p ∣ (k + 1)`), periodic `BoostConv` transitions via
`boostConvStep` (`main.tex:404--411`). -/
theorem boostConvPeriodicRun_active {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hact : 0 < p ∧ p ∣ (k + 1)) :
    boostConvPeriodicRun F B N p x₀ (k + 1) =
      boostConvStep F B N (boostConvPeriodicRun F B N p x₀ k) := by
  rw [boostConvPeriodicRun_succ, boostConvPeriodicStep_def, boostConvPeriodicRun_step]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hact)

/-- At inactive iterations (`¬ (0 < p ∧ p ∣ (k + 1))`), periodic `BoostConv` advances `x` using
`s.xi`, preserves `colCount`, `W`, and `V`, and resets `xi` to `residual F xNext`
(`main.tex:404--411`). -/
theorem boostConvPeriodicRun_inactive {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N p : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hinact : ¬ (0 < p ∧ p ∣ (k + 1))) :
    let s := boostConvPeriodicRun F B N p x₀ k
    let xNext := s.x + B.toEuclideanLin s.xi
    boostConvPeriodicRun F B N p x₀ (k + 1) =
      { step := k + 1
        colCount := s.colCount
        x := xNext
        W := s.W
        V := s.V
        xi := residual F xNext } := by
  intro s xNext
  rw [boostConvPeriodicRun_succ, boostConvPeriodicStep_def, boostConvPeriodicRun_step]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hinact h)

/-- Periodic `BoostConv` with period `p = 1` coincides identically with plain `boostConvRun`. -/
theorem boostConvPeriodicRun_one_eq_boostConvRun {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    boostConvPeriodicRun F B N 1 x₀ k = boostConvRun F B N x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [boostConvPeriodicRun_succ, boostConvRun_succ, ih, boostConvPeriodicStep_def,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨Nat.one_pos, one_dvd _⟩)]

/-- Non-vacuity witness for periodic `BoostConv` (`p = 2`, `N = 2`, `main.tex:404--411`):
for `F(z) = (1/2) z`, `B = 1`, `x₀ = 1`, step `1` is inactive (`colCount = 0`), step `2` activates
(`colCount = 1` and `xi₂ ≠ r₂`), and step `3` uses `xi₂` to reach `x₃ = 0 ≠ basicStep F 1 x₂`. -/
theorem boostConvPeriodicRun_period_two_witness :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ (1 / 2 : ℝ) • z
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let s := boostConvPeriodicRun F 1 2 2 x₀
    (s 1).colCount = 0 ∧
      (s 2).colCount = 1 ∧
      (s 2).xi ≠ residual F (s 2).x ∧
      (s 3).colCount = 1 ∧
      (s 3).x = (s 2).x + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (s 2).xi ∧
      (s 3).x ≠ basicStep F 1 (s 2).x := by
  intro F x₀ s
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℝ)]
  let xi₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 / 4 : ℝ)]
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 / 4 : ℝ)]
  let r₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 / 8 : ℝ)]
  let xi₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 / 4 : ℝ)]
  let W₂ : Matrix (Fin 1) (Fin 1) ℝ := (-1 / 8 : ℝ) • 1
  let V₂ : Matrix (Fin 1) (Fin 1) ℝ := (-1 / 8 : ℝ) • 1
  let s₁ : BoostConvState 1 :=
    { step := 1, colCount := 0, x := x₁, W := 0, V := 0, xi := xi₁ }
  have hx1_eq : (s 0).x + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (s 0).xi = x₁ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    change (x₀ + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (residual F x₀)).ofLp 0 = x₁.ofLp 0
    rw [residual_def, toEuclideanLin_one_apply]
    simp [F, x₀, x₁]; norm_num
  have hxi1_eq : residual F x₁ = xi₁ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    rw [residual_def]; simp [F, x₁, xi₁]; norm_num
  have h1 : s 1 = s₁ := by
    dsimp [s]
    rw [boostConvPeriodicRun_inactive F 1 2 2 x₀ (k := 0) (by decide), hx1_eq, hxi1_eq]
    rfl
  have hcol1 : (s 1).colCount = 0 := by rw [h1]
  have hx2_eq : s₁.x + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin s₁.xi = x₂ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [s₁, x₁, xi₁, x₂]; norm_num
  have hr2_eq : residual F x₂ = r₂ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    rw [residual_def]; simp [F, x₂, r₂]; norm_num
  have hW2_eq : appendCol (0 : Matrix (Fin 1) (Fin 0) ℝ) (xi₁ + r₂ - residual F x₁) = W₂ := by
    ext i j
    rw [show i = 0 from Fin.ext (by omega), show j = Fin.last 0 from Fin.ext (by omega),
      appendCol_apply_last, residual_def]
    simp [W₂, xi₁, r₂, F, x₁]; norm_num
  have hV2_eq : appendCol (0 : Matrix (Fin 1) (Fin 0) ℝ) (residual F x₁ - r₂) = V₂ := by
    ext i j
    rw [show i = 0 from Fin.ext (by omega), show j = Fin.last 0 from Fin.ext (by omega),
      appendCol_apply_last, residual_def]
    simp [V₂, r₂, F, x₁]; norm_num
  have hV2_inv : V₂ * ((-8 : ℝ) • 1) = 1 ∧ ((-8 : ℝ) • 1) * V₂ = 1 := by
    refine ⟨?_, ?_⟩ <;> [change ((-1 / 8 : ℝ) • 1) * ((-8 : ℝ) • 1) = 1;
      change ((-8 : ℝ) • 1) * ((-1 / 8 : ℝ) • 1) = 1] <;>
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hV2_pinv : V₂.pinv = (-8 : ℝ) • 1 := by
    have hunit : IsUnit V₂ := ⟨⟨V₂, (-8 : ℝ) • 1, hV2_inv.1, hV2_inv.2⟩, rfl⟩
    rw [Matrix.IsUnit.pinv_eq_inv hunit]
    exact Matrix.inv_eq_right_inv hV2_inv.1
  have hxi2_eq : r₂ + W₂.toEuclideanLin (V₂.pinv.toEuclideanLin r₂) = xi₂ := by
    rw [hV2_pinv, toEuclideanLin_smul_apply, toEuclideanLin_one_apply,
      toEuclideanLin_smul_apply, toEuclideanLin_one_apply]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [r₂, xi₂]; norm_num
  have h1' : boostConvPeriodicRun F 1 2 2 x₀ 1 = s₁ := h1
  have h2 : s 2 = { step := 2, colCount := 1, x := x₂, W := W₂, V := V₂, xi := xi₂ } := by
    dsimp [s]
    rw [boostConvPeriodicRun_active F 1 2 2 x₀ (k := 1) (by decide), h1',
      boostConvStep_eq_of_lt F 1 (N := 2) (by decide) (by decide)]
    rw [hx2_eq, hr2_eq, hW2_eq, hV2_eq, hxi2_eq]
  have hcol2 : (s 2).colCount = 1 := by rw [h2]
  have hxi2_ne : (s 2).xi ≠ residual F (s 2).x := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [h2, hr2_eq] at h0
    simp [xi₂, r₂] at h0
    norm_num at h0
  have h3 : s 3 =
      { step := 3, colCount := (s 2).colCount,
        x := (s 2).x + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (s 2).xi,
        W := (s 2).W, V := (s 2).V,
        xi := residual F ((s 2).x + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (s 2).xi) } := by
    dsimp [s]
    exact boostConvPeriodicRun_inactive F 1 2 2 x₀ (k := 2) (by decide)
  have hcol3 : (s 3).colCount = 1 := by rw [h3, hcol2]
  have hx3 : (s 3).x = (s 2).x + (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (s 2).xi := by
    rw [h3]
  have hx3_ne : (s 3).x ≠ basicStep F 1 (s 2).x := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hx3, h2, basicStep_def, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h0
    simp [x₂, xi₂, F] at h0
    norm_num at h0
  exact ⟨hcol1, hcol2, hxi2_ne, hcol3, hx3, hx3_ne⟩

/-- Linear system specialization (`subsec:linear`, `main.tex:849--858`): for `F(x) = A x - b`,
one basic step is `x + B (b - A x) = (I - B A) x + B b`. -/
theorem basicStep_linear {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    basicStep (fun z ↦ A.toEuclideanLin z - b) B x =
      (1 - B * A).toEuclideanLin x + B.toEuclideanLin b := by
  rw [basicStep_def, map_sub, toEuclideanLin_sub_apply,
    toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  abel

/-- Richardson specialization (`B = I`, `main.tex:855, 865`): for a linear system `F(x) = A x - b`,
plain `BoostConv` with `B = 1` agrees with Anderson acceleration with mixing parameter `β = -1`. -/
theorem boostConvRun_richardson_eq_andersonAccelStep {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {N : ℕ} (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ A.toEuclideanLin z - b
    let x := fun j ↦ (boostConvRun F 1 N x₀ j).x
    let d := min N k
    (boostConvRun F 1 N x₀ (k + 1)).x =
      andersonAccelStep F (-1) (deltaX x (k - d) d) (deltaF F x (k - d) d) (x k) := by
  intro F x d
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = (-(-1 : ℝ)) • 1 := by simp
  have heq := boostConvRun_eq_andersonAccelStep_of_neg_smul_one F (-1) hN x₀ k
  dsimp only at heq
  rw [← h1] at heq
  exact heq

end AndersonPrecondPeriodicLinear

end Papers.arxiv_2603_20749
