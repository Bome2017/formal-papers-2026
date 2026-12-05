/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hartz, John E. McCarthy, "From
   Clouatre-Ostermann-Ransford to Okubo-Ando", arXiv:2606.02922,
   https://arxiv.org/abs/2606.02922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02922.MainTheorem

/-!
# Proof of the Okubo–Ando Theorem (Section 3, `\label{secoa}`)

This module formalizes Section 3 and Theorem 1.3 (`\label{thm:OA}`) of Michael Hartz and John E.
McCarthy, *From Clouâtre–Ostermann–Ransford to Okubo–Ando* (`arXiv:2606.02922v1`), strictly inside
`namespace Papers.arxiv_2606_02922`:

1. **`norm_aeval_le_naive_of_isClassCRho`** (`CORtoOA.tex` lines 237–240): the naive bound
   `‖f(T)‖ ≤ ρ ‖f‖_{closedBall 0 1} + |ρ - 1| |f(0)|` deduced directly from the polynomial
   `ρ`-dilation identity `(1)`.
2. **`closedDiskPolyFunCalc` & `continuous_closedDiskPolyFunCalc_of_isClassCRho`**: polynomial
   functional calculus `closedDiskPolyOpAlg →ₐ[ℂ] B(H)` and its continuity for every `T ∈ C_ρ`.
3. **`thm_OA_matrix_ineq` & `thm_OA_ineq`** (`\label{eqn:OA_ineq}`, `CORtoOA.tex` lines 232–235,
   248): for `ρ ≥ 1` and `T ∈ C_ρ`, the matrix-valued and scalar Okubo–Ando inequalities
   `‖P(T)‖ ≤ ρ ‖P‖_{closedBall 0 1}` and `‖f(T)‖ ≤ ρ ‖f‖_{closedBall 0 1}`.
4. **`isCompleteContraction_conjCLM_closedDiskPolyFunCalc_iff` &
   `cbNorm_closedDiskPolyFunCalc_eq_sInf_conditionNumber`** (`CORtoOA.tex` lines 249–253):
   specialization of Paulsen's similarity theorem to the polynomial functional calculus `f ↦ f(T)`.
5. **`thm_OA`** (Theorem 1.3, `\label{thm:OA}`, `CORtoOA.tex` lines 108–112, 256–262): every
   `T ∈ C_ρ` (`ρ ≥ 1`) admits an invertible `S : (H →L[ℂ] H)ˣ` with `‖S⁻¹ T S‖ ≤ 1` and
   `‖S‖ ‖S⁻¹‖ ≤ ρ`.
6. **`thm_OA_implies_OA_ineq` & `exists_thm_OA_witness_of_gt_one`**: converse implication from
   `thm_OA` to `(2)` (`CORtoOA.tex` lines 230–235) and non-contraction sharpness witnesses
   `T ∈ C_ρ` (`ρ > 1`) achieving exact condition number `‖S‖ ‖S⁻¹‖ = ρ`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2606_02922

universe u

/-! ### 1. Polynomial Supremum Bounds and the Naive Class `C_ρ` Estimate -/

section NaiveBound

private lemma bddAbove_norm_eval_closedBall (p : Polynomial ℂ) :
    BddAbove (Set.range fun z : Metric.closedBall (0 : ℂ) 1 ↦ ‖p.eval z.1‖) := by
  have himg :
      (Set.range fun z : Metric.closedBall (0 : ℂ) 1 ↦ ‖p.eval z.1‖) =
        (fun z : ℂ ↦ ‖p.eval z‖) '' Metric.closedBall (0 : ℂ) 1 := by
    ext r; simp [Set.mem_image]
  rw [himg]
  exact ((isCompact_closedBall (0 : ℂ) 1).image p.continuous.norm).bddAbove

private lemma norm_eval_zero_le_iSup_closedBall (p : Polynomial ℂ) :
    ‖p.eval 0‖ ≤ ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖ :=
  le_ciSup (bddAbove_norm_eval_closedBall p) ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private lemma opNorm_one_le {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

/-- **Naive polynomial bound (`CORtoOA.tex`, lines 237–240)**: if `T` is of class `C_ρ`, then for
every polynomial `f ∈ ℂ[z]`,
`‖f(T)‖ ≤ ρ * sup_{|z| ≤ 1} |f(z)| + |ρ - 1| * |f(0)|`. -/
theorem norm_aeval_le_naive_of_isClassCRho {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H}
    (hT : IsClassCRho ρ T) (f : Polynomial ℂ) :
    ‖Polynomial.aeval T f‖ ≤
      ρ * (⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖) + |ρ - 1| * ‖f.eval 0‖ := by
  obtain ⟨K, _, _, _, I, U, hDil⟩ := hT.exists_poly_dilation
  have hρ_pos : 0 < ρ := hT.pos
  have heq : Polynomial.aeval T f =
      ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
        I.toContinuousLinearMap) -
        (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) :=
    eq_sub_of_add_eq (hDil f)
  have hcomp_le :
      ‖(Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
        I.toContinuousLinearMap‖ ≤
        ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖ := by
    let F : Matrix (Fin 1) (Fin 1) (Polynomial ℂ) := Matrix.of fun _ _ ↦ f
    have h1 := matrixNorm_map_compression_le I 1 1
      (F.map fun p ↦ Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap p)
    have h2 := OperatorDilation.matrixNorm_aeval_unitary_le_closedBall U 1 1 F
    have hmapL :
        ((F.map fun p ↦ Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap p).map
            fun X ↦ X.compression I.toContinuousLinearMap) =
          Matrix.of fun _ _ ↦
            (Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
              I.toContinuousLinearMap :=
      Matrix.ext fun _ _ ↦ rfl
    rw [hmapL, OperatorSpace.matrixNorm_one_one] at h1
    have hR : (⨆ z : Metric.closedBall (0 : ℂ) 1,
          Matrix.l2OpNorm (F.map fun p ↦ p.eval z.1)) =
        ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖ := by
      refine iSup_congr fun z ↦ ?_
      have hmat : (F.map fun p ↦ p.eval z.1) = Matrix.of fun _ _ : Fin 1 ↦ f.eval z.1 :=
        Matrix.ext fun _ _ ↦ rfl
      rw [hmat, ← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OperatorSpace.matrixNorm_one_one]
    exact (h1.trans h2).trans_eq hR
  have hterm1 :
      ‖ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
          I.toContinuousLinearMap)‖ ≤
        ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
    exact mul_le_mul_of_nonneg_left hcomp_le hρ_pos.le
  have hterm2 : ‖(((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H)‖ ≤ |ρ - 1| * ‖f.eval 0‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |ρ - 1| * ‖f.eval 0‖ * ‖(1 : H →L[ℂ] H)‖
        ≤ |ρ - 1| * ‖f.eval 0‖ * 1 :=
          mul_le_mul_of_nonneg_left opNorm_one_le (by positivity)
      _ = |ρ - 1| * ‖f.eval 0‖ := mul_one _
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)

end NaiveBound

/-! ### 2. Polynomial Functional Calculus on `closedDiskPolyOpAlg` -/

section FunctionalCalculus

/-- The unital polynomial functional calculus `f(z) ↦ f(T)` realized on the closed-disk operator
algebra `OperatorDilation.closedDiskPolyOpAlg`. -/
@[expose] def closedDiskPolyFunCalc {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    OperatorDilation.closedDiskPolyOpAlg →ₐ[ℂ] (H →L[ℂ] H) :=
  (Polynomial.aeval T).comp OperatorDilation.closedDiskPolyAlgEquiv.symm.toAlgHom

/-- Definitional unfolding of `closedDiskPolyFunCalc`. -/
theorem closedDiskPolyFunCalc_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    closedDiskPolyFunCalc T =
      (Polynomial.aeval T).comp OperatorDilation.closedDiskPolyAlgEquiv.symm.toAlgHom :=
  rfl

/-- Evaluation of `closedDiskPolyFunCalc T` at `closedDiskPolyAlgEquiv p` equals
`Polynomial.aeval T p`. -/
@[simp] theorem closedDiskPolyFunCalc_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (p : Polynomial ℂ) :
    closedDiskPolyFunCalc T (OperatorDilation.closedDiskPolyAlgEquiv p) =
      Polynomial.aeval T p := by
  simp [closedDiskPolyFunCalc_def]

/-- For every operator `T` of class `C_ρ`, the polynomial functional calculus
`closedDiskPolyFunCalc T` is continuous on `closedDiskPolyOpAlg`. -/
theorem continuous_closedDiskPolyFunCalc_of_isClassCRho {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H}
    (hT : IsClassCRho ρ T) :
    Continuous (closedDiskPolyFunCalc T) := by
  refine AddMonoidHomClass.continuous_of_bound (closedDiskPolyFunCalc T) (ρ + |ρ - 1|) fun a ↦ ?_
  let p := OperatorDilation.closedDiskPolyAlgEquiv.symm a
  have ha_eq : OperatorDilation.closedDiskPolyAlgEquiv p = a :=
    OperatorDilation.closedDiskPolyAlgEquiv.apply_symm_apply a
  have hnorm_a : ‖a‖ = ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖ := by
    calc ‖a‖ = ‖OperatorDilation.closedDiskPolyAlgEquiv p‖ := by rw [ha_eq]
      _ = ‖((OperatorDilation.closedDiskPolyAlgEquiv p :
              OperatorDilation.closedDiskPolyOpAlg) :
            lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
              lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2)‖ := rfl
      _ = ‖OperatorDilation.closedDiskPolyRep p‖ := by
          rw [OperatorDilation.closedDiskPolyAlgEquiv_apply]
      _ = ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖ :=
          OperatorDilation.norm_closedDiskPolyRep_eq p
  have hval : closedDiskPolyFunCalc T a = Polynomial.aeval T p := by
    rw [← ha_eq, closedDiskPolyFunCalc_apply]
  have hnaive := norm_aeval_le_naive_of_isClassCRho hT p
  have h0 := norm_eval_zero_le_iSup_closedBall p
  rw [hval, hnorm_a]
  calc ‖Polynomial.aeval T p‖
      ≤ ρ * (⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖) + |ρ - 1| * ‖p.eval 0‖ := hnaive
    _ ≤ ρ * (⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖) +
          |ρ - 1| * (⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖) := by gcongr
    _ = (ρ + |ρ - 1|) * ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖ := by ring

end FunctionalCalculus

/-! ### 3. Abstract Operator-Algebra Bridge & Section 3 Main Proofs -/

section AbstractBridge

private lemma aeval_conjCLM {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (S : (H →L[ℂ] H)ˣ) (p : Polynomial ℂ) :
    (Polynomial.aeval T).conjCLM S p =
      Polynomial.aeval ((↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)) p := by
  congr 1
  ext1
  simp [AlgHom.conjCLM_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

private lemma aeval_eq_conj_similarity {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (S : (H →L[ℂ] H)ˣ) (p : Polynomial ℂ) :
    Polynomial.aeval T p =
      (↑S : H →L[ℂ] H) *
        Polynomial.aeval ((↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)) p *
        (↑S⁻¹ : H →L[ℂ] H) := by
  have h := aeval_conjCLM ((↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)) S⁻¹ p
  have hconj :
      (↑S⁻¹⁻¹ : H →L[ℂ] H) * ((↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)) * (↑S⁻¹ : H →L[ℂ] H) =
        T := by
    simp only [inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  rw [hconj] at h
  rw [← h, AlgHom.conjCLM_apply, inv_inv]
  rfl

private lemma okuboAndo_ampliation_le_of_opAlg
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (e : Polynomial ℂ ≃ₐ[ℂ] A)
    (he_mat : ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
      (Subalgebra.instOperatorSpace A).matrixNorm m n (P.map e) =
        ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1))
    (he_norm : ∀ p : Polynomial ℂ,
      ‖(e p : K →L[ℂ] K)‖ = ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {T : H →L[ℂ] H} (hT : IsClassCRho ρ T)
    (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ_eq : ∀ p : Polynomial ℂ, θ (e p) = Polynomial.aeval T p)
    (hθ : Continuous θ) :
    ∀ n : ℕ, ‖ampliation n (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤ ρ := by
  have hρ_pos : 0 < ρ := hT.pos
  let θCLM : A →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mk θ.toLinearMap hθ
  let βLM : A →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ ((ρ - 1 : ℝ) : ℂ) * (e.symm a).eval 0
      map_add' := fun a b ↦ by simp [mul_add]
      map_smul' := fun c a ↦ by simp [mul_left_comm] }
  have hβ_bound : ∀ a : A, ‖βLM a‖ ≤ |ρ - 1| * ‖a‖ := fun a ↦ by
    have h0 := norm_eval_zero_le_iSup_closedBall (e.symm a)
    have ha_norm : ‖a‖ = ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖(e.symm a).eval z.1‖ := by
      change ‖(a : K →L[ℂ] K)‖ = _
      simpa only [e.apply_symm_apply] using he_norm (e.symm a)
    change ‖((ρ - 1 : ℝ) : ℂ) * (e.symm a).eval 0‖ ≤ |ρ - 1| * ‖a‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ha_norm]
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
  let β : A →L[ℂ] ℂ :=
    { toLinearMap := βLM
      cont := AddMonoidHomClass.continuous_of_bound βLM |ρ - 1| hβ_bound }
  obtain ⟨K₁, _, _, _, I₁, U₁, hDil⟩ := hT.exists_poly_dilation
  have hshift_le : ∀ n : ℕ, ‖ampliation n (twistedLinearShift θCLM β)‖ ≤ ρ := by
    intro n
    rw [ampliation_def, ContinuousLinearMap.norm_opAmplify_le_iff _ hρ_pos.le]
    intro x
    let P : Matrix (Fin n) (Fin n) (Polynomial ℂ) := x.map e.symm
    have hx_eq : P.map e = x := Matrix.ext fun i j ↦ e.apply_symm_apply (x i j)
    let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) :=
      P.map fun p ↦
        (Polynomial.aeval U₁.toLinearIsometry.toContinuousLinearMap p).compression
          I₁.toContinuousLinearMap
    have hmap_eq : x.map (twistedLinearShift θCLM β) = (ρ : ℂ) • Q := by
      refine Matrix.ext fun i j ↦ ?_
      change θ (x i j) + β (x i j) • (1 : H →L[ℂ] H) = (ρ : ℂ) • Q i j
      have hxe : x i j = e (P i j) := (hx_eq ▸ rfl)
      have hθx : θ (x i j) = Polynomial.aeval T (P i j) := by rw [hxe, hθ_eq]
      have hβx : β (x i j) = ((ρ - 1 : ℝ) : ℂ) * (P i j).eval 0 := by
        change ((ρ - 1 : ℝ) : ℂ) * (e.symm (x i j)).eval 0 = _
        rfl
      rw [hθx, hβx]
      calc Polynomial.aeval T (P i j) +
            (((ρ - 1 : ℝ) : ℂ) * (P i j).eval 0) • (1 : H →L[ℂ] H)
          = ρ • ((Polynomial.aeval U₁.toLinearIsometry.toContinuousLinearMap (P i j)).compression
              I₁.toContinuousLinearMap) := hDil (P i j)
        _ = (ρ : ℂ) • Q i j := Complex.coe_smul ρ (Q i j)
    have hcomp : OperatorSpace.matrixNorm ℂ n n Q ≤
        OperatorSpace.matrixNorm ℂ n n
          (P.map fun p ↦ Polynomial.aeval U₁.toLinearIsometry.toContinuousLinearMap p) :=
      matrixNorm_map_compression_le I₁ n n _
    have hunit : OperatorSpace.matrixNorm ℂ n n
          (P.map fun p ↦ Polynomial.aeval U₁.toLinearIsometry.toContinuousLinearMap p) ≤
        ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1) :=
      OperatorDilation.matrixNorm_aeval_unitary_le_closedBall U₁ n n P
    have hP_norm : (⨆ z : Metric.closedBall (0 : ℂ) 1,
          Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1)) =
        (Subalgebra.instOperatorSpace A).matrixNorm n n x := by
      rw [← he_mat n n P, hx_eq]
    calc OperatorSpace.matrixNorm ℂ n n (x.map (twistedLinearShift θCLM β))
        = OperatorSpace.matrixNorm ℂ n n ((ρ : ℂ) • Q) := by rw [hmap_eq]
      _ = ‖(ρ : ℂ)‖ * OperatorSpace.matrixNorm ℂ n n Q := OperatorSpace.matrixNorm_smul (ρ : ℂ) Q
      _ = ρ * OperatorSpace.matrixNorm ℂ n n Q := by
          rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      _ ≤ ρ * (Subalgebra.instOperatorSpace A).matrixNorm n n x :=
          mul_le_mul_of_nonneg_left ((hcomp.trans hunit).trans_eq hP_norm) hρ_pos.le
  exact fun n ↦ (thm_main_OA A θ hθ n β).trans (max_le hρ (hshift_le n))

private lemma okuboAndo_matrix_ineq_of_opAlg
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (e : Polynomial ℂ ≃ₐ[ℂ] A)
    (he_mat : ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
      (Subalgebra.instOperatorSpace A).matrixNorm m n (P.map e) =
        ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1))
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ℝ} {T : H →L[ℂ] H} (θ : A →ₐ[ℂ] (H →L[ℂ] H))
    (hθ_eq : ∀ p : Polynomial ℂ, θ (e p) = Polynomial.aeval T p)
    (hθ : Continuous θ)
    (hθ_amp_le : ∀ n : ℕ, ‖ampliation n (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤ ρ) :
    ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
      OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
        ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1) := by
  intro m n P
  let θCLM : A →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mk θ.toLinearMap hθ
  let k := max m n
  have hmono : ‖θCLM.opAmplify m n‖ ≤ ‖ampliation k θCLM‖ :=
    ContinuousLinearMap.norm_opAmplify_mono (le_max_left m n) (le_max_right m n) θCLM
  have hle : ‖θCLM.opAmplify m n‖ ≤ ρ := hmono.trans (hθ_amp_le k)
  have hmap : (P.map e).map θCLM = P.map fun p ↦ Polynomial.aeval T p :=
    Matrix.ext fun i j ↦ hθ_eq (P i j)
  calc OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p)
      = OperatorSpace.matrixNorm ℂ m n ((P.map e).map θCLM) := by rw [hmap]
    _ ≤ ‖θCLM.opAmplify m n‖ * (Subalgebra.instOperatorSpace A).matrixNorm m n (P.map e) :=
        θCLM.matrixNorm_map_le_opAmplify m n (P.map e)
    _ ≤ ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1) := by
        rw [he_mat m n P]
        exact mul_le_mul_of_nonneg_right hle (by
          rw [← he_mat m n P]
          exact OperatorSpace.matrixNorm_nonneg (𝕜 := ℂ) (E := A) (P.map e))

private lemma okuboAndo_similarity_of_opAlg
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (e : Polynomial ℂ ≃ₐ[ℂ] A)
    (he_norm : ∀ p : Polynomial ℂ,
      ‖(e p : K →L[ℂ] K)‖ = ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ℝ} (hρ_pos : 0 < ρ) {T : H →L[ℂ] H} (θ : A →ₐ[ℂ] (H →L[ℂ] H))
    (hθ_eq : ∀ p : Polynomial ℂ, θ (e p) = Polynomial.aeval T p)
    (hθ : Continuous θ)
    (hθ_amp_le : ∀ n : ℕ, ‖ampliation n (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤ ρ) :
    ∃ S : (H →L[ℂ] H)ˣ,
      ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ ≤ ρ := by
  let θCLM : A →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mk θ.toLinearMap hθ
  let ρnn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hcb_le : θCLM.ecbNorm ≤ (ρnn : ℝ≥0∞) := by
    rw [ContinuousLinearMap.ecbNorm_def]
    refine iSup_le fun n ↦ ?_
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hθ_amp_le n)
  have hcb : θCLM.IsCompletelyBounded ℂ := by
    rw [ContinuousLinearMap.isCompletelyBounded_iff_ecbNorm_lt_top]
    exact hcb_le.trans_lt ENNReal.coe_lt_top
  obtain ⟨S, hS_cc, hS_cond⟩ := AlgHom.exists_similarity_isCompleteContraction A θ hθ hcb
  have hS_cond_le : ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ ≤ ρ := by
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top hcb_le
    rw [ENNReal.coe_toReal] at h1
    exact hS_cond.trans h1
  have hSTS_le : ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖ ≤ 1 := by
    let θS := ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap (θ.continuous_conjCLM S hθ)
    have hX_norm : ‖(e Polynomial.X : A)‖ ≤ 1 := by
      change ‖(e Polynomial.X : K →L[ℂ] K)‖ ≤ 1
      rw [he_norm Polynomial.X]
      exact ciSup_le fun z ↦ by simpa [dist_zero_right] using Metric.mem_closedBall.mp z.2
    have hθS_X : θS (e Polynomial.X) = (↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H) := by
      change (↑S⁻¹ : H →L[ℂ] H).comp ((θ (e Polynomial.X)).comp (↑S : H →L[ℂ] H)) = _
      rw [hθ_eq Polynomial.X, Polynomial.aeval_X]
      rfl
    have hθS_ecb : θS.ecbNorm ≤ 1 :=
      (ContinuousLinearMap.isCompleteContraction_iff θS).mp hS_cc
    have hθS_norm : ‖θS‖ ≤ 1 := by
      have hn := θS.nnnorm_le_ecbNorm.trans hθS_ecb
      have hnn : (‖θS‖₊ : ℝ≥0∞) ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hn
      exact_mod_cast ENNReal.coe_le_coe.mp hnn
    calc ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖
        = ‖θS (e Polynomial.X)‖ := by rw [hθS_X]
      _ ≤ ‖θS‖ * ‖e Polynomial.X‖ := θS.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hθS_norm hX_norm (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  exact ⟨S, hSTS_le, hS_cond_le⟩

private lemma okuboAndo_of_opAlg
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (e : Polynomial ℂ ≃ₐ[ℂ] A)
    (he_mat : ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
      (Subalgebra.instOperatorSpace A).matrixNorm m n (P.map e) =
        ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1))
    (he_norm : ∀ p : Polynomial ℂ,
      ‖(e p : K →L[ℂ] K)‖ = ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {T : H →L[ℂ] H} (hT : IsClassCRho ρ T)
    (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ_eq : ∀ p : Polynomial ℂ, θ (e p) = Polynomial.aeval T p)
    (hθ : Continuous θ) :
    (∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
      OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
        ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1)) ∧
    ∃ S : (H →L[ℂ] H)ˣ,
      ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ ≤ ρ := by
  have hθ_amp_le := okuboAndo_ampliation_le_of_opAlg A e he_mat he_norm hρ hT θ hθ_eq hθ
  exact ⟨okuboAndo_matrix_ineq_of_opAlg A e he_mat θ hθ_eq hθ hθ_amp_le,
    okuboAndo_similarity_of_opAlg A e he_norm hT.pos θ hθ_eq hθ hθ_amp_le⟩

private lemma closedDiskPoly_he_mat (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    (Subalgebra.instOperatorSpace OperatorDilation.closedDiskPolyOpAlg).matrixNorm m n
        (P.map OperatorDilation.closedDiskPolyAlgEquiv) =
      ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1) := by
  rw [Subalgebra.matrixNorm_apply]
  have hmap : (P.map OperatorDilation.closedDiskPolyAlgEquiv).map
        ((↑) : OperatorDilation.closedDiskPolyOpAlg →
          (lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2)) =
      P.map (fun p ↦ OperatorDilation.closedDiskPolyRep p) :=
    Matrix.ext fun i j ↦ OperatorDilation.closedDiskPolyAlgEquiv_apply (P i j)
  rw [hmap, OperatorDilation.matrixNorm_closedDiskPolyRep_eq]

private lemma closedDiskPoly_he_norm (p : Polynomial ℂ) :
    ‖((OperatorDilation.closedDiskPolyAlgEquiv p : OperatorDilation.closedDiskPolyOpAlg) :
      lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2)‖ =
      ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.1‖ := by
  rw [OperatorDilation.closedDiskPolyAlgEquiv_apply, OperatorDilation.norm_closedDiskPolyRep_eq]

end AbstractBridge

/-! ### 4. Okubo–Ando Inequality `(2)`, Paulsen Similarity, and Theorem 1.3 (`\label{thm:OA}`) -/

section OkuboAndo

/-- **Matrix-valued Okubo–Ando inequality (`CORtoOA.tex`, line 248)**: if `ρ ≥ 1` and
`T : H →L[ℂ] H` is of class `C_ρ`, then for every `m, n : ℕ` and matrix polynomial
`P ∈ M_{m × n}(ℂ[z])`,
`‖P(T)‖ ≤ ρ * sup_{|z| ≤ 1} ‖P(z)‖`. -/
theorem thm_OA_matrix_ineq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} (hρ : 1 ≤ ρ) {T : H →L[ℂ] H} (hT : IsClassCRho ρ T)
    (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
      ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1) :=
  (okuboAndo_of_opAlg OperatorDilation.closedDiskPolyOpAlg OperatorDilation.closedDiskPolyAlgEquiv
    closedDiskPoly_he_mat closedDiskPoly_he_norm hρ hT (closedDiskPolyFunCalc T)
    (closedDiskPolyFunCalc_apply T) (continuous_closedDiskPolyFunCalc_of_isClassCRho hT)).1 m n P

/-- **Scalar Okubo–Ando inequality `(2)` (`\label{eqn:OA_ineq}`, `CORtoOA.tex`, lines 232–235)**:
if `ρ ≥ 1` and `T : H →L[ℂ] H` is of class `C_ρ`, then for every polynomial `f ∈ ℂ[z]`,
`‖f(T)‖ ≤ ρ * sup_{|z| ≤ 1} |f(z)|`. -/
theorem thm_OA_ineq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} (hρ : 1 ≤ ρ) {T : H →L[ℂ] H} (hT : IsClassCRho ρ T)
    (f : Polynomial ℂ) :
    ‖Polynomial.aeval T f‖ ≤ ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖ := by
  let F : Matrix (Fin 1) (Fin 1) (Polynomial ℂ) := Matrix.of fun _ _ ↦ f
  have h := thm_OA_matrix_ineq hρ hT 1 1 F
  have hL : (F.map fun p ↦ Polynomial.aeval T p) =
      Matrix.of fun _ _ : Fin 1 ↦ Polynomial.aeval T f :=
    Matrix.ext fun _ _ ↦ rfl
  have hR : (⨆ z : Metric.closedBall (0 : ℂ) 1,
        Matrix.l2OpNorm (F.map fun p ↦ p.eval z.1)) =
      ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖ := by
    refine iSup_congr fun z ↦ ?_
    have hmat : (F.map fun p ↦ p.eval z.1) = Matrix.of fun _ _ : Fin 1 ↦ f.eval z.1 :=
      Matrix.ext fun _ _ ↦ rfl
    rw [hmat, ← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OperatorSpace.matrixNorm_one_one]
  rw [hL, OperatorSpace.matrixNorm_one_one, hR] at h
  exact h

/-- **Similarity–contraction equivalence for polynomial functional calculus**
(`CORtoOA.tex`, lines 249–253): conjugating `closedDiskPolyFunCalc T` by `S : (H →L[ℂ] H)ˣ`
yields a complete contraction if and only if `‖S⁻¹ * T * S‖ ≤ 1`. -/
theorem isCompleteContraction_conjCLM_closedDiskPolyFunCalc_iff {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hθ : Continuous (closedDiskPolyFunCalc T)) (S : (H →L[ℂ] H)ˣ) :
    (ContinuousLinearMap.mk ((closedDiskPolyFunCalc T).conjCLM S).toLinearMap
      ((closedDiskPolyFunCalc T).continuous_conjCLM S hθ)).IsCompleteContraction ℂ ↔
      ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖ ≤ 1 := by
  let θ := closedDiskPolyFunCalc T
  let θS := ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap (θ.continuous_conjCLM S hθ)
  refine ⟨fun hcc ↦ ?_, fun hSTS ↦ ?_⟩
  · have hX_norm : ‖(OperatorDilation.closedDiskPolyAlgEquiv Polynomial.X :
        OperatorDilation.closedDiskPolyOpAlg)‖ ≤ 1 := by
      change ‖((OperatorDilation.closedDiskPolyAlgEquiv Polynomial.X :
        OperatorDilation.closedDiskPolyOpAlg) :
          lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2)‖ ≤ 1
      rw [closedDiskPoly_he_norm Polynomial.X]
      exact ciSup_le fun z ↦ by simpa [dist_zero_right] using Metric.mem_closedBall.mp z.2
    have hθS_X : θS (OperatorDilation.closedDiskPolyAlgEquiv Polynomial.X) =
        (↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H) := by
      change (↑S⁻¹ : H →L[ℂ] H).comp
          ((θ (OperatorDilation.closedDiskPolyAlgEquiv Polynomial.X)).comp (↑S : H →L[ℂ] H)) = _
      rw [closedDiskPolyFunCalc_apply, Polynomial.aeval_X]
      rfl
    have hθS_ecb : θS.ecbNorm ≤ 1 :=
      (ContinuousLinearMap.isCompleteContraction_iff θS).mp hcc
    have hθS_norm : ‖θS‖ ≤ 1 := by
      have hn := θS.nnnorm_le_ecbNorm.trans hθS_ecb
      have hnn : (‖θS‖₊ : ℝ≥0∞) ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hn
      exact_mod_cast ENNReal.coe_le_coe.mp hnn
    calc ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖
        = ‖θS (OperatorDilation.closedDiskPolyAlgEquiv Polynomial.X)‖ := by rw [hθS_X]
      _ ≤ ‖θS‖ * ‖OperatorDilation.closedDiskPolyAlgEquiv Polynomial.X‖ := θS.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hθS_norm hX_norm (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  · rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
    intro m n X
    let P : Matrix (Fin m) (Fin n) (Polynomial ℂ) :=
      X.map OperatorDilation.closedDiskPolyAlgEquiv.symm
    have hX_map : X.map θS = P.map fun p ↦ Polynomial.aeval
        ((↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)) p := by
      refine Matrix.ext fun i j ↦ ?_
      have hxe : OperatorDilation.closedDiskPolyAlgEquiv (P i j) = X i j :=
        OperatorDilation.closedDiskPolyAlgEquiv.apply_symm_apply (X i j)
      change θS (X i j) = _
      rw [← hxe]
      have hconj_eq : θS (OperatorDilation.closedDiskPolyAlgEquiv (P i j)) =
          (Polynomial.aeval T).conjCLM S (P i j) := by
        change (↑S⁻¹ : H →L[ℂ] H).comp
            ((θ (OperatorDilation.closedDiskPolyAlgEquiv (P i j))).comp (↑S : H →L[ℂ] H)) =
          (↑S⁻¹ : H →L[ℂ] H).comp ((Polynomial.aeval T (P i j)).comp (↑S : H →L[ℂ] H))
        rw [closedDiskPolyFunCalc_apply]
      rw [hconj_eq, aeval_conjCLM]
      rfl
    have hX_norm : OperatorSpace.matrixNorm ℂ m n X =
        OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ OperatorDilation.closedDiskPolyRep p) := by
      have hPX : P.map OperatorDilation.closedDiskPolyAlgEquiv = X :=
        Matrix.ext fun i j ↦ OperatorDilation.closedDiskPolyAlgEquiv.apply_symm_apply (X i j)
      have h1 := closedDiskPoly_he_mat m n P
      rw [hPX] at h1
      rw [h1, OperatorDilation.matrixNorm_closedDiskPolyRep_eq]
    rw [hX_map, hX_norm]
    exact OperatorDilation.matrixNorm_aeval_contraction_le_closedDiskPolyRep hSTS m n P

/-- **Paulsen's similarity theorem for polynomial functional calculus (`CORtoOA.tex`, lines
249–253)**: whenever `f ↦ f(T)` is completely bounded on `(ℂ[z], ‖·‖_{closedBall 0 1})`, its
completely bounded norm equals the infimum of condition numbers `‖S‖ ‖S⁻¹‖` over all similarities
`S` making `‖S⁻¹ T S‖ ≤ 1`. -/
theorem cbNorm_closedDiskPolyFunCalc_eq_sInf_conditionNumber {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hθ : Continuous (closedDiskPolyFunCalc T))
    (hcb : (ContinuousLinearMap.mk (closedDiskPolyFunCalc T).toLinearMap
      hθ).IsCompletelyBounded ℂ) :
    (cbNorm (ContinuousLinearMap.mk (closedDiskPolyFunCalc T).toLinearMap hθ)).toReal =
      sInf {c : ℝ | ∃ S : (H →L[ℂ] H)ˣ,
        ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖ ≤ 1 ∧
        c = ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖} := by
  have hps := AlgHom.ecbNorm_toReal_eq_sInf_conditionNumber OperatorDilation.closedDiskPolyOpAlg
    (closedDiskPolyFunCalc T) hθ hcb
  rw [cbNorm_def, hps]
  congr 1
  ext c
  constructor
  · rintro ⟨S, hcc, rfl⟩
    exact ⟨S, (isCompleteContraction_conjCLM_closedDiskPolyFunCalc_iff T hθ S).mp hcc, rfl⟩
  · rintro ⟨S, hSTS, rfl⟩
    exact ⟨S, (isCompleteContraction_conjCLM_closedDiskPolyFunCalc_iff T hθ S).mpr hSTS, rfl⟩

/-- **Theorem 1.3 (Okubo–Ando, `\label{thm:OA}`, `CORtoOA.tex` lines 108–112, 256–262)**:
Let `ρ ≥ 1` and let `T : H →L[ℂ] H` be of class `C_ρ`. Then there exists an invertible operator
`S : (H →L[ℂ] H)ˣ` such that `‖S⁻¹ * T * S‖ ≤ 1` and `‖S‖ * ‖S⁻¹‖ ≤ ρ`. -/
theorem thm_OA {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {T : H →L[ℂ] H} (hT : IsClassCRho ρ T) :
    ∃ S : (H →L[ℂ] H)ˣ,
      ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ ≤ ρ :=
  (okuboAndo_of_opAlg OperatorDilation.closedDiskPolyOpAlg OperatorDilation.closedDiskPolyAlgEquiv
    closedDiskPoly_he_mat closedDiskPoly_he_norm hρ hT (closedDiskPolyFunCalc T)
    (closedDiskPolyFunCalc_apply T) (continuous_closedDiskPolyFunCalc_of_isClassCRho hT)).2

private lemma matrixNorm_map_mul_left_right_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P Q : H →L[ℂ] H) (m n : ℕ)
    (M : Matrix (Fin m) (Fin n) (H →L[ℂ] H)) :
    OperatorSpace.matrixNorm ℂ m n (M.map fun X ↦ P * X * Q) ≤
      ‖P‖ * ‖Q‖ * OperatorSpace.matrixNorm ℂ m n M := by
  let diagP : PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H) :=
    ContinuousLinearMap.blockCLM (Matrix.diagonal fun _ : Fin m ↦ P)
  let diagQ : PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    ContinuousLinearMap.blockCLM (Matrix.diagonal fun _ : Fin n ↦ Q)
  have hdiagP_apply : ∀ (ξ : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin m),
      diagP ξ i = P (ξ i) := fun ξ i ↦ by
    rw [ContinuousLinearMap.blockCLM_apply]
    have hterm : ∀ j : Fin m, (Matrix.diagonal (fun _ : Fin m ↦ P) i j) (ξ j) =
        if i = j then P (ξ j) else 0 := fun j ↦ by
      by_cases hij : i = j <;> simp [hij]
    simp [hterm]
  have hdiagQ_apply : ∀ (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n),
      diagQ ξ i = Q (ξ i) := fun ξ i ↦ by
    rw [ContinuousLinearMap.blockCLM_apply]
    have hterm : ∀ j : Fin n, (Matrix.diagonal (fun _ : Fin n ↦ Q) i j) (ξ j) =
        if i = j then Q (ξ j) else 0 := fun j ↦ by
      by_cases hij : i = j <;> simp [hij]
    simp [hterm]
  have hdiagP : ‖diagP‖ ≤ ‖P‖ := by
    refine diagP.opNorm_le_bound (norm_nonneg P) fun ξ ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg P) (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hdiagP_apply, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg P) (norm_nonneg _))).mpr
      (P.le_opNorm (ξ i))
  have hdiagQ : ‖diagQ‖ ≤ ‖Q‖ := by
    refine diagQ.opNorm_le_bound (norm_nonneg Q) fun ξ ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Q) (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hdiagQ_apply, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Q) (norm_nonneg _))).mpr
      (Q.le_opNorm (ξ i))
  have hblk : ContinuousLinearMap.blockCLM (M.map fun X ↦ P * X * Q) =
      diagP.comp ((ContinuousLinearMap.blockCLM M).comp diagQ) := by
    ext ξ i
    simp [ContinuousLinearMap.blockCLM_apply, hdiagP_apply, hdiagQ_apply,
      ContinuousLinearMap.mul_def, map_sum]
  change ‖ContinuousLinearMap.blockCLM (M.map fun X ↦ P * X * Q)‖ ≤
    ‖P‖ * ‖Q‖ * ‖ContinuousLinearMap.blockCLM M‖
  rw [hblk]
  calc ‖diagP.comp ((ContinuousLinearMap.blockCLM M).comp diagQ)‖
      ≤ ‖diagP‖ * ‖(ContinuousLinearMap.blockCLM M).comp diagQ‖ :=
        diagP.opNorm_comp_le _
    _ ≤ ‖diagP‖ * (‖ContinuousLinearMap.blockCLM M‖ * ‖diagQ‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.blockCLM M).opNorm_comp_le _)
          (norm_nonneg diagP)
    _ ≤ ‖P‖ * (‖ContinuousLinearMap.blockCLM M‖ * ‖Q‖) :=
        mul_le_mul hdiagP (mul_le_mul_of_nonneg_left hdiagQ (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg diagQ)) (norm_nonneg P)
    _ = ‖P‖ * ‖Q‖ * ‖ContinuousLinearMap.blockCLM M‖ := by ring

/-- **Converse implication from Theorem 1.3 to the Okubo–Ando inequality `(2)` (`CORtoOA.tex`,
lines 230–235)**: if `T` is similar via `S` to a contraction with `‖S‖ ‖S⁻¹‖ ≤ ρ`, then both
the matrix-valued and scalar Okubo–Ando polynomial inequalities hold. -/
theorem thm_OA_implies_OA_ineq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H} (S : (H →L[ℂ] H)ˣ)
    (hSTS : ‖(↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)‖ ≤ 1)
    (hcond : ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ ≤ ρ) :
    (∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
      OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
        ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1)) ∧
    (∀ f : Polynomial ℂ,
      ‖Polynomial.aeval T f‖ ≤ ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖) := by
  have hmat : ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
      OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
        ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1) := by
    intro m n P
    let T₀ := (↑S⁻¹ : H →L[ℂ] H) * T * (↑S : H →L[ℂ] H)
    have hmap : (P.map fun p ↦ Polynomial.aeval T p) =
        (P.map fun p ↦ Polynomial.aeval T₀ p).map
          fun X ↦ (↑S : H →L[ℂ] H) * X * (↑S⁻¹ : H →L[ℂ] H) := by
      refine Matrix.ext fun i j ↦ aeval_eq_conj_similarity T S (P i j)
    have h1 := matrixNorm_map_mul_left_right_le (↑S : H →L[ℂ] H) (↑S⁻¹ : H →L[ℂ] H) m n
      (P.map fun p ↦ Polynomial.aeval T₀ p)
    have h2 := OperatorDilation.matrixNorm_aeval_contraction_le_closedBall hSTS m n P
    rw [← hmap] at h1
    calc OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p)
        ≤ ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ *
            OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T₀ p) := h1
      _ ≤ ρ * ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1) := by
          refine mul_le_mul hcond h2 (OperatorSpace.matrixNorm_nonneg _) ?_
          exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hcond
  refine ⟨hmat, fun f ↦ ?_⟩
  let F : Matrix (Fin 1) (Fin 1) (Polynomial ℂ) := Matrix.of fun _ _ ↦ f
  have h := hmat 1 1 F
  have hL : (F.map fun p ↦ Polynomial.aeval T p) =
      Matrix.of fun _ _ : Fin 1 ↦ Polynomial.aeval T f :=
    Matrix.ext fun _ _ ↦ rfl
  have hR : (⨆ z : Metric.closedBall (0 : ℂ) 1,
        Matrix.l2OpNorm (F.map fun p ↦ p.eval z.1)) =
      ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖f.eval z.1‖ := by
    refine iSup_congr fun z ↦ ?_
    have hmat1 : (F.map fun p ↦ p.eval z.1) = Matrix.of fun _ _ : Fin 1 ↦ f.eval z.1 :=
      Matrix.ext fun _ _ ↦ rfl
    rw [hmat1, ← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OperatorSpace.matrixNorm_one_one]
  rw [hL, OperatorSpace.matrixNorm_one_one, hR] at h
  exact h

/-- **Concrete `C_ρ` non-contraction sharpness witness (`ρ > 1`)**: for every `ρ > 1`, there
exists a nilpotent operator `T` on `EuclideanSpace ℂ (Fin 2)` with `T ^ 2 = 0`, `1 < ‖T‖ = ρ`,
`IsClassCRho ρ T`, `¬ IsClassCRho ρ' T` for every `0 < ρ' < ρ`, and an invertible similarity
`S` from `thm_OA` satisfying `‖S⁻¹ * T * S‖ ≤ 1` and exact optimal condition number
`‖S‖ * ‖S⁻¹‖ = ρ`. -/
theorem exists_thm_OA_witness_of_gt_one {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (S : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      T ^ 2 = 0 ∧
      ‖T‖ = ρ ∧
      1 < ‖T‖ ∧
      IsClassCRho ρ T ∧
      (∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ → ¬ IsClassCRho ρ' T) ∧
      ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * T *
          (↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 ∧
      ‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ *
          ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = ρ := by
  obtain ⟨T, hnt, hT_sq, hT_norm, hT_gt, hCρ, hsharp⟩ :=
    OperatorDilation.exists_isClassCRho_nilpotent_noncontraction_witness hρ
  obtain ⟨S, hSTS, hcond_le⟩ := thm_OA hρ.le hCρ
  have hT_fac : T =
      (↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        ((↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * T *
          (↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) *
        (↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  have hcond_ge :
      ρ ≤ ‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ *
        ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ := by
    rw [← hT_norm]
    conv_lhs => rw [hT_fac]
    calc ‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
            ((↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * T *
              (↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) *
            (↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖
        ≤ ‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
              ((↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * T *
                (↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖ *
            ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ *
              ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * T *
                (↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) *
            ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ * 1) *
            ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ := by
          gcongr
      _ = ‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ *
            ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ := by ring
  exact ⟨T, S, hnt, hT_sq, hT_norm, hT_gt, hCρ, hsharp, hSTS, le_antisymm hcond_le hcond_ge⟩

end OkuboAndo

end Papers.arxiv_2606_02922
