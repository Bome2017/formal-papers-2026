module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Garate, Felipe Osorio, Federico
   Crudu, "An invariant modification of the bilinear form test", arXiv:2602.05592v1,
   https://arxiv.org/abs/2602.05592. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05592.Invariance
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Errata Counterexample for Theorem 3.1

This module proves a concrete counterexample (`thm1_counterexample_distinct_eval_points`)
documenting the evaluation-point subtlety in Theorem 3.1 (`BF_invariance.tex:237-289`, logged in
`README.md#formalization-notes`):

In Equation (2.2) (`BF_invariance.tex:192-197`), the gradient `∂Q_n/∂θ` is evaluated at the
constrained estimator `θTilde`, whereas `G = G(θ)` (and hence `S`, `Ω`) is evaluated at `θ`.
In the proof of Theorem 3.1 (`BF_invariance.tex:281-286`), applying Assumption B3 at `θTilde`
introduces `K(φ θTilde)ᵀ`, while B1 and B2 at `θ` introduce `K(φ θ)⁺`, so the cancellation
`K K⁺ = I` requires `K(φ θTilde) = K(φ θ)` (for instance, evaluating `G`, `S`, and `Ω` at
`θTilde` as in the feasible statistic of the Remark in Section 2).

When `θ ≠ θTilde` and `K(φ θTilde) ≠ K(φ θ)`, invariance of the infeasible statistic `bfStatFun`
fails even when every standing and local assumption of Sections 2–3 holds simultaneously: on
`Θ = Θ_* = (0, ∞)²` with `φ⁻¹(u₁, u₂) = (u₁³, u₂³)`, `g(θ₁, θ₂) = θ₁ - θ₂`,
`Q(θ₁, θ₂) = -(θ₁ - 9)² - (θ₂ - 7)²`, `A = -2 I₂`, `B = 2 I₂ = -A`, `θ = (1, 1) ∈ H_0`,
`θTilde = (8, 8) ∈ H_0`, and `θHat = (9, 7)`, all of A1, full row rank of `G`, diffeomorphism
reparameterization, unrestricted/constrained extremum optimality, and Assumptions B1–B6 hold, yet
`bfStatFun` takes value `4` in the original parameterization and `16 ≠ 4` in the reparameterized
model.
-/

public section

namespace Papers.arxiv_2602_05592

open Matrix

section ErrataCounterexample

private lemma hasFDerivAt_proj2_err (i : Fin 2) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ v i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_fin2_pair_err {f₀ f₁ : (Fin 2 → ℝ) → ℝ}
    {L₀ L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ} {x : Fin 2 → ℝ}
    (h₀ : HasFDerivAt f₀ L₀ x) (h₁ : HasFDerivAt f₁ L₁ x) :
    HasFDerivAt (fun v ↦ ![f₀ v, f₁ v]) (ContinuousLinearMap.pi ![L₀, L₁]) x := by
  have hpi : HasFDerivAt (fun v i ↦ (![f₀, f₁] i) v) (ContinuousLinearMap.pi ![L₀, L₁]) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact h₀
    · exact h₁
  have heq : (fun v ↦ ![f₀ v, f₁ v]) = (fun v i ↦ (![f₀, f₁] i) v) := by
    ext v i; fin_cases i <;> rfl
  rwa [heq]

private lemma matrix_inv_one_fin1_err :
    (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private lemma pinv_diff_row :
    (Matrix.of ![![(1 : ℝ), -1]] : Matrix (Fin 1) (Fin 2) ℝ).pinv =
      Matrix.of ![![(1 / 2 : ℝ)], ![-(1 / 2 : ℝ)]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pinv_scaled_diff_row :
    (Matrix.of ![![(3 : ℝ), -3]] : Matrix (Fin 1) (Fin 2) ℝ).pinv =
      Matrix.of ![![(1 / 6 : ℝ)], ![-(1 / 6 : ℝ)]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Counterexample to Theorem 3.1 (`BF_invariance.tex:237-289`) when `θ ≠ θTilde` and
`K(φ θTilde) ≠ K(φ θ)`**:
on `Θ = (0, ∞)²` with the smooth bijection `φ⁻¹(u₁, u₂) = (u₁³, u₂³)`, `g(θ₁, θ₂) = θ₁ - θ₂`,
`Q(θ₁, θ₂) = -(θ₁ - 9)² - (θ₂ - 7)²`, `A = -2 I₂`, `B = 2 I₂ = -A`, true parameter
`θ = (1, 1) ∈ H_0`, constrained maximizer `θTilde = (8, 8) ∈ H_0`, and unrestricted maximizer
`θHat = (9, 7)`, all standing and local assumptions of Sections 2–3 (bijectivity on `Θ`, full row
rank of `G`, nonsingular `A` and `K`, extremum optimality of `θHat` and `θTilde`, Assumptions B1
and B2 at `θ`, B3 at `θTilde`, and B4–B6 by construction) hold jointly, yet
`bfStatFun 1 (Q ∘ φInv) (g ∘ φInv) (φ θ) (φ θTilde) (φ θHat) Astar Bstar = 16 ≠ 4 =
bfStatFun 1 Q g θ θTilde θHat A B`. -/
theorem thm1_counterexample_distinct_eval_points :
    let Θ : Set (Fin 2 → ℝ) := {v | 0 < v 0 ∧ 0 < v 1}
    let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun v ↦ ![(v 0) ^ (1 / 3 : ℝ), (v 1) ^ (1 / 3 : ℝ)]
    let φInv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ ![(u 0) ^ (3 : ℕ), (u 1) ^ (3 : ℕ)]
    let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun v _ ↦ v 0 - v 1
    let gstar : (Fin 2 → ℝ) → (Fin 1 → ℝ) := g ∘ φInv
    let Q : (Fin 2 → ℝ) → ℝ := fun v ↦ -((v 0 - 9) ^ 2 + (v 1 - 7) ^ 2)
    let Qstar : (Fin 2 → ℝ) → ℝ := Q ∘ φInv
    let θ : Fin 2 → ℝ := ![1, 1]
    let θTilde : Fin 2 → ℝ := ![8, 8]
    let θHat : Fin 2 → ℝ := ![9, 7]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let K := jacobian φInv (φ θ)
    let Astar := Kᵀ * A * K
    let Bstar := Kᵀ * B * K
    (∀ v ∈ Θ, φ v ∈ Θ ∧ φInv (φ v) = v) ∧
      (∀ u ∈ Θ, φInv u ∈ Θ ∧ φ (φInv u) = u) ∧
      θ ∈ Θ ∧ g θ = 0 ∧
      Function.Injective (jacobian g θ).vecMul ∧
      IsUnit A ∧ IsUnit K ∧
      IsUnrestrictedExtremumEstimator Q Θ θHat ∧
      IsConstrainedExtremumEstimator Q g Θ θTilde ∧
      jacobian gstar (φ θ) = jacobian g θ * K ∧
      (jacobian g θ * K).pinv = K.pinv * (jacobian g θ).pinv ∧
      grad Qstar (φ θTilde) = (jacobian φInv (φ θTilde))ᵀ *ᵥ grad Q θTilde ∧
      bfStatFun 1 Q g θ θTilde θHat A B = 4 ∧
      bfStatFun 1 Qstar gstar (φ θ) (φ θTilde) (φ θHat) Astar Bstar = 16 ∧
      bfStatFun 1 Qstar gstar (φ θ) (φ θTilde) (φ θHat) Astar Bstar ≠
        bfStatFun 1 Q g θ θTilde θHat A B := by
  intro Θ φ φInv g gstar Q Qstar θ θTilde θHat A B K Astar Bstar
  have hBij1 : ∀ v ∈ Θ, φ v ∈ Θ ∧ φInv (φ v) = v := by
    intro v ⟨hv0, hv1⟩
    refine ⟨⟨by change 0 < (v 0) ^ (1 / 3 : ℝ); exact Real.rpow_pos_of_pos hv0 _,
        by change 0 < (v 1) ^ (1 / 3 : ℝ); exact Real.rpow_pos_of_pos hv1 _⟩, ?_⟩
    ext i; fin_cases i
    · change ((v 0) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = v 0
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
      norm_num
    · change ((v 1) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = v 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv1.le]
      norm_num
  have hBij2 : ∀ u ∈ Θ, φInv u ∈ Θ ∧ φ (φInv u) = u := by
    intro u ⟨hu0, hu1⟩
    refine ⟨⟨by change 0 < (u 0) ^ (3 : ℕ); exact pow_pos hu0 3,
        by change 0 < (u 1) ^ (3 : ℕ); exact pow_pos hu1 3⟩, ?_⟩
    ext i; fin_cases i
    · change ((u 0) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = u 0
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num
    · change ((u 1) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = u 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu1.le]
      norm_num
  have hφθ : φ θ = ![1, 1] := by
    ext i; fin_cases i <;> simp [φ, θ]
  have hφTilde : φ θTilde = ![2, 2] := by
    have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      have h2 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    ext i; fin_cases i
    · change (8 : ℝ) ^ (1 / 3 : ℝ) = 2; exact h8
    · change (8 : ℝ) ^ (1 / 3 : ℝ) = 2; exact h8
  have hgDeriv : ∀ v : Fin 2 → ℝ, HasFDerivAt g
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) -
          ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) v := fun v ↦
    hasFDerivAt_pi.mpr fun _ ↦ (hasFDerivAt_proj2_err 0 v).sub (hasFDerivAt_proj2_err 1 v)
  have hJacG : ∀ v : Fin 2 → ℝ, jacobian g v = Matrix.of ![![(1 : ℝ), -1]] := by
    intro v
    have hfd := (hgDeriv v).fderiv
    ext i j; fin_cases i; fin_cases j <;> simp [jacobian_apply, hfd]
  have hPhiInvDeriv : ∀ u : Fin 2 → ℝ, HasFDerivAt φInv
      (ContinuousLinearMap.pi
        ![(3 * (u 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2),
          (3 * (u 1) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)]) u := by
    intro u
    have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (w 0) ^ (3 : ℕ))
        ((3 * (u 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) u := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ (3 : ℕ)) (3 * (u 0) ^ 2) (u 0) := by
        simpa using hasDerivAt_pow 3 (u 0)
      exact HasDerivAt.comp_hasFDerivAt u hp (hasFDerivAt_proj2_err 0 u)
    have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (w 1) ^ (3 : ℕ))
        ((3 * (u 1) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) u := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ (3 : ℕ)) (3 * (u 1) ^ 2) (u 1) := by
        simpa using hasDerivAt_pow 3 (u 1)
      exact HasDerivAt.comp_hasFDerivAt u hp (hasFDerivAt_proj2_err 1 u)
    exact hasFDerivAt_fin2_pair_err h0 h1
  have hJacPhiInv : ∀ u : Fin 2 → ℝ,
      jacobian φInv u = Matrix.of ![![3 * (u 0) ^ 2, 0], ![0, 3 * (u 1) ^ 2]] := by
    intro u
    have hfd := (hPhiInvDeriv u).fderiv
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacobian_apply, hfd]
  have hKval : K = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change jacobian φInv (φ θ) = _
    rw [hφθ, hJacPhiInv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hKTildeVal : jacobian φInv (φ θTilde) = (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hφTilde, hJacPhiInv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hGinj : Function.Injective (jacobian g θ).vecMul := by
    rw [hJacG θ]
    intro u w huw
    ext i; fin_cases i
    have h0 := congrFun huw 0
    simpa [Matrix.vecMul, dotProduct] using h0
  have hAunit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    norm_num [A, Matrix.det_fin_two]
  have hKunit : IsUnit K := by
    rw [hKval, Matrix.isUnit_iff_isUnit_det]
    norm_num [Matrix.det_fin_two]
  have hUnrest : IsUnrestrictedExtremumEstimator Q Θ θHat := by
    rw [isUnrestrictedExtremumEstimator_def]
    refine ⟨by norm_num [Θ, θHat], fun v _ ↦ ?_⟩
    simp only [Q, θHat, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : 0 ≤ (v 0 - 9) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (v 1 - 7) ^ 2 := sq_nonneg _
    linarith
  have hConstr : IsConstrainedExtremumEstimator Q g Θ θTilde := by
    rw [isConstrainedExtremumEstimator_def]
    refine ⟨by norm_num [Θ, θTilde], by ext i; norm_num [g, θTilde], fun v _ hgv ↦ ?_⟩
    have hv : v 0 = v 1 := by
      have h0 : v 0 - v 1 = 0 := congrFun hgv 0
      linarith
    simp only [Q, θTilde, Matrix.cons_val_zero, Matrix.cons_val_one, hv]
    nlinarith [sq_nonneg (v 1 - 8)]
  have hB1 : jacobian gstar (φ θ) = jacobian g θ * K := by
    have hL : φInv (φ θ) = θ := (hBij1 θ (by norm_num [Θ, θ])).2
    have hg' : DifferentiableAt ℝ g (φInv (φ θ)) := (hgDeriv _).differentiableAt
    simpa only [gstar, K, hL] using jacobian_comp hg' (hPhiInvDeriv (φ θ)).differentiableAt
  have hB2 : (jacobian g θ * K).pinv = K.pinv * (jacobian g θ).pinv := by
    rw [greville_cond_iff_B2 _ hKunit, hKval]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hQDeriv : HasFDerivAt Q
      ((-2 * (θTilde 0 - 9)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (-2 * (θTilde 1 - 7)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) θTilde := by
    have ha : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v 0 - 9) ^ 2)
        ((2 * (θTilde 0 - 9)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) θTilde := by
      have hsub : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 - 9)
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) θTilde := by
        have hs := (hasFDerivAt_proj2_err 0 θTilde).sub (hasFDerivAt_const (9 : ℝ) θTilde)
        rw [sub_zero] at hs
        exact hs
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ (2 : ℕ)) (2 * (θTilde 0 - 9)) (θTilde 0 - 9) := by
        simpa using hasDerivAt_pow 2 (θTilde 0 - 9)
      exact HasDerivAt.comp_hasFDerivAt θTilde hsq hsub
    have hb : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v 1 - 7) ^ 2)
        ((2 * (θTilde 1 - 7)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) θTilde := by
      have hsub : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1 - 7)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) θTilde := by
        have hs := (hasFDerivAt_proj2_err 1 θTilde).sub (hasFDerivAt_const (7 : ℝ) θTilde)
        rw [sub_zero] at hs
        exact hs
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ (2 : ℕ)) (2 * (θTilde 1 - 7)) (θTilde 1 - 7) := by
        simpa using hasDerivAt_pow 2 (θTilde 1 - 7)
      exact HasDerivAt.comp_hasFDerivAt θTilde hsq hsub
    have hneg := (ha.add hb).neg
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hL : -((2 * (θTilde 0 - 9)) • p0 + (2 * (θTilde 1 - 7)) • p1) =
        (-2 * (θTilde 0 - 9)) • p0 + (-2 * (θTilde 1 - 7)) • p1 := by
      ext v; simp; ring
    rwa [hL] at hneg
  have hGradQ : grad Q θTilde = ![2, -2] := by
    have hfd := hQDeriv.fderiv
    ext j; fin_cases j <;> norm_num [grad_apply, hfd, θTilde]
  have hB3Tilde : grad Qstar (φ θTilde) = (jacobian φInv (φ θTilde))ᵀ *ᵥ grad Q θTilde := by
    have hL : φInv (φ θTilde) = θTilde := (hBij1 θTilde (by norm_num [Θ, θTilde])).2
    have hQ' : DifferentiableAt ℝ Q (φInv (φ θTilde)) := by
      rw [hL]; exact hQDeriv.differentiableAt
    simpa only [Qstar, hL] using grad_comp hQ' (hPhiInvDeriv (φ θTilde)).differentiableAt
  have hS : bfMatrixS (jacobian g θ) A = 1 := by
    have hnegA : (-A)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hGT : (Matrix.of ![![(1 : ℝ), -1]] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
        Matrix.of ![![1], ![-1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [bfMatrixS_def, hJacG θ, hnegA, hGT]
    ext i j; fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hOm : bfMatrixOmega (jacobian g θ) A B = 1 := by
    have hBA : B = -A := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
    rw [hBA, bfMatrixOmega_eq_bfMatrixS_of_eq_neg _ hAunit, hS]
  have hBF : bfStatFun 1 Q g θ θTilde θHat A B = 4 := by
    rw [bfStatFun_def, bfStat_def, hS, hOm, matrix_inv_one_fin1_err, Matrix.mul_one,
      Matrix.mul_one, hGradQ, hJacG θ, pinv_diff_row]
    norm_num [g, θHat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hSstar : bfMatrixS (jacobian gstar (φ θ)) Astar = 1 := by
    rw [bfMatrixS_invariant hAunit hKunit hB1 rfl, hS]
  have hOmstar : bfMatrixOmega (jacobian gstar (φ θ)) Astar Bstar = 1 := by
    rw [bfMatrixOmega_invariant hAunit hKunit hB1 rfl rfl, hOm]
  have hJacGstar : jacobian gstar (φ θ) = Matrix.of ![![(3 : ℝ), -3]] := by
    rw [hB1, hJacG θ, hKval]
    ext i j; fin_cases i; fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hgstarHat : gstar (φ θHat) = g θHat := by
    have hL : φInv (φ θHat) = θHat := (hBij1 θHat (by norm_num [Θ, θHat])).2
    simp only [gstar, Function.comp_apply, hL]
  have hBFstar : bfStatFun 1 Qstar gstar (φ θ) (φ θTilde) (φ θHat) Astar Bstar = 16 := by
    rw [bfStatFun_def, bfStat_def, hSstar, hOmstar, matrix_inv_one_fin1_err, Matrix.mul_one,
      Matrix.mul_one, hB3Tilde, hKTildeVal, hGradQ, hJacGstar, pinv_scaled_diff_row, hgstarHat]
    norm_num [g, θHat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  exact ⟨hBij1, hBij2, by norm_num [Θ, θ], by ext i; norm_num [g, θ], hGinj, hAunit, hKunit,
    hUnrest, hConstr, hB1, hB2, hB3Tilde, hBF, hBFstar, by rw [hBF, hBFstar]; norm_num⟩

end ErrataCounterexample

end Papers.arxiv_2602_05592
