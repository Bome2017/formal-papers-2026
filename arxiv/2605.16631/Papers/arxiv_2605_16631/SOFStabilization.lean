module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.PIEConverse

/-!
# Static Output Feedback Stabilization of PIEs and Multi-Delay DDEs

Complete Static Output Feedback (SOF) exponential stabilization theorem for Partial Integral
Equations (Theorem 11) and its application to multi-delay Delay Differential
Equations (Corollary 12) for Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.sof_pie_stabilization`: full SOF PIE stabilization theorem
  (Theorem 11), establishing invertibility of $F$ and exponential stability
  of the closed-loop PIE $\{\mathcal{T}, \mathcal{A} + \mathcal{B} L \mathcal{C}\}$ with
  gain $L = F^{-1} Z$ and decay rate $\alpha > 0$.
- `Papers.arxiv_2605_16631.dde_sof_stabilization`: SOF stabilization of multi-delay DDEs
  (Corollary 12), proving both closed-loop exponential stability (`IsDDEExpStable`) and
  exponential decay for every solution of the feedback-coupled DDE with $u(t) = L y(t)$.

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{stage2}` (Theorem 11), `\label{PIE_CLo}`
  (Equation (7)), and Section 5.3 Corollary (Corollary 12).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

private lemma isFourPI_comp_matrix_comp {n_u n_y m n : ℕ}
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (hB : IsFourPI (B.comp (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap))
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) :
    IsFourPI (B.comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp C)) := by
  let L_op := (Matrix.toEuclideanLin L).toContinuousLinearMap
  let L₀ : RL2 n_y 0 →L[ℝ] RL2 n_u 0 :=
    (rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp
      (L_op.comp (rl2ZeroEquiv n_y).symm.toLinearIsometry.toContinuousLinearMap)
  let L_params : FourPIParams n_u 0 n_y 0 := ⟨L, 0, 0, 0, 0, 0⟩
  have hL₀_eq : L₀ = L_params.toCLM := by
    ext v
    refine rl2_ext ?_ ?_
    · ext i
      simp only [L₀, L_op, L_params, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        rl2ZeroEquiv_apply, rl2ZeroEquiv_symm_apply, mkRL2_fst, FourPIParams.toCLM_apply_fst,
        Pi.zero_apply, Polynomial.eval_zero, zero_mul, MeasureTheory.integral_zero,
        Finset.sum_const_zero, add_zero]
      rfl
    · rw [Lp.ext_iff]
      filter_upwards [FourPIParams.toCLM_apply_snd_ae L_params v] with s _
      ext i
      exact Fin.elim0 i
  have hL₀ : IsFourPI L₀ := ⟨L_params, hL₀_eq.symm⟩
  have hfac : B.comp (L_op.comp C) =
      (B.comp (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap).comp
        (L₀.comp ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C)) := by
    ext x
    simp only [L₀, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply]
  rw [hfac]
  exact hB.comp (hL₀.comp hC)

public section

/-! ### Full Static Output Feedback PIE Stabilization (Theorem 11) -/

/-- Full Static Output Feedback (SOF) PIE stabilization theorem (Theorem 11,
of Braghini, Tognetti, and Peet, `arXiv:2605.16631v1`): given 4-PI operators
$\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}$ and a state-feedback 4-PI operator
$\mathcal{K}$, if there exist a self-adjoint coercive 4-PI operator $\mathcal{P} \succcurlyeq
\delta I$, matrices $F \in \mathbb{R}^{n_u \times n_u}$ and $Z \in \mathbb{R}^{n_u \times
n_y}$, and constants $\alpha, \delta, \epsilon > 0$ such that $\Phi + \Phi^* \preccurlyeq 0$,
then $F$ is invertible and the closed-loop PIE defined by
$\{\mathcal{T}, \mathcal{A} + \mathcal{B} L \mathcal{C}\}$ with $L = F^{-1} Z$ is
exponentially stable with decay rate $\alpha$. -/
theorem sof_pie_stabilization {n_u n_y m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (hT : IsFourPI T) (hA : IsFourPI A)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (hB : IsFourPI (B.comp (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap))
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    {α δ ε : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε)
    (P : RL2 m n →L[ℝ] RL2 m n)
    (hP_pi : IsFourPI P) (hPsa : P.adjoint = P) (hP_coerc : OpCoercive P δ)
    (F : Matrix (Fin n_u) (Fin n_u) ℝ) (Z : Matrix (Fin n_u) (Fin n_y) ℝ)
    (hPhi : OpNonpos (sofBlockPhi T A B C K_op P F Z α ε +
      (sofBlockPhi T A B C K_op P F Z α ε).adjoint)) :
    IsUnit F ∧
      let L : Matrix (Fin n_u) (Fin n_y) ℝ := F⁻¹ * Z
      let A_cl := A + B.comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp C)
      IsPIEExpStable T A_cl (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n) C α := by
  obtain ⟨hF_unit, hLPI⟩ := sof_stabilization_lpi_step T A hT hA B hB C hC K_op hK
    hα hδ hε P hP_pi hPsa hP_coerc F Z hPhi
  refine ⟨hF_unit, ?_⟩
  dsimp only
  let L : Matrix (Fin n_u) (Fin n_y) ℝ := F⁻¹ * Z
  let A_cl := A + B.comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp C)
  have hAcl_pi : IsFourPI A_cl :=
    hA.add (isFourPI_comp_matrix_comp B hB C hC L)
  exact lyapunov_pie_stability T A_cl (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n) C
    hT hAcl_pi hδ hα P hP_pi hPsa hP_coerc hLPI

/-! ### Application to Multi-Delay Time-Delay Systems (Corollary 12) -/

/-- Static Output Feedback stabilization of multi-delay DDEs (Corollary 12 of Braghini,
Tognetti, and Peet, `arXiv:2605.16631v1`): if the PIE parametrization
$\{\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}\}$ of Equation (6) satisfies the SOF
LPI of Theorem 11 with parameters $(P, F, Z, \alpha, \delta, \epsilon)$, then $F$ is
invertible and the gain $L = F^{-1} Z$ exponentially stabilizes the closed-loop multi-delay DDE
(both `IsClosedLoopDDESol` and open-loop `IsDDESol` coupled with $u(t) = L y(t)$) with decay
rate $\alpha > 0$. -/
theorem dde_sof_stabilization {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (τ_max : ℝ) (hτ_max : 0 ≤ τ_max)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_le : ∀ i, τ i ≤ τ_max)
    (K_op : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    {α δ ε : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε)
    (P : RL2 m (m * K) →L[ℝ] RL2 m (m * K))
    (hP_pi : IsFourPI P) (hPsa : P.adjoint = P) (hP_coerc : OpCoercive P δ)
    (F : Matrix (Fin n_u) (Fin n_u) ℝ) (Z : Matrix (Fin n_u) (Fin n_y) ℝ)
    (hPhi : OpNonpos (sofBlockPhi (pieT K m) (pieA A Aᵢ τ) (pieB K B) (pieC C Cᵢ)
        K_op P F Z α ε +
      (sofBlockPhi (pieT K m) (pieA A Aᵢ τ) (pieB K B) (pieC C Cᵢ)
        K_op P F Z α ε).adjoint)) :
    IsUnit F ∧
      let L : Matrix (Fin n_u) (Fin n_y) ℝ := F⁻¹ * Z
      IsDDEExpStable (n_u := n_u) (n_y := n_y) (A + B * L * C)
        (fun i => Aᵢ i + B * L * Cᵢ i) 0 0 (fun _ => 0) τ τ_max α ∧
      ∃ M : ℝ, 0 < M ∧
        ∀ (x₀ dx₀ x dx : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n_y)),
          IsDDESol A Aᵢ B C Cᵢ τ τ_max x₀ dx₀ x dx
            (fun t => (Matrix.toEuclideanLin L) (y t)) y →
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * historyLInfNorm τ_max x₀ * Real.exp (-α * t) := by
  have hB_pi : IsFourPI ((pieB K B).comp
      (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap) := by
    have hcomp : (pieB K B).comp (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap =
        (pieBParams K B).toCLM := by
      ext v
      simp only [pieB_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hcomp]
    exact isFourPI_pieBParams K B
  have hC_pi : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp
      (pieC C Cᵢ)) := by
    have hcomp : (rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp (pieC C Cᵢ) =
        (pieCParams C Cᵢ).toCLM := by
      ext v
      simp only [pieC_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hcomp]
    exact isFourPI_pieCParams C Cᵢ
  obtain ⟨hF_unit, hPIE⟩ := sof_pie_stabilization (pieT K m) (pieA A Aᵢ τ)
    (isFourPI_pieT K m) (isFourPI_pieA A Aᵢ τ) (pieB K B) hB_pi (pieC C Cᵢ) hC_pi
    K_op hK hα hδ hε P hP_pi hPsa hP_coerc F Z hPhi
  let L : Matrix (Fin n_u) (Fin n_y) ℝ := F⁻¹ * Z
  change IsPIEExpStable (pieT K m)
    (pieA A Aᵢ τ + (pieB K B).comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp
      (pieC C Cᵢ))) 0 (pieC C Cᵢ) α at hPIE
  rw [pie_closed_loop_op_eq A Aᵢ B C Cᵢ L τ] at hPIE
  have hDDE_cl : IsDDEExpStable (n_u := n_u) (n_y := n_y) (A + B * L * C)
      (fun i => Aᵢ i + B * L * Cᵢ i) 0 0 (fun _ => 0) τ τ_max α :=
    pie_exp_stable_implies_dde (A + B * L * C) (fun i => Aᵢ i + B * L * Cᵢ i)
      0 0 (fun _ => 0) τ τ_max hτ_max hτ_pos hτ_le hPIE
  rcases hDDE_cl with ⟨_, M, hM, hbound⟩
  refine ⟨hF_unit, ⟨hα, M, hM, hbound⟩, M, hM, ?_⟩
  intro x₀ dx₀ x dx y hsol t ht
  have hcl : IsDDESol (n_u := n_u) (n_y := n_y) (A + B * L * C)
      (fun i => Aᵢ i + B * L * Cᵢ i) 0 0 (fun _ => 0) τ τ_max x₀ dx₀ x dx
      (fun _ => 0) (fun _ => 0) := by
    refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, ?_, ?_⟩
    · intro r hr
      rw [hsol.2.2.2.2.1 r hr]
      dsimp only
      rw [hsol.2.2.2.2.2 r hr]
      simp only [map_zero, add_zero]
      have hBLC : ∀ (M_mat : Matrix (Fin n_y) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
          (Matrix.toEuclideanLin B)
            ((Matrix.toEuclideanLin (F⁻¹ * Z)) ((Matrix.toEuclideanLin M_mat) v)) =
            (Matrix.toEuclideanLin (B * L * M_mat)) v := by
        intro M_mat v
        ext i
        change (Matrix.mulVec B (Matrix.mulVec (F⁻¹ * Z) (Matrix.mulVec M_mat v.ofLp))) i =
          (Matrix.mulVec (B * L * M_mat) v.ofLp) i
        change (Matrix.mulVec B (Matrix.mulVec L (Matrix.mulVec M_mat v.ofLp))) i =
          (Matrix.mulVec (B * L * M_mat) v.ofLp) i
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [map_add, map_add, map_sum, map_sum]
      simp_rw [hBLC]
      have hadd0 : (Matrix.toEuclideanLin (A + B * L * C)) (x r) =
          (Matrix.toEuclideanLin A) (x r) + (Matrix.toEuclideanLin (B * L * C)) (x r) := by
        rw [map_add, LinearMap.add_apply]
      have haddᵢ : ∀ i : Fin K,
          (Matrix.toEuclideanLin (Aᵢ i + B * L * Cᵢ i)) (x (r - τ i)) =
            (Matrix.toEuclideanLin (Aᵢ i)) (x (r - τ i)) +
              (Matrix.toEuclideanLin (B * L * Cᵢ i)) (x (r - τ i)) := fun i => by
        rw [map_add, LinearMap.add_apply]
      rw [hadd0]
      simp_rw [haddᵢ, Finset.sum_add_distrib]
      abel
    · intro r _
      simp
  exact hbound x₀ dx₀ x dx (fun _ => 0) hcl t ht

end

end Papers.arxiv_2605_16631
