module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.Mobility
public import Papers.arxiv_2608_00293.PeriodicBox
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.WithLp

/-!
# Discrete CFL Energy Stability

Formalizes under standard Lean axioms the positive discrete stability results of Section 8
(`8-numerics.tex`, lines 3--40) of `arXiv:2608.00293`:
- Proximal majorant characterization `discreteProximalMajorant_sub_minimizer`, quadratic
  majorization `discreteModicaMortola_le_majorant`, and general discrete CFL Lyapunov stability
  `discrete_energy_stability` without smuggled `hInvSymm` (derived from
  `Mobility.invMobilityMatrix_isHermitian`).
- Concrete 2D periodic uniform grid (`Fin M × Fin N`) operators using forward differences
  `gradForwardPeriodic` and the standard 5-point Laplacian `lap5Periodic`, proving `hGradLin`,
  discrete summation by parts (`hSBP`), and inverse inequality (`hInvBound`, `C_inv = 8`), plus
  a concrete bounded-Hessian potential witness `discrete_stability_periodic_grid_nonvacuity`.

See `Papers.arxiv_2608_00293.CenteredDifferenceErrata` for the Case-1 counterexamples refuting
summation by parts and monotone energy decay for the literal centered-difference pairing.

## Source correspondence

- `8-numerics.tex` (`\eqref{eq:udiscretized}`,
  `\eqref{timestep}`, `\eqref{eq:stability0}`, `\eqref{eq:stability1}`, lines 3--40).
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix Matrix.Norms.Frobenius

private lemma sum_sq_symm_mulVec_disc {d : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.IsSymm)
    (G : Matrix (Fin d) (Fin 2) ℝ) (v : Fin d → ℝ) :
    ∑ j : Fin 2, ((S * Gᵀ).mulVec v j) ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d, v a * (G * (S * S) * Gᵀ) a b * v b := by
  have hS01 : S 0 1 = S 1 0 := congrFun (congrFun hS 1) 0
  have expand1 (a b : Fin d) :
      v a * (G * (S * S) * Gᵀ) a b * v b =
        (v a * (S 0 0 * G a 0 + S 0 1 * G a 1)) * (v b * (S 0 0 * G b 0 + S 0 1 * G b 1)) +
        (v a * (S 1 0 * G a 0 + S 1 1 * G a 1)) * (v b * (S 1 0 * G b 0 + S 1 1 * G b 1)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [hS01]
    ring
  simp_rw [expand1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_toEuclideanLin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (M.toEuclideanLin v) = inner ℝ (M.toEuclideanLin u) v := by
  rw [inner_toEuclideanLin_eq_sum, real_inner_comm, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hab : M b a = M a b := congrFun (congrFun hM a) b
  rw [hab]
  ring

/-! ### Proximal Majorant and General Discrete CFL Energy Stability -/

/-- Evaluating `discreteProximalMajorant` at $u = u_n$ recovers `discreteModicaMortola`
at $u_n$. -/
theorem discreteProximalMajorant_self {ι : Type*} [Fintype ι] {d : ℕ}
    (A_W eps m_TJ dt : ℝ) (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (lap_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (u_n : ι → EuclideanSpace ℝ (Fin d)) :
    discreteProximalMajorant A_W eps m_TJ dt W gradW grad_h lap_h u_n u_n =
      discreteModicaMortola eps W grad_h u_n := by
  simp [discreteProximalMajorant_def]

/-- Lower bound $\|v\|^2 \le \langle v, M(\nabla u)^{-1} v \rangle$ (`8-numerics.tex:16`),
reflecting $\lambda_{\min}(M(\nabla u)^{-1}) \ge 1$. -/
theorem invMobilityMatrix_euclidean_quad_ge_normSq {d : ℕ}
    {A_W eps m_TJ : ℝ} (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ)
    (G : Matrix (Fin d) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 ≤
      ∑ a : Fin d, ∑ b : Fin d, v a * invMobilityMatrix A_W eps m_TJ G a b * v b := by
  rw [EuclideanSpace.real_norm_sq_eq]
  set S : Matrix (Fin 2) (Fin 2) ℝ := (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
  have hS_symm : S.IsSymm := by
    refine Matrix.IsSymm.inv ?_
    ext i j
    simp [gramMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hS2 : ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ = S * S := by
    simp only [S, sq, Matrix.mul_inv_rev]
  have hquad_nonneg :
      0 ≤ ∑ a : Fin d, ∑ b : Fin d,
        v a * (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ) a b * v b := by
    rw [hS2, ← sum_sq_symm_mulVec_disc S hS_symm G v.ofLp]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hcoeff : 0 ≤ jacobianDet G / (eps * m_TJ * A_W) :=
    div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hsplit :
      ∑ a : Fin d, ∑ b : Fin d, v a * invMobilityMatrix A_W eps m_TJ G a b * v b =
        (∑ a : Fin d, v a ^ 2) +
          (jacobianDet G / (eps * m_TJ * A_W)) *
            ∑ a : Fin d, ∑ b : Fin d,
              v a *
                (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ) a b *
                v b := by
    simp only [invMobilityMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [sq]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  linarith [mul_nonneg hcoeff hquad_nonneg]

/-- Exact quadratic expansion of $G_n(u) - G_n(u_{n+1})$ around the explicit Euler update
$u_{n+1} = u_n + \delta t \, M(\nabla_h u_n)(\Delta_h u_n - \varepsilon^{-2}\nabla W(u_n))$,
with symmetry of $M(\nabla_h u_n)^{-1}$ proved from `invMobilityMatrix_isHermitian`. -/
theorem discreteProximalMajorant_sub_minimizer {ι : Type*} [Fintype ι] {d : ℕ}
    (A_W eps m_TJ dt : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (lap_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (u_n u_next u : ι → EuclideanSpace ℝ (Fin d))
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (hdt : 0 < dt)
    (hStep : ∀ i : ι,
      (invMobilityMatrix A_W eps m_TJ (grad_h u_n i)).toEuclideanLin (u_next i - u_n i) =
        dt • (lap_h u_n i - (1 / eps ^ 2) • gradW (u_n i))) :
    discreteProximalMajorant A_W eps m_TJ dt W gradW grad_h lap_h u_n u -
      discreteProximalMajorant A_W eps m_TJ dt W gradW grad_h lap_h u_n u_next =
      ∑ i : ι,
        (eps / (2 * dt)) *
          ∑ a : Fin d, ∑ b : Fin d,
            (u i - u_next i) a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b *
              (u i - u_next i) b := by
  have hInvSymm : ∀ i : ι, (invMobilityMatrix A_W eps m_TJ (grad_h u_n i)).IsSymm := fun i ↦
    (invMobilityMatrix_isHermitian hA heps hm (grad_h u_n i)).isSymm
  have hsub :
      discreteProximalMajorant A_W eps m_TJ dt W gradW grad_h lap_h u_n u -
        discreteProximalMajorant A_W eps m_TJ dt W gradW grad_h lap_h u_n u_next =
        ∑ i : ι,
          ((-eps * inner ℝ (lap_h u_n i) (u i - u_next i) +
              (1 / eps) * inner ℝ (gradW (u_n i)) (u i - u_next i)) +
            (eps / (2 * dt)) *
              (inner ℝ (u i - u_n i)
                  ((invMobilityMatrix A_W eps m_TJ (grad_h u_n i)).toEuclideanLin
                    (u i - u_n i)) -
                inner ℝ (u_next i - u_n i)
                  ((invMobilityMatrix A_W eps m_TJ (grad_h u_n i)).toEuclideanLin
                    (u_next i - u_n i)))) := by
    rw [discreteProximalMajorant_def, discreteProximalMajorant_def]
    have hlin_sub :
        (∑ i : ι, (-eps * inner ℝ (lap_h u_n i) (u i - u_n i) +
            (1 / eps) * inner ℝ (gradW (u_n i)) (u i - u_n i))) -
          (∑ i : ι, (-eps * inner ℝ (lap_h u_n i) (u_next i - u_n i) +
            (1 / eps) * inner ℝ (gradW (u_n i)) (u_next i - u_n i))) =
          ∑ i : ι, (-eps * inner ℝ (lap_h u_n i) (u i - u_next i) +
            (1 / eps) * inner ℝ (gradW (u_n i)) (u i - u_next i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : inner ℝ (lap_h u_n i) (u i - u_n i) -
          inner ℝ (lap_h u_n i) (u_next i - u_n i) =
          inner ℝ (lap_h u_n i) (u i - u_next i) := by
        rw [← inner_sub_right]; congr 1; abel
      have h2 : inner ℝ (gradW (u_n i)) (u i - u_n i) -
          inner ℝ (gradW (u_n i)) (u_next i - u_n i) =
          inner ℝ (gradW (u_n i)) (u i - u_next i) := by
        rw [← inner_sub_right]; congr 1; abel
      linear_combination -eps * h1 + (1 / eps) * h2
    have hquad_sub :
        (∑ i : ι, (eps / (2 * dt)) *
            ∑ a : Fin d, ∑ b : Fin d,
              (u i - u_n i) a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b *
                (u i - u_n i) b) -
          (∑ i : ι, (eps / (2 * dt)) *
            ∑ a : Fin d, ∑ b : Fin d,
              (u_next i - u_n i) a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b *
                (u_next i - u_n i) b) =
          ∑ i : ι, (eps / (2 * dt)) *
            (inner ℝ (u i - u_n i)
                ((invMobilityMatrix A_W eps m_TJ (grad_h u_n i)).toEuclideanLin (u i - u_n i)) -
              inner ℝ (u_next i - u_n i)
                ((invMobilityMatrix A_W eps m_TJ (grad_h u_n i)).toEuclideanLin
                  (u_next i - u_n i))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [inner_toEuclideanLin_eq_sum, mul_sub]
    rw [add_sub_add_comm, add_sub_add_comm, sub_self, zero_add, hlin_sub, hquad_sub,
      ← Finset.sum_add_distrib]
  rw [hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set Minv := invMobilityMatrix A_W eps m_TJ (grad_h u_n i)
  set w := u i - u_next i
  set s := u_next i - u_n i
  have hus : u i - u_n i = w + s := by simp [w, s]
  have hquad_expand :
      inner ℝ (w + s) (Minv.toEuclideanLin (w + s)) - inner ℝ s (Minv.toEuclideanLin s) =
        inner ℝ w (Minv.toEuclideanLin w) + 2 * inner ℝ w (Minv.toEuclideanLin s) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    have hsym : inner ℝ s (Minv.toEuclideanLin w) = inner ℝ w (Minv.toEuclideanLin s) := by
      rw [inner_toEuclideanLin_symm (hInvSymm i) s w, real_inner_comm]
    linarith
  have hlin_term :
      (eps / (2 * dt)) * (2 * inner ℝ w (Minv.toEuclideanLin s)) =
        eps * inner ℝ (lap_h u_n i) w - (1 / eps) * inner ℝ (gradW (u_n i)) w := by
    have hs_eq : Minv.toEuclideanLin s = dt • (lap_h u_n i - (1 / eps ^ 2) • gradW (u_n i)) :=
      hStep i
    rw [hs_eq, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_comm (lap_h u_n i) w,
      real_inner_comm (gradW (u_n i)) w]
    field_simp [heps.ne', hdt.ne']
  rw [hus, hquad_expand, inner_toEuclideanLin_eq_sum]
  linarith

/-- Majorization inequality $E_{\delta x, \varepsilon}(u) \le G_n(u)$ under bounded Hessian of $W$
and the CFL condition $\delta t (C_{\mathrm{inv}} \delta x^{-2} + L_W \varepsilon^{-2}) \le 1$. -/
theorem discreteModicaMortola_le_majorant {ι : Type*} [Fintype ι] {d : ℕ}
    (A_W eps m_TJ dx dt C_inv L_W : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (lap_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (u_n u : ι → EuclideanSpace ℝ (Fin d))
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (hdt : 0 < dt)
    (hGradLin : ∀ v w : ι → EuclideanSpace ℝ (Fin d), ∀ i : ι,
      grad_h (fun j ↦ v j + w j) i = grad_h v i + grad_h w i)
    (hSBP : ∀ v w : ι → EuclideanSpace ℝ (Fin d),
      ∑ i : ι, inner ℝ (-lap_h v i) (w i) =
        ∑ i : ι, ∑ a : Fin d, ∑ b : Fin 2, grad_h v i a b * grad_h w i a b)
    (hInvBound : ∀ v : ι → EuclideanSpace ℝ (Fin d),
      ∑ i : ι, ‖grad_h v i‖ ^ 2 ≤ (C_inv / dx ^ 2) * ∑ i : ι, ‖v i‖ ^ 2)
    (hHessBound : ∀ x y : EuclideanSpace ℝ (Fin d),
      W y ≤ W x + inner ℝ (gradW x) (y - x) + (L_W / 2) * ‖y - x‖ ^ 2)
    (hCFL : dt * (C_inv / dx ^ 2 + L_W / eps ^ 2) ≤ 1) :
    discreteModicaMortola eps W grad_h u ≤
      discreteProximalMajorant A_W eps m_TJ dt W gradW grad_h lap_h u_n u := by
  set δu : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ u i - u_n i
  have hu_decomp : u = fun i ↦ u_n i + δu i := by
    ext i a
    simp [δu]
  have hGrad_expand :
      ∑ i : ι, ‖grad_h u i‖ ^ 2 =
        (∑ i : ι, ‖grad_h u_n i‖ ^ 2) +
          2 * (∑ i : ι, inner ℝ (-lap_h u_n i) (δu i)) +
          ∑ i : ι, ‖grad_h δu i‖ ^ 2 := by
    rw [hSBP u_n δu]
    simp only [frobenius_norm_sq_eq_sum, hu_decomp, hGradLin u_n δu, Matrix.add_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hW_expand :
      ∑ i : ι, W (u i) ≤
        (∑ i : ι, W (u_n i)) + (∑ i : ι, inner ℝ (gradW (u_n i)) (δu i)) +
          (L_W / 2) * ∑ i : ι, ‖δu i‖ ^ 2 := by
    calc
      ∑ i : ι, W (u i) ≤
          ∑ i : ι, (W (u_n i) + inner ℝ (gradW (u_n i)) (δu i) + (L_W / 2) * ‖δu i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hHessBound (u_n i) (u i)
      _ = (∑ i : ι, W (u_n i)) + (∑ i : ι, inner ℝ (gradW (u_n i)) (δu i)) +
            (L_W / 2) * ∑ i : ι, ‖δu i‖ ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (eps / 2) * ∑ i : ι, ‖grad_h u i‖ ^ 2 ≤
      (eps / 2) * (∑ i : ι, ‖grad_h u_n i‖ ^ 2) +
        (∑ i : ι, -eps * inner ℝ (lap_h u_n i) (δu i)) +
        ((eps / 2) * (C_inv / dx ^ 2)) * ∑ i : ι, ‖δu i‖ ^ 2 := by
    have hpos : 0 ≤ eps / 2 := by positivity
    have hib := mul_le_mul_of_nonneg_left (hInvBound δu) hpos
    have hlap_sign : (eps / 2) * (2 * ∑ i : ι, inner ℝ (-lap_h u_n i) (δu i)) =
        ∑ i : ι, -eps * inner ℝ (lap_h u_n i) (δu i) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_neg_left]
      ring
    calc
      (eps / 2) * ∑ i : ι, ‖grad_h u i‖ ^ 2
        = (eps / 2) * (∑ i : ι, ‖grad_h u_n i‖ ^ 2) +
            (eps / 2) * (2 * ∑ i : ι, inner ℝ (-lap_h u_n i) (δu i)) +
            (eps / 2) * ∑ i : ι, ‖grad_h δu i‖ ^ 2 := by
          rw [hGrad_expand]
          ring
      _ ≤ (eps / 2) * (∑ i : ι, ‖grad_h u_n i‖ ^ 2) +
            (∑ i : ι, -eps * inner ℝ (lap_h u_n i) (δu i)) +
            ((eps / 2) * (C_inv / dx ^ 2)) * ∑ i : ι, ‖δu i‖ ^ 2 := by
          linarith
  have h2 : (1 / eps) * ∑ i : ι, W (u i) ≤
      (1 / eps) * (∑ i : ι, W (u_n i)) +
        (∑ i : ι, (1 / eps) * inner ℝ (gradW (u_n i)) (δu i)) +
        ((eps / 2) * (L_W / eps ^ 2)) * ∑ i : ι, ‖δu i‖ ^ 2 := by
    have hpos : 0 ≤ 1 / eps := by positivity
    have hwb := mul_le_mul_of_nonneg_left hW_expand hpos
    have hcoeff_eq : (1 / eps) * ((L_W / 2) * ∑ i : ι, ‖δu i‖ ^ 2) =
        ((eps / 2) * (L_W / eps ^ 2)) * ∑ i : ι, ‖δu i‖ ^ 2 := by
      field_simp [heps.ne']
    calc
      (1 / eps) * ∑ i : ι, W (u i)
        ≤ (1 / eps) * ((∑ i : ι, W (u_n i)) + (∑ i : ι, inner ℝ (gradW (u_n i)) (δu i)) +
            (L_W / 2) * ∑ i : ι, ‖δu i‖ ^ 2) := hwb
      _ = (1 / eps) * (∑ i : ι, W (u_n i)) +
            (∑ i : ι, (1 / eps) * inner ℝ (gradW (u_n i)) (δu i)) +
            ((eps / 2) * (L_W / eps ^ 2)) * ∑ i : ι, ‖δu i‖ ^ 2 := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, hcoeff_eq]
  have hsum_split :
      (∑ i : ι, (-eps * inner ℝ (lap_h u_n i) (δu i) +
          (1 / eps) * inner ℝ (gradW (u_n i)) (δu i))) =
        (∑ i : ι, -eps * inner ℝ (lap_h u_n i) (δu i)) +
          ∑ i : ι, (1 / eps) * inner ℝ (gradW (u_n i)) (δu i) :=
    Finset.sum_add_distrib
  have hProx_lower :
      ((eps / 2) * (C_inv / dx ^ 2 + L_W / eps ^ 2)) * ∑ i : ι, ‖δu i‖ ^ 2 ≤
        ∑ i : ι, (eps / (2 * dt)) *
          ∑ a : Fin d, ∑ b : Fin d,
            δu i a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b * δu i b := by
    have hcoeff : (eps / 2) * (C_inv / dx ^ 2 + L_W / eps ^ 2) ≤ eps / (2 * dt) := by
      have hdiv : C_inv / dx ^ 2 + L_W / eps ^ 2 ≤ 1 / dt := by
        rw [le_div_iff₀ hdt]
        linarith
      calc
        (eps / 2) * (C_inv / dx ^ 2 + L_W / eps ^ 2) ≤ (eps / 2) * (1 / dt) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = eps / (2 * dt) := by field_simp [hdt.ne']
    have hsum_nonneg : 0 ≤ ∑ i : ι, ‖δu i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    calc
      ((eps / 2) * (C_inv / dx ^ 2 + L_W / eps ^ 2)) * ∑ i : ι, ‖δu i‖ ^ 2
        ≤ (eps / (2 * dt)) * ∑ i : ι, ‖δu i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hsum_nonneg
      _ = ∑ i : ι, (eps / (2 * dt)) * ‖δu i‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : ι, (eps / (2 * dt)) *
            ∑ a : Fin d, ∑ b : Fin d,
              δu i a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b * δu i b := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (invMobilityMatrix_euclidean_quad_ge_normSq hA heps hm (grad_h u_n i) (δu i))
            (by positivity)
  have hEu_split : ∑ i : ι, ((eps / 2) * ‖grad_h u i‖ ^ 2 + (1 / eps) * W (u i)) =
      (eps / 2) * ∑ i : ι, ‖grad_h u i‖ ^ 2 + (1 / eps) * ∑ i : ι, W (u i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hEun_split : ∑ i : ι, ((eps / 2) * ‖grad_h u_n i‖ ^ 2 + (1 / eps) * W (u_n i)) =
      (eps / 2) * ∑ i : ι, ‖grad_h u_n i‖ ^ 2 + (1 / eps) * ∑ i : ι, W (u_n i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [discreteModicaMortola_def, discreteProximalMajorant_def, discreteModicaMortola_def,
    hsum_split, hEu_split, hEun_split]
  linarith

/-- Discrete CFL Lyapunov energy stability $E_{\delta x, \varepsilon}(u_{n+1}) \le
E_{\delta x, \varepsilon}(u_n)$ (`\eqref{eq:stability0}`, `\eqref{eq:stability1}`).
Symmetry of $M(\nabla_h u_n)^{-1}$ is derived unconditionally via `invMobilityMatrix_isHermitian`.
-/
theorem discrete_energy_stability {ι : Type*} [Fintype ι] {d : ℕ}
    (A_W eps m_TJ dx dt C_inv L_W : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (lap_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (u_n u_next : ι → EuclideanSpace ℝ (Fin d))
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (hdt : 0 < dt)
    (hStep : ∀ i : ι,
      (invMobilityMatrix A_W eps m_TJ (grad_h u_n i)).toEuclideanLin (u_next i - u_n i) =
        dt • (lap_h u_n i - (1 / eps ^ 2) • gradW (u_n i)))
    (hGradLin : ∀ v w : ι → EuclideanSpace ℝ (Fin d), ∀ i : ι,
      grad_h (fun j ↦ v j + w j) i = grad_h v i + grad_h w i)
    (hSBP : ∀ v w : ι → EuclideanSpace ℝ (Fin d),
      ∑ i : ι, inner ℝ (-lap_h v i) (w i) =
        ∑ i : ι, ∑ a : Fin d, ∑ b : Fin 2, grad_h v i a b * grad_h w i a b)
    (hInvBound : ∀ v : ι → EuclideanSpace ℝ (Fin d),
      ∑ i : ι, ‖grad_h v i‖ ^ 2 ≤ (C_inv / dx ^ 2) * ∑ i : ι, ‖v i‖ ^ 2)
    (hHessBound : ∀ x y : EuclideanSpace ℝ (Fin d),
      W y ≤ W x + inner ℝ (gradW x) (y - x) + (L_W / 2) * ‖y - x‖ ^ 2)
    (hCFL : dt * (C_inv / dx ^ 2 + L_W / eps ^ 2) ≤ 1) :
    discreteModicaMortola eps W grad_h u_next ≤ discreteModicaMortola eps W grad_h u_n := by
  have h1 := discreteModicaMortola_le_majorant A_W eps m_TJ dx dt C_inv L_W W gradW grad_h lap_h
    u_n u_next hA heps hm hdt hGradLin hSBP hInvBound hHessBound hCFL
  have h2 := discreteProximalMajorant_sub_minimizer A_W eps m_TJ dt W gradW grad_h lap_h
    u_n u_next u_n hA heps hm hdt hStep
  have h3 := discreteProximalMajorant_self A_W eps m_TJ dt W gradW grad_h lap_h u_n
  have hdiff_nonneg :
      0 ≤ ∑ i : ι, (eps / (2 * dt)) *
        ∑ a : Fin d, ∑ b : Fin d,
          (u_n i - u_next i) a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b *
            (u_n i - u_next i) b := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) ?_
    have hq := invMobilityMatrix_euclidean_quad_ge_normSq hA heps hm (grad_h u_n i)
      (u_n i - u_next i)
    have hnn : 0 ≤ ‖u_n i - u_next i‖ ^ 2 := sq_nonneg _
    linarith
  linarith

/-! ### Concrete 2D Periodic Grid Instantiation and Non-Vacuity Witness -/

/-- Forward-difference spatial gradient $\nabla^+_{\delta x}$ on a periodic `M × N` uniform
grid with spacing `dx`. -/
noncomputable def gradForwardPeriodic {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) :
    Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    match b with
    | 0 => (v (p.1 + 1, p.2) a - v p a) / dx
    | 1 => (v (p.1, p.2 + 1) a - v p a) / dx

/-- Defining formula for `gradForwardPeriodic`. -/
@[simp]
theorem gradForwardPeriodic_apply_zero {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) (a : Fin d) :
    gradForwardPeriodic dx v p a 0 = (v (p.1 + 1, p.2) a - v p a) / dx := by
  simp [gradForwardPeriodic]

/-- Defining formula for `gradForwardPeriodic` in the second direction. -/
@[simp]
theorem gradForwardPeriodic_apply_one {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) (a : Fin d) :
    gradForwardPeriodic dx v p a 1 = (v (p.1, p.2 + 1) a - v p a) / dx := by
  simp [gradForwardPeriodic]

/-- Standard 5-point discrete Laplacian $\Delta_{\delta x}$ on a periodic `M × N` uniform grid. -/
noncomputable def lap5Periodic {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / dx ^ 2) •
    ((v (p.1 + 1, p.2) - v p) + (v (p.1 - 1, p.2) - v p) +
      (v (p.1, p.2 + 1) - v p) + (v (p.1, p.2 - 1) - v p))

/-- Entrywise formula for `lap5Periodic`. -/
@[simp]
theorem lap5Periodic_apply {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) (a : Fin d) :
    lap5Periodic dx v p a =
      ((v (p.1 + 1, p.2) a - v p a) + (v (p.1 - 1, p.2) a - v p a) +
        (v (p.1, p.2 + 1) a - v p a) + (v (p.1, p.2 - 1) a - v p a)) / dx ^ 2 := by
  simp [lap5Periodic, div_eq_mul_inv]
  ring

/-- Linearity of `gradForwardPeriodic`. -/
theorem gradForwardPeriodic_add {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v w : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin M × Fin N) :
    gradForwardPeriodic dx (fun q ↦ v q + w q) p =
      gradForwardPeriodic dx v p + gradForwardPeriodic dx w p := by
  ext a b
  fin_cases b <;> simp <;> ring

private lemma sum_fin_shift_one {M : ℕ} [NeZero M] (f : Fin M → ℝ) :
    ∑ i : Fin M, f (i + 1) = ∑ i : Fin M, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin M)) f

private lemma sum_fin_sub_one {M : ℕ} [NeZero M] (f : Fin M → ℝ) :
    ∑ i : Fin M, f (i - 1) = ∑ i : Fin M, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : Fin M)) f

private lemma sbp_1d_periodic {M : ℕ} [NeZero M] (f g : Fin M → ℝ) :
    ∑ i : Fin M, (-(f (i + 1) - 2 * f i + f (i - 1))) * g i =
      ∑ i : Fin M, (f (i + 1) - f i) * (g (i + 1) - g i) := by
  have hshift :
      ∑ i : Fin M, f i * g (i + 1) = ∑ i : Fin M, f (i - 1) * g i := by
    have h := sum_fin_shift_one (fun i : Fin M ↦ f (i - 1) * g i)
    simpa [sub_add_cancel] using h
  have hshift2 :
      ∑ i : Fin M, f (i + 1) * g (i + 1) = ∑ i : Fin M, f i * g i :=
    sum_fin_shift_one (fun i : Fin M ↦ f i * g i)
  have hlhs :
      ∑ i : Fin M, (-(f (i + 1) - 2 * f i + f (i - 1))) * g i =
        (∑ i : Fin M, 2 * (f i * g i)) - (∑ i : Fin M, f (i + 1) * g i) -
          (∑ i : Fin M, f (i - 1) * g i) := by
    have hexp : ∀ i : Fin M, (-(f (i + 1) - 2 * f i + f (i - 1))) * g i =
        2 * (f i * g i) - f (i + 1) * g i - f (i - 1) * g i := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib]
  have hrhs :
      ∑ i : Fin M, (f (i + 1) - f i) * (g (i + 1) - g i) =
        (∑ i : Fin M, f (i + 1) * g (i + 1)) - (∑ i : Fin M, f (i + 1) * g i) -
          (∑ i : Fin M, f i * g (i + 1)) + (∑ i : Fin M, f i * g i) := by
    have hexp : ∀ i : Fin M, (f (i + 1) - f i) * (g (i + 1) - g i) =
        f (i + 1) * g (i + 1) - f (i + 1) * g i - f i * g (i + 1) + f i * g i := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlhs, hrhs, hshift2, hshift]
  have h2 : ∑ i : Fin M, 2 * (f i * g i) = 2 * ∑ i : Fin M, f i * g i :=
    (Finset.mul_sum _ _ _).symm
  linarith

/-- Discrete summation by parts (`hSBP`) pairing `lap5Periodic` with `gradForwardPeriodic` on
any periodic `M × N` uniform grid. -/
theorem lap5Periodic_sbp_gradForward {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v w : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ p : Fin M × Fin N, inner ℝ (-lap5Periodic dx v p) (w p) =
      ∑ p : Fin M × Fin N, ∑ a : Fin d, ∑ b : Fin 2,
        gradForwardPeriodic dx v p a b * gradForwardPeriodic dx w p a b := by
  have hlhs :
      ∑ p : Fin M × Fin N, inner ℝ (-lap5Periodic dx v p) (w p) =
        ∑ a : Fin d, (1 / dx ^ 2) *
          ((∑ j : Fin N, ∑ i : Fin M,
              (-(v (i + 1, j) a - 2 * v (i, j) a + v (i - 1, j) a)) * w (i, j) a) +
           (∑ i : Fin M, ∑ j : Fin N,
              (-(v (i, j + 1) a - 2 * v (i, j) a + v (i, j - 1) a)) * w (i, j) a)) := by
    have hin : ∀ p : Fin M × Fin N, inner ℝ (-lap5Periodic dx v p) (w p) =
        ∑ a : Fin d, (1 / dx ^ 2) *
          ((-(v (p.1 + 1, p.2) a - 2 * v p a + v (p.1 - 1, p.2) a)) * w p a +
           (-(v (p.1, p.2 + 1) a - 2 * v p a + v (p.1, p.2 - 1) a)) * w p a) := by
      intro p
      rw [inner_neg_left, PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [lap5Periodic_apply, RCLike.inner_apply, conj_trivial]
      ring
    simp_rw [hin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
  have hrhs :
      ∑ p : Fin M × Fin N, ∑ a : Fin d, ∑ b : Fin 2,
          gradForwardPeriodic dx v p a b * gradForwardPeriodic dx w p a b =
        ∑ a : Fin d, (1 / dx ^ 2) *
          ((∑ j : Fin N, ∑ i : Fin M,
              (v (i + 1, j) a - v (i, j) a) * (w (i + 1, j) a - w (i, j) a)) +
           (∑ i : Fin M, ∑ j : Fin N,
              (v (i, j + 1) a - v (i, j) a) * (w (i, j + 1) a - w (i, j) a))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hterm : ∀ p : Fin M × Fin N,
        (∑ b : Fin 2, gradForwardPeriodic dx v p a b * gradForwardPeriodic dx w p a b) =
          (1 / dx ^ 2) *
            ((v (p.1 + 1, p.2) a - v p a) * (w (p.1 + 1, p.2) a - w p a) +
             (v (p.1, p.2 + 1) a - v p a) * (w (p.1, p.2 + 1) a - w p a)) := fun p ↦ by
      simp only [Fin.sum_univ_two, gradForwardPeriodic_apply_zero, gradForwardPeriodic_apply_one]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_add_distrib]
    congr 2
    rw [Finset.sum_comm]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact sbp_1d_periodic (fun i ↦ v (i, j) a) (fun i ↦ w (i, j) a)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sbp_1d_periodic (fun j ↦ v (i, j) a) (fun j ↦ w (i, j) a)

/-- Discrete inverse inequality (`hInvBound` with $C_{\mathrm{inv}} = 8$) for
`gradForwardPeriodic` on any periodic `M × N` uniform grid (sharp for the 2D checkerboard mode
$v_{i,j} = (-1)^{i+j}$). -/
theorem gradForwardPeriodic_inv_bound {M N d : ℕ} [NeZero M] [NeZero N] (dx : ℝ)
    (v : Fin M × Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ p : Fin M × Fin N, ‖gradForwardPeriodic dx v p‖ ^ 2 ≤
      (8 / dx ^ 2) * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
  have h1 : ∀ x y : ℝ, (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y ↦ by
    nlinarith [sq_nonneg (x + y)]
  have hsum_dir0 :
      ∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1 + 1, p.2) a - v p a) ^ 2 ≤
        4 * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
    calc
      ∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1 + 1, p.2) a - v p a) ^ 2
        ≤ ∑ p : Fin M × Fin N, ∑ a : Fin d, 2 * (v (p.1 + 1, p.2) a ^ 2 + v p a ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun a _ ↦ h1 _ _
      _ = 2 * ((∑ p : Fin M × Fin N, ‖v (p.1 + 1, p.2)‖ ^ 2) +
            ∑ p : Fin M × Fin N, ‖v p‖ ^ 2) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ = 4 * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
          have hs : ∑ p : Fin M × Fin N, ‖v (p.1 + 1, p.2)‖ ^ 2 =
              ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
            nth_rw 2 [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ sum_fin_shift_one (fun i ↦ ‖v (i, j)‖ ^ 2)
          rw [hs]
          ring
  have hsum_dir1 :
      ∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1, p.2 + 1) a - v p a) ^ 2 ≤
        4 * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
    calc
      ∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1, p.2 + 1) a - v p a) ^ 2
        ≤ ∑ p : Fin M × Fin N, ∑ a : Fin d, 2 * (v (p.1, p.2 + 1) a ^ 2 + v p a ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun a _ ↦ h1 _ _
      _ = 2 * ((∑ p : Fin M × Fin N, ‖v (p.1, p.2 + 1)‖ ^ 2) +
            ∑ p : Fin M × Fin N, ‖v p‖ ^ 2) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ = 4 * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
          have hs : ∑ p : Fin M × Fin N, ‖v (p.1, p.2 + 1)‖ ^ 2 =
              ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ sum_fin_shift_one (fun j ↦ ‖v (i, j)‖ ^ 2)
          rw [hs]
          ring
  have hlhs :
      ∑ p : Fin M × Fin N, ‖gradForwardPeriodic dx v p‖ ^ 2 =
        (1 / dx ^ 2) *
          ((∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1 + 1, p.2) a - v p a) ^ 2) +
           ∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1, p.2 + 1) a - v p a) ^ 2) := by
    have hin : ∀ p : Fin M × Fin N, ‖gradForwardPeriodic dx v p‖ ^ 2 =
        (1 / dx ^ 2) * ((∑ a : Fin d, (v (p.1 + 1, p.2) a - v p a) ^ 2) +
          ∑ a : Fin d, (v (p.1, p.2 + 1) a - v p a) ^ 2) := by
      intro p
      rw [frobenius_norm_sq_eq_sum]
      simp_rw [Fin.sum_univ_two, gradForwardPeriodic_apply_zero, gradForwardPeriodic_apply_one,
        Finset.sum_add_distrib]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hin, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hlhs]
  have hadd : (∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1 + 1, p.2) a - v p a) ^ 2) +
        ∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1, p.2 + 1) a - v p a) ^ 2 ≤
      8 * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by
    linarith
  have hscale := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ 1 / dx ^ 2)
  calc
    (1 / dx ^ 2) *
        ((∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1 + 1, p.2) a - v p a) ^ 2) +
          ∑ p : Fin M × Fin N, ∑ a : Fin d, (v (p.1, p.2 + 1) a - v p a) ^ 2)
      ≤ (1 / dx ^ 2) * (8 * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2) := hscale
    _ = (8 / dx ^ 2) * ∑ p : Fin M × Fin N, ‖v p‖ ^ 2 := by ring

/-- Concrete non-vacuity witness instantiating `discrete_energy_stability` on the `4 × 4` periodic
grid with forward differences `gradForwardPeriodic`, 5-point Laplacian `lap5Periodic`, explicit
bounded-Hessian quadratic potential $W(x) = \frac{1}{2}\|x\|^2$ (`L_W = 1`), and explicit Euler
step $u_{n+1} = u_n + \delta t M(\nabla^+ u_n)(\Delta u_n - \varepsilon^{-2}\nabla W(u_n))$. -/
theorem discrete_stability_periodic_grid_nonvacuity :
    ∃ (u_n u_next : Fin 4 × Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ p : Fin 4 × Fin 4,
        (invMobilityMatrix (1 : ℝ) (1 : ℝ) (1 : ℝ)
            (gradForwardPeriodic (1 : ℝ) u_n p)).toEuclideanLin (u_next p - u_n p) =
          (1 / 9 : ℝ) •
            (lap5Periodic (1 : ℝ) u_n p -
              (1 / (1 : ℝ) ^ 2) •
                gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * ‖x‖ ^ 2) (u_n p))) ∧
      0 < jacobianDet (gradForwardPeriodic (1 : ℝ) u_n (0, 0)) ∧
      u_next ≠ u_n ∧
      discreteModicaMortola (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * ‖x‖ ^ 2)
          (gradForwardPeriodic (1 : ℝ)) u_next ≤
        discreteModicaMortola (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * ‖x‖ ^ 2)
          (gradForwardPeriodic (1 : ℝ)) u_n := by
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
  let gradW : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
  let grad_h := gradForwardPeriodic (M := 4) (N := 4) (d := 2) (1 : ℝ)
  let lap_h := lap5Periodic (M := 4) (N := 4) (d := 2) (1 : ℝ)
  let A_W : ℝ := 1
  let eps : ℝ := 1
  let m_TJ : ℝ := 1
  let dx : ℝ := 1
  let dt : ℝ := 1 / 9
  let u_n : Fin 4 × Fin 4 → EuclideanSpace ℝ (Fin 2) := fun p ↦
    !₂[if p.1 = 0 then 1 else 0, if p.2 = 0 then 1 else 0]
  let u_next : Fin 4 × Fin 4 → EuclideanSpace ℝ (Fin 2) := fun p ↦
    u_n p + dt • (mobilityMatrix A_W eps m_TJ (grad_h u_n p)).toEuclideanLin
      (lap_h u_n p - (1 / eps ^ 2) • gradW (u_n p))
  have hgradW_eq : ∀ x : EuclideanSpace ℝ (Fin 2), gradient W x = gradW x := by
    intro x
    have hfd : HasFDerivAt W (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
      have hsc := (hasFDerivAt_id x).norm_sq.const_smul (1 / 2 : ℝ)
      convert hsc using 1
      · ext y
        simp [W, smul_eq_mul]
      · ext v
        simp [smul_eq_mul]
    simpa [gradW] using hfd.hasGradientAt.gradient
  have hStep : ∀ p : Fin 4 × Fin 4,
      (invMobilityMatrix A_W eps m_TJ (grad_h u_n p)).toEuclideanLin (u_next p - u_n p) =
        dt • (lap_h u_n p - (1 / eps ^ 2) • gradW (u_n p)) := by
    intro p
    have hdiff : u_next p - u_n p =
        dt • (mobilityMatrix A_W eps m_TJ (grad_h u_n p)).toEuclideanLin
          (lap_h u_n p - (1 / eps ^ 2) • gradW (u_n p)) := by
      simp [u_next]
    rw [hdiff, map_smul, ← toEuclideanLin_mul_apply,
      invMobilityMatrix_mul_mobilityMatrix one_pos one_pos one_pos (grad_h u_n p),
      toEuclideanLin_one_apply]
  have hHessBound : ∀ x y : EuclideanSpace ℝ (Fin 2),
      W y ≤ W x + inner ℝ (gradW x) (y - x) + (1 / 2) * ‖y - x‖ ^ 2 := by
    intro x y
    have hid : W y = W x + inner ℝ (gradW x) (y - x) + (1 / 2) * ‖y - x‖ ^ 2 := by
      dsimp [W, gradW]
      have hy : y = x + (y - x) := by abel
      nth_rw 1 [hy]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (y - x) x]
      ring
    exact le_of_eq hid
  have hStab := discrete_energy_stability A_W eps m_TJ dx dt 8 1 W gradW grad_h lap_h u_n u_next
    one_pos one_pos one_pos (by norm_num) hStep (gradForwardPeriodic_add 1)
    (lap5Periodic_sbp_gradForward 1) (gradForwardPeriodic_inv_bound 1) hHessBound (by norm_num)
  have hJ0 : 0 < jacobianDet (grad_h u_n (0, 0)) := by
    have hG : grad_h u_n (0, 0) = -1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [grad_h, u_n]
    rw [hG, jacobianDet_def, gramMatrix_def]
    norm_num
  have hStep' : ∀ p : Fin 4 × Fin 4,
      (invMobilityMatrix (1 : ℝ) (1 : ℝ) (1 : ℝ)
          (gradForwardPeriodic (1 : ℝ) u_n p)).toEuclideanLin (u_next p - u_n p) =
        (1 / 9 : ℝ) • (lap5Periodic (1 : ℝ) u_n p - (1 / (1 : ℝ) ^ 2) • gradient W (u_n p)) := by
    intro p
    rw [hgradW_eq]
    exact hStep p
  refine ⟨u_n, u_next, hStep', hJ0, ?_, hStab⟩
  intro heq
  have h0 : u_next (0, 0) - u_n (0, 0) = 0 := by rw [heq, sub_self]
  have hs0 := hStep (0, 0)
  rw [h0, map_zero] at hs0
  have hval : (dt • (lap_h u_n (0, 0) - (1 / eps ^ 2) • gradW (u_n (0, 0)))) 0 = 0 := by
    rw [← hs0]; rfl
  have hlap0 : lap_h u_n (0, 0) 0 = -2 := by
    simp [lap_h, lap5Periodic_apply, u_n]
    norm_num
  have hgrad0 : gradW (u_n (0, 0)) 0 = 1 := by
    simp [gradW, u_n]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dt, eps, one_div, inv_one, one_pow,
    hlap0, hgrad0] at hval
  norm_num at hval

end Papers.arxiv_2608_00293


