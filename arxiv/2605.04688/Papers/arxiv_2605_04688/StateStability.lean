module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.StateRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Control-to-State Stability, Cost Functional, and Theorem `prop:H3`(i)

Operator formulation of the Gram penalty on $L^2(0, T; \mathbb{R}^N)$ (`gramOp`), Rayleigh
quotient coercivity with the smallest Gram eigenvalue $\lambda_{\min}(M)$, local Lipschitz
stability of the control-to-state map $u \mapsto (X_u, a_u)$ in $C([0, T] \times [0, 1])$,
the regularized length and cost functional (`eq:cost`), Theorem `prop:H3`(i), and the
exponential-vs-quadratic estimates of Remark `rem:control_constraints` (`eq:length_u_bound`).

## Main declarations

* `Papers.arxiv_2605_04688.gramOp`: continuous self-adjoint Gram operator on `ControlSpace N T`,
  with `controlPenalty_eq_inner_gramOp`, `hasFDerivAt_controlPenalty`, and
  `continuous_controlPenalty`.
* `Papers.arxiv_2605_04688.gramMatrixMinEig`, `Papers.arxiv_2605_04688.gramMatrixMinEig_pos`,
  `Papers.arxiv_2605_04688.gramMatrixMinEig_mul_norm_sq_le`: smallest eigenvalue
  $\lambda_{\min}(M)$ and Rayleigh quotient lower bound.
* `Papers.arxiv_2605_04688.exists_velJacobian_extBasis_lip`,
  `Papers.arxiv_2605_04688.exists_state_control_lipschitz`: local Lipschitz continuity of
  $u \mapsto (X_u, a_u)$ in $C([0, T] \times [0, 1])$.
* `Papers.arxiv_2605_04688.regInterfaceLength`, `Papers.arxiv_2605_04688.costFunctional`,
  `Papers.arxiv_2605_04688.continuousOn_regInterfaceLength`,
  `Papers.arxiv_2605_04688.continuous_costFunctional`: regularized length and cost (`eq:cost`).
* `Papers.arxiv_2605_04688.theorem_H3_part_i`: Theorem `prop:H3`(i) (state regularity,
  flow invariance, unique jointly continuous state, and cost continuity).
* `Papers.arxiv_2605_04688.regInterfaceLength_le`,
  `Papers.arxiv_2605_04688.costFunctional_ge_of_admissible`,
  `Papers.arxiv_2605_04688.costFunctional_ge_eigenvalue`: Remark `rem:control_constraints`
  (`eq:length_u_bound`) and Step 1 lower bound of Theorem `prop:H3`(ii).

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 3.1 (Eq. (3.9) (`eq:cost`), Theorem 3.3 (`prop:H3`)(i), Theorem 3.3 (`prop:H3`)(ii)
    Step 1, Remark 3.5 (`rem:control_constraints`)).

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### Gram operator on `ControlSpace` and minimum eigenvalue coercivity -/

section GramOperator

/-- The pointwise Gram multiplication operator $(Mu)(t) = M u(t)$ on
`ControlSpace N T = L²([0, T]; ℝ^N)`. -/
@[nolint defsWithUnderscore]
noncomputable def gramOp (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ) :
    ControlSpace N T →L[ℝ] ControlSpace N T :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h)).compLpL 2 (volume.restrict (Icc 0 T))

/-- Definitional unfolding of `gramOp`. -/
lemma gramOp_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ) :
    gramOp Ω h T =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h)).compLpL 2 (volume.restrict (Icc 0 T)) := by
  rw [gramOp]

/-- The $L^2$ inner product $\langle u, M v \rangle_{L^2(0, T)}$ equals the interval integral
$\int_0^T u(t) \cdot (M v(t))\,dt$. -/
theorem inner_gramOp_eq_integral (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (hT : 0 ≤ T) (u v : ControlSpace N T) :
    ⟪u, gramOp Ω h T v⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪u t, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (v t)⟫_ℝ := by
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    L2.inner_def (f := u) (g := gramOp Ω h T v)]
  refine integral_congr_ae ?_
  have hcoe := ContinuousLinearMap.coeFn_compLpL
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h)) v (p := 2) (μ := volume.restrict (Icc 0 T))
  filter_upwards [hcoe] with t ht
  rw [gramOp_def, ht, real_inner_comm]

/-- Symmetry of `gramOp`: $\langle u, M v \rangle_{L^2} = \langle M u, v \rangle_{L^2}$. -/
theorem inner_gramOp_comm (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (hT : 0 ≤ T) (u v : ControlSpace N T) :
    ⟪u, gramOp Ω h T v⟫_ℝ = ⟪gramOp Ω h T u, v⟫_ℝ := by
  rw [real_inner_comm v (gramOp Ω h T u), inner_gramOp_eq_integral Ω h hT u v,
    inner_gramOp_eq_integral Ω h hT v u]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ i : Fin N, (u t).ofLp i * ∑ j : Fin N, gramMatrix Ω h i j * (v t).ofLp j
    _ = ∑ i : Fin N, ∑ j : Fin N, (u t).ofLp i * (gramMatrix Ω h i j * (v t).ofLp j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : Fin N, ∑ i : Fin N, (u t).ofLp i * (gramMatrix Ω h i j * (v t).ofLp j) :=
        Finset.sum_comm
    _ = ∑ j : Fin N, (v t).ofLp j * ∑ i : Fin N, gramMatrix Ω h j i * (u t).ofLp i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : gramMatrix Ω h i j = gramMatrix Ω h j i :=
          congrFun (congrFun (gramMatrix_isSymm Ω h) j) i
        rw [hsym]; ring

/-- Nonnegativity of the quadratic form $\langle u, M u \rangle_{L^2} \ge 0$. -/
theorem inner_gramOp_nonneg {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) :
    0 ≤ ⟪u, gramOp Ω h T u⟫_ℝ := by
  rw [inner_gramOp_eq_integral Ω h hT u u]
  refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
  rw [← integral_sq_streamFun_eq_gram hΩ hb (u t)]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- Operator representation of `controlPenalty`:
$\frac{\lambda}{2} \int_0^T \|\psi(t, \cdot)\|_{L^2(\Omega)}^2\,dt
= \frac{\lambda}{2} \langle u, M u \rangle_{L^2}$. -/
theorem controlPenalty_eq_inner_gramOp {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) (u : ControlSpace N T) :
    controlPenalty Ω h lam T u = (lam / 2) * ⟪u, gramOp Ω h T u⟫_ℝ := by
  rw [controlPenalty_eq_gram hΩ hb lam T u, inner_gramOp_eq_integral Ω h hT u u]

/-- Fréchet derivative of `controlPenalty` on `ControlSpace N T`:
$D\bigl(\frac{\lambda}{2} \langle u, M u \rangle\bigr)[\delta u]
= \lambda \langle M u, \delta u \rangle$. -/
theorem hasFDerivAt_controlPenalty {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) (u : ControlSpace N T) :
    HasFDerivAt (fun v : ControlSpace N T ↦ controlPenalty Ω h lam T v)
      (lam • innerSL ℝ (gramOp Ω h T u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ w : ControlSpace N T,
      controlPenalty Ω h lam T (u + w) - controlPenalty Ω h lam T u -
        (lam • innerSL ℝ (gramOp Ω h T u)) w =
      (lam / 2) * ⟪w, gramOp Ω h T w⟫_ℝ := fun w ↦ by
    rw [controlPenalty_eq_inner_gramOp hΩ hb hT lam (u + w),
      controlPenalty_eq_inner_gramOp hΩ hb hT lam u,
      smul_apply, innerSL_apply_apply, smul_eq_mul,
      map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_gramOp_comm Ω h hT u w, real_inner_comm w (gramOp Ω h T u)]
    ring
  simp_rw [hrem]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let K := |lam / 2| * ‖gramOp Ω h T‖ + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ |lam / 2| * ‖gramOp Ω h T‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    dsimp only [K]; linarith
  refine Metric.eventually_nhds_iff.mpr ⟨c / K, div_pos hc hK_pos, fun w hw ↦ ?_⟩
  rw [dist_zero_right] at hw
  rw [Real.norm_eq_abs, abs_mul]
  calc |lam / 2| * |⟪w, gramOp Ω h T w⟫_ℝ|
    _ ≤ |lam / 2| * (‖w‖ * ‖gramOp Ω h T w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |lam / 2| * (‖w‖ * (‖gramOp Ω h T‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((gramOp Ω h T).le_opNorm w) (norm_nonneg w)) (abs_nonneg _)
    _ = (|lam / 2| * ‖gramOp Ω h T‖) * ‖w‖ * ‖w‖ := by ring
    _ ≤ K * ‖w‖ * ‖w‖ := by
        have h1 : |lam / 2| * ‖gramOp Ω h T‖ ≤ K := by dsimp only [K]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg w))
          (norm_nonneg w)
    _ ≤ K * (c / K) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.le hK_pos.le) (norm_nonneg w)
    _ = c * ‖w‖ := by field_simp [hK_pos.ne']

/-- Continuity of `controlPenalty` on `ControlSpace N T`. -/
theorem continuous_controlPenalty {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T) (lam : ℝ) :
    Continuous (fun u : ControlSpace N T ↦ controlPenalty Ω h lam T u) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasFDerivAt_controlPenalty hΩ hb hT lam u).continuousAt

/-- Smallest eigenvalue $\lambda_{\min}(M)$ of the Gram matrix $M$ for $N > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def gramMatrixMinEig (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (hN : 0 < N) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    (gramMatrix_isHermitian Ω h).eigenvalues

/-- Positivity $\lambda_{\min}(M) > 0$ for linearly independent basis functions and $N > 0$. -/
theorem gramMatrixMinEig_pos {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hN : 0 < N) :
    0 < gramMatrixMinEig Ω h hN := by
  rw [gramMatrixMinEig, Finset.lt_inf'_iff]
  intro i _
  exact (gramMatrix_posDef hΩ hb).eigenvalues_pos i

/-- Rayleigh quotient lower bound $v^\top M v \ge \lambda_{\min}(M)\,|v|^2$. -/
theorem gramMatrixMinEig_mul_norm_sq_le (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (hN : 0 < N) (v : EuclideanSpace ℝ (Fin N)) :
    gramMatrixMinEig Ω h hN * ‖v‖ ^ 2 ≤
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) v⟫_ℝ := by
  let hM := gramMatrix_isHermitian Ω h
  let b := hM.eigenvectorBasis
  have hv_repr : v = ∑ i : Fin N, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hMv_eq : (gramMatrix Ω h).mulVec (WithLp.ofLp v) =
      WithLp.ofLp (∑ i : Fin N, (hM.eigenvalues i * ⟪b i, v⟫_ℝ) • b i) := by
    have hv_ofLp : WithLp.ofLp v = ∑ i : Fin N, ⟪b i, v⟫_ℝ • WithLp.ofLp (b i) := by
      conv_lhs => rw [hv_repr]
      simp
    rw [hv_ofLp, Matrix.mulVec_sum]
    ext j
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, WithLp.ofLp_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig := congrFun (hM.mulVec_eigenvectorBasis i) j
    have heig' : (gramMatrix Ω h).mulVec (b i).ofLp j = hM.eigenvalues i * (b i).ofLp j := by
      simpa [Pi.smul_apply, smul_eq_mul] using heig
    rw [heig']; ring
  have hquad : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) v⟫_ℝ =
      ∑ i : Fin N, hM.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
    rw [Matrix.inner_toEuclideanCLM, hMv_eq]
    have hdot_inner :
        WithLp.ofLp v ⬝ᵥ WithLp.ofLp (∑ i : Fin N, (hM.eigenvalues i * ⟪b i, v⟫_ℝ) • b i) =
        ⟪v, ∑ i : Fin N, (hM.eigenvalues i * ⟪b i, v⟫_ℝ) • b i⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hdot_inner]
    have hfirst : ⟪v, ∑ i : Fin N, (hM.eigenvalues i * ⟪b i, v⟫_ℝ) • b i⟫_ℝ =
        ⟪∑ i : Fin N, ⟪b i, v⟫_ℝ • b i, ∑ i : Fin N, (hM.eigenvalues i * ⟪b i, v⟫_ℝ) • b i⟫_ℝ :=
      congrArg (fun w ↦ ⟪w, ∑ i : Fin N, (hM.eigenvalues i * ⟪b i, v⟫_ℝ) • b i⟫_ℝ) hv_repr
    rw [hfirst, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp; ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin N, ⟪b i, v⟫_ℝ ^ 2 := by
    have hp := b.sum_sq_norm_inner_right v
    simpa [Real.norm_eq_abs, sq_abs] using hp.symm
  rw [hquad, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : gramMatrixMinEig Ω h hN ≤ hM.eigenvalues i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Integrated Gram coercivity on `ControlSpace N T`:
$\frac{\lambda}{2} \lambda_{\min}(M) \|u\|_{L^2}^2
\le \frac{\lambda}{2} \int_0^T u^\top M u\,dt$. -/
theorem gramMatrixMinEig_mul_norm_sq_le_controlPenalty {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T) (hN : 0 < N)
    {lam : ℝ} (hlam : 0 ≤ lam) (u : ControlSpace N T) :
    (lam / 2) * gramMatrixMinEig Ω h hN * ‖u‖ ^ 2 ≤ controlPenalty Ω h lam T u := by
  rw [controlPenalty_eq_gram hΩ hb lam T u, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlam zero_le_two)
  have hnorm_eq : ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ real_inner_self_eq_norm_sq _)
  have hint_sq : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    have h1 : Integrable (fun t ↦ ⟪u t, u t⟫_ℝ) (volume.restrict (Icc 0 T)) :=
      L2.integrable_inner (𝕜 := ℝ) u u
    exact h1.congr (Eventually.of_forall fun t ↦ real_inner_self_eq_norm_sq (u t))
  have hint_gram : IntervalIntegrable
      (fun t ↦ ⟪u t, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t)⟫_ℝ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    have hcoe := ContinuousLinearMap.coeFn_compLpL
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h)) u (p := 2) (μ := volume.restrict (Icc 0 T))
    refine (L2.integrable_inner (𝕜 := ℝ) (gramOp Ω h T u) u).congr ?_
    filter_upwards [hcoe] with t ht
    rw [gramOp_def, ht, real_inner_comm]
  rw [hnorm_eq, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT (hint_sq.const_mul _) hint_gram fun t _ ↦
    gramMatrixMinEig_mul_norm_sq_le Ω h hN (u t)

end GramOperator

/-! ### Global Lipschitz bounds on extended basis and control-to-state stability -/

section ControlStability

/-- Global spatial Lipschitz bound on the extended velocity field independent of $u$ and $T$. -/
theorem exists_extVelocityField_lip {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {T : ℝ} (u : ControlSpace N T) (t : ℝ)
      (x y : EuclideanSpace ℝ (Fin 2)),
      ‖extVelocityField hΩ hb u t x - extVelocityField hΩ hb u t y‖ ≤
        C₁ * ‖u t‖ * ‖x - y‖ := by
  have hk : ∀ k : Fin N, ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖streamVelocity (extBasis hΩ hb k) x - streamVelocity (extBasis hΩ hb k) y‖ ≤
        L * ‖x - y‖ := fun k ↦ by
    obtain ⟨_, L, _, hL_nn, _, hL_le⟩ := exists_lipschitz_streamVelocity_of_contDiff_compact
      ((contDiff_extBasis hΩ hb k).of_le (by simp)) (hasCompactSupport_extBasis hΩ hb k)
    exact ⟨L, hL_nn, hL_le⟩
  choose L hL_nn hL_le using hk
  refine ⟨∑ k : Fin N, L k, Finset.sum_nonneg fun k _ ↦ hL_nn k, fun u t x y ↦ ?_⟩
  rw [extVelocityField_def, extVelocityField_def, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin N, (u t k • streamVelocity (extBasis hΩ hb k) x -
          u t k • streamVelocity (extBasis hΩ hb k) y)‖
    _ ≤ ∑ k : Fin N, ‖u t k • (streamVelocity (extBasis hΩ hb k) x -
          streamVelocity (extBasis hΩ hb k) y)‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
        rw [smul_sub]
    _ ≤ ∑ k : Fin N, ‖u t‖ * (L k * ‖x - y‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (PiLp.norm_apply_le (u t) k) (hL_le k x y) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ k : Fin N, L k) * ‖u t‖ * ‖x - y‖ := by
        simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Global spatial Lipschitz bound on `velJacobian (extBasis hΩ hb)` independent of $u$ and $T$:
$\|J\nabla_x^2 \tilde{\psi}(x) - J\nabla_x^2 \tilde{\psi}(y)\|_{\mathrm{op}}
\le C_3\,|v|\,|x - y|$ for all $x, y \in \mathbb{R}^2$. -/
theorem exists_velJacobian_extBasis_lip {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (v : EuclideanSpace ℝ (Fin N)) (x y : EuclideanSpace ℝ (Fin 2)),
      ‖velJacobian (extBasis hΩ hb) v x - velJacobian (extBasis hΩ hb) v y‖ ≤
        C₃ * ‖v‖ * ‖x - y‖ := by
  have hk : ∀ k : Fin N, ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (gradient (extBasis hΩ hb k)) x - fderiv ℝ (gradient (extBasis hΩ hb k)) y‖ ≤
        L * ‖x - y‖ := fun k ↦ by
    have hgrad_smooth : ContDiff ℝ 2 (gradient (extBasis hΩ hb k)) :=
      ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
        ((contDiff_extBasis hΩ hb k).fderiv_right (m := 2) (by simp))
    have hgrad_supp : HasCompactSupport (gradient (extBasis hΩ hb k)) := by
      refine (hasCompactSupport_extBasis hΩ hb k).of_isClosed_subset isClosed_closure ?_
      refine (isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_
      by_contra hnot
      have hev : extBasis hΩ hb k =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      exact hx (by simp [gradient, hev.fderiv_eq])
    have hfd_smooth : ContDiff ℝ 1 (fderiv ℝ (gradient (extBasis hΩ hb k))) :=
      hgrad_smooth.fderiv_right (m := 1) (by norm_num)
    have hfd2_supp : HasCompactSupport (fderiv ℝ (fderiv ℝ (gradient (extBasis hΩ hb k)))) :=
      (hgrad_supp.fderiv ℝ).fderiv ℝ
    obtain ⟨L₀, hL₀⟩ :=
      (hfd_smooth.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
        (hfd2_supp.comp_left norm_zero)
    let L := max L₀ 0
    have hL_nn : 0 ≤ L := le_max_right _ _
    have hlip := lipschitzWith_of_nnNorm_fderiv_le (hfd_smooth.differentiable one_ne_zero)
      (C := Real.toNNReal L) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nn]
        exact (hL₀ (mem_range_self x)).trans (le_max_left _ _)
    exact ⟨L, hL_nn, fun x y ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL_nn] using hlip.dist_le_mul x y⟩
  choose L hL_nn hL_le using hk
  refine ⟨∑ k : Fin N, L k, Finset.sum_nonneg fun k _ ↦ hL_nn k, fun v x y ↦ ?_⟩
  rw [velJacobian_def, velJacobian_def, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin N, (v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) -
          v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) y)))‖
    _ ≤ ∑ k : Fin N, ‖v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x -
          fderiv ℝ (gradient (extBasis hΩ hb k)) y))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
        rw [← smul_sub, ContinuousLinearMap.comp_sub]
    _ ≤ ∑ k : Fin N, ‖v‖ * (L k * ‖x - y‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hcomp : ‖symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x -
            fderiv ℝ (gradient (extBasis hΩ hb k)) y)‖ ≤ L k * ‖x - y‖ := by
          calc ‖symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x -
                  fderiv ℝ (gradient (extBasis hΩ hb k)) y)‖
            _ ≤ ‖symplecticJ‖ * ‖fderiv ℝ (gradient (extBasis hΩ hb k)) x -
                  fderiv ℝ (gradient (extBasis hΩ hb k)) y‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ = ‖fderiv ℝ (gradient (extBasis hΩ hb k)) x -
                  fderiv ℝ (gradient (extBasis hΩ hb k)) y‖ := by rw [opNorm_symplecticJ, one_mul]
            _ ≤ L k * ‖x - y‖ := hL_le k x y
        exact mul_le_mul (PiLp.norm_apply_le v k) hcomp (norm_nonneg _) (norm_nonneg _)
    _ = (∑ k : Fin N, L k) * ‖v‖ * ‖x - y‖ := by
        simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma norm_sum_streamVelocity_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖∑ k : Fin N, v k • streamVelocity (h k) x‖ ≤ Real.sqrt N * basisConst Ω h 1 * ‖v‖ := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hvel_eq : ∑ k : Fin N, v k • streamVelocity (h k) x =
      symplecticJ (gradient (fun y ↦ ∑ k : Fin N, v k * h k y) x) := by
    have hfd : HasFDerivAt (fun y ↦ ∑ k : Fin N, v k * h k y)
        (InnerProductSpace.toDual ℝ _ (∑ k : Fin N, v k • gradient (h k) x)) x := by
      rw [map_sum]
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      rw [map_smul]
      exact (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).differentiableAt
        (by simp)).hasGradientAt.hasFDerivAt.const_mul (v k)
    have hgrad : gradient (fun y ↦ ∑ k : Fin N, v k * h k y) x =
        ∑ k : Fin N, v k • gradient (h k) x := by
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
    rw [hgrad, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [streamVelocity_def, map_smul]
  rw [hvel_eq, norm_symplecticJ]
  exact norm_gradient_streamFun_le hΩ hb v hx

private lemma integral_norm_control_sub_le {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u₁ u₂ : ControlSpace N T) :
    ∫ τ in (0 : ℝ)..T, ‖u₁ τ - u₂ τ‖ ≤ Real.sqrt T * ‖u₁ - u₂‖ := by
  have heq : ∫ τ in (0 : ℝ)..T, ‖u₁ τ - u₂ τ‖ = ∫ τ in (0 : ℝ)..T, ‖(u₁ - u₂) τ‖ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u₁ u₂] with τ hτ
    rw [hτ, Pi.sub_apply]
  rw [heq]
  exact integral_norm_control_le hT (u₁ - u₂)

/-- **Local Lipschitz continuity of the control-to-state map** in $C([0, T] \times [0, 1])$:
on every $L^2$-ball $\|u_1\|, \|u_2\| \le R$, both $X_u$ and $a_u$ depend Lipschitz-continuously
on $u \in L^2(0, T; \mathbb{R}^N)$ uniformly in $(t, s) \in [0, T] \times [0, 1]$. -/
theorem exists_state_control_lipschitz {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (hγ : IsW2InfCurve Ω γ₀) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u₁ u₂ : ControlSpace N T), ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        ‖statePos hΩ hb hT u₁ γ₀ t s - statePos hΩ hb hT u₂ γ₀ t s‖ ≤ L * ‖u₁ - u₂‖ ∧
        ‖stateTan hΩ hb hT u₁ γ₀ t s - stateTan hΩ hb hT u₂ γ₀ t s‖ ≤ L * ‖u₁ - u₂‖ := by
  obtain ⟨C₁, hC₁_nn, hC₁_le⟩ := exists_extVelocityField_lip hΩ hb
  obtain ⟨C₃, hC₃_nn, hC₃_le⟩ := exists_velJacobian_extBasis_lip hΩ hb
  let R₀ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right _ _
  let Ma := tangentBound Ω h γ₀ T R₀
  have hMa_nn : 0 ≤ Ma := by
    dsimp only [Ma]; rw [tangentBound_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  let Lx := Real.sqrt N * basisConst Ω h 1 * Real.sqrt T *
    Real.exp (C₁ * Real.sqrt T * R₀)
  let La := (C₃ * Ma * Lx * Real.sqrt T * R₀ +
      Real.sqrt N * basisConst Ω h 2 * Ma * Real.sqrt T) *
    Real.exp (Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R₀)
  have hLx_nn : 0 ≤ Lx := by
    dsimp only [Lx]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 1))
      (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  have hLa_nn : 0 ≤ La := by
    dsimp only [La]
    exact mul_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hLx_nn) (Real.sqrt_nonneg _))
        hR₀_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) hMa_nn)
        (Real.sqrt_nonneg _))) (Real.exp_nonneg _)
  refine ⟨max Lx La, le_trans hLx_nn (le_max_left _ _), fun u₁ u₂ hu₁ hu₂ t ht s hs ↦ ?_⟩
  have hu₁' : ‖u₁‖ ≤ R₀ := hu₁.trans (le_max_left _ _)
  have hu₂' : ‖u₂‖ ≤ R₀ := hu₂.trans (le_max_left _ _)
  have hcs₁ : ∫ τ in (0 : ℝ)..T, ‖u₁ τ‖ ≤ Real.sqrt T * R₀ :=
    (integral_norm_control_le hT u₁).trans (mul_le_mul_of_nonneg_left hu₁' (Real.sqrt_nonneg _))
  have hX_le : ∀ r ∈ Icc 0 T,
      ‖statePos hΩ hb hT u₁ γ₀ r s - statePos hΩ hb hT u₂ γ₀ r s‖ ≤ Lx * ‖u₁ - u₂‖ := by
    intro r hr
    let DX : ℝ → ℝ := fun τ ↦ ‖statePos hΩ hb hT u₁ γ₀ τ s - statePos hΩ hb hT u₂ γ₀ τ s‖
    have hDX_cont : ContinuousOn DX (Icc 0 T) :=
      ((continuousOn_statePos_time hΩ hb hT u₁ γ₀ s).sub
        (continuousOn_statePos_time hΩ hb hT u₂ γ₀ s)).norm
    let kX : ℝ → ℝ := fun τ ↦ C₁ * ‖u₁ τ‖
    have hkX_int : IntegrableOn kX (Icc 0 T) := (integrableOn_norm_control u₁).const_mul C₁
    have hkX_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ kX τ :=
      Eventually.of_forall fun τ ↦ mul_nonneg hC₁_nn (norm_nonneg _)
    let C0X := Real.sqrt N * basisConst Ω h 1 * Real.sqrt T * ‖u₁ - u₂‖
    have hgrX : ∀ ρ ∈ Icc 0 T, DX ρ ≤ C0X + ∫ τ in (0 : ℝ)..ρ, kX τ * DX τ := by
      intro ρ hρ
      have hf₁ := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u₁).choose_spec.2
      have hf₂ := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u₂).choose_spec.2
      have hsub : Icc 0 ρ ⊆ Icc 0 T := Icc_subset_Icc_right hρ.2
      have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
        ((hf₁.integrableOn_comp (continuousOn_statePos_time hΩ hb hT u₁ γ₀ s)).mono_set hsub)
      have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
        ((hf₂.integrableOn_comp (continuousOn_statePos_time hΩ hb hT u₂ γ₀ s)).mono_set hsub)
      have hdiff : statePos hΩ hb hT u₁ γ₀ ρ s - statePos hΩ hb hT u₂ γ₀ ρ s =
          ∫ τ in (0 : ℝ)..ρ,
            (extVelocityField hΩ hb u₁ τ (statePos hΩ hb hT u₁ γ₀ τ s) -
              extVelocityField hΩ hb u₂ τ (statePos hΩ hb hT u₂ γ₀ τ s)) := by
        rw [intervalIntegral.integral_sub hi₁ hi₂]
        simp only [statePos_def]
        rw [hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u₁ (γ₀ s) hρ,
          hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u₂ (γ₀ s) hρ,
          add_sub_add_left_eq_sub]
      have hkDX_int : IntegrableOn (fun τ ↦ kX τ * DX τ) (Icc 0 T) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hDX_cont
        refine Integrable.mono' (hkX_int.const_mul (max M 0))
          (hkX_int.aestronglyMeasurable.mul (hDX_cont.aestronglyMeasurable measurableSet_Icc)) ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun τ hτ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg hC₁_nn (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM ⟨τ, hτ, rfl⟩).trans (le_max_left _ _))
          (mul_nonneg hC₁_nn (norm_nonneg _))
      have hkDX_i : IntervalIntegrable (fun τ ↦ kX τ * DX τ) volume 0 ρ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr (hkDX_int.mono_set hsub)
      have hdu_int : IntegrableOn (fun τ ↦ ‖u₁ τ - u₂ τ‖) (Icc 0 T) := by
        refine (integrableOn_norm_control (u₁ - u₂)).congr_fun_ae ?_
        filter_upwards [Lp.coeFn_sub u₁ u₂] with τ hτ
        rw [hτ, Pi.sub_apply]
      have hrem_i : IntervalIntegrable
          (fun τ ↦ Real.sqrt N * basisConst Ω h 1 * ‖u₁ τ - u₂ τ‖) volume 0 ρ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
          ((hdu_int.mono_set hsub).const_mul _)
      have hpt : ∀ τ ∈ Ioc 0 ρ,
          ‖extVelocityField hΩ hb u₁ τ (statePos hΩ hb hT u₁ γ₀ τ s) -
            extVelocityField hΩ hb u₂ τ (statePos hΩ hb hT u₂ γ₀ τ s)‖ ≤
            kX τ * DX τ + Real.sqrt N * basisConst Ω h 1 * ‖u₁ τ - u₂ τ‖ := by
        intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hρ.2⟩
        have hsplit : extVelocityField hΩ hb u₁ τ (statePos hΩ hb hT u₁ γ₀ τ s) -
            extVelocityField hΩ hb u₂ τ (statePos hΩ hb hT u₂ γ₀ τ s) =
            (extVelocityField hΩ hb u₁ τ (statePos hΩ hb hT u₁ γ₀ τ s) -
              extVelocityField hΩ hb u₁ τ (statePos hΩ hb hT u₂ γ₀ τ s)) +
            (extVelocityField hΩ hb u₁ τ (statePos hΩ hb hT u₂ γ₀ τ s) -
              extVelocityField hΩ hb u₂ τ (statePos hΩ hb hT u₂ γ₀ τ s)) := by abel
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add (hC₁_le u₁ τ _ _) ?_)
        have hx2 := statePos_mem_closure hΩ hb hT u₂ hγ hτT hs
        rw [extVelocityField_eq_on_closure hΩ hb u₁ τ hx2,
          extVelocityField_eq_on_closure hΩ hb u₂ τ hx2, ← Finset.sum_sub_distrib]
        have hsum_eq : ∑ k : Fin N, (u₁ τ k • streamVelocity (h k) (statePos hΩ hb hT u₂ γ₀ τ s) -
            u₂ τ k • streamVelocity (h k) (statePos hΩ hb hT u₂ γ₀ τ s)) =
            ∑ k : Fin N, (u₁ τ - u₂ τ) k • streamVelocity (h k) (statePos hΩ hb hT u₂ γ₀ τ s) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← sub_smul]; rfl
        rw [hsum_eq]
        exact norm_sum_streamVelocity_le hΩ hb (u₁ τ - u₂ τ) hx2
      have hdu_mono : ∫ τ in (0 : ℝ)..ρ, ‖u₁ τ - u₂ τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖u₁ τ - u₂ τ‖ :=
        intervalIntegral.integral_mono_interval le_rfl hρ.1 hρ.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdu_int)
      calc DX ρ
        _ ≤ ∫ τ in (0 : ℝ)..ρ,
              (kX τ * DX τ + Real.sqrt N * basisConst Ω h 1 * ‖u₁ τ - u₂ τ‖) := by
            dsimp only [DX]; rw [hdiff]
            exact intervalIntegral.norm_integral_le_of_norm_le hρ.1 (Eventually.of_forall hpt)
              (hkDX_i.add hrem_i)
        _ = (∫ τ in (0 : ℝ)..ρ, kX τ * DX τ) +
              Real.sqrt N * basisConst Ω h 1 * ∫ τ in (0 : ℝ)..ρ, ‖u₁ τ - u₂ τ‖ := by
            rw [intervalIntegral.integral_add hkDX_i hrem_i, intervalIntegral.integral_const_mul]
        _ ≤ C0X + ∫ τ in (0 : ℝ)..ρ, kX τ * DX τ := by
            have h1 := mul_le_mul_of_nonneg_left
              (hdu_mono.trans (integral_norm_control_sub_le hT u₁ u₂))
              (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (basisConst_nonneg Ω h 1))
            dsimp only [C0X]; linarith
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hDX_cont hkX_int hkX_nn hgrX r hr
    have hint_le : ∫ τ in (0 : ℝ)..r, kX τ ≤ C₁ * Real.sqrt T * R₀ := by
      rw [intervalIntegral.integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            (integrableOn_norm_control u₁))).trans hcs₁) hC₁_nn
    have hC0X_nn : 0 ≤ C0X := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (basisConst_nonneg Ω h 1)) (Real.sqrt_nonneg _)) (norm_nonneg _)
    calc DX r
      _ ≤ C0X * Real.exp (C₁ * Real.sqrt T * R₀) :=
          hres.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hC0X_nn)
      _ = Lx * ‖u₁ - u₂‖ := by dsimp only [C0X, Lx]; ring
  have ha_le : ‖stateTan hΩ hb hT u₁ γ₀ t s - stateTan hΩ hb hT u₂ γ₀ t s‖ ≤ La * ‖u₁ - u₂‖ := by
    let Da : ℝ → ℝ := fun τ ↦ ‖stateTan hΩ hb hT u₁ γ₀ τ s - stateTan hΩ hb hT u₂ γ₀ τ s‖
    have hDa_cont : ContinuousOn Da (Icc 0 T) :=
      ((continuousOn_stateTan_time hΩ hb hT u₁ γ₀ s).sub
        (continuousOn_stateTan_time hΩ hb hT u₂ γ₀ s)).norm
    let ka : ℝ → ℝ := fun τ ↦ Real.sqrt N * basisConst Ω h 2 * ‖u₁ τ‖
    have hka_int : IntegrableOn ka (Icc 0 T) := (integrableOn_norm_control u₁).const_mul _
    have hka_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ ka τ :=
      Eventually.of_forall fun τ ↦ mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _)
    let C0a := (C₃ * Ma * Lx * Real.sqrt T * R₀ +
        Real.sqrt N * basisConst Ω h 2 * Ma * Real.sqrt T) * ‖u₁ - u₂‖
    have hgr_a : ∀ ρ ∈ Icc 0 T, Da ρ ≤ C0a + ∫ τ in (0 : ℝ)..ρ, ka τ * Da τ := by
      intro ρ hρ
      have hf₁ := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u₁ γ₀ s
      have hf₂ := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u₂ γ₀ s
      have hsub : Icc 0 ρ ⊆ Icc 0 T := Icc_subset_Icc_right hρ.2
      have hi₁ : IntervalIntegrable
          (fun τ ↦ velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s)
            (stateTan hΩ hb hT u₁ γ₀ τ s)) volume 0 ρ := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr ?_
        refine ((hf₁.integrableOn_comp (continuousOn_stateTan_time hΩ hb hT u₁ γ₀ s)).mono_set
          hsub).congr_fun ?_ measurableSet_Icc
        intro τ hτ; dsimp only
        rw [add_zero, velJacobian_extBasis_eq_on_closure hΩ hb (u₁ τ)
          (statePos_mem_closure hΩ hb hT u₁ hγ (hsub hτ) hs)]
      have hi₂ : IntervalIntegrable
          (fun τ ↦ velJacobian h (u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s)
            (stateTan hΩ hb hT u₂ γ₀ τ s)) volume 0 ρ := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr ?_
        refine ((hf₂.integrableOn_comp (continuousOn_stateTan_time hΩ hb hT u₂ γ₀ s)).mono_set
          hsub).congr_fun ?_ measurableSet_Icc
        intro τ hτ; dsimp only
        rw [add_zero, velJacobian_extBasis_eq_on_closure hΩ hb (u₂ τ)
          (statePos_mem_closure hΩ hb hT u₂ hγ (hsub hτ) hs)]
      have hdiff : stateTan hΩ hb hT u₁ γ₀ ρ s - stateTan hΩ hb hT u₂ γ₀ ρ s =
          ∫ τ in (0 : ℝ)..ρ,
            (velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s)
                (stateTan hΩ hb hT u₁ γ₀ τ s) -
              velJacobian h (u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s)
                (stateTan hΩ hb hT u₂ γ₀ τ s)) := by
        rw [stateTan_eq_add_intervalIntegral hΩ hb hT u₁ hγ hρ hs,
          stateTan_eq_add_intervalIntegral hΩ hb hT u₂ hγ hρ hs,
          add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
      have hkaDa_int : IntegrableOn (fun τ ↦ ka τ * Da τ) (Icc 0 T) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hDa_cont
        refine Integrable.mono' (hka_int.const_mul (max M 0))
          (hka_int.aestronglyMeasurable.mul (hDa_cont.aestronglyMeasurable measurableSet_Icc)) ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun τ hτ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
            (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM ⟨τ, hτ, rfl⟩).trans (le_max_left _ _))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
      have hkaDa_i : IntervalIntegrable (fun τ ↦ ka τ * Da τ) volume 0 ρ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr (hkaDa_int.mono_set hsub)
      have hdu_int : IntegrableOn (fun τ ↦ ‖u₁ τ - u₂ τ‖) (Icc 0 T) := by
        refine (integrableOn_norm_control (u₁ - u₂)).congr_fun_ae ?_
        filter_upwards [Lp.coeFn_sub u₁ u₂] with τ hτ
        rw [hτ, Pi.sub_apply]
      have hrem1_i : IntervalIntegrable
          (fun τ ↦ C₃ * Ma * Lx * ‖u₁ - u₂‖ * ‖u₁ τ‖) volume 0 ρ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
          (((integrableOn_norm_control u₁).mono_set hsub).const_mul _)
      have hrem2_i : IntervalIntegrable
          (fun τ ↦ Real.sqrt N * basisConst Ω h 2 * Ma * ‖u₁ τ - u₂ τ‖) volume 0 ρ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
          ((hdu_int.mono_set hsub).const_mul _)
      have hpt : ∀ τ ∈ Ioc 0 ρ,
          ‖velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s) (stateTan hΩ hb hT u₁ γ₀ τ s) -
            velJacobian h (u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s) (stateTan hΩ hb hT u₂ γ₀ τ s)‖ ≤
            ka τ * Da τ + C₃ * Ma * Lx * ‖u₁ - u₂‖ * ‖u₁ τ‖ +
              Real.sqrt N * basisConst Ω h 2 * Ma * ‖u₁ τ - u₂ τ‖ := by
        intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans hρ.2⟩
        have hx1 := statePos_mem_closure hΩ hb hT u₁ hγ hτT hs
        have hx2 := statePos_mem_closure hΩ hb hT u₂ hγ hτT hs
        have ha2 : ‖stateTan hΩ hb hT u₂ γ₀ τ s‖ ≤ Ma :=
          norm_stateTan_le_of_admissible hΩ hb hT (mem_admissibleControls_iff.mpr hu₂') hγ hτT hs
        have hsplit :
            velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s) (stateTan hΩ hb hT u₁ γ₀ τ s) -
            velJacobian h (u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s) (stateTan hΩ hb hT u₂ γ₀ τ s) =
            velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s)
              (stateTan hΩ hb hT u₁ γ₀ τ s - stateTan hΩ hb hT u₂ γ₀ τ s) +
            (velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s) -
              velJacobian h (u₁ τ) (statePos hΩ hb hT u₂ γ₀ τ s))
              (stateTan hΩ hb hT u₂ γ₀ τ s) +
            velJacobian h (u₁ τ - u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s)
              (stateTan hΩ hb hT u₂ γ₀ τ s) := by
          have hsub_u : velJacobian h (u₁ τ - u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s) =
              velJacobian h (u₁ τ) (statePos hΩ hb hT u₂ γ₀ τ s) -
              velJacobian h (u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s) := by
            rw [velJacobian_def, velJacobian_def, velJacobian_def, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [← sub_smul]; rfl
          rw [hsub_u, map_sub, sub_apply, sub_apply]; abel
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact ((velJacobian h (u₁ τ) _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_velJacobian_le hΩ hb (u₁ τ) hx1) (norm_nonneg _))
        · calc ‖(velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s) -
                  velJacobian h (u₁ τ) (statePos hΩ hb hT u₂ γ₀ τ s))
                  (stateTan hΩ hb hT u₂ γ₀ τ s)‖
            _ ≤ ‖velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s) -
                  velJacobian h (u₁ τ) (statePos hΩ hb hT u₂ γ₀ τ s)‖ *
                  ‖stateTan hΩ hb hT u₂ γ₀ τ s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (C₃ * ‖u₁ τ‖ * (Lx * ‖u₁ - u₂‖)) * Ma := by
                have hlip_j : ‖velJacobian h (u₁ τ) (statePos hΩ hb hT u₁ γ₀ τ s) -
                    velJacobian h (u₁ τ) (statePos hΩ hb hT u₂ γ₀ τ s)‖ ≤
                    C₃ * ‖u₁ τ‖ * (Lx * ‖u₁ - u₂‖) := by
                  rw [← velJacobian_extBasis_eq_on_closure hΩ hb (u₁ τ) hx1,
                    ← velJacobian_extBasis_eq_on_closure hΩ hb (u₁ τ) hx2]
                  exact (hC₃_le (u₁ τ) _ _).trans (mul_le_mul_of_nonneg_left (hX_le τ hτT)
                    (mul_nonneg hC₃_nn (norm_nonneg _)))
                exact mul_le_mul hlip_j ha2 (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
                    (mul_nonneg hLx_nn (norm_nonneg _)))
            _ = C₃ * Ma * Lx * ‖u₁ - u₂‖ * ‖u₁ τ‖ := by ring
        · calc ‖velJacobian h (u₁ τ - u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s)
                  (stateTan hΩ hb hT u₂ γ₀ τ s)‖
            _ ≤ ‖velJacobian h (u₁ τ - u₂ τ) (statePos hΩ hb hT u₂ γ₀ τ s)‖ *
                  ‖stateTan hΩ hb hT u₂ γ₀ τ s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖u₁ τ - u₂ τ‖) * Ma :=
                mul_le_mul (norm_velJacobian_le hΩ hb (u₁ τ - u₂ τ) hx2) ha2 (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
                    (norm_nonneg _))
            _ = Real.sqrt N * basisConst Ω h 2 * Ma * ‖u₁ τ - u₂ τ‖ := by ring
      have hu₁_mono : ∫ τ in (0 : ℝ)..ρ, ‖u₁ τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖u₁ τ‖ :=
        intervalIntegral.integral_mono_interval le_rfl hρ.1 hρ.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u₁))
      have hdu_mono : ∫ τ in (0 : ℝ)..ρ, ‖u₁ τ - u₂ τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖u₁ τ - u₂ τ‖ :=
        intervalIntegral.integral_mono_interval le_rfl hρ.1 hρ.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdu_int)
      calc Da ρ
        _ ≤ ∫ τ in (0 : ℝ)..ρ,
              (ka τ * Da τ + C₃ * Ma * Lx * ‖u₁ - u₂‖ * ‖u₁ τ‖ +
                Real.sqrt N * basisConst Ω h 2 * Ma * ‖u₁ τ - u₂ τ‖) := by
            dsimp only [Da]; rw [hdiff]
            exact intervalIntegral.norm_integral_le_of_norm_le hρ.1 (Eventually.of_forall hpt)
              ((hkaDa_i.add hrem1_i).add hrem2_i)
        _ = (∫ τ in (0 : ℝ)..ρ, ka τ * Da τ) +
              (C₃ * Ma * Lx * ‖u₁ - u₂‖) * (∫ τ in (0 : ℝ)..ρ, ‖u₁ τ‖) +
              (Real.sqrt N * basisConst Ω h 2 * Ma) * (∫ τ in (0 : ℝ)..ρ, ‖u₁ τ - u₂ τ‖) := by
            rw [intervalIntegral.integral_add (hkaDa_i.add hrem1_i) hrem2_i,
              intervalIntegral.integral_add hkaDa_i hrem1_i,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ C0a + ∫ τ in (0 : ℝ)..ρ, ka τ * Da τ := by
            have h1 := mul_le_mul_of_nonneg_left (hu₁_mono.trans hcs₁)
              (mul_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hLx_nn) (norm_nonneg (u₁ - u₂)))
            have h2 := mul_le_mul_of_nonneg_left
              (hdu_mono.trans (integral_norm_control_sub_le hT u₁ u₂))
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (basisConst_nonneg Ω h 2)) hMa_nn)
            dsimp only [C0a]; linarith
    have hres :=
      ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hDa_cont hka_int hka_nn hgr_a t ht
    have hint_le : ∫ τ in (0 : ℝ)..t, ka τ ≤
        Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R₀ := by
      rw [intervalIntegral.integral_const_mul, mul_assoc (Real.sqrt N * basisConst Ω h 2)]
      exact mul_le_mul_of_nonneg_left
        ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            (integrableOn_norm_control u₁))).trans hcs₁)
        (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
    have hC0a_nn : 0 ≤ C0a := mul_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hLx_nn) (Real.sqrt_nonneg _))
        hR₀_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) hMa_nn)
        (Real.sqrt_nonneg _))) (norm_nonneg _)
    calc Da t
      _ ≤ C0a * Real.exp (Real.sqrt N * basisConst Ω h 2 * Real.sqrt T * R₀) :=
          hres.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hC0a_nn)
      _ = La * ‖u₁ - u₂‖ := by dsimp only [C0a, La]; ring
  exact ⟨(hX_le t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    ha_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end ControlStability

/-! ### Regularized length, cost functional, and Theorem `prop:H3`(i) -/

section CostAndWellPosedness

/-- Regularized interface length at time $t$:
$\mathcal{L}_\varepsilon(\psi; t) = \int_0^1 \ell_\varepsilon(a(t, s))\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def regInterfaceLength {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, regNorm ε (stateTan hΩ hb hT u γ₀ t s)

/-- Definitional unfolding of `regInterfaceLength`. -/
lemma regInterfaceLength_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    regInterfaceLength hΩ hb hT ε u γ₀ t =
      ∫ s in (0 : ℝ)..1, regNorm ε (stateTan hΩ hb hT u γ₀ t s) := by
  rw [regInterfaceLength]

/-- Regularized optimal-control cost functional (`eq:cost`):
$\mathcal{J}_{\lambda, \varepsilon}(u) = -\int_0^1 \ell_\varepsilon(a(T, s))\,ds +
\frac{\lambda}{2} \int_0^T \|\psi(t, \cdot)\|_{L^2(\Omega)}^2\,dt$. -/
@[nolint defsWithUnderscore]
noncomputable def costFunctional {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam ε : ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ControlSpace N T) : ℝ :=
  -regInterfaceLength hΩ hb hT ε u γ₀ T + controlPenalty Ω h lam T u

/-- Definitional unfolding of `costFunctional`. -/
lemma costFunctional_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam ε : ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ControlSpace N T) :
    costFunctional hΩ hb hT lam ε γ₀ u =
      -regInterfaceLength hΩ hb hT ε u γ₀ T + controlPenalty Ω h lam T u := by
  rw [costFunctional]

/-- Continuity of $t \mapsto \mathcal{L}_\varepsilon(\psi; t)$ on $[0, T]$
(Theorem `prop:H3`(i), Step 4). -/
theorem continuousOn_regInterfaceLength {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (fun t ↦ regInterfaceLength hΩ hb hT ε u γ₀ t) (Icc 0 T) := by
  have hlip_reg : ∀ x y : EuclideanSpace ℝ (Fin 2), |regNorm ε x - regNorm ε y| ≤ ‖x - y‖ := by
    intro x y
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_regNorm hε).dist_le_mul x y
  have hbound : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
      |regInterfaceLength hΩ hb hT ε u γ₀ t - regInterfaceLength hΩ hb hT ε u γ₀ t'| ≤
        Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ * Real.sqrt |t - t'| := by
    intro t ht t' ht'
    have hcont : ∀ r ∈ Icc 0 T,
        ContinuousOn (fun s ↦ regNorm ε (stateTan hΩ hb hT u γ₀ r s)) (Icc 0 1) := fun r hr ↦
      (lipschitzWith_one_regNorm hε).continuous.comp_continuousOn
        ((continuousOn_stateTan hΩ hb hT u hγ).comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hr, hs⟩)
    have hi_t := (hcont t ht).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi_t' := (hcont t' ht').intervalIntegrable_of_Icc (μ := volume) zero_le_one
    rw [regInterfaceLength_def, regInterfaceLength_def, ← intervalIntegral.integral_sub hi_t hi_t',
      ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..1,
            (regNorm ε (stateTan hΩ hb hT u γ₀ t s) - regNorm ε (stateTan hΩ hb hT u γ₀ t' s))‖
      _ ≤ ∫ _ in (0 : ℝ)..1,
            Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ * Real.sqrt |t - t'| := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
            intervalIntegrable_const
          refine Eventually.of_forall fun s hs ↦ ?_
          rw [Real.norm_eq_abs]
          exact (hlip_reg _ _).trans
            (norm_stateTan_sub_time_le hΩ hb hT u hγ ht ht' ⟨hs.1.le, hs.2⟩)
      _ = Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ * Real.sqrt |t - t'| := by
          simp
  rw [Metric.continuousOn_iff]
  intro t ht δ hδ
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := by
    rw [tangentBoundU_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  let C := Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) hMa_nn)
        (norm_nonneg _)
    dsimp only [C]; linarith
  refine ⟨(δ / C) ^ 2, sq_pos_of_pos (div_pos hδ hC_pos), fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsq : Real.sqrt |t' - t| < δ / C := by
    rw [Real.sqrt_lt' (div_pos hδ hC_pos)]; exact hdist
  calc |regInterfaceLength hΩ hb hT ε u γ₀ t' - regInterfaceLength hΩ hb hT ε u γ₀ t|
    _ ≤ Real.sqrt N * basisConst Ω h 2 * tangentBoundU Ω h γ₀ u * ‖u‖ * Real.sqrt |t' - t| :=
        hbound t' ht' t ht
    _ ≤ C * Real.sqrt |t' - t| :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.sqrt_nonneg _)
    _ < C * (δ / C) := mul_lt_mul_of_pos_left hsq hC_pos
    _ = δ := by field_simp [hC_pos.ne']

/-- Continuity of the reduced cost functional $u \mapsto \mathcal{J}_{\lambda, \varepsilon}(u)$ on
`ControlSpace N T` (Theorem `prop:H3`(i)). -/
theorem continuous_costFunctional {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) :
    Continuous (fun u : ControlSpace N T ↦ costFunctional hΩ hb hT lam ε γ₀ u) := by
  have hfun : (fun u : ControlSpace N T ↦ costFunctional hΩ hb hT lam ε γ₀ u) =
      fun u ↦ -regInterfaceLength hΩ hb hT ε u γ₀ T + controlPenalty Ω h lam T u :=
    funext fun u ↦ costFunctional_def hΩ hb hT lam ε γ₀ u
  rw [hfun]
  refine Continuous.add (Continuous.neg ?_) (continuous_controlPenalty hΩ hb hT lam)
  rw [Metric.continuous_iff]
  intro u δ hδ
  obtain ⟨L, hL_nn, hL_le⟩ := exists_state_control_lipschitz hΩ hb hT hγ (‖u‖ + 1)
  refine ⟨min 1 (δ / (L + 1)), lt_min one_pos (div_pos hδ (by linarith)), fun v hv ↦ ?_⟩
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    have h1 : ‖v - u‖ < 1 := by simpa only [dist_eq_norm] using hv.trans_le (min_le_left _ _)
    calc ‖v‖ = ‖(v - u) + u‖ := by congr 1; abel
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + ‖u‖ := by linarith
      _ = ‖u‖ + 1 := by ring
  have hcont : ∀ w : ControlSpace N T,
      ContinuousOn (fun s ↦ regNorm ε (stateTan hΩ hb hT w γ₀ T s)) (Icc 0 1) := fun w ↦
    (lipschitzWith_one_regNorm hε).continuous.comp_continuousOn
      ((continuousOn_stateTan hΩ hb hT w hγ).comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨⟨hT, le_rfl⟩, hs⟩)
  have hi_v := (hcont v).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi_u := (hcont u).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [Real.dist_eq, regInterfaceLength_def, regInterfaceLength_def,
    ← intervalIntegral.integral_sub hi_v hi_u, ← Real.norm_eq_abs]
  have hle : ‖∫ s in (0 : ℝ)..1,
      (regNorm ε (stateTan hΩ hb hT v γ₀ T s) - regNorm ε (stateTan hΩ hb hT u γ₀ T s))‖ ≤
      L * ‖v - u‖ := by
    calc ‖∫ s in (0 : ℝ)..1,
            (regNorm ε (stateTan hΩ hb hT v γ₀ T s) - regNorm ε (stateTan hΩ hb hT u γ₀ T s))‖
      _ ≤ ∫ _ in (0 : ℝ)..1, L * ‖v - u‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
            intervalIntegrable_const
          refine Eventually.of_forall fun s hs ↦ ?_
          rw [Real.norm_eq_abs]
          have h1 : |regNorm ε (stateTan hΩ hb hT v γ₀ T s) -
              regNorm ε (stateTan hΩ hb hT u γ₀ T s)| ≤
              ‖stateTan hΩ hb hT v γ₀ T s - stateTan hΩ hb hT u γ₀ T s‖ := by
            simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
              (lipschitzWith_one_regNorm hε).dist_le_mul _ _
          exact h1.trans (hL_le v u hv_norm (by linarith) T ⟨hT, le_rfl⟩ s ⟨hs.1.le, hs.2⟩).2
      _ = L * ‖v - u‖ := by simp
  have hvu_lt : ‖v - u‖ < δ / (L + 1) := by
    simpa only [dist_eq_norm] using hv.trans_le (min_le_right _ _)
  calc ‖∫ s in (0 : ℝ)..1,
          (regNorm ε (stateTan hΩ hb hT v γ₀ T s) - regNorm ε (stateTan hΩ hb hT u γ₀ T s))‖
    _ ≤ L * ‖v - u‖ := hle
    _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hvu_lt (by linarith)
    _ = δ := by field_simp [show (L + 1 : ℝ) ≠ 0 by linarith]

/-- **Theorem `prop:H3`(i)** (State regularity, flow invariance, unique well-posed state system,
and continuity of length and cost): for every $u \in L^2(0, T; \mathbb{R}^N)$,
1. the pointwise $W^{j, \infty}$ bounds (`eq:v_reg`, `eq:pt_bound`) hold for $m \le j \le 3$;
2. the Hamiltonian flow $\Phi_\psi$ preserves $\overline{\Omega}$;
3. there exists a unique jointly continuous pair $(X, a) \in C([0, T] \times [0, 1];
   \overline{\Omega} \times \mathbb{R}^2)$ solving the Carathéodory state system (`eq:state`);
4. $t \mapsto \mathcal{L}_\varepsilon(\psi; t)$ is continuous on $[0, T]$ and
   $u \mapsto \mathcal{J}_{\lambda, \varepsilon}(u)$ is continuous on $L^2(0, T; \mathbb{R}^N)$. -/
theorem theorem_H3_part_i {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) :
    (∀ (u : ControlSpace N T) (t : ℝ) (j m : ℕ), m ≤ j → j ≤ 3 → ∀ x ∈ closure Ω,
      ‖iteratedFDeriv ℝ m (streamFun h u t) x‖ ≤ Real.sqrt N * basisConst Ω h j * ‖u t‖) ∧
    (∀ (u : ControlSpace N T) {t : ℝ}, t ∈ Icc 0 T →
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ closure Ω →
        hamiltonianFlow hΩ hb hT u t x ∈ closure Ω) ∧
    (∀ (u : ControlSpace N T),
      ContinuousOn (fun p : ℝ × ℝ ↦ statePos hΩ hb hT u γ₀ p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ stateTan hΩ hb hT u γ₀ p.1 p.2) (Icc 0 T ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1, statePos hΩ hb hT u γ₀ t s ∈ closure Ω) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        statePos hΩ hb hT u γ₀ t s =
          γ₀ s + ∫ τ in (0 : ℝ)..t,
            ∑ k : Fin N, u τ k • streamVelocity (h k) (statePos hΩ hb hT u γ₀ τ s)) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        stateTan hΩ hb hT u γ₀ t s =
          curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t,
            velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)) ∧
      (∀ (X' a' : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ s ∈ Icc 0 1, ContinuousOn (fun t ↦ X' t s) (Icc 0 T)) →
        (∀ s ∈ Icc 0 1, ContinuousOn (fun t ↦ a' t s) (Icc 0 T)) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1, X' t s ∈ closure Ω) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
          X' t s = γ₀ s + ∫ τ in (0 : ℝ)..t, ∑ k : Fin N, u τ k • streamVelocity (h k) (X' τ s)) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
          a' t s = curveDeriv γ₀ s + ∫ τ in (0 : ℝ)..t, velJacobian h (u τ) (X' τ s) (a' τ s)) →
        ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
          X' t s = statePos hΩ hb hT u γ₀ t s ∧ a' t s = stateTan hΩ hb hT u γ₀ t s)) ∧
    (∀ (u : ControlSpace N T),
      ContinuousOn (fun t ↦ regInterfaceLength hΩ hb hT ε u γ₀ t) (Icc 0 T)) ∧
    Continuous (fun u : ControlSpace N T ↦ costFunctional hΩ hb hT lam ε γ₀ u) := by
  refine ⟨fun u t j m hm _ x hx ↦ ?_,
    fun u _ ht _ hx ↦ hamiltonianFlow_mem_closure hΩ hb hT u hx ht,
    fun u ↦ ⟨continuousOn_statePos hΩ hb hT u hγ, continuousOn_stateTan hΩ hb hT u hγ,
      fun t ht s hs ↦ statePos_mem_closure hΩ hb hT u hγ ht hs,
      fun t ht s hs ↦ statePos_eq_add_intervalIntegral hΩ hb hT u hγ ht hs,
      fun t ht s hs ↦ stateTan_eq_add_intervalIntegral hΩ hb hT u hγ ht hs,
      fun X' a' hXc hac hcl hXi hai t ht s hs ↦ by
        have huq := state_unique hΩ hb hT u hγ hs (hXc s hs) (hac s hs)
          (fun r hr ↦ hcl r hr s hs) (fun r hr ↦ hXi r hr s hs) (fun r hr ↦ hai r hr s hs)
        exact ⟨huq.1 ht, huq.2 ht⟩⟩,
    fun u ↦ continuousOn_regInterfaceLength hΩ hb hT hε u hγ,
    continuous_costFunctional hΩ hb hT lam hε hγ⟩
  have hfun : streamFun h u t = fun y ↦ ∑ k : Fin N, u t k * h k y :=
    funext fun y ↦ streamFun_def h u t y
  rw [hfun]
  exact norm_iteratedFDeriv_streamFun_le hΩ hb (u t) hm hx

/-- **Remark `rem:control_constraints` (`eq:length_u_bound`)**: exponential growth upper bound
$\mathcal{L}_\varepsilon(\psi; t) \le \|\gamma_0'\|_{L^\infty([0, 1])}
\exp(\sqrt{NT}\,B^{(2)}\,\|u\|_{L^2}) + \varepsilon$. -/
theorem regInterfaceLength_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    regInterfaceLength hΩ hb hT ε u γ₀ t ≤
      curveDerivNorm γ₀ * Real.exp (Real.sqrt (N * T) * basisConst Ω h 2 * ‖u‖) + ε := by
  have hcont : ContinuousOn (fun s ↦ regNorm ε (stateTan hΩ hb hT u γ₀ t s)) (Icc 0 1) :=
    (lipschitzWith_one_regNorm hε).continuous.comp_continuousOn
      ((continuousOn_stateTan hΩ hb hT u hγ).comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ht, hs⟩)
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hMa_le : tangentBoundU Ω h γ₀ u ≤
      curveDerivNorm γ₀ * Real.exp (Real.sqrt (N * T) * basisConst Ω h 2 * ‖u‖) := by
    rw [tangentBoundU_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hγ.exists_deriv_lipschitz.2.2.1
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have hcs := integral_norm_control_le hT u
    calc Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖
      _ ≤ Real.sqrt N * basisConst Ω h 2 * (Real.sqrt T * ‖u‖) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      _ = Real.sqrt N * Real.sqrt T * basisConst Ω h 2 * ‖u‖ := by ring
  rw [regInterfaceLength_def]
  calc ∫ s in (0 : ℝ)..1, regNorm ε (stateTan hΩ hb hT u γ₀ t s)
    _ ≤ ∫ _ in (0 : ℝ)..1,
          (curveDerivNorm γ₀ * Real.exp (Real.sqrt (N * T) * basisConst Ω h 2 * ‖u‖) + ε) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const ?_
        intro s hs
        have hreg : regNorm ε (stateTan hΩ hb hT u γ₀ t s) ≤
            ‖stateTan hΩ hb hT u γ₀ t s‖ + ε := by
          rw [regNorm_def]
          have hsq : ‖stateTan hΩ hb hT u γ₀ t s‖ ^ 2 + ε ^ 2 ≤
              (‖stateTan hΩ hb hT u γ₀ t s‖ + ε) ^ 2 := by
            nlinarith [norm_nonneg (stateTan hΩ hb hT u γ₀ t s), hε.le]
          calc Real.sqrt (‖stateTan hΩ hb hT u γ₀ t s‖ ^ 2 + ε ^ 2)
            _ ≤ Real.sqrt ((‖stateTan hΩ hb hT u γ₀ t s‖ + ε) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = ‖stateTan hΩ hb hT u γ₀ t s‖ + ε :=
                Real.sqrt_sq (add_nonneg (norm_nonneg _) hε.le)
        have htan := (norm_stateTan_le hΩ hb hT u hγ ht hs).trans hMa_le
        linarith
    _ = curveDerivNorm γ₀ * Real.exp (Real.sqrt (N * T) * basisConst Ω h 2 * ‖u‖) + ε := by simp

/-- **Uniform lower bound on the cost functional on $\mathcal{U}_{\mathrm{ad}}^{R_u}$**
(Theorem `prop:H3`(ii), Step 1):
$\mathcal{J}_{\lambda, \varepsilon}(u) \ge -\sqrt{M_a^2 + \varepsilon^2}$. -/
theorem costFunctional_ge_of_admissible {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {T R_u lam ε : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (hlam : 0 ≤ lam) (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀)
    {u : ControlSpace N T} (hu : u ∈ admissibleControls N T R_u) :
    -Real.sqrt (tangentBound Ω h γ₀ T R_u ^ 2 + ε ^ 2) ≤
      costFunctional hΩ hb hT lam ε γ₀ u := by
  have hpen_nn : 0 ≤ controlPenalty Ω h lam T u := by
    rw [controlPenalty_eq_inner_gramOp hΩ hb hT lam u]
    exact mul_nonneg (div_nonneg hlam zero_le_two) (inner_gramOp_nonneg hΩ hb hT u)
  have hcont : ContinuousOn (fun s ↦ regNorm ε (stateTan hΩ hb hT u γ₀ T s)) (Icc 0 1) :=
    (lipschitzWith_one_regNorm hε).continuous.comp_continuousOn
      ((continuousOn_stateTan hΩ hb hT u hγ).comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨⟨hT, le_rfl⟩, hs⟩)
  have hlen : regInterfaceLength hΩ hb hT ε u γ₀ T ≤
      Real.sqrt (tangentBound Ω h γ₀ T R_u ^ 2 + ε ^ 2) := by
    rw [regInterfaceLength_def]
    calc ∫ s in (0 : ℝ)..1, regNorm ε (stateTan hΩ hb hT u γ₀ T s)
      _ ≤ ∫ _ in (0 : ℝ)..1, Real.sqrt (tangentBound Ω h γ₀ T R_u ^ 2 + ε ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun s hs ↦ ?_
          rw [regNorm_def]
          have h1 := norm_stateTan_le_of_admissible hΩ hb hT hu hγ ⟨hT, le_rfl⟩ hs
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (stateTan hΩ hb hT u γ₀ T s)])
      _ = Real.sqrt (tangentBound Ω h γ₀ T R_u ^ 2 + ε ^ 2) := by simp
  rw [costFunctional_def]
  linarith

/-- **Remark `rem:control_constraints` eigenvalue lower bound**:
$\mathcal{J}_{\lambda, \varepsilon}(u) \ge -\mathcal{L}_\varepsilon(\psi; T) +
\frac{\lambda}{2} \lambda_{\min}(M) \|u\|_{L^2}^2$. -/
theorem costFunctional_ge_eigenvalue {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T) (hN : 0 < N)
    {lam : ℝ} (hlam : 0 ≤ lam) (ε : ℝ) (u : ControlSpace N T) :
    -regInterfaceLength hΩ hb hT ε u γ₀ T + (lam / 2) * gramMatrixMinEig Ω h hN * ‖u‖ ^ 2 ≤
      costFunctional hΩ hb hT lam ε γ₀ u := by
  rw [costFunctional_def]
  linarith [gramMatrixMinEig_mul_norm_sq_le_controlPenalty hΩ hb hT hN hlam u]

end CostAndWellPosedness

end Papers.arxiv_2605_04688
