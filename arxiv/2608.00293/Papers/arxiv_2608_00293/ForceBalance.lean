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

public import Papers.arxiv_2608_00293.PeriodicBox
public import Papers.arxiv_2608_00293.TriangleDivergence
public import Papers.arxiv_2608_00293.Asymptotics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Penalty Scaling, Leading-Order Balance, Stress-Energy Divergence, and Force Balance

Formalizes under standard Lean axioms Sections 6 and 7 of `arXiv:2608.00293` connecting
`tripleJunctionPenalty`, `invMobilityMatrix`, `Asymptotics.asymptotic_mobility_vec_norm_le`, and
`stressEnergyTensor`:
- Section 6 (`\eqref{eq:tjperturbation}`): `tripleJunctionPenalty_taylor_eq` plugging the Taylor
  perturbation $u(x) - u_n(x) = \varepsilon^{-1} G((x - p_n)/\varepsilon)(p - p_n)$ and
  $\nabla u_n(x) = \varepsilon^{-1} G((x - p_n)/\varepsilon)$ into `Defs.tripleJunctionPenalty`,
  `tripleJunctionPenalty_stretched_change_of_var`, `tripleJunctionPenalty_asymptotic_error`, and
  their end-to-end corollary `tripleJunctionPenalty_taylor_error`.
- Section 7 (`\eqref{eq:rearranged}`--`\eqref{eq:tjprofile}`): `leading_lhs_algebraic_eq`,
  `leading_lhs_approx_norm_le`, and full `invMobilityMatrix` leading-order reduction
  `tj_profile_leading_balance`.
- Section 7 (`\eqref{eq:forcebalance}`): `stressEnergyTensor_div_eq`, callback-free
  `stressEnergyTensor_rect_divergence` and `stressEnergyTensor_tri_divergence` directly integrating
  `(∇u⁰)ᵀ(Δu⁰ - ∇W(u⁰))` over rectangles and general triangular domains $T_R$ via
  `stressEnergyTensor_div_eq`, and the $R \to \infty$ limit `force_balance_limit` deriving
  $\dot{p}(t) = m_{TJ} (\tau_1 + \tau_2 + \tau_3)$ from `\eqref{eq:tjprofile}` and
  `stressEnergyTensor_tri_divergence`.

## Source correspondence

- `6-variational.tex` (`\eqref{eq:tjperturbation}`, lines 47--77).
- `7-asymptotics.tex` (`\eqref{eq:rearranged}`,
  `\eqref{eq:asymptotic2}`, `\eqref{eq:LHSleading}`, `\eqref{eq:tjprofile}`,
  `\eqref{eq:forcebalance}`, lines 21--38, 103--149).
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix

/-! ### Section 6: `tripleJunctionPenalty` Taylor Bridge and Asymptotic Error -/

private lemma gramMatrix_smul_fb {d : ℕ} (c : ℝ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    gramMatrix (c • G) = c ^ 2 • gramMatrix G := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq]

private lemma jacobianDet_smul_fb {d : ℕ} (c : ℝ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    jacobianDet (c • G) = c ^ 2 * jacobianDet G := by
  rw [jacobianDet_def, jacobianDet_def, gramMatrix_smul_fb, Matrix.det_smul, Fintype.card_fin]
  rw [Real.sqrt_mul (sq_nonneg (c ^ 2)), Real.sqrt_sq (sq_nonneg c)]

private lemma gramMatrix_inv_add_one_fb {d : ℕ} {eps : ℝ} (heps : eps ≠ 0)
    (G : Matrix (Fin d) (Fin 2) ℝ) :
    (gramMatrix (eps⁻¹ • G) + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      eps ^ 2 • (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
  have heps2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps
  have hlin : gramMatrix (eps⁻¹ • G) + (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (eps ^ 2)⁻¹ • (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [gramMatrix_smul_fb, inv_pow, smul_add, smul_smul, inv_mul_cancel₀ heps2, one_smul]
  have hpos : (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add (gramMatrix_posSemidef G)
      (Matrix.PosDef.one.smul (sq_pos_of_ne_zero heps))
  refine Matrix.inv_eq_right_inv ?_
  rw [hlin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ heps2, one_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit)]

private lemma gramMatrix_inv_add_one_sq_fb {d : ℕ} {eps : ℝ} (heps : eps ≠ 0)
    (G : Matrix (Fin d) (Fin 2) ℝ) :
    ((gramMatrix (eps⁻¹ • G) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ =
      eps ^ 4 • ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ := by
  rw [sq, Matrix.mul_inv_rev, gramMatrix_inv_add_one_fb heps G, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)), Matrix.mul_inv_rev]
  congr 1
  ring

private lemma toEuclideanLin_smul_sub_one_fb {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    (c • M - c • (1 : Matrix n n ℝ)).toEuclideanLin v = c • (M.toEuclideanLin v) - c • v := by
  rw [map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply]
  congr 2
  ext i
  simp

/-- Algebraic bridge for the first-to-second line of `\eqref{eq:tjperturbation}` (Section 6):
substituting the Taylor perturbation $u(x) - u_n(x) = \varepsilon^{-1} G((x - p_n)/\varepsilon)
(p - p_n)$ and $\nabla u_n(x) = \varepsilon^{-1} G((x - p_n)/\varepsilon)$ into
`Defs.tripleJunctionPenalty` yields the rescaled integral
$$\frac{1}{\varepsilon^2} \int_\Omega \frac{J_G}{A_W}
  \langle v,\, B (B + \varepsilon^2 I_2)^{-2} B v \rangle \, dx,$$
where $v = p_n - p$ and $B = G^\top G$ at $(x - p_n)/\varepsilon$. -/
theorem tripleJunctionPenalty_taylor_eq {d : ℕ}
    (A_W eps : ℝ) (heps : eps ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : MeasurableSet Ω) (p_n p : EuclideanSpace ℝ (Fin 2))
    (G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (u_n u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hTaylor : ∀ x ∈ Ω,
      u x - u_n x = (eps⁻¹ • G (eps⁻¹ • (x - p_n))).toEuclideanLin (p - p_n)) :
    tripleJunctionPenalty MeasureTheory.volume A_W Ω u_n
        (fun x ↦ eps⁻¹ • G (eps⁻¹ • (x - p_n))) u =
      (1 / eps ^ 2) *
        ∫ x in Ω,
          let G_y := G (eps⁻¹ • (x - p_n))
          let B := gramMatrix G_y
          (jacobianDet G_y / A_W) *
            inner ℝ (p_n - p)
              ((B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin
                (p_n - p)) ∂MeasureTheory.volume := by
  rw [tripleJunctionPenalty_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun hΩ fun x hx ↦ ?_
  set G_y := G (eps⁻¹ • (x - p_n))
  set B := gramMatrix G_y
  set S_eps := (B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
  have hS_eps_symm : S_eps.IsSymm := by
    refine Matrix.IsSymm.inv ?_
    ext i j
    simp [B, gramMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm,
      mul_comm]
  have hS_symm_mul : (S_eps * B).toEuclideanLin (p_n - p) =
      S_eps.toEuclideanLin (B.toEuclideanLin (p_n - p)) :=
    toEuclideanLin_mul_apply S_eps B (p_n - p)
  have hdiff_eq : (fun i : Fin d ↦ u x i - u_n x i) =
      (-(eps⁻¹ • G_y)).mulVec (p_n - p).ofLp := by
    ext i
    have ht := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hTaylor x hx)
    change u x i - u_n x i = (eps⁻¹ • G_y).toEuclideanLin (p - p_n) i at ht
    rw [ht, toEuclideanLin_apply_eq_mulVec]
    have hp : p - p_n = -(p_n - p) := by abel
    simp only [hp, PiLp.neg_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hvec_simp :
      ((gramMatrix (eps⁻¹ • G_y) + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * (eps⁻¹ • G_y)ᵀ).mulVec
          (fun i : Fin d ↦ u x i - u_n x i) =
        -((S_eps * B).toEuclideanLin (p_n - p)).ofLp := by
    have hmat1 : (eps ^ 2 • S_eps) * (eps⁻¹ • G_y)ᵀ = eps • (S_eps * G_yᵀ) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      field_simp [heps]
    have hmat :
        (eps ^ 2 • S_eps) * (eps⁻¹ • G_y)ᵀ * (-(eps⁻¹ • G_y)) = -(S_eps * B) := by
      rw [hmat1, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ heps, one_smul, Matrix.mul_assoc, ← gramMatrix_def]
    rw [hdiff_eq, gramMatrix_inv_add_one_fb heps G_y, Matrix.mulVec_mulVec, hmat,
      Matrix.neg_mulVec]
    congr 1
  have hsum_sq :
      ∑ j : Fin 2,
          ((((gramMatrix (eps⁻¹ • G_y) + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
              (eps⁻¹ • G_y)ᵀ).mulVec (fun i : Fin d ↦ u x i - u_n x i)) j) ^ 2 =
        inner ℝ (p_n - p)
          ((B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin
            (p_n - p)) := by
    rw [hvec_simp]
    have hneg_sq :
        ∑ j : Fin 2, ((-((S_eps * B).toEuclideanLin (p_n - p)).ofLp) j) ^ 2 =
          ∑ j : Fin 2, ((S_eps * B).toEuclideanLin (p_n - p) j) ^ 2 := by
      simp only [Pi.neg_apply, neg_sq]
    rw [hneg_sq]
    have h1 : ∑ j : Fin 2, ((S_eps * B).toEuclideanLin (p_n - p) j) ^ 2 =
        inner ℝ ((S_eps * B).toEuclideanLin (p_n - p)) ((S_eps * B).toEuclideanLin (p_n - p)) := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    have hB_symm : B.IsSymm := (gramMatrix_isHermitian G_y).isSymm
    have h2 :
        inner ℝ ((S_eps * B).toEuclideanLin (p_n - p)) ((S_eps * B).toEuclideanLin (p_n - p)) =
          inner ℝ (p_n - p)
            ((B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin
              (p_n - p)) := by
      have hsq_inv : ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ = S_eps * S_eps := by
        simp [S_eps, sq, Matrix.mul_inv_rev]
      rw [hsq_inv, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        toEuclideanLin_mul_apply]
      have hadjB : ∀ u v : EuclideanSpace ℝ (Fin 2),
          inner ℝ (B.toEuclideanLin u) v = inner ℝ u (B.toEuclideanLin v) := by
        intro u v
        rw [real_inner_comm, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hba : B b a = B a b := congrFun (congrFun hB_symm a) b
        rw [hba]
        ring
      have hadjS : ∀ u v : EuclideanSpace ℝ (Fin 2),
          inner ℝ (S_eps.toEuclideanLin u) v = inner ℝ u (S_eps.toEuclideanLin v) := by
        intro u v
        rw [real_inner_comm, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hba : S_eps b a = S_eps a b := congrFun (congrFun hS_eps_symm a) b
        rw [hba]
        ring
      rw [hadjS, hadjB]
    rw [h1, h2]
  rw [hsum_sq, jacobianDet_smul_fb, inv_pow]
  ring

/-- Exact stretched-coordinate change of variables $y = (x - p_n) / \varepsilon$ for the
second line of `\eqref{eq:tjperturbation}` (Section 6, line 73). -/
theorem tripleJunctionPenalty_stretched_change_of_var {d : ℕ}
    (A_W eps : ℝ) (heps : 0 < eps) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : MeasurableSet Ω)
    (p_n : EuclideanSpace ℝ (Fin 2)) (G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (1 / eps ^ 2) *
      ∫ x in Ω,
        let G_y := G (eps⁻¹ • (x - p_n))
        let B := gramMatrix G_y
        (jacobianDet G_y / A_W) *
          inner ℝ v ((B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin
            v) ∂MeasureTheory.volume =
      ∫ y in (fun z ↦ eps⁻¹ • z) '' ((fun x ↦ x - p_n) '' Ω),
        let G_y := G y
        let B := gramMatrix G_y
        (jacobianDet G_y / A_W) *
          inner ℝ v ((B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin
            v) ∂MeasureTheory.volume := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    let G_y := G y
    let B := gramMatrix G_y
    (jacobianDet G_y / A_W) *
      inner ℝ v ((B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin v)
  have htrans :
      ∫ x in Ω, f (eps⁻¹ • (x - p_n)) ∂MeasureTheory.volume =
        ∫ z in (fun x ↦ x - p_n) '' Ω, f (eps⁻¹ • z) ∂MeasureTheory.volume := by
    have hderiv : ∀ x ∈ Ω,
        HasFDerivWithinAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - p_n)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) Ω x := fun x _ ↦
      (hasFDerivAt_id x).sub_const p_n |>.hasFDerivWithinAt
    have hinj : Set.InjOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - p_n) Ω :=
      fun x₁ _ x₂ _ h ↦ sub_left_inj.mp h
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      MeasureTheory.volume hΩ hderiv hinj (fun z ↦ f (eps⁻¹ • z))
    have hdet1 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = 1 :=
      LinearMap.det_id
    simpa [hdet1] using hcov.symm
  rw [htrans]
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := (fun x ↦ x - p_n) '' Ω
  have hderiv2 : ∀ z ∈ S₀,
      HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ eps⁻¹ • z)
        (eps⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) S₀ z := fun z _ ↦
    ((hasFDerivAt_id z).const_smul eps⁻¹).hasFDerivWithinAt
  have hinj2 : Set.InjOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ eps⁻¹ • z) S₀ :=
    fun z₁ _ z₂ _ h ↦ smul_right_injective (EuclideanSpace ℝ (Fin 2)) (inv_ne_zero heps.ne') h
  have hS₀ : MeasurableSet S₀ := by
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (Homeomorph.subRight p_n).toMeasurableEquiv
    have hS₀_eq : S₀ = e '' Ω := rfl
    rw [hS₀_eq]
    exact e.measurableEmbedding.measurableSet_image.mpr hΩ
  have hcov2 := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume hS₀ hderiv2 hinj2 f
  have hdet2 :
      (eps⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = (eps⁻¹) ^ 2 := by
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    change LinearMap.det (eps⁻¹ • LinearMap.id) = (eps⁻¹) ^ 2
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hrank]
  rw [hcov2, hdet2, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr heps.le) 2)]
  change (1 / eps ^ 2) * ∫ z in S₀, f (eps⁻¹ • z) ∂MeasureTheory.volume =
    ∫ z in S₀, ((eps⁻¹) ^ 2) • f (eps⁻¹ • z) ∂MeasureTheory.volume
  rw [MeasureTheory.integral_smul, smul_eq_mul]
  have heps_ne : eps ≠ 0 := heps.ne'
  field_simp [heps_ne]

/-- Asymptotic error bound for `\eqref{eq:tjperturbation}` (Section 6, line 75):
given $C > 0$ bounding $\|G(y)\|_2$ on the stretched domain $\Omega_\varepsilon$, the stretched
quadratic form approximates $\big(\frac{1}{A_W} \int_{\Omega_\varepsilon} J_G(y)\,dy\big) \|v\|^2$
to within $(M_G C / A_W) |\varepsilon| \|v\|^2$. -/
theorem tripleJunctionPenalty_asymptotic_error {d : ℕ}
    (A_W eps C M_G : ℝ) (hA : 0 < A_W) (heps : eps ≠ 0) (hC : 0 ≤ C)
    (Ω_eps : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : MeasurableSet Ω_eps)
    (hΩFin : MeasureTheory.volume Ω_eps ≠ ⊤)
    (G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2))
    (hNorm : ∀ y ∈ Ω_eps, Matrix.spectralNorm (G y) ≤ C)
    (hArea : MeasureTheory.IntegrableOn (fun y ↦ jacobianDet (G y)) Ω_eps MeasureTheory.volume)
    (hQuadInt : MeasureTheory.IntegrableOn
      (fun y ↦ (jacobianDet (G y) / A_W) *
        inner ℝ v ((gramMatrix (G y) *
          ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
          gramMatrix (G y)).toEuclideanLin v))
      Ω_eps MeasureTheory.volume)
    (hMassBound : MeasureTheory.volume.real Ω_eps ≤ M_G) :
    |∫ y in Ω_eps,
        (jacobianDet (G y) / A_W) *
          inner ℝ v ((gramMatrix (G y) *
            ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
            gramMatrix (G y)).toEuclideanLin v) ∂MeasureTheory.volume -
      (∫ y in Ω_eps, (jacobianDet (G y) / A_W) * ‖v‖ ^ 2 ∂MeasureTheory.volume)| ≤
      (M_G * C / A_W) * |eps| * ‖v‖ ^ 2 := by
  rw [← MeasureTheory.integral_sub hQuadInt ((hArea.div_const A_W).mul_const (‖v‖ ^ 2))]
  have hpt : ∀ y ∈ Ω_eps,
      ‖(jacobianDet (G y) / A_W) *
          inner ℝ v ((gramMatrix (G y) *
            ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
            gramMatrix (G y)).toEuclideanLin v) -
        (jacobianDet (G y) / A_W) * ‖v‖ ^ 2‖ ≤ (C / A_W) * |eps| * ‖v‖ ^ 2 := by
    intro y hy
    have hsplit :
        (jacobianDet (G y) / A_W) *
            inner ℝ v ((gramMatrix (G y) *
              ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
              gramMatrix (G y)).toEuclideanLin v) -
          (jacobianDet (G y) / A_W) * ‖v‖ ^ 2 =
        (1 / A_W) *
          inner ℝ v
            ((jacobianDet (G y) •
                (gramMatrix (G y) *
                  ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                  gramMatrix (G y)) -
              jacobianDet (G y) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v) := by
      rw [toEuclideanLin_smul_sub_one_fb, inner_sub_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [Real.norm_eq_abs, hsplit, abs_mul, abs_of_pos (one_div_pos.mpr hA)]
    have hlem := asymptotic_mobility_quad_abs_le (G y) heps v
    have hG := hNorm y hy
    calc
      (1 / A_W) *
          |inner ℝ v
            ((jacobianDet (G y) •
                (gramMatrix (G y) *
                  ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                  gramMatrix (G y)) -
              jacobianDet (G y) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v)|
        ≤ (1 / A_W) * (Matrix.spectralNorm (G y) * |eps| * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlem (one_div_nonneg.mpr hA.le)
      _ ≤ (1 / A_W) * (C * |eps| * ‖v‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hA.le)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG (abs_nonneg eps))
              (sq_nonneg _)
      _ = (C / A_W) * |eps| * ‖v‖ ^ 2 := by ring
  have hbound :
      ‖∫ y in Ω_eps,
        ((jacobianDet (G y) / A_W) *
            inner ℝ v ((gramMatrix (G y) *
              ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
              gramMatrix (G y)).toEuclideanLin v) -
          (jacobianDet (G y) / A_W) * ‖v‖ ^ 2) ∂MeasureTheory.volume‖ ≤
      ((C / A_W) * |eps| * ‖v‖ ^ 2) * MeasureTheory.volume.real Ω_eps :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae (lt_top_iff_ne_top.mpr hΩFin)
      (MeasureTheory.ae_restrict_of_forall_mem hΩ hpt)
  rw [Real.norm_eq_abs] at hbound
  have hcoeff_nonneg : 0 ≤ (C / A_W) * |eps| * ‖v‖ ^ 2 := by positivity
  calc
    |∫ y in Ω_eps,
        ((jacobianDet (G y) / A_W) *
            inner ℝ v ((gramMatrix (G y) *
              ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
              gramMatrix (G y)).toEuclideanLin v) -
          (jacobianDet (G y) / A_W) * ‖v‖ ^ 2) ∂MeasureTheory.volume|
      ≤ ((C / A_W) * |eps| * ‖v‖ ^ 2) * MeasureTheory.volume.real Ω_eps := hbound
    _ ≤ ((C / A_W) * |eps| * ‖v‖ ^ 2) * M_G :=
        mul_le_mul_of_nonneg_left hMassBound hcoeff_nonneg
    _ = (M_G * C / A_W) * |eps| * ‖v‖ ^ 2 := by ring

/-- End-to-end estimate combining `tripleJunctionPenalty_taylor_eq`,
`tripleJunctionPenalty_stretched_change_of_var`, and `tripleJunctionPenalty_asymptotic_error`
directly on `Defs.tripleJunctionPenalty`. -/
theorem tripleJunctionPenalty_taylor_error {d : ℕ}
    (A_W eps C M_G : ℝ) (hA : 0 < A_W) (heps : 0 < eps) (hC : 0 ≤ C)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : MeasurableSet Ω)
    (p_n p : EuclideanSpace ℝ (Fin 2))
    (G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (u_n u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hTaylor : ∀ x ∈ Ω,
      u x - u_n x = (eps⁻¹ • G (eps⁻¹ • (x - p_n))).toEuclideanLin (p - p_n))
    (hFin : MeasureTheory.volume
      ((fun z ↦ eps⁻¹ • z) '' ((fun x ↦ x - p_n) '' Ω)) ≠ ⊤)
    (hNorm : ∀ y ∈ (fun z ↦ eps⁻¹ • z) '' ((fun x ↦ x - p_n) '' Ω),
      Matrix.spectralNorm (G y) ≤ C)
    (hArea : MeasureTheory.IntegrableOn (fun y ↦ jacobianDet (G y))
      ((fun z ↦ eps⁻¹ • z) '' ((fun x ↦ x - p_n) '' Ω)) MeasureTheory.volume)
    (hQuadInt : MeasureTheory.IntegrableOn
      (fun y ↦ (jacobianDet (G y) / A_W) *
        inner ℝ (p_n - p) ((gramMatrix (G y) *
          ((gramMatrix (G y) + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
          gramMatrix (G y)).toEuclideanLin (p_n - p)))
      ((fun z ↦ eps⁻¹ • z) '' ((fun x ↦ x - p_n) '' Ω)) MeasureTheory.volume)
    (hMassBound : MeasureTheory.volume.real
      ((fun z ↦ eps⁻¹ • z) '' ((fun x ↦ x - p_n) '' Ω)) ≤ M_G) :
    let Ω_eps := (fun z ↦ eps⁻¹ • z) '' ((fun x ↦ x - p_n) '' Ω)
    |tripleJunctionPenalty MeasureTheory.volume A_W Ω u_n
        (fun x ↦ eps⁻¹ • G (eps⁻¹ • (x - p_n))) u -
      (∫ y in Ω_eps, (jacobianDet (G y) / A_W) * ‖p - p_n‖ ^ 2 ∂MeasureTheory.volume)| ≤
      (M_G * C / A_W) * |eps| * ‖p - p_n‖ ^ 2 := by
  intro Ω_eps
  have hS₀ : MeasurableSet ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x - p_n) '' Ω) := by
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (Homeomorph.subRight p_n).toMeasurableEquiv
    exact e.measurableEmbedding.measurableSet_image.mpr hΩ
  have hΩeps : MeasurableSet Ω_eps := by
    let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (Homeomorph.smulOfNeZero eps⁻¹ (inv_ne_zero heps.ne')).toMeasurableEquiv
    exact e2.measurableEmbedding.measurableSet_image.mpr hS₀
  rw [tripleJunctionPenalty_taylor_eq A_W eps heps.ne' Ω hΩ p_n p G u_n u hTaylor,
    tripleJunctionPenalty_stretched_change_of_var A_W eps heps Ω hΩ p_n G (p_n - p)]
  have hnorm_symm : ‖p - p_n‖ = ‖p_n - p‖ := norm_sub_rev p p_n
  rw [hnorm_symm]
  exact tripleJunctionPenalty_asymptotic_error A_W eps C M_G hA heps.ne' hC Ω_eps hΩeps
    hFin G (p_n - p) hNorm hArea hQuadInt hMassBound

/-! ### Section 7: Leading-Order Balance `\eqref{eq:rearranged}` $\to$ `\eqref{eq:tjprofile}` -/

/-- Exact matrix algebra for `\eqref{eq:LHSleading}` (Section 7):
when $\nabla u = \varepsilon^{-1} G$, the triple-junction part of
$(\nabla u)^\top M(\nabla u)^{-1} \dot{u}$ with $\dot{u} = -\varepsilon^{-1} G \dot{p}$ equals
$-\frac{J_G}{\varepsilon^3 m_{TJ} A_W} B (B + \varepsilon^2 I_2)^{-2} B \dot{p}$, where
$B = G^\top G$. -/
theorem leading_lhs_algebraic_eq {d : ℕ} (A_W eps m_TJ : ℝ) (heps : eps ≠ 0)
    (G : Matrix (Fin d) (Fin 2) ℝ) (p_dot : EuclideanSpace ℝ (Fin 2)) :
    let gradU := eps⁻¹ • G
    let tjInv := (jacobianDet gradU / (eps * m_TJ * A_W)) •
        (gradU * ((gramMatrix gradU + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * gradUᵀ)
    (gradUᵀ).toEuclideanLin (tjInv.toEuclideanLin (-(eps⁻¹) • G.toEuclideanLin p_dot)) =
      -(jacobianDet G / (eps ^ 3 * m_TJ * A_W)) •
        (gramMatrix G * ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
          gramMatrix G).toEuclideanLin p_dot := by
  intro gradU tjInv
  have h1 : gradUᵀ * tjInv * G =
      (jacobianDet G / (eps ^ 2 * m_TJ * A_W)) •
        (gramMatrix G * ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
          gramMatrix G) := by
    dsimp [gradU, tjInv]
    rw [jacobianDet_smul_fb, gramMatrix_inv_add_one_sq_fb heps]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gᵀ G, ← gramMatrix_def]
    congr 1
    field_simp [heps]
  have hvec :
      (gradUᵀ).toEuclideanLin (tjInv.toEuclideanLin (-(eps⁻¹) • G.toEuclideanLin p_dot)) =
        -(eps⁻¹) • ((gradUᵀ * tjInv * G).toEuclideanLin p_dot) := by
    rw [map_smul, map_smul, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc]
  rw [hvec, h1, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  field_simp [heps]

/-- Leading-order approximation of `\eqref{eq:LHSleading}` reducing to `\eqref{eq:tjprofile}`:
the difference between $-\frac{J_G}{m_{TJ} A_W} B(B + \varepsilon^2 I_2)^{-2} B \dot{p}$ and
$-\frac{J_G}{m_{TJ} A_W} \dot{p}$ is bounded in Euclidean norm by
$\frac{\|G\|_2 |\varepsilon|}{m_{TJ} A_W} \|\dot{p}\|$. -/
theorem leading_lhs_approx_norm_le {d : ℕ} (A_W eps m_TJ : ℝ)
    (hA : 0 < A_W) (heps : eps ≠ 0) (hm : 0 < m_TJ)
    (G : Matrix (Fin d) (Fin 2) ℝ) (p_dot : EuclideanSpace ℝ (Fin 2)) :
    let B := gramMatrix G
    ‖-(jacobianDet G / (m_TJ * A_W)) •
        (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin p_dot -
      (-(jacobianDet G / (m_TJ * A_W)) • p_dot)‖ ≤
      (Matrix.spectralNorm G * |eps| / (m_TJ * A_W)) * ‖p_dot‖ := by
  intro B
  have hvec :
      -(jacobianDet G / (m_TJ * A_W)) •
          (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B).toEuclideanLin p_dot -
        (-(jacobianDet G / (m_TJ * A_W)) • p_dot) =
      -(1 / (m_TJ * A_W)) •
        ((jacobianDet G •
            (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B) -
          jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin p_dot) := by
    rw [toEuclideanLin_smul_sub_one_fb, smul_sub]
    ext i
    simp [div_eq_mul_inv]
    ring
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr (mul_pos hm hA))]
  have hv := asymptotic_mobility_vec_norm_le G heps p_dot
  calc
    (1 / (m_TJ * A_W)) *
        ‖(jacobianDet G • (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B) -
          jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin p_dot‖
      ≤ (1 / (m_TJ * A_W)) * (Matrix.spectralNorm G * |eps| * ‖p_dot‖) :=
          mul_le_mul_of_nonneg_left hv (one_div_nonneg.mpr (mul_pos hm hA).le)
    _ = (Matrix.spectralNorm G * |eps| / (m_TJ * A_W)) * ‖p_dot‖ := by ring

/-- Complete `\eqref{eq:rearranged}` $\to$ `\eqref{eq:tjprofile}` leading-order expansion for the
full `invMobilityMatrix` (including the $I_d$ term): at $\nabla u = \varepsilon^{-1} G$,
$\dot{u} = -\varepsilon^{-1} G \dot{p}$, the LHS decomposes into the $O(\varepsilon^{-3})$
triple-junction term plus the subleading $O(\varepsilon^{-2})$ $I_d$ term $-\varepsilon^{-2} B
\dot{p}$; multiplying by $\varepsilon^3$ shows the $O(\varepsilon^{-3})$ leading LHS equals
$-\frac{J_G}{m_{TJ} A_W} \dot{p}$ up to error
$\frac{\|G\|_2 |\varepsilon|}{m_{TJ} A_W} \|\dot{p}\|$,
yielding `\eqref{eq:tjprofile}` when equated to the $O(\varepsilon^{-3})$ RHS
$\varepsilon^{-3} G^\top(\Delta u^0 - \nabla W(u^0))$. -/
theorem tj_profile_leading_balance {d : ℕ} (A_W eps m_TJ : ℝ)
    (hA : 0 < A_W) (heps : eps ≠ 0) (hm : 0 < m_TJ)
    (G : Matrix (Fin d) (Fin 2) ℝ) (p_dot : EuclideanSpace ℝ (Fin 2)) :
    let gradU := eps⁻¹ • G
    let lhs := (gradUᵀ).toEuclideanLin
      ((invMobilityMatrix A_W eps m_TJ gradU).toEuclideanLin (-(eps⁻¹) • G.toEuclideanLin p_dot))
    let lead := -(jacobianDet G / (eps ^ 3 * m_TJ * A_W)) •
      (gramMatrix G * ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
        gramMatrix G).toEuclideanLin p_dot
    let subLead := -(eps⁻¹ ^ 2) • (gramMatrix G).toEuclideanLin p_dot
    lhs = lead + subLead ∧
      ‖eps ^ 3 • lead - (-(jacobianDet G / (m_TJ * A_W)) • p_dot)‖ ≤
        (Matrix.spectralNorm G * |eps| / (m_TJ * A_W)) * ‖p_dot‖ := by
  intro gradU lhs lead subLead
  let tjInv := (jacobianDet gradU / (eps * m_TJ * A_W)) •
    (gradU * ((gramMatrix gradU + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * gradUᵀ)
  have hinv_decomp : invMobilityMatrix A_W eps m_TJ gradU =
      (1 : Matrix (Fin d) (Fin d) ℝ) + tjInv := rfl
  have hsplit : lhs =
      (gradUᵀ).toEuclideanLin ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
        (-(eps⁻¹) • G.toEuclideanLin p_dot)) +
      (gradUᵀ).toEuclideanLin (tjInv.toEuclideanLin (-(eps⁻¹) • G.toEuclideanLin p_dot)) := by
    dsimp [lhs]
    rw [hinv_decomp, map_add, LinearMap.add_apply, map_add]
  have hid_term :
      (gradUᵀ).toEuclideanLin ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
        (-(eps⁻¹) • G.toEuclideanLin p_dot)) = subLead := by
    rw [toEuclideanLin_one_apply, map_smul]
    have hmul : (gradUᵀ).toEuclideanLin (G.toEuclideanLin p_dot) =
        eps⁻¹ • (gramMatrix G).toEuclideanLin p_dot := by
      dsimp [gradU]
      rw [← toEuclideanLin_mul_apply, Matrix.smul_mul, map_smul, LinearMap.smul_apply,
        ← gramMatrix_def]
    dsimp [subLead]
    rw [hmul, smul_smul]
    congr 1
    ring
  have hlead_term :
      (gradUᵀ).toEuclideanLin (tjInv.toEuclideanLin (-(eps⁻¹) • G.toEuclideanLin p_dot)) =
        lead :=
    leading_lhs_algebraic_eq A_W eps m_TJ heps G p_dot
  refine ⟨by rw [hsplit, hid_term, hlead_term, add_comm], ?_⟩
  have hnorm_eq : eps ^ 3 • lead =
      -(jacobianDet G / (m_TJ * A_W)) •
        (gramMatrix G * ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
          gramMatrix G).toEuclideanLin p_dot := by
    dsimp [lead]
    rw [smul_smul]
    congr 1
    field_simp [heps]
  rw [hnorm_eq]
  exact leading_lhs_approx_norm_le A_W eps m_TJ hA heps hm G p_dot

/-! ### Section 7: Stress-Energy Tensor Divergence Identity and Force Balance -/

private lemma snd_fderiv_symmetric_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (hf.isSymmSndFDerivAt (by norm_num)).eq v w

private lemma euclid_inner_eq_sum_fb {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ c : Fin d, x c * y c := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Componentwise divergence identity for the stress-energy tensor
$T_{ij} = \langle \partial_i u^0, \partial_j u^0 \rangle - \delta_{ij}\big(\frac{1}{2}
|\nabla u^0|^2 + W(u^0)\big)$ (Section 7, line 135): for $u^0 \in C^2(\mathbb{R}^2;
\mathbb{R}^d)$ and $W \in C^1(\mathbb{R}^d; \mathbb{R})$,
$$\sum_{i=1}^2 \partial_{y_i} T_{ij}(y) =
  \langle \partial_{y_j} u^0(y), \Delta u^0(y) - \nabla W(u^0(y)) \rangle.$$ -/
theorem stressEnergyTensor_div_eq {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin 2))
    (hu0 : ContDiffAt ℝ 2 u0 y)
    (hW : DifferentiableAt ℝ W (u0 y))
    (j : Fin 2) :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k 1
    let du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
      fun k z ↦ fderiv ℝ u0 z (e k)
    let lapU0 : EuclideanSpace ℝ (Fin d) :=
      ∑ i : Fin 2, fderiv ℝ (du0 i) y (e i)
    ∑ i : Fin 2,
        fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z i j) y (e i) =
      inner ℝ (du0 j y) lapU0 - fderiv ℝ W (u0 y) (du0 j y) := by
  intro e du0 lapU0
  have hu0_diff : DifferentiableAt ℝ u0 y :=
    hu0.differentiableAt (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ u0) y :=
    (hu0.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdu0_diff : ∀ k : Fin 2, DifferentiableAt ℝ (du0 k) y := fun k ↦
    hfderiv_diff.clm_apply (differentiableAt_const (e k))
  have hcompW : HasFDerivAt (fun z ↦ W (u0 z))
      ((fderiv ℝ W (u0 y)).comp (fderiv ℝ u0 y)) y :=
    hW.hasFDerivAt.comp y hu0_diff.hasFDerivAt
  let innerDeriv : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun a b ↦
    ∑ c : Fin d,
      (du0 b y c • ((EuclideanSpace.proj c).comp (fderiv ℝ (du0 a) y)) +
        du0 a y c • ((EuclideanSpace.proj c).comp (fderiv ℝ (du0 b) y)))
  have hinner_deriv : ∀ a b : Fin 2,
      HasFDerivAt (fun z ↦ inner ℝ (du0 a z) (du0 b z)) (innerDeriv a b) y := by
    intro a b
    have hfun : (fun z ↦ inner ℝ (du0 a z) (du0 b z)) =
        fun z ↦ ∑ c : Fin d, du0 a z c * du0 b z c := by
      ext z
      exact euclid_inner_eq_sum_fb _ _
    rw [hfun]
    refine HasFDerivAt.fun_sum fun c _ ↦ ?_
    have hca : HasFDerivAt (fun z ↦ du0 a z c)
        ((EuclideanSpace.proj c).comp (fderiv ℝ (du0 a) y)) y := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj c).hasFDerivAt.comp y (hdu0_diff a).hasFDerivAt
    have hcb : HasFDerivAt (fun z ↦ du0 b z c)
        ((EuclideanSpace.proj c).comp (fderiv ℝ (du0 b) y)) y := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj c).hasFDerivAt.comp y (hdu0_diff b).hasFDerivAt
    have hmul := hca.mul hcb
    rw [add_comm] at hmul
    exact hmul
  have hinnerDeriv_apply : ∀ a b : Fin 2, ∀ v : EuclideanSpace ℝ (Fin 2),
      innerDeriv a b v =
        inner ℝ (fderiv ℝ (du0 a) y v) (du0 b y) +
          inner ℝ (du0 a y) (fderiv ℝ (du0 b) y v) := by
    intro a b v
    simp only [innerDeriv, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    rw [Finset.sum_add_distrib, euclid_inner_eq_sum_fb, euclid_inner_eq_sum_fb]
    congr 1
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
  have hT_deriv : ∀ i : Fin 2,
      fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z i j) y (e i) =
        inner ℝ (fderiv ℝ (du0 i) y (e i)) (du0 j y) +
          inner ℝ (du0 i y) (fderiv ℝ (du0 j) y (e i)) -
          (if i = j then
            (∑ k : Fin 2, inner ℝ (fderiv ℝ (du0 k) y (e i)) (du0 k y)) +
              fderiv ℝ W (u0 y) (du0 i y)
          else 0) := by
    intro i
    have hfun : (fun z ↦ stressEnergyTensor W u0 du0 z i j) =
        (fun z ↦ inner ℝ (du0 i z) (du0 j z)) -
          (fun z ↦ if i = j then
            (1 / 2 : ℝ) * (∑ k : Fin 2, inner ℝ (du0 k z) (du0 k z)) + W (u0 z) else 0) := by
      ext z
      simp only [Pi.sub_apply, stressEnergyTensor_def, real_inner_self_eq_norm_sq]
    rw [hfun]
    have hT1 := hinner_deriv i j
    have hT2 : HasFDerivAt
        (fun z ↦ if i = j then
          (1 / 2 : ℝ) * (∑ k : Fin 2, inner ℝ (du0 k z) (du0 k z)) + W (u0 z) else 0)
        (if i = j then (1 / 2 : ℝ) • ∑ k : Fin 2, innerDeriv k k +
          (fderiv ℝ W (u0 y)).comp (fderiv ℝ u0 y) else 0) y := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        have hsum : HasFDerivAt (fun z ↦ ∑ k : Fin 2, inner ℝ (du0 k z) (du0 k z))
            (∑ k : Fin 2, innerDeriv k k) y :=
          HasFDerivAt.fun_sum fun k _ ↦ hinner_deriv k k
        exact (hsum.const_smul (1 / 2 : ℝ)).add hcompW
      · simp only [hij, ↓reduceIte]
        exact hasFDerivAt_const 0 y
    have hsub := hT1.sub hT2
    rw [hsub.fderiv]
    simp only [sub_apply]
    rw [hinnerDeriv_apply i j (e i)]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, smul_eq_mul, hinnerDeriv_apply, Fin.sum_univ_two, Fin.isValue]
      rw [real_inner_comm (du0 0 y), real_inner_comm (du0 1 y)]
      have hfdu : (fderiv ℝ u0 y) (e j) = du0 j y := rfl
      rw [hfdu]
      ring
    · simp [hij]
  simp_rw [hT_deriv]
  have hsymm : ∀ k : Fin 2,
      fderiv ℝ (du0 k) y (e j) = fderiv ℝ (du0 j) y (e k) := by
    intro k
    have hk_comp : fderiv ℝ (du0 k) y =
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (e k)).comp
          (fderiv ℝ (fderiv ℝ u0) y) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (e k)).hasFDerivAt.comp y
        hfderiv_diff.hasFDerivAt).fderiv
    have hj_comp : fderiv ℝ (du0 j) y =
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (e j)).comp
          (fderiv ℝ (fderiv ℝ u0) y) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (e j)).hasFDerivAt.comp y
        hfderiv_diff.hasFDerivAt).fderiv
    rw [hk_comp, hj_comp]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
    exact snd_fderiv_symmetric_apply hu0 (e j) (e k)
  fin_cases j
  · have hsymm01 : fderiv ℝ (du0 1) y (e 0) = fderiv ℝ (du0 0) y (e 1) := by
      simpa using hsymm 1
    simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, ↓reduceIte, one_ne_zero, sub_zero,
      inner_add_right, real_inner_comm (du0 0 y), lapU0, hsymm01]
    rw [real_inner_comm (du0 1 y)]
    ring
  · have hsymm10 : fderiv ℝ (du0 0) y (e 1) = fderiv ℝ (du0 1) y (e 0) := by
      simpa using hsymm 0
    simp only [Fin.sum_univ_two, Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte, sub_zero,
      inner_add_right, real_inner_comm (du0 1 y), lapU0, hsymm10]
    rw [real_inner_comm (du0 0 y)]
    ring

private lemma stressEnergyTensor_symm {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    stressEnergyTensor W u0 du0 y j i = stressEnergyTensor W u0 du0 y i j := by
  simp only [stressEnergyTensor_def, real_inner_comm (du0 j y) (du0 i y), eq_comm]

private lemma stressEnergyTensor_contDiff {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (hW : ContDiff ℝ 1 W) (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hu0 : ContDiff ℝ 2 u0) (i j : Fin 2) :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k 1
    let du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
      fun k z ↦ fderiv ℝ u0 z (e k)
    ContDiff ℝ 1 (fun z ↦ stressEnergyTensor W u0 du0 z i j) := by
  intro e du0
  have hdu0_cd : ∀ k : Fin 2, ContDiff ℝ 1 (du0 k) := fun k ↦
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (e k)).contDiff.comp
      (hu0.fderiv_right (m := 1) (by norm_num))
  have hfun : (fun z ↦ stressEnergyTensor W u0 du0 z i j) =
      fun z ↦ inner ℝ (du0 i z) (du0 j z) -
        (if i = j then (1 / 2 : ℝ) * (∑ k : Fin 2, inner ℝ (du0 k z) (du0 k z)) + W (u0 z)
        else 0) := by
    ext z
    simp only [stressEnergyTensor_def, real_inner_self_eq_norm_sq]
  rw [hfun]
  refine ((hdu0_cd i).inner ℝ (hdu0_cd j)).sub ?_
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    have hsum : ContDiff ℝ 1 (fun z ↦ ∑ k : Fin 2, inner ℝ (du0 k z) (du0 k z)) :=
      ContDiff.sum fun k _ ↦ (hdu0_cd k).inner ℝ (hdu0_cd k)
    exact (contDiff_const.mul hsum).add (hW.comp (hu0.of_le (by norm_num)))
  · simp only [hij, ↓reduceIte]
    exact contDiff_const

/-- Rectangle divergence theorem for the stress-energy tensor row $j \in \{0, 1\}$ (Section 7,
lines 132--138), derived directly from `ContDiff ℝ 2 u0`, `ContDiff ℝ 1 W`, and
`stressEnergyTensor_div_eq` without free derivative callbacks:
$$\int_{a_1}^{b_1}\!\int_{a_2}^{b_2}
  \langle \partial_{y_j} u^0(x, y),\, \Delta u^0(x, y) - \nabla W(u^0(x, y)) \rangle\,dy\,dx =
  \left(\int_{a_1}^{b_1} \big(T_{1,j}(x, b_2) - T_{1,j}(x, a_2)\big)\,dx\right) +
  \left(\int_{a_2}^{b_2} \big(T_{0,j}(b_1, y) - T_{0,j}(a_1, y)\big)\,dy\right).$$ -/
theorem stressEnergyTensor_rect_divergence {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (hW : ContDiff ℝ 1 W)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hu0 : ContDiff ℝ 2 u0)
    (a₁ a₂ b₁ b₂ : ℝ) (j : Fin 2) :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k 1
    let du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
      fun k z ↦ fderiv ℝ u0 z (e k)
    (∫ x in a₁..b₁, ∫ y in a₂..b₂,
        inner ℝ (du0 j !₂[x, y]) (spatialLaplacian u0 !₂[x, y]) -
          fderiv ℝ W (u0 !₂[x, y]) (du0 j !₂[x, y])) =
      (((∫ x in a₁..b₁, stressEnergyTensor W u0 du0 !₂[x, b₂] 1 j) -
          ∫ x in a₁..b₁, stressEnergyTensor W u0 du0 !₂[x, a₂] 1 j) +
          ∫ y in a₂..b₂, stressEnergyTensor W u0 du0 !₂[b₁, y] 0 j) -
        ∫ y in a₂..b₂, stressEnergyTensor W u0 du0 !₂[a₁, y] 0 j := by
  intro e du0
  let pairToVec : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
      ((ContinuousLinearEquiv.piFinTwo ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap)
  have hpair_apply : ∀ p : ℝ × ℝ, pairToVec p = !₂[p.1, p.2] := fun p ↦ by
    ext i
    fin_cases i <;> rfl
  have hp0 : pairToVec (1, 0) = e 0 := by
    rw [hpair_apply]
    ext i
    fin_cases i <;> simp [e]
  have hp1 : pairToVec (0, 1) = e 1 := by
    rw [hpair_apply]
    ext i
    fin_cases i <;> simp [e]
  have hT_cd : ∀ i : Fin 2, ContDiff ℝ 1 (fun z ↦ stressEnergyTensor W u0 du0 z i j) :=
    fun i ↦ stressEnergyTensor_contDiff W hW u0 hu0 i j
  have hT0_cd : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[p.1, p.2] 0 j) := by
    have heq : (fun p : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[p.1, p.2] 0 j) =
        (fun z ↦ stressEnergyTensor W u0 du0 z 0 j) ∘ ⇑pairToVec := by
      funext p
      simp [hpair_apply p]
    rw [heq]
    exact (hT_cd 0).comp pairToVec.contDiff
  have hT1_cd : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[p.1, p.2] 1 j) := by
    have heq : (fun p : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[p.1, p.2] 1 j) =
        (fun z ↦ stressEnergyTensor W u0 du0 z 1 j) ∘ ⇑pairToVec := by
      funext p
      simp [hpair_apply p]
    rw [heq]
    exact (hT_cd 1).comp pairToVec.contDiff
  let T0' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    fderiv ℝ (fun q : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[q.1, q.2] 0 j) p
  let T1' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    fderiv ℝ (fun q : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[q.1, q.2] 1 j) p
  have hDiff0 : ∀ p ∈ Set.Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Set.Ioo (min a₂ b₂) (max a₂ b₂),
      HasFDerivAt (fun q : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[q.1, q.2] 0 j) (T0' p) p :=
    fun p _ ↦ (hT0_cd.differentiable (by norm_num) p).hasFDerivAt
  have hDiff1 : ∀ p ∈ Set.Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Set.Ioo (min a₂ b₂) (max a₂ b₂),
      HasFDerivAt (fun q : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[q.1, q.2] 1 j) (T1' p) p :=
    fun p _ ↦ (hT1_cd.differentiable (by norm_num) p).hasFDerivAt
  have hInt : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ T0' p (1, 0) + T1' p (0, 1))
      (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) := by
    have hc0 : Continuous (fun p : ℝ × ℝ ↦ T0' p (1, 0)) :=
      (hT0_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hc1 : Continuous (fun p : ℝ × ℝ ↦ T1' p (0, 1)) :=
      (hT1_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hc0.add hc1).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have hdiv_rect := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt
    (fun p : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[p.1, p.2] 0 j)
    (fun p : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[p.1, p.2] 1 j)
    T0' T1' a₁ a₂ b₁ b₂
    hT0_cd.continuous.continuousOn hT1_cd.continuous.continuousOn hDiff0 hDiff1 hInt
  have hpt : ∀ x y : ℝ,
      T0' (x, y) (1, 0) + T1' (x, y) (0, 1) =
        inner ℝ (du0 j !₂[x, y]) (spatialLaplacian u0 !₂[x, y]) -
          fderiv ℝ W (u0 !₂[x, y]) (du0 j !₂[x, y]) := by
    intro x y
    have h0_comp : T0' (x, y) (1, 0) =
        fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z 0 j) !₂[x, y] (e 0) := by
      have hd := ((hT_cd 0).differentiable (by norm_num) !₂[x, y]).hasFDerivAt.comp (x, y)
        (pairToVec.hasFDerivAt (x := (x, y)))
      have heq : (fun z ↦ stressEnergyTensor W u0 du0 z 0 j) ∘ ⇑pairToVec =
          fun q : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[q.1, q.2] 0 j := by
        funext q
        simp [hpair_apply q]
      rw [heq] at hd
      have hf : T0' (x, y) =
          (fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z 0 j) !₂[x, y]).comp pairToVec := by
        rw [← hd.fderiv]
      rw [hf, ContinuousLinearMap.coe_comp, Function.comp_apply, hp0]
    have h1_comp : T1' (x, y) (0, 1) =
        fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z 1 j) !₂[x, y] (e 1) := by
      have hd := ((hT_cd 1).differentiable (by norm_num) !₂[x, y]).hasFDerivAt.comp (x, y)
        (pairToVec.hasFDerivAt (x := (x, y)))
      have heq : (fun z ↦ stressEnergyTensor W u0 du0 z 1 j) ∘ ⇑pairToVec =
          fun q : ℝ × ℝ ↦ stressEnergyTensor W u0 du0 !₂[q.1, q.2] 1 j := by
        funext q
        simp [hpair_apply q]
      rw [heq] at hd
      have hf : T1' (x, y) =
          (fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z 1 j) !₂[x, y]).comp pairToVec := by
        rw [← hd.fderiv]
      rw [hf, ContinuousLinearMap.coe_comp, Function.comp_apply, hp1]
    rw [h0_comp, h1_comp]
    have hdiv_pt := stressEnergyTensor_div_eq W u0 !₂[x, y] (hu0.contDiffAt)
      (hW.differentiable (by norm_num) _) j
    simpa [Fin.sum_univ_two, spatialLaplacian_def, e, du0] using hdiv_pt
  simpa [hpt] using hdiv_rect

/-- $2 \times 2$ stress-energy tensor matrix $T(y) = (T_{ij}(y))_{i,j \in \{0,1\}}$ associated with
$u^0$ and $W$ (`7-asymptotics.tex`, line 130). -/
@[expose] noncomputable def stressEnergyMatrix {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
    fun k z ↦ fderiv ℝ u0 z (EuclideanSpace.single k 1)
  Matrix.of fun i j ↦ stressEnergyTensor W u0 du0 y i j

/-- Defining formula for `stressEnergyMatrix`. -/
theorem stressEnergyMatrix_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin 2)) :
    stressEnergyMatrix W u0 y =
      let du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
        fun k z ↦ fderiv ℝ u0 z (EuclideanSpace.single k 1)
      Matrix.of fun i j ↦ stressEnergyTensor W u0 du0 y i j := rfl

/-- Triangular domain divergence theorem for `\eqref{eq:forcebalance}` (Section 7, lines 125--138),
derived directly from `ContDiff ℝ 2 u0`, `ContDiff ℝ 1 W`, `stressEnergyTensor_div_eq`, and
`triangle_div_eq_boundary_flux_coord` over any non-degenerate triangle
$T = \mathrm{conv}\{v_0, v_1, v_2\}$:
$$\int_{T} (\nabla u^0(y))^\top \big(\Delta u^0(y) - \nabla W(u^0(y))\big)\,dy =
  \int_{\partial T} T(y) \nu(y)\,dS(y).$$ -/
theorem stressEnergyTensor_tri_divergence {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (hW : ContDiff ℝ 1 W)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hu0 : ContDiff ℝ 2 u0)
    (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (hD : triangleSignedArea2 v₀ v₁ v₂ ≠ 0) :
    (∫ y in triangleDomain v₀ v₁ v₂,
        (spatialGradMatrix u0 y)ᵀ.toEuclideanLin
          (spatialLaplacian u0 y - gradient W (u0 y)) ∂MeasureTheory.volume) =
      triangleBoundaryFlux v₀ v₁ v₂ (fun y ν ↦ (stressEnergyMatrix W u0 y).toEuclideanLin ν) := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k 1
  let du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
    fun k z ↦ fderiv ℝ u0 z (e k)
  let s : ℝ := if 0 ≤ triangleSignedArea2 v₀ v₁ v₂ then 1 else -1
  let lhsVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    (spatialGradMatrix u0 y)ᵀ.toEuclideanLin (spatialLaplacian u0 y - gradient W (u0 y))
  have hdu0_cont : ∀ k : Fin 2, Continuous (du0 k) := fun k ↦
    (hu0.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hlap_cont : Continuous (spatialLaplacian u0) :=
    continuous_sum_univ _ fun k ↦ continuous_snd_dir_deriv u0 hu0 (e k)
  have hgradW_cont : Continuous (fun y ↦ gradient W (u0 y)) :=
    continuous_gradient_comp W hW u0 hu0.continuous
  have hlhs_cont : Continuous lhsVec := by
    let pack : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
    have heq : lhsVec = fun y ↦ pack (fun j ↦ lhsVec y j) := by
      ext y j
      rfl
    rw [heq]
    refine pack.continuous.comp (continuous_pi_iff.mpr fun j ↦ ?_)
    have hcoord : (fun y ↦ lhsVec y j) = fun y ↦
        ∑ a : Fin d, (du0 j y a) * (spatialLaplacian u0 y - gradient W (u0 y)) a := by
      funext y
      simp only [lhsVec, toEuclideanLin_apply_eq_mulVec, Matrix.transpose_apply,
        spatialGradMatrix_apply, du0, e, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hcoord]
    exact continuous_sum_univ _ fun a ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (hdu0_cont j)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (hlap_cont.sub hgradW_cont))
  have hlhs_int :
      MeasureTheory.IntegrableOn lhsVec (triangleDomain v₀ v₁ v₂) MeasureTheory.volume :=
    hlhs_cont.continuousOn.integrableOn_compact (triangleDomain_isCompact v₀ v₁ v₂)
  have hT_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z ↦ stressEnergyTensor W u0 du0 z i j) :=
    fun i j ↦ stressEnergyTensor_contDiff W hW u0 hu0 i j
  have hedge_int : ∀ a b : EuclideanSpace ℝ (Fin 2),
      IntervalIntegrable
        (fun r : ℝ ↦ ‖b - a‖ • (stressEnergyMatrix W u0 ((1 - r) • a + r • b)).toEuclideanLin
          (triangleEdgeOutwardNormal s a b))
        MeasureTheory.volume 0 1 := by
    intro a b
    let pack : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦
      ‖b - a‖ • (stressEnergyMatrix W u0 ((1 - r) • a + r • b)).toEuclideanLin
        (triangleEdgeOutwardNormal s a b)
    have hpath : Continuous (fun r : ℝ ↦ (1 - r) • a + r • b) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hc : Continuous g := by
      have heq : g = fun r ↦ pack (fun j ↦ g r j) := by
        ext r j
        rfl
      rw [heq]
      refine pack.continuous.comp (continuous_pi_iff.mpr fun j ↦ ?_)
      have hcoord : (fun r ↦ g r j) = fun r ↦
          ‖b - a‖ * ∑ i : Fin 2,
            stressEnergyTensor W u0 du0 ((1 - r) • a + r • b) j i *
              triangleEdgeOutwardNormal s a b i := by
        funext r
        simp [g, toEuclideanLin_apply_eq_mulVec, stressEnergyMatrix_def, e, du0]
      rw [hcoord]
      exact continuous_const.mul (continuous_sum_univ _ fun i ↦
        (((hT_cd j i).continuous (n := 1)).comp hpath).mul continuous_const)
    exact hc.intervalIntegrable 0 1
  ext j
  have hlhs_j :
      (∫ y in triangleDomain v₀ v₁ v₂, lhsVec y ∂MeasureTheory.volume) j =
        ∫ y in triangleDomain v₀ v₁ v₂, lhsVec y j ∂MeasureTheory.volume :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hlhs_int).symm
  have hflux_j :
      (triangleBoundaryFlux v₀ v₁ v₂
          (fun y ν ↦ (stressEnergyMatrix W u0 y).toEuclideanLin ν)) j =
        (∫ r in (0 : ℝ)..1,
            inner ℝ
              !₂[stressEnergyTensor W u0 du0 ((1 - r) • v₀ + r • v₁) 0 j,
                 stressEnergyTensor W u0 du0 ((1 - r) • v₀ + r • v₁) 1 j]
              (triangleEdgeOutwardNormal s v₀ v₁) * ‖v₁ - v₀‖) +
          (∫ r in (0 : ℝ)..1,
            inner ℝ
              !₂[stressEnergyTensor W u0 du0 ((1 - r) • v₁ + r • v₂) 0 j,
                 stressEnergyTensor W u0 du0 ((1 - r) • v₁ + r • v₂) 1 j]
              (triangleEdgeOutwardNormal s v₁ v₂) * ‖v₂ - v₁‖) +
          (∫ r in (0 : ℝ)..1,
            inner ℝ
              !₂[stressEnergyTensor W u0 du0 ((1 - r) • v₂ + r • v₀) 0 j,
                 stressEnergyTensor W u0 du0 ((1 - r) • v₂ + r • v₀) 1 j]
              (triangleEdgeOutwardNormal s v₂ v₀) * ‖v₀ - v₂‖) := by
    have hedge_coord : ∀ a b : EuclideanSpace ℝ (Fin 2),
        (triangleEdgeFlux s a b (fun y ν ↦ (stressEnergyMatrix W u0 y).toEuclideanLin ν)) j =
          ∫ r in (0 : ℝ)..1,
            inner ℝ
              !₂[stressEnergyTensor W u0 du0 ((1 - r) • a + r • b) 0 j,
                 stressEnergyTensor W u0 du0 ((1 - r) • a + r • b) 1 j]
              (triangleEdgeOutwardNormal s a b) * ‖b - a‖ := by
      intro a b
      rw [triangleEdgeFlux_def]
      have hcomm := ((EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm
        (hedge_int a b)).symm
      change (EuclideanSpace.proj (𝕜 := ℝ) j)
          (∫ r in (0 : ℝ)..1,
            ‖b - a‖ • (stressEnergyMatrix W u0 ((1 - r) • a + r • b)).toEuclideanLin
              (triangleEdgeOutwardNormal s a b)) = _
      rw [hcomm]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_apply_eq_mulVec, stressEnergyMatrix_def, Matrix.of_apply, e, du0,
        euclid_inner_eq_sum_fb, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [stressEnergyTensor_symm W u0 du0 _ j 0, stressEnergyTensor_symm W u0 du0 _ j 1]
      dsimp only [du0, e]
      ring
    rw [triangleBoundaryFlux_def]
    simp only [PiLp.add_apply]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hedge_coord v₀ v₁) (hedge_coord v₁ v₂))
      (hedge_coord v₂ v₀)
  have hlhs_pt : ∀ y : EuclideanSpace ℝ (Fin 2),
      lhsVec y j =
        fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z 0 j) y (e 0) +
          fderiv ℝ (fun z ↦ stressEnergyTensor W u0 du0 z 1 j) y (e 1) := by
    intro y
    have hW_inner : fderiv ℝ W (u0 y) (du0 j y) = inner ℝ (gradient W (u0 y)) (du0 j y) := by
      have hgrad := (hW.differentiable (by norm_num) (u0 y)).hasGradientAt
      have h1 := ((hW.differentiable (by norm_num) (u0 y)).hasFDerivAt).unique hgrad.hasFDerivAt
      rw [h1]
      simp
    have hcoord : lhsVec y j =
        inner ℝ (du0 j y) (spatialLaplacian u0 y) - fderiv ℝ W (u0 y) (du0 j y) := by
      rw [hW_inner, real_inner_comm (du0 j y) (gradient W (u0 y)), ← inner_sub_right]
      simp only [lhsVec, toEuclideanLin_apply_eq_mulVec, Matrix.transpose_apply,
        spatialGradMatrix_apply, euclid_inner_eq_sum_fb, e, du0, PiLp.sub_apply, mul_sub,
        Finset.sum_sub_distrib]
    have hdiv_pt := stressEnergyTensor_div_eq W u0 y hu0.contDiffAt
      (hW.differentiable (by norm_num) _) j
    rw [hcoord]
    simpa [Fin.sum_univ_two, spatialLaplacian_def, e, du0] using hdiv_pt.symm
  rw [hlhs_j, hflux_j]
  simp_rw [hlhs_pt]
  exact triangle_div_eq_boundary_flux_coord
    (fun z ↦ stressEnergyTensor W u0 du0 z 0 j) (fun z ↦ stressEnergyTensor W u0 du0 z 1 j)
    (hT_cd 0 j) (hT_cd 1 j) v₀ v₁ v₂ hD

/-- Triple-junction force balance limit `\eqref{eq:forcebalance}` as $R \to \infty$ (Section 7,
lines 112--149): given $W \in C^1$, $u^0 \in C^2$, and a family of non-degenerate triangular
domains $T_R = \mathrm{conv}\{v_0(R), v_1(R), v_2(R)\}$ along which the leading-order profile
equation `\eqref{eq:tjprofile}` holds,
$$(\nabla u^0(y))^\top \big(\Delta u^0(y) - \nabla W(u^0(y))\big) =
  -\frac{J_{u^0}(y)}{m_{TJ} A_W} \dot{p},$$
integrating over $T_R$ via `stressEnergyTensor_tri_divergence` equates $-\frac{1}{m_{TJ} A_W}
\left(\int_{T_R} J_{u^0}(y)\,dy\right)\dot{p}$ to the outward boundary stress flux
$\int_{\partial T_R} T\nu\,dS$. Passing $R \to \infty$ under $\int_{T_R} J_{u^0} \to A_W$ and
$\int_{\partial T_R} T\nu\,dS \to -(\tau_1 + \tau_2 + \tau_3)$ yields
$\dot{p} = m_{TJ} (\tau_1 + \tau_2 + \tau_3)$. -/
theorem force_balance_limit {d : ℕ} {A_W m_TJ : ℝ} (hA : A_W ≠ 0) (hm : m_TJ ≠ 0)
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW : ContDiff ℝ 1 W)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) (hu0 : ContDiff ℝ 2 u0)
    (v₀ v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (p_dot τ₁ τ₂ τ₃ : EuclideanSpace ℝ (Fin 2))
    (hNondeg : ∀ᶠ R in Filter.atTop, triangleSignedArea2 (v₀ R) (v₁ R) (v₂ R) ≠ 0)
    (hProfile : ∀ᶠ R in Filter.atTop, ∀ y ∈ triangleDomain (v₀ R) (v₁ R) (v₂ R),
      (spatialGradMatrix u0 y)ᵀ.toEuclideanLin (spatialLaplacian u0 y - gradient W (u0 y)) =
        -(jacobianDet (spatialGradMatrix u0 y) / (m_TJ * A_W)) • p_dot)
    (hJLim : Filter.Tendsto
      (fun R ↦ ∫ y in triangleDomain (v₀ R) (v₁ R) (v₂ R),
        jacobianDet (spatialGradMatrix u0 y) ∂MeasureTheory.volume)
      Filter.atTop (nhds A_W))
    (hFluxLim : Filter.Tendsto
      (fun R ↦ triangleBoundaryFlux (v₀ R) (v₁ R) (v₂ R)
        (fun y ν ↦ (stressEnergyMatrix W u0 y).toEuclideanLin ν))
      Filter.atTop (nhds (-(τ₁ + τ₂ + τ₃)))) :
    p_dot = m_TJ • (τ₁ + τ₂ + τ₃) := by
  let intJ : ℝ → ℝ := fun R ↦
    ∫ y in triangleDomain (v₀ R) (v₁ R) (v₂ R),
      jacobianDet (spatialGradMatrix u0 y) ∂MeasureTheory.volume
  let intFlux : ℝ → EuclideanSpace ℝ (Fin 2) := fun R ↦
    triangleBoundaryFlux (v₀ R) (v₁ R) (v₂ R)
      (fun y ν ↦ (stressEnergyMatrix W u0 y).toEuclideanLin ν)
  have hBalance : ∀ᶠ R in Filter.atTop,
      (-(1 / (m_TJ * A_W)) * intJ R) • p_dot = intFlux R := by
    filter_upwards [hNondeg, hProfile] with R hD hP
    have hdiv := stressEnergyTensor_tri_divergence W hW u0 hu0 (v₀ R) (v₁ R) (v₂ R) hD
    have hint_lhs :
        (∫ y in triangleDomain (v₀ R) (v₁ R) (v₂ R),
            (spatialGradMatrix u0 y)ᵀ.toEuclideanLin
              (spatialLaplacian u0 y - gradient W (u0 y)) ∂MeasureTheory.volume) =
          ∫ y in triangleDomain (v₀ R) (v₁ R) (v₂ R),
            (-(jacobianDet (spatialGradMatrix u0 y) / (m_TJ * A_W))) • p_dot
            ∂MeasureTheory.volume :=
      MeasureTheory.setIntegral_congr_fun (triangleDomain_measurableSet _ _ _) hP
    have hsmul :
        (∫ y in triangleDomain (v₀ R) (v₁ R) (v₂ R),
            (-(jacobianDet (spatialGradMatrix u0 y) / (m_TJ * A_W))) • p_dot
            ∂MeasureTheory.volume) =
          (-(1 / (m_TJ * A_W)) * intJ R) • p_dot := by
      rw [integral_smul_const]
      congr 1
      have hcoeff :
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
              -(jacobianDet (spatialGradMatrix u0 y) / (m_TJ * A_W))) =
            fun y ↦ (-(1 / (m_TJ * A_W))) * jacobianDet (spatialGradMatrix u0 y) := by
        ext y
        ring
      rw [hcoeff, MeasureTheory.integral_const_mul]
    rw [← hsmul, ← hint_lhs]
    exact hdiv
  have hLhsLim : Filter.Tendsto (fun R ↦ (-(1 / (m_TJ * A_W)) * intJ R) • p_dot)
      Filter.atTop (nhds (-(1 / m_TJ) • p_dot)) := by
    have hcoeff : Filter.Tendsto (fun R ↦ -(1 / (m_TJ * A_W)) * intJ R)
        Filter.atTop (nhds (-(1 / m_TJ))) := by
      have ht := hJLim.const_mul (-(1 / (m_TJ * A_W)))
      have heq : -(1 / (m_TJ * A_W)) * A_W = -(1 / m_TJ) := by field_simp [hm, hA]
      rwa [heq] at ht
    exact hcoeff.smul_const p_dot
  have hRhsLim : Filter.Tendsto (fun R ↦ (-(1 / (m_TJ * A_W)) * intJ R) • p_dot)
      Filter.atTop (nhds (-(τ₁ + τ₂ + τ₃))) :=
    hFluxLim.congr' (hBalance.mono fun _ h ↦ h.symm)
  have hEq : -(1 / m_TJ) • p_dot = -(τ₁ + τ₂ + τ₃) :=
    tendsto_nhds_unique hLhsLim hRhsLim
  have hNeg : (1 / m_TJ) • p_dot = τ₁ + τ₂ + τ₃ := by
    rw [neg_smul] at hEq
    exact neg_inj.mp hEq
  calc
    p_dot = m_TJ • ((1 / m_TJ) • p_dot) := by
      rw [smul_smul, mul_one_div_cancel hm, one_smul]
    _ = m_TJ • (τ₁ + τ₂ + τ₃) := by rw [hNeg]

end Papers.arxiv_2608_00293
