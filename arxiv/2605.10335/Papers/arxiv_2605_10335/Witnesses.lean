module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_10335.Convergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Standing-Hypothesis Non-Vacuity Witnesses and Scalar Non-Commutativity Example

Formalizes non-vacuity witnesses for Theorem 1, Corollary 1, and Corollary 2, together with the
scalar
unbiased-noise non-commutativity example (`proofs.tex:198`), for `arXiv:2605.10335v2`, strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Concrete 3D objective & regularity: `Papers.arxiv_2605_10335.ones3`,
  `Papers.arxiv_2605_10335.coordSum3`, `Papers.arxiv_2605_10335.witness3DObj`,
  `Papers.arxiv_2605_10335.witness3DGrad`, `Papers.arxiv_2605_10335.witness3DTheta0`,
  `Papers.arxiv_2605_10335.isLSmooth_witness3D`,
  `Papers.arxiv_2605_10335.isBoundedBelow_witness3D`,
  `Papers.arxiv_2605_10335.hasBoundedGradient_witness3D`,
  `Papers.arxiv_2605_10335.isDualSmooth_witness3D`,
  `Papers.arxiv_2605_10335.hasBoundedDualGrad_witness3D`.
* Product probability space & cyclic noise process: `Papers.arxiv_2605_10335.uniformFin3`,
  `Papers.arxiv_2605_10335.cyclicMeasure`, `Papers.arxiv_2605_10335.cyclicFiltration`,
  `Papers.arxiv_2605_10335.cyclicNoise`, `Papers.arxiv_2605_10335.witness3DTheta`,
  `Papers.arxiv_2605_10335.witness3DGradProcess`,
  `Papers.arxiv_2605_10335.stochTheta_witness3D`,
  `Papers.arxiv_2605_10335.hasCondLpNoiseBound_witness3D`.
* Non-vacuity witnesses:
  `Papers.arxiv_2605_10335.powerStep_standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2605_10335.vanishing_noise_zero_nonvacuous`,
  `Papers.arxiv_2605_10335.relative_noise_nonvacuous`.
* Scalar unbiased-noise non-commutativity (`proofs.tex:198`):
  `Papers.arxiv_2605_10335.unbiasedAsymmetricRV`,
  `Papers.arxiv_2605_10335.integral_unbiasedAsymmetricRV_eq_zero`,
  `Papers.arxiv_2605_10335.integral_signedPower_unbiasedAsymmetricRV_eq`,
  `Papers.arxiv_2605_10335.integral_signedPower_unbiasedAsymmetricRV_ne_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2605_10335

/-! ### Section 1: Concrete 3D Objective and Regularity Verification -/

/-- The all-ones vector $\mathbf{1}_3 = (1, 1, 1) \in \mathbb{R}^3$. -/
noncomputable def ones3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))

theorem ones3_def : ones3 = WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) := by rfl

@[simp]
theorem ones3_apply (i : Fin 3) : ones3 i = 1 := by rfl

private theorem norm_ones3 : ‖ones3‖ = Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq]
  simp [ones3]

/-- Coordinate sum $S(\boldsymbol{\theta}) = \theta_0 + \theta_1 + \theta_2$. -/
def coordSum3 (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  θ 0 + θ 1 + θ 2

theorem coordSum3_def (θ : EuclideanSpace ℝ (Fin 3)) :
    coordSum3 θ = θ 0 + θ 1 + θ 2 := by rfl

private theorem coordSum3_eq_inner_ones3 (θ : EuclideanSpace ℝ (Fin 3)) :
    coordSum3 θ = ⟪ones3, θ⟫_ℝ := by
  rw [coordSum3, PiLp.inner_apply, Fin.sum_univ_three]
  simp [ones3]

private theorem abs_coordSum3_sub_le (x y : EuclideanSpace ℝ (Fin 3)) :
    |coordSum3 x - coordSum3 y| ≤ Real.sqrt 3 * ‖x - y‖ := by
  have hsub : coordSum3 x - coordSum3 y = ⟪ones3, x - y⟫_ℝ := by
    rw [inner_sub_right, ← coordSum3_eq_inner_ones3, ← coordSum3_eq_inner_ones3]
  rw [hsub, ← Real.norm_eq_abs]
  simpa [norm_ones3] using abs_real_inner_le_norm ones3 (x - y)

/-- Concrete 3D objective
$f(\boldsymbol{\theta}) = \sqrt{(\theta_0 + \theta_1 + \theta_2)^2 + 1}$. -/
noncomputable def witness3DObj (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((coordSum3 θ) ^ 2 + 1)

theorem witness3DObj_def (θ : EuclideanSpace ℝ (Fin 3)) :
    witness3DObj θ = Real.sqrt ((coordSum3 θ) ^ 2 + 1) := by rfl

/-- Gradient $\nabla f(\boldsymbol{\theta}) =
\frac{S(\boldsymbol{\theta})}{\sqrt{S(\boldsymbol{\theta})^2 + 1}} \mathbf{1}_3$. -/
noncomputable def witness3DGrad (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (coordSum3 θ / Real.sqrt ((coordSum3 θ) ^ 2 + 1)) • ones3

theorem witness3DGrad_def (θ : EuclideanSpace ℝ (Fin 3)) :
    witness3DGrad θ =
      (coordSum3 θ / Real.sqrt ((coordSum3 θ) ^ 2 + 1)) • ones3 := by rfl

/-- Initial parameter $\boldsymbol{\theta}_0 = (1, 0, 0) \in \mathbb{R}^3$
(so $S(\boldsymbol{\theta}_0) = 1$). -/
noncomputable def witness3DTheta0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

theorem witness3DTheta0_def : witness3DTheta0 = WithLp.toLp 2 ![1, 0, 0] := by rfl

@[simp]
theorem coordSum3_witness3DTheta0 : coordSum3 witness3DTheta0 = 1 := by
  simp [coordSum3, witness3DTheta0]

private theorem scalarPhi_hasDerivAt (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1)) (s / Real.sqrt (s ^ 2 + 1)) s := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hinner : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * s) s := by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      have hmul := (hasDerivAt_id' s).mul (hasDerivAt_id' s)
      have hfun : (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ u * u := funext sq
      rw [hfun]
      convert hmul using 1
      ring
    exact hpow.add_const (1 : ℝ)
  have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1))
      (1 / (2 * Real.sqrt (s ^ 2 + 1)) * (2 * s)) s :=
    (Real.hasDerivAt_sqrt hpos.ne').comp s hinner
  convert hsq using 1
  field_simp

private theorem scalarPhiDeriv_hasDerivAt (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u / Real.sqrt (u ^ 2 + 1))
      (1 / (Real.sqrt (s ^ 2 + 1) * (s ^ 2 + 1))) s := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt (u ^ 2 + 1))
      ((1 * Real.sqrt (s ^ 2 + 1) - s * (s / Real.sqrt (s ^ 2 + 1))) /
        Real.sqrt (s ^ 2 + 1) ^ 2) s :=
    (hasDerivAt_id' s).div (scalarPhi_hasDerivAt s) hsqrt_pos.ne'
  convert hdiv using 1
  have hsq : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hpos.le
  field_simp [hsqrt_pos.ne', hpos.ne']
  rw [hsq]
  ring

private theorem scalarPhiDeriv_lipschitz (a b : ℝ) :
    |a / Real.sqrt (a ^ 2 + 1) - b / Real.sqrt (b ^ 2 + 1)| ≤ |a - b| := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖1 / (Real.sqrt (x ^ 2 + 1) * (x ^ 2 + 1))‖ ≤ (1 : ℝ) := by
    intro x _
    have hx1 : (1 : ℝ) ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg x]
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (x ^ 2 + 1) := by
      simpa using Real.sqrt_le_sqrt hx1
    have hprod : (1 : ℝ) ≤ Real.sqrt (x ^ 2 + 1) * (x ^ 2 + 1) := by nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hprod (by positivity)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (scalarPhiDeriv_hasDerivAt x).hasDerivWithinAt) hbound convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hmv

private theorem abs_scalarPhiDeriv_lt_one (s : ℝ) :
    |s / Real.sqrt (s ^ 2 + 1)| < 1 := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)

private theorem continuous_scalarPhiDeriv :
    Continuous (fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + 1)) :=
  continuous_id.div (((continuous_pow 2).add continuous_const).sqrt)
    fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- `witness3DObj` is Euclidean $L_2$-smooth with $L_2 = 3$. -/
theorem isLSmooth_witness3D :
    IsLSmooth 3 witness3DObj witness3DGrad := by
  rw [isLSmooth_iff]
  refine ⟨by norm_num, ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hlin : HasFDerivAt coordSum3 (innerSL ℝ ones3) x := by
      have heq : coordSum3 = fun θ ↦ innerSL ℝ ones3 θ := funext coordSum3_eq_inner_ones3
      rw [heq]
      exact (innerSL ℝ ones3).hasFDerivAt
    have hcomp : HasFDerivAt witness3DObj
        ((coordSum3 x / Real.sqrt (coordSum3 x ^ 2 + 1)) • innerSL ℝ ones3) x :=
      (scalarPhi_hasDerivAt (coordSum3 x)).comp_hasFDerivAt x hlin
    have hderiv_eq : innerSL ℝ (witness3DGrad x) =
        (coordSum3 x / Real.sqrt (coordSum3 x ^ 2 + 1)) • innerSL ℝ ones3 := by
      ext v
      simp [witness3DGrad]
    rwa [hderiv_eq]
  · rw [witness3DGrad, witness3DGrad, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_ones3]
    calc
      |coordSum3 x / Real.sqrt (coordSum3 x ^ 2 + 1) -
          coordSum3 y / Real.sqrt (coordSum3 y ^ 2 + 1)| * Real.sqrt 3
          ≤ |coordSum3 x - coordSum3 y| * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_right (scalarPhiDeriv_lipschitz _ _) (Real.sqrt_nonneg 3)
      _ ≤ (Real.sqrt 3 * ‖x - y‖) * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_right (abs_coordSum3_sub_le x y) (Real.sqrt_nonneg 3)
      _ = (Real.sqrt 3 * Real.sqrt 3) * ‖x - y‖ := by ring
      _ = 3 * ‖x - y‖ := by rw [Real.mul_self_sqrt (by norm_num)]

/-- `witness3DObj` is bounded below by $f^* = 1$. -/
theorem isBoundedBelow_witness3D :
    IsBoundedBelow 1 witness3DObj := by
  rw [isBoundedBelow_iff]
  intro θ
  rw [witness3DObj]
  have h1 : (1 : ℝ) ≤ coordSum3 θ ^ 2 + 1 := by nlinarith [sq_nonneg (coordSum3 θ)]
  simpa using Real.sqrt_le_sqrt h1

/-- `witness3DGrad` is Euclidean norm-bounded by $G_2 = \sqrt{3}$. -/
theorem hasBoundedGradient_witness3D :
    HasBoundedGradient (Real.sqrt 3) witness3DGrad := by
  rw [hasBoundedGradient_iff]
  refine ⟨Real.sqrt_pos.mpr (by norm_num), fun θ ↦ ?_⟩
  rw [witness3DGrad, norm_smul, Real.norm_eq_abs, norm_ones3]
  have hlt : |coordSum3 θ / Real.sqrt (coordSum3 θ ^ 2 + 1)| ≤ 1 :=
    (abs_scalarPhiDeriv_lt_one (coordSum3 θ)).le
  simpa using mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg 3)

/-- `witness3DObj` satisfies dual-pair smoothness (`IsDualSmooth`) for every $\beta \in (0, 1]$
with converted constant $L_p = 3^{(1-\beta)/(1+\beta)} \cdot 3$. -/
theorem isDualSmooth_witness3D {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsDualSmooth β ((3 : ℝ) ^ ((1 - β) / (1 + β)) * 3) witness3DObj witness3DGrad :=
  isDualSmooth_of_isLSmooth (by decide) hβ0 hβ1 isLSmooth_witness3D

/-- `witness3DGrad` satisfies the native bounded-gradient condition (`HasBoundedDualGrad`) for
every $\beta \in (0, 1]$ with converted constant $G = 3^{1/(1+\beta) - 1/2} \sqrt{3}$. -/
theorem hasBoundedDualGrad_witness3D {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasBoundedDualGrad β ((3 : ℝ) ^ (1 / (1 + β) - 1 / 2) * Real.sqrt 3) witness3DGrad :=
  hasBoundedDualGrad_of_hasBoundedGradient (by decide) hβ0 hβ1 hasBoundedGradient_witness3D

/-- The initial parameter $\boldsymbol{\theta}_0 = (1, 0, 0)$ has nonzero gradient. -/
theorem witness3DGrad_witness3DTheta0_ne_zero :
    witness3DGrad witness3DTheta0 ≠ 0 := by
  intro h0
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  simp only [witness3DGrad, PiLp.smul_apply, coordSum3_witness3DTheta0, ones3_apply,
    PiLp.zero_apply, smul_eq_mul, mul_one] at hcoord
  have hpos : 0 < (1 : ℝ) / Real.sqrt ((1 : ℝ) ^ 2 + 1) := by positivity
  exact hpos.ne' hcoord

/-! ### Section 2: Product Probability Space and Adapted Cyclic Noise Process -/

/-- Uniform probability measure on `Fin 3`. -/
noncomputable def uniformFin3 : Measure (Fin 3) :=
  (3 : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformFin3_def : uniformFin3 = (3 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

instance instIsProbabilityMeasureUniformFin3 : IsProbabilityMeasure uniformFin3 := by
  constructor
  simp [uniformFin3, Measure.count_univ, ENNReal.inv_mul_cancel]

/-- Product probability space
$(\Omega, \mu) = ((\mathrm{Fin}\ 3)^{\mathbb{N}}, \mathrm{Unif}^{\otimes \mathbb{N}})$. -/
noncomputable def cyclicMeasure : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformFin3)

theorem cyclicMeasure_def :
    cyclicMeasure = Measure.infinitePi (fun _ : ℕ ↦ uniformFin3) := by rfl

instance instIsProbabilityMeasureCyclicMeasure : IsProbabilityMeasure cyclicMeasure := by
  dsimp [cyclicMeasure]
  infer_instance

/-- Natural filtration $\mathcal{F}_s = \sigma(\omega_0, \dots, \omega_s)$
on $\mathbb{N} \to \mathrm{Fin}\ 3$. -/
@[instance_reducible]
def cyclicFiltration (s : ℕ) : MeasurableSpace (ℕ → Fin 3) :=
  MeasurableSpace.comap
    ((Set.Iic s).domRestrict : (ℕ → Fin 3) → (Set.Iic s → Fin 3)) inferInstance

theorem cyclicFiltration_le (s : ℕ) :
    cyclicFiltration s ≤ (inferInstance : MeasurableSpace (ℕ → Fin 3)) :=
  (Measurable.of_eval fun i : Set.Iic s ↦ measurable_pi_apply i.1).comap_le

theorem cyclicFiltration_mono {s r : ℕ} (hsr : s ≤ r) :
    cyclicFiltration s ≤ cyclicFiltration r := by
  let proj : (Set.Iic r → Fin 3) → (Set.Iic s → Fin 3) :=
    fun g i ↦ g ⟨i.1, le_trans i.2 hsr⟩
  have hcomp :
      ((Set.Iic s).domRestrict : (ℕ → Fin 3) → (Set.Iic s → Fin 3)) =
        proj ∘ ((Set.Iic r).domRestrict : (ℕ → Fin 3) → (Set.Iic r → Fin 3)) := rfl
  rw [cyclicFiltration, cyclicFiltration, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun i : Set.Iic s ↦
      measurable_pi_apply (⟨i.1, le_trans i.2 hsr⟩ : Set.Iic r)).comap_le

private theorem measurable_eval_cyclicFiltration {s k : ℕ} (hks : k ≤ s) :
    Measurable[cyclicFiltration s] (fun ω : ℕ → Fin 3 ↦ ω k) := by
  have heq : (fun ω : ℕ → Fin 3 ↦ ω k) =
      (fun g : Set.Iic s → Fin 3 ↦ g ⟨k, hks⟩) ∘ (Set.Iic s).domRestrict := rfl
  rw [heq]
  exact (measurable_pi_apply (⟨k, hks⟩ : Set.Iic s)).comp (Measurable.of_comap_le le_rfl)

private theorem indep_eval_cyclicFiltration {t : ℕ} (ht : 1 ≤ t) :
    Indep ((inferInstance : MeasurableSpace (Fin 3)).comap (fun ω : ℕ → Fin 3 ↦ ω t))
      (cyclicFiltration (t - 1)) cyclicMeasure := by
  have hdisj : Disjoint (Set.Iic (t - 1)) ({t} : Set ℕ) := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_Iic]
    omega
  have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ uniformFin3) hdisj).symm
  have hind' : IndepFun (fun ω : ℕ → Fin 3 ↦ ω t)
      ((Set.Iic (t - 1)).domRestrict : (ℕ → Fin 3) → (Set.Iic (t - 1) → Fin 3))
      cyclicMeasure :=
    hind.comp (measurable_pi_apply (⟨t, rfl⟩ : ({t} : Set ℕ))) measurable_id
  exact (IndepFun_iff_Indep _ _ _).mp hind'

private theorem integral_uniformFin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 3 → E) :
    ∫ k : Fin 3, f k ∂uniformFin3 = (3 : ℝ)⁻¹ • ∑ k : Fin 3, f k := by
  rw [integral_fintype (Integrable.of_finite), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hreal : uniformFin3.real {k} = (3 : ℝ)⁻¹ := by
    simp [Measure.real, uniformFin3]
  rw [hreal]

/-- Cyclic zero-mean asymmetric noise vectors in $\mathbb{R}^3$:
$(2R, -R, -R)$, $(-R, 2R, -R)$, $(-R, -R, 2R)$. -/
noncomputable def cyclicNoise (R : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![2 * R, -R, -R]
  | 1 => WithLp.toLp 2 ![-R, 2 * R, -R]
  | 2 => WithLp.toLp 2 ![-R, -R, 2 * R]

private theorem sum_cyclicNoise (R : ℝ) :
    ∑ k : Fin 3, cyclicNoise R k = 0 := by
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [cyclicNoise] <;> ring

private theorem norm_cyclicNoise_sq (R : ℝ) (k : Fin 3) :
    ‖cyclicNoise R k‖ ^ 2 = 6 * R ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases k <;> simp [cyclicNoise, Real.norm_eq_abs, mul_pow, sq_abs] <;> ring

private theorem cyclicNoise_zero (k : Fin 3) :
    cyclicNoise 0 k = 0 := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [cyclicNoise]

private noncomputable def witness3DGenState
    (noiseFn : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3)) (γ β : ℝ) (eta : ℕ → ℝ) :
    ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0, _ => (witness3DTheta0, 0)
  | t + 1, ω =>
      let st := witness3DGenState noiseFn γ β eta t ω
      let g := witness3DGrad st.1 + noiseFn (coordSum3 st.1) (ω (t + 1))
      powerStepStep γ β 0 (eta (t + 1)) st g

private noncomputable def witness3DGenGradProcess
    (noiseFn : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3)) (γ β : ℝ) (eta : ℕ → ℝ)
    (t : ℕ) (ω : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  let θ := (witness3DGenState noiseFn γ β eta (t - 1) ω).1
  witness3DGrad θ + noiseFn (coordSum3 θ) (ω t)

private theorem powerStepRollout_witness3DGen
    (noiseFn : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3)) (γ β : ℝ) (eta : ℕ → ℝ)
    (t : ℕ) (ω : ℕ → Fin 3) :
    powerStepRollout γ β 0 eta (fun s ↦ witness3DGenGradProcess noiseFn γ β eta s ω)
        witness3DTheta0 t =
      witness3DGenState noiseFn γ β eta t ω := by
  induction t with
  | zero => simp [witness3DGenState]
  | succ t ih =>
      rw [powerStepRollout_succ, ih]
      rfl

private theorem measurable_scalarSignedPower (β : ℝ) :
    Measurable (scalarSignedPower β) := by
  have heq : scalarSignedPower β = fun x : ℝ ↦ x.sign * |x| ^ β :=
    funext (scalarSignedPower_def β)
  rw [heq]
  have hsign : Measurable (Real.sign : ℝ → ℝ) := by
    have hs : (Real.sign : ℝ → ℝ) = fun x ↦ if x < 0 then -1 else if 0 < x then 1 else 0 :=
      funext fun _ ↦ rfl
    rw [hs]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  have hrpow : Measurable (fun x : ℝ ↦ |x| ^ β) := by
    rcases le_or_gt 0 β with hβ | hβ
    · exact ((Real.continuous_rpow_const hβ).comp continuous_abs).measurable
    · have hinv : (fun x : ℝ ↦ |x| ^ β) = fun x : ℝ ↦ (|x| ^ (-β))⁻¹ := funext fun x ↦ by
        rw [Real.rpow_neg (abs_nonneg x), inv_inv]
      rw [hinv]
      exact ((Real.continuous_rpow_const (by linarith)).comp continuous_abs).measurable.inv
  exact hsign.mul hrpow

private theorem measurable_witness3DGenState_coord
    (noiseFn : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hnoise : ∀ k : Fin 3, Continuous (fun s : ℝ ↦ noiseFn s k))
    (γ β : ℝ) (eta : ℕ → ℝ) (t : ℕ) :
    (∀ i : Fin 3, Measurable[cyclicFiltration t]
        (fun ω ↦ (witness3DGenState noiseFn γ β eta t ω).1 i)) ∧
      (∀ i : Fin 3, Measurable[cyclicFiltration t]
        (fun ω ↦ (witness3DGenState noiseFn γ β eta t ω).2 i)) := by
  induction t with
  | zero => exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ t ih =>
      have hθ : ∀ j : Fin 3, Measurable[cyclicFiltration (t + 1)]
          (fun ω ↦ (witness3DGenState noiseFn γ β eta t ω).1 j) :=
        fun j ↦ (ih.1 j).mono (cyclicFiltration_mono (Nat.le_succ t)) le_rfl
      have hm : ∀ j : Fin 3, Measurable[cyclicFiltration (t + 1)]
          (fun ω ↦ (witness3DGenState noiseFn γ β eta t ω).2 j) :=
        fun j ↦ (ih.2 j).mono (cyclicFiltration_mono (Nat.le_succ t)) le_rfl
      have hsum : Measurable[cyclicFiltration (t + 1)]
          (fun ω ↦ coordSum3 (witness3DGenState noiseFn γ β eta t ω).1) :=
        ((hθ 0).add (hθ 1)).add (hθ 2)
      have hgrad_i : ∀ i : Fin 3, Measurable[cyclicFiltration (t + 1)]
          (fun ω ↦ witness3DGrad (witness3DGenState noiseFn γ β eta t ω).1 i) := fun i ↦ by
        have heq : (fun ω ↦ witness3DGrad (witness3DGenState noiseFn γ β eta t ω).1 i) =
            fun ω ↦ coordSum3 (witness3DGenState noiseFn γ β eta t ω).1 /
              Real.sqrt (coordSum3 (witness3DGenState noiseFn γ β eta t ω).1 ^ 2 + 1) := by
          ext ω
          simp [witness3DGrad]
        rw [heq]
        exact continuous_scalarPhiDeriv.measurable.comp hsum
      have hnoise_c : ∀ i : Fin 3, Measurable[cyclicFiltration (t + 1)]
          (fun ω ↦ noiseFn (coordSum3 (witness3DGenState noiseFn γ β eta t ω).1)
            (ω (t + 1)) i) := fun i ↦ by
        have heq :
            (fun ω ↦ noiseFn (coordSum3 (witness3DGenState noiseFn γ β eta t ω).1)
              (ω (t + 1)) i) =
              fun ω ↦ ∑ k : Fin 3, if ω (t + 1) = k then
                noiseFn (coordSum3 (witness3DGenState noiseFn γ β eta t ω).1) k i else 0 := by
          ext ω
          simp
        rw [heq]
        refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite ?_ ?_ measurable_const
        · exact (measurableSet_singleton k).preimage (measurable_eval_cyclicFiltration le_rfl)
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
            (hnoise k)).measurable.comp hsum
      have hm_next : ∀ i : Fin 3, Measurable[cyclicFiltration (t + 1)]
          (fun ω ↦ (witness3DGenState noiseFn γ β eta (t + 1) ω).2 i) := fun i ↦ by
        have heq : (fun ω ↦ (witness3DGenState noiseFn γ β eta (t + 1) ω).2 i) =
            fun ω ↦ γ * (witness3DGenState noiseFn γ β eta t ω).2 i +
              (witness3DGrad (witness3DGenState noiseFn γ β eta t ω).1 i +
                noiseFn (coordSum3 (witness3DGenState noiseFn γ β eta t ω).1)
                  (ω (t + 1)) i) := by
          ext ω
          simp [witness3DGenState]
        rw [heq]
        exact ((hm i).const_mul γ).add ((hgrad_i i).add (hnoise_c i))
      have hθ_next : ∀ i : Fin 3, Measurable[cyclicFiltration (t + 1)]
          (fun ω ↦ (witness3DGenState noiseFn γ β eta (t + 1) ω).1 i) := fun i ↦ by
        have heq : (fun ω ↦ (witness3DGenState noiseFn γ β eta (t + 1) ω).1 i) =
            fun ω ↦ (witness3DGenState noiseFn γ β eta t ω).1 i -
              eta (t + 1) * scalarSignedPower β
                ((witness3DGenState noiseFn γ β eta (t + 1) ω).2 i) := by
          ext ω
          simp [witness3DGenState, signedPower_apply]
        rw [heq]
        exact (hθ i).sub (((measurable_scalarSignedPower β).comp (hm_next i)).const_mul _)
      exact ⟨hθ_next, hm_next⟩

private theorem stronglyMeasurable_witness3DGenGrad_theta
    (noiseFn : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hnoise : ∀ k : Fin 3, Continuous (fun s : ℝ ↦ noiseFn s k))
    (γ β : ℝ) (eta : ℕ → ℝ) (t : ℕ) :
    StronglyMeasurable[cyclicFiltration (t - 1)]
      (fun ω ↦ witness3DGrad (witness3DGenState noiseFn γ β eta (t - 1) ω).1) := by
  have hθ := (measurable_witness3DGenState_coord noiseFn hnoise γ β eta (t - 1)).1
  have hsum : Measurable[cyclicFiltration (t - 1)]
      (fun ω ↦ coordSum3 (witness3DGenState noiseFn γ β eta (t - 1) ω).1) :=
    ((hθ 0).add (hθ 1)).add (hθ 2)
  have heq : (fun ω ↦ witness3DGrad (witness3DGenState noiseFn γ β eta (t - 1) ω).1) =
      (fun s : ℝ ↦ (s / Real.sqrt (s ^ 2 + 1)) • ones3) ∘
        fun ω ↦ coordSum3 (witness3DGenState noiseFn γ β eta (t - 1) ω).1 := by
    ext ω
    simp [witness3DGrad]
  rw [heq]
  exact (continuous_scalarPhiDeriv.smul continuous_const).comp_stronglyMeasurable
    hsum.stronglyMeasurable

private theorem continuous_prod_of_fin3
    (noiseFn : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hnoise : ∀ k : Fin 3, Continuous (fun s : ℝ ↦ noiseFn s k)) :
    Continuous (fun p : ℝ × Fin 3 ↦ noiseFn p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨s₀, k⟩
  have hmem : {p : ℝ × Fin 3 | p.2 = k} ∈ 𝓝 (s₀, k) :=
    (continuous_snd.isOpen_preimage {k} (isOpen_discrete _)).mem_nhds rfl
  exact ((hnoise k).continuousAt.comp continuousAt_fst).congr
    (Filter.Eventually.mono hmem fun p hp ↦ congrArg (noiseFn p.1) hp.symm)

private theorem stronglyMeasurable_witness3DGenGradProcess
    (noiseFn : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hnoise : ∀ k : Fin 3, Continuous (fun s : ℝ ↦ noiseFn s k))
    (γ β : ℝ) (eta : ℕ → ℝ) (t : ℕ) :
    StronglyMeasurable[cyclicFiltration t] (witness3DGenGradProcess noiseFn γ β eta t) := by
  have hprev : StronglyMeasurable[cyclicFiltration t]
      (fun ω ↦ witness3DGrad (witness3DGenState noiseFn γ β eta (t - 1) ω).1) :=
    (stronglyMeasurable_witness3DGenGrad_theta noiseFn hnoise γ β eta t).mono
      (cyclicFiltration_mono (Nat.sub_le t 1))
  have hθ := (measurable_witness3DGenState_coord noiseFn hnoise γ β eta (t - 1)).1
  have hsum : Measurable[cyclicFiltration t]
      (fun ω ↦ coordSum3 (witness3DGenState noiseFn γ β eta (t - 1) ω).1) :=
    (((hθ 0).add (hθ 1)).add (hθ 2)).mono (cyclicFiltration_mono (Nat.sub_le t 1)) le_rfl
  have hpair : Measurable[cyclicFiltration t]
      (fun ω ↦ (coordSum3 (witness3DGenState noiseFn γ β eta (t - 1) ω).1, ω t)) :=
    hsum.prodMk (measurable_eval_cyclicFiltration le_rfl)
  have hnoise_sm : StronglyMeasurable[cyclicFiltration t]
      (fun ω ↦ noiseFn (coordSum3 (witness3DGenState noiseFn γ β eta (t - 1) ω).1) (ω t)) :=
    (continuous_prod_of_fin3 noiseFn hnoise).comp_stronglyMeasurable hpair.stronglyMeasurable
  exact hprev.add hnoise_sm

/-- Sample-path parameter trajectory for the 3D stochastic PowerStep process. -/
noncomputable def witness3DTheta (γ β R : ℝ) (eta : ℕ → ℝ) (t : ℕ) (ω : ℕ → Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  (witness3DGenState (fun _ k ↦ cyclicNoise R k) γ β eta t ω).1

/-- Adapted stochastic gradient oracle $\mathbf{g}_t(\omega) =
\nabla f(\boldsymbol{\theta}_{t-1}(\omega)) + \boldsymbol{\zeta}_R(\omega_t)$. -/
noncomputable def witness3DGradProcess (γ β R : ℝ) (eta : ℕ → ℝ)
    (t : ℕ) (ω : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  witness3DGrad (witness3DTheta γ β R eta (t - 1) ω) + cyclicNoise R (ω t)

theorem witness3DGradProcess_def (γ β R : ℝ) (eta : ℕ → ℝ) (t : ℕ) (ω : ℕ → Fin 3) :
    witness3DGradProcess γ β R eta t ω =
      witness3DGrad (witness3DTheta γ β R eta (t - 1) ω) + cyclicNoise R (ω t) := by
  rfl

/-- The canonical PowerStep rollout `stochTheta` coincides pointwise with
`witness3DTheta`. -/
theorem stochTheta_witness3D (γ β R : ℝ) (eta : ℕ → ℝ) (t : ℕ) (ω : ℕ → Fin 3) :
    stochTheta γ β eta (witness3DGradProcess γ β R eta) witness3DTheta0 t ω =
      witness3DTheta γ β R eta t ω := by
  rw [stochTheta_def]
  exact congrArg Prod.fst
    (powerStepRollout_witness3DGen (fun _ k ↦ cyclicNoise R k) γ β eta t ω)

private theorem gradNoise_witness3D (γ β R : ℝ) (eta : ℕ → ℝ) (t : ℕ) (ω : ℕ → Fin 3) :
    gradNoise γ β eta witness3DGrad (witness3DGradProcess γ β R eta) witness3DTheta0 t ω =
      cyclicNoise R (ω t) := by
  rw [gradNoise_def, stochTheta_witness3D, witness3DGradProcess, add_sub_cancel_left]

/-- The cyclic gradient noise has zero conditional mean given $\mathcal{F}_{t-1}$. -/
theorem condExp_gradNoise_witness3D_eq_zero (γ β R : ℝ) (eta : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    cyclicMeasure[gradNoise γ β eta witness3DGrad (witness3DGradProcess γ β R eta)
        witness3DTheta0 t | cyclicFiltration (t - 1)] =ᵐ[cyclicMeasure] 0 := by
  have heq : gradNoise γ β eta witness3DGrad (witness3DGradProcess γ β R eta)
      witness3DTheta0 t = fun ω ↦ cyclicNoise R (ω t) :=
    funext (gradNoise_witness3D γ β R eta t)
  rw [heq]
  let f : ℝ × Fin 3 → EuclideanSpace ℝ (Fin 3) := fun p ↦ cyclicNoise R p.2
  have hf_sm : StronglyMeasurable f :=
    ((continuous_of_discreteTopology (f := cyclicNoise R)).comp
      continuous_snd).stronglyMeasurable
  have hf_int : Integrable (fun ω : ℕ → Fin 3 ↦ f ((0 : ℝ), ω t)) cyclicMeasure := by
    refine Integrable.of_bound
      ((continuous_of_discreteTopology (f := cyclicNoise R)).comp_stronglyMeasurable
        (measurable_pi_apply t).stronglyMeasurable).aestronglyMeasurable
      (Real.sqrt 6 * |R|) ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hsq : ‖cyclicNoise R (ω t)‖ ^ 2 ≤ (Real.sqrt 6 * |R|) ^ 2 := by
      rw [norm_cyclicNoise_sq, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    nlinarith [norm_nonneg (cyclicNoise R (ω t)),
      mul_nonneg (Real.sqrt_nonneg 6) (abs_nonneg R)]
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (μ := cyclicMeasure) (cyclicFiltration_le (t - 1)) measurable_const
    (measurable_pi_apply t) (indep_eval_cyclicFiltration ht) hf_sm hf_int
  have hmap : cyclicMeasure.map (fun ω : ℕ → Fin 3 ↦ ω t) = uniformFin3 :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformFin3) t
  filter_upwards [hcond] with ω hω
  change cyclicMeasure[fun ω' ↦ f ((0 : ℝ), ω' t) | cyclicFiltration (t - 1)] ω = 0
  rw [hω, hmap]
  dsimp [f]
  rw [integral_uniformFin3, sum_cyclicNoise, smul_zero]

/-- Assumption 2 (`HasCondLpNoiseBound`) holds on `(ℕ → Fin 3, cyclicMeasure)` with respect to
`cyclicFiltration` for any $\gamma \in \mathbb{R}$, $\beta \in (0, 1]$, $R \ge 0$, and step
schedule $\eta$, with $\sigma = 3^{1/(1+\beta) - 1/2} \sqrt{6} R$. -/
theorem hasCondLpNoiseBound_witness3D (γ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (eta : ℕ → ℝ) :
    HasCondLpNoiseBound cyclicMeasure cyclicFiltration
      ((3 : ℝ) ^ (1 / (1 + β) - 1 / 2) * (Real.sqrt 6 * R)) γ β eta
      witness3DGrad (witness3DGradProcess γ β R eta) witness3DTheta0 := by
  refine hasCondLpNoiseBound_of_condEuclideanVariance hβ0 hβ1
    isLSmooth_witness3D.continuous_grad (mul_nonneg (Real.sqrt_nonneg 6) hR)
    cyclicFiltration_le fun t _ ↦ ?_
  have hsm : AEStronglyMeasurable (witness3DGradProcess γ β R eta t) cyclicMeasure :=
    ((stronglyMeasurable_witness3DGenGradProcess (fun _ k ↦ cyclicNoise R k)
      (fun _ ↦ continuous_const) γ β eta t).mono (cyclicFiltration_le t)).aestronglyMeasurable
  have hconst :
      (fun ω ↦ ‖gradNoise γ β eta witness3DGrad (witness3DGradProcess γ β R eta)
        witness3DTheta0 t ω‖ ^ 2) = fun _ ↦ (Real.sqrt 6 * R) ^ 2 := by
    ext ω
    rw [gradNoise_witness3D, norm_cyclicNoise_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨hsm, ?_, ?_⟩
  · rw [hconst]
    exact integrable_const _
  · rw [hconst, condExp_const (cyclicFiltration_le (t - 1))]

/-! ### Section 3: Non-Vacuity Witnesses for Theorem 1, Corollary 1, and Corollary 2 -/

private noncomputable def witnessEta : ℕ → ℝ :=
  fun _ ↦ (1 : ℝ) / Real.sqrt (4 : ℝ)

private noncomputable def witnessLp (β : ℝ) : ℝ :=
  (3 : ℝ) ^ ((1 - β) / (1 + β)) * 3

private noncomputable def witnessG (β : ℝ) : ℝ :=
  (3 : ℝ) ^ (1 / (1 + β) - 1 / 2) * Real.sqrt 3

/-- **Standing-hypothesis non-vacuity for Theorem 1**:
all hypotheses of `finite_horizon_stationarity_bound` hold simultaneously on a genuine 3D
stochastic PowerStep instance with nonzero momentum ($\gamma = 1/2$), $\beta = 1/2$, $c = 1$,
$T = 4$, $R = 1$, $\sigma > 0$, nonzero initial gradient, and strictly positive noise moment. -/
theorem powerStep_standing_hypotheses_nonvacuous :
    ∃ (L_p fStar G σ γ β c : ℝ) (T : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (theta0 : EuclideanSpace ℝ (Fin 3))
      (grad : ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 3)),
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < c ∧ 1 ≤ T ∧ 0 < σ ∧
      IsDualSmooth β L_p f gradF ∧
      IsBoundedBelow fStar f ∧
      HasBoundedDualGrad β G gradF ∧
      HasCondLpNoiseBound cyclicMeasure cyclicFiltration σ γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 ∧
      gradF theta0 ≠ 0 ∧
      0 < ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 1 ω) ^ (1 + β)
        ∂cyclicMeasure := by
  let σ : ℝ := (3 : ℝ) ^ (1 / (1 + (1 / 2 : ℝ)) - 1 / 2) * (Real.sqrt 6 * 1)
  let grad := witness3DGradProcess (1 / 2) (1 / 2) 1 witnessEta
  have hcond : HasCondLpNoiseBound cyclicMeasure cyclicFiltration σ (1 / 2) (1 / 2) witnessEta
      witness3DGrad grad witness3DTheta0 :=
    hasCondLpNoiseBound_witness3D (1 / 2) (by norm_num) (by norm_num) zero_le_one witnessEta
  refine ⟨witnessLp (1 / 2), 1, witnessG (1 / 2), σ, 1 / 2, 1 / 2, 1, 4, witness3DObj,
    witness3DGrad, witness3DTheta0, grad, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by decide, by positivity,
    isDualSmooth_witness3D (by norm_num) (by norm_num), isBoundedBelow_witness3D,
    hasBoundedDualGrad_witness3D (by norm_num) (by norm_num), hcond,
    witness3DGrad_witness3DTheta0_ne_zero, ?_⟩
  have hnoise_pos : ∀ ω : ℕ → Fin 3,
      (Real.sqrt 6) ^ (1 + (1 / 2 : ℝ)) ≤ Convex.lpNorm (ENNReal.ofReal (1 + (1 / 2 : ℝ)))
        (gradNoise (1 / 2) (1 / 2) witnessEta witness3DGrad grad witness3DTheta0 1 ω) ^
          (1 + (1 / 2 : ℝ)) := by
    intro ω
    rw [gradNoise_witness3D]
    have hnorm : Real.sqrt 6 = ‖cyclicNoise 1 (ω 1)‖ := by
      have hsq : ‖cyclicNoise 1 (ω 1)‖ ^ 2 = (Real.sqrt 6) ^ 2 := by
        rw [norm_cyclicNoise_sq, Real.sq_sqrt (by norm_num)]
        ring
      nlinarith [norm_nonneg (cyclicNoise 1 (ω 1)), Real.sqrt_nonneg 6]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg 6)
      (hnorm ▸ norm_le_lpNorm_one_add_beta (by norm_num) (by norm_num) _) (by norm_num)
  have hint_noise := hcond.integrable_gradNoise_lpNorm_rpow (t := 1) le_rfl
  have hmono :=
    integral_mono (integrable_const ((Real.sqrt 6) ^ (1 + (1 / 2 : ℝ)))) hint_noise hnoise_pos
  have hconst_pos :
      0 < ∫ _ : ℕ → Fin 3, (Real.sqrt 6) ^ (1 + (1 / 2 : ℝ)) ∂cyclicMeasure := by
    rw [integral_const, probReal_univ, one_smul]
    positivity
  exact hconst_pos.trans_le hmono

/-- **Non-vacuity witness for Corollary 1**:
all hypotheses of `vanishing_noise_zero_rate` ($\sigma = 0$, deterministic gradient oracle,
nonzero momentum $\gamma = 1/2$, $\beta = 1/2$, $c = 1$, $T = 4$) hold simultaneously with
nonzero initial gradient. -/
theorem vanishing_noise_zero_nonvacuous :
    ∃ (L_p fStar G γ β c : ℝ) (T : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (theta0 : EuclideanSpace ℝ (Fin 3))
      (grad : ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 3)),
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < c ∧ 1 ≤ T ∧
      IsDualSmooth β L_p f gradF ∧
      IsBoundedBelow fStar f ∧
      HasBoundedDualGrad β G gradF ∧
      HasCondLpNoiseBound cyclicMeasure cyclicFiltration 0 γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 ∧
      (∀ t ω, grad t ω = gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
        grad theta0 (t - 1) ω)) ∧
      gradF theta0 ≠ 0 := by
  let grad := witness3DGradProcess (1 / 2) (1 / 2) 0 witnessEta
  have hcond : HasCondLpNoiseBound cyclicMeasure cyclicFiltration 0 (1 / 2) (1 / 2) witnessEta
      witness3DGrad grad witness3DTheta0 := by
    simpa only [mul_zero] using
      hasCondLpNoiseBound_witness3D (1 / 2) (by norm_num) (by norm_num) le_rfl witnessEta
  refine ⟨witnessLp (1 / 2), 1, witnessG (1 / 2), 1 / 2, 1 / 2, 1, 4, witness3DObj,
    witness3DGrad, witness3DTheta0, grad, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by decide, isDualSmooth_witness3D (by norm_num) (by norm_num),
    isBoundedBelow_witness3D, hasBoundedDualGrad_witness3D (by norm_num) (by norm_num), hcond,
    ?_, witness3DGrad_witness3DTheta0_ne_zero⟩
  intro t ω
  dsimp [grad]
  rw [witness3DGradProcess_def, cyclicNoise_zero, add_zero]
  exact congrArg witness3DGrad (stochTheta_witness3D (1 / 2) (1 / 2) 0 witnessEta (t - 1) ω).symm

private noncomputable def relNoiseFn (ρ : ℝ) (s : ℝ) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  ((if k = 0 then ρ else -ρ) * (s / Real.sqrt (s ^ 2 + 1))) • ones3

private theorem continuous_relNoiseFn (ρ : ℝ) (k : Fin 3) :
    Continuous (fun s : ℝ ↦ relNoiseFn ρ s k) :=
  (continuous_const.mul continuous_scalarPhiDeriv).smul continuous_const

private theorem abs_relNoiseCoeff {ρ : ℝ} (hρ : 0 ≤ ρ) (k : Fin 3) :
    |if k = 0 then ρ else -ρ| = ρ := by
  fin_cases k <;> simp [abs_of_nonneg hρ]

/-- Adapted stochastic gradient oracle for Corollary 2 with multiplicative relative noise
$\boldsymbol{\xi}_t(\omega) = \pm \rho \nabla f(\boldsymbol{\theta}_{t-1}(\omega))$. -/
noncomputable def witness3DRelGradProcess (γ β ρ : ℝ) (eta : ℕ → ℝ)
    (t : ℕ) (ω : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  witness3DGenGradProcess (relNoiseFn ρ) γ β eta t ω

/-- The relative-noise oracle `witness3DRelGradProcess` satisfies `HasCondRelativeNoiseBound`
for every $\gamma \in \mathbb{R}$, $\beta \in (0, 1]$, $\rho \ge 0$, and $\eta$. -/
theorem hasCondRelativeNoiseBound_witness3D (γ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (eta : ℕ → ℝ) :
    HasCondRelativeNoiseBound cyclicMeasure cyclicFiltration ρ γ β eta
      witness3DGrad (witness3DRelGradProcess γ β ρ eta) witness3DTheta0 := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + β) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have h1β : 0 < 1 + β := by linarith
  have hG : HasBoundedDualGrad β (witnessG β) witness3DGrad :=
    hasBoundedDualGrad_witness3D hβ0 hβ1
  have htheta : ∀ t ω,
      stochTheta γ β eta (witness3DRelGradProcess γ β ρ eta) witness3DTheta0 t ω =
        (witness3DGenState (relNoiseFn ρ) γ β eta t ω).1 := fun t ω ↦ by
    rw [stochTheta_def]
    exact congrArg Prod.fst (powerStepRollout_witness3DGen (relNoiseFn ρ) γ β eta t ω)
  have hnoise_eq : ∀ t ω,
      gradNoise γ β eta witness3DGrad (witness3DRelGradProcess γ β ρ eta) witness3DTheta0 t ω =
        (if ω t = 0 then ρ else -ρ) •
          witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1 := fun t ω ↦ by
    rw [gradNoise_def, htheta]
    calc
      witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1 +
          relNoiseFn ρ (coordSum3 (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1) (ω t) -
          witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1
          = relNoiseFn ρ (coordSum3 (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1)
              (ω t) := add_sub_cancel_left _ _
      _ = (if ω t = 0 then ρ else -ρ) •
            witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1 := by
          rw [relNoiseFn, witness3DGrad, smul_smul]
  refine hasCondRelativeNoiseBound_iff.mpr ⟨hρ, cyclicFiltration_le, fun t _ ↦ ?_⟩
  have hsm_grad : AEStronglyMeasurable (witness3DRelGradProcess γ β ρ eta t) cyclicMeasure :=
    ((stronglyMeasurable_witness3DGenGradProcess (relNoiseFn ρ) (continuous_relNoiseFn ρ)
      γ β eta t).mono (cyclicFiltration_le t)).aestronglyMeasurable
  have hnorm_eq :
      (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta witness3DGrad (witness3DRelGradProcess γ β ρ eta)
            witness3DTheta0 t ω) ^ (1 + β)) =
        fun ω ↦ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
          (witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1) ^
            (1 + β) := by
    ext ω
    rw [hnoise_eq, Convex.lpNorm_smul hq1, abs_relNoiseCoeff hρ,
      Real.mul_rpow hρ (Convex.lpNorm_nonneg _ _)]
  have hsm_rhs : StronglyMeasurable[cyclicFiltration (t - 1)]
      (fun ω ↦ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
        (witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1) ^
          (1 + β)) := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β)) v ^ (1 + β)) := by
      have hcoord : ∀ i : Fin 3, Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
          |v i| ^ (1 + β)) := fun i ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).abs).rpow_const fun _ ↦ Or.inr h1β.le
      have hsum : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
          ∑ i : Fin 3, |v i| ^ (1 + β)) := by
        simp_rw [Fin.sum_univ_three]
        exact ((hcoord 0).add (hcoord 1)).add (hcoord 2)
      exact continuous_const.mul
        (hsum.congr fun v ↦ (Convex.lpNorm_ofReal_rpow_eq_sum h1β v).symm)
    exact hcont.comp_stronglyMeasurable
      (stronglyMeasurable_witness3DGenGrad_theta (relNoiseFn ρ) (continuous_relNoiseFn ρ)
        γ β eta t)
  have hint_rhs : Integrable
      (fun ω ↦ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
        (witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1) ^
          (1 + β))
      cyclicMeasure := by
    refine Integrable.of_bound
      (hsm_rhs.mono (cyclicFiltration_le (t - 1))).aestronglyMeasurable
      (ρ ^ (1 + β) * witnessG β ^ (1 + β)) ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hnn : 0 ≤ ρ ^ (1 + β) * Convex.lpNorm (ENNReal.ofReal (1 + β))
        (witness3DGrad (witness3DGenState (relNoiseFn ρ) γ β eta (t - 1) ω).1) ^ (1 + β) :=
      mul_nonneg (Real.rpow_nonneg hρ _) (Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Convex.lpNorm_nonneg _ _) (hG.lpNorm_le _) h1β.le)
      (Real.rpow_nonneg hρ _)
  refine ⟨hsm_grad, hnorm_eq ▸ hint_rhs, ?_⟩
  rw [hnorm_eq, condExp_of_stronglyMeasurable (cyclicFiltration_le (t - 1)) hsm_rhs hint_rhs]
  exact Eventually.of_forall fun ω ↦ by dsimp only; rw [htheta]

/-- **Non-vacuity witness for Corollary 2**:
all hypotheses of `relative_noise_stationarity_bound` hold simultaneously ($\beta = 1$,
$\gamma = 1/2$, $\rho = 1/2$, $c = 1$, $T = 4$, $C_\beta \rho^q = 1/2 \le 1/2$) with nonzero
initial gradient and nontrivial stochastic relative noise at every sample path. -/
theorem relative_noise_nonvacuous :
    ∃ (L_p fStar G ρ γ β c : ℝ) (T : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (theta0 : EuclideanSpace ℝ (Fin 3))
      (grad : ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 3)),
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < c ∧ 1 ≤ T ∧ 0 < ρ ∧
      IsDualSmooth β L_p f gradF ∧
      IsBoundedBelow fStar f ∧
      HasBoundedDualGrad β G gradF ∧
      HasCondRelativeNoiseBound cyclicMeasure cyclicFiltration ρ γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 ∧
      theoryCBeta β * ρ ^ (1 + β) ≤ 1 / 2 ∧
      gradF theta0 ≠ 0 ∧
      (∀ ω, gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 1 ω ≠ 0) ∧
      0 < ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 1 ω) ^ (1 + β)
        ∂cyclicMeasure := by
  let grad := witness3DRelGradProcess (1 / 2) 1 (1 / 2) witnessEta
  have hrel : HasCondRelativeNoiseBound cyclicMeasure cyclicFiltration (1 / 2) (1 / 2) 1
      witnessEta witness3DGrad grad witness3DTheta0 :=
    hasCondRelativeNoiseBound_witness3D (1 / 2) zero_lt_one le_rfl (by norm_num) witnessEta
  have hsmall : theoryCBeta 1 * (1 / 2 : ℝ) ^ (1 + (1 : ℝ)) ≤ 1 / 2 := by
    rw [theoryCBeta_def, youngConst_def]
    norm_num
  have hnoise_eq : ∀ ω : ℕ → Fin 3,
      gradNoise (1 / 2) 1 witnessEta witness3DGrad grad witness3DTheta0 1 ω =
        (if ω 1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • witness3DGrad witness3DTheta0 := by
    intro ω
    have htheta0 : stochTheta (1 / 2) 1 witnessEta grad witness3DTheta0 0 ω = witness3DTheta0 :=
      stochTheta_zero (1 / 2) 1 witnessEta grad witness3DTheta0 ω
    rw [gradNoise_def, Nat.sub_self, htheta0]
    change witness3DGrad witness3DTheta0 +
        relNoiseFn (1 / 2) (coordSum3 witness3DTheta0) (ω 1) -
        witness3DGrad witness3DTheta0 =
      (if ω 1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • witness3DGrad witness3DTheta0
    rw [add_sub_cancel_left, relNoiseFn, witness3DGrad, smul_smul]
  have hnoise_ne : ∀ ω : ℕ → Fin 3,
      gradNoise (1 / 2) 1 witnessEta witness3DGrad grad witness3DTheta0 1 ω ≠ 0 := by
    intro ω h0
    rw [hnoise_eq] at h0
    have hcoeff : (if ω 1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ≠ 0 := by
      split_ifs <;> norm_num
    exact witness3DGrad_witness3DTheta0_ne_zero ((smul_eq_zero.mp h0).resolve_left hcoeff)
  refine ⟨witnessLp 1, 1, witnessG 1, 1 / 2, 1 / 2, 1, 1, 4, witness3DObj, witness3DGrad,
    witness3DTheta0, grad, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by decide, by norm_num, isDualSmooth_witness3D zero_lt_one le_rfl,
    isBoundedBelow_witness3D, hasBoundedDualGrad_witness3D zero_lt_one le_rfl, hrel, hsmall,
    witness3DGrad_witness3DTheta0_ne_zero, hnoise_ne, ?_⟩
  have hconst_val : ∀ ω : ℕ → Fin 3,
      Convex.lpNorm (ENNReal.ofReal (1 + (1 : ℝ)))
          (gradNoise (1 / 2) 1 witnessEta witness3DGrad grad witness3DTheta0 1 ω) ^
            (1 + (1 : ℝ)) =
        (1 / 2 : ℝ) ^ (1 + (1 : ℝ)) * Convex.lpNorm (ENNReal.ofReal (1 + (1 : ℝ)))
          (witness3DGrad witness3DTheta0) ^ (1 + (1 : ℝ)) := by
    intro ω
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + (1 : ℝ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    rw [hnoise_eq, Convex.lpNorm_smul hq1, abs_relNoiseCoeff (by norm_num),
      Real.mul_rpow (by norm_num) (Convex.lpNorm_nonneg _ _)]
  have hconst_int :
      (∫ ω : ℕ → Fin 3, Convex.lpNorm (ENNReal.ofReal (1 + (1 : ℝ)))
          (gradNoise (1 / 2) 1 witnessEta witness3DGrad grad witness3DTheta0 1 ω) ^
            (1 + (1 : ℝ)) ∂cyclicMeasure) =
        (1 / 2 : ℝ) ^ (1 + (1 : ℝ)) * Convex.lpNorm (ENNReal.ofReal (1 + (1 : ℝ)))
          (witness3DGrad witness3DTheta0) ^ (1 + (1 : ℝ)) := by
    simp_rw [hconst_val]
    rw [integral_const, probReal_univ, one_smul]
  change 0 < ∫ ω : ℕ → Fin 3, Convex.lpNorm (ENNReal.ofReal (1 + (1 : ℝ)))
      (gradNoise (1 / 2) 1 witnessEta witness3DGrad grad witness3DTheta0 1 ω) ^
        (1 + (1 : ℝ)) ∂cyclicMeasure
  rw [hconst_int]
  have hgrad_pos : 0 < Convex.lpNorm (ENNReal.ofReal (1 + (1 : ℝ)))
      (witness3DGrad witness3DTheta0) :=
    (Convex.lpNorm_pos_iff _ _).mpr witness3DGrad_witness3DTheta0_ne_zero
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hgrad_pos _)

/-! ### Section 4: Scalar Unbiased-Noise Non-Commutativity Example (`proofs.tex:198`) -/

/-- Scalar zero-mean asymmetric random variable on `(Fin 3, uniformFin3)` taking value $2$ with
probability $1/3$ and $-1$ with probability $2/3$ (`proofs.tex:198`). -/
def unbiasedAsymmetricRV : Fin 3 → ℝ := ![2, -1, -1]

theorem unbiasedAsymmetricRV_def : unbiasedAsymmetricRV = ![2, -1, -1] := by rfl

/-- The scalar asymmetric noise `unbiasedAsymmetricRV` has zero mean under `uniformFin3`. -/
theorem integral_unbiasedAsymmetricRV_eq_zero :
    ∫ k : Fin 3, unbiasedAsymmetricRV k ∂uniformFin3 = 0 := by
  rw [integral_uniformFin3, Fin.sum_univ_three]
  simp [unbiasedAsymmetricRV]
  norm_num

/-- Under `uniformFin3`, $\mathbb{E}[\Phi_\beta(\xi)] = (2^\beta - 2) / 3$ (`proofs.tex:198`). -/
theorem integral_signedPower_unbiasedAsymmetricRV_eq (β : ℝ) :
    ∫ k : Fin 3, scalarSignedPower β (unbiasedAsymmetricRV k) ∂uniformFin3 =
      ((2 : ℝ) ^ β - 2) / 3 := by
  rw [integral_uniformFin3, Fin.sum_univ_three]
  have h0 : scalarSignedPower β (unbiasedAsymmetricRV 0) = (2 : ℝ) ^ β := by
    simpa [unbiasedAsymmetricRV] using
      scalarSignedPower_of_pos (β := β) (by norm_num : (0 : ℝ) < 2)
  have h1 : scalarSignedPower β (unbiasedAsymmetricRV 1) = -1 := by
    have hneg := scalarSignedPower_of_neg (β := β) (by norm_num : (-1 : ℝ) < 0)
    simpa [unbiasedAsymmetricRV] using hneg
  have h2 : scalarSignedPower β (unbiasedAsymmetricRV 2) = -1 := by
    have hneg := scalarSignedPower_of_neg (β := β) (by norm_num : (-1 : ℝ) < 0)
    simpa [unbiasedAsymmetricRV] using hneg
  rw [h0, h1, h2, smul_eq_mul]
  ring

/-- For every $\beta \in [0, 1)$, $\mathbb{E}[\Phi_\beta(\xi)] \ne 0$ even though
$\mathbb{E}[\xi] = 0$ (`proofs.tex:198`). -/
theorem integral_signedPower_unbiasedAsymmetricRV_ne_zero {β : ℝ} (_hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∫ k : Fin 3, scalarSignedPower β (unbiasedAsymmetricRV k) ∂uniformFin3 ≠ 0 := by
  rw [integral_signedPower_unbiasedAsymmetricRV_eq]
  have hlt : (2 : ℝ) ^ β < 2 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hβ1
  linarith

end Papers.arxiv_2605_10335
