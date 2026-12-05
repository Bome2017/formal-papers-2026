module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Goodman, Leonardo Colombo, Juan
   Giribet, "Observer-Based Estimation and Hydrostatic Inertia Modeling for Cooperative
   Transport of Variable-Inertia Loads with Quadrotors", arXiv:2602.24260 (v1),
   https://arxiv.org/abs/2602.24260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_24260.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Splines in Tension, Net-Thrust Optimal Control, and Minimum-Jerk Quintic Trajectories
Formalizes trajectory-generation variational problems and optimal-control reductions from
Section III-A (Eqs. (25)–(27), lines 526–565) and Section III-B (line 685) of `arXiv:2602.24260v1`
under standard Lean axioms: (1) tension-spline action, optimality, hyperbolic/cubic curves and
derivative chains; (2) completeness of $C^4$ ODE solutions (`eq_hyperbolicTensionCurve_of_ode`,
`eq_cubicSplineCurve_of_ode`); (3) net-thrust OCP, time-varying relative mass-rate reduction,
$\sup |\dot{\alpha}| T$ remainder bound, and exact viscous-leak reduction; (4) minimum-jerk
quintic splines (`jerkAction_le_of_sixthDeriv_zero`, `eq_quinticSplineCurve_of_sixthDeriv_zero`). -/
public section
noncomputable section
namespace Papers.arxiv_2602_24260
open Matrix MeasureTheory
open scoped Matrix
/-! ## 1. Splines in Tension and Variational Optimality (Section III-A, Eqs. (25)–(26)) -/
private lemma dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
private lemma continuousOn_dotProduct {S : Set ℝ} {u v : ℝ → Fin 3 → ℝ}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun σ ↦ u σ ⬝ᵥ v σ) S := by
  simp only [dotProduct, Fin.sum_univ_three]
  have hc (i : Fin 3) : ContinuousOn (fun σ ↦ u σ i * v σ i) S :=
    ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply i).comp_continuousOn hv)
  exact ((hc 0).add (hc 1)).add (hc 2)
private lemma eq_const_of_hasDerivAt_zero_on_Icc {a b : ℝ} {f : ℝ → Fin 3 → ℝ}
    (hf : ∀ σ ∈ Set.Icc a b, HasDerivAt f 0 σ) {σ : ℝ} (hσ : σ ∈ Set.Icc a b) :
    f σ = f a := by
  ext i
  rcases eq_or_lt_of_le hσ.1 with rfl | hlt
  · rfl
  · have hg : ∀ s ∈ Set.Icc a σ, HasDerivAt (fun r ↦ f r i) 0 s := fun s hs ↦ by
      simpa using (hasDerivAt_pi.mp (hf s ⟨hs.1, hs.2.trans hσ.2⟩) i)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun r ↦ f r i) (fun _ ↦ 0) hlt
      (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt) (fun s hs ↦ hg s ⟨hs.1.le, hs.2.le⟩)
    have hsub : f σ i - f a i = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
private lemma exists_add_const_of_hasDerivAt_eq_on_Icc {a b : ℝ} {f f' g g' : ℝ → Fin 3 → ℝ}
    (hf : ∀ σ ∈ Set.Icc a b, HasDerivAt f (f' σ) σ)
    (hg : ∀ σ ∈ Set.Icc a b, HasDerivAt g (g' σ) σ)
    (heq : ∀ σ ∈ Set.Icc a b, f' σ = g' σ) :
    ∃ c : Fin 3 → ℝ, ∀ σ ∈ Set.Icc a b, f σ = c + g σ := by
  refine ⟨f a - g a, fun σ hσ ↦ ?_⟩
  have h := eq_const_of_hasDerivAt_zero_on_Icc (fun s hs ↦
    ((hf s hs).sub (hg s hs)).congr_deriv (sub_eq_zero.mpr (heq s hs))) hσ
  ext i; have hi := congrFun h i
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
/-- Pointwise integrand $\|\ddot{x}(\sigma) + g e_3\|^2 + \tau \|\dot{x}(\sigma)\|^2$. -/
def tensionSplineIntegrand (g τ : ℝ) (x' x'' : ℝ → Fin 3 → ℝ) (σ : ℝ) : ℝ :=
  (x'' σ + g • e3Vec) ⬝ᵥ (x'' σ + g • e3Vec) + τ * (x' σ ⬝ᵥ x' σ)
/-- Tension-spline action functional $\mathcal{A}_{\mathrm{TS}}$ over $[t, t + T]$. -/
def tensionSplineAction (t T g τ : ℝ) (x' x'' : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ σ in t..(t + T), tensionSplineIntegrand g τ x' x'' σ
/-- Pointwise expansion of the gravity-shifted tension-spline integrand. -/
theorem tensionSplineIntegrand_eq_hom_add (g τ : ℝ) (x' x'' : ℝ → Fin 3 → ℝ) (σ : ℝ) :
    tensionSplineIntegrand g τ x' x'' σ =
      (x'' σ ⬝ᵥ x'' σ + τ * (x' σ ⬝ᵥ x' σ)) + (2 * g * (e3Vec ⬝ᵥ x'' σ) + g ^ 2) := by
  unfold tensionSplineIntegrand
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_e3Vec_self, dotProduct_comm (x'' σ) e3Vec]; ring
/-- Gravity-offset boundary decomposition of the tension-spline action functional. -/
theorem tensionSplineAction_eq_hom_add_boundary (t T g τ : ℝ) (x' x'' : ℝ → Fin 3 → ℝ)
    (hx' : ContinuousOn x' (Set.uIcc t (t + T))) (hx'' : ContinuousOn x'' (Set.uIcc t (t + T)))
    (hderiv : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x' (x'' σ) σ) :
    tensionSplineAction t T g τ x' x'' =
      (∫ σ in t..(t + T), (x'' σ ⬝ᵥ x'' σ + τ * (x' σ ⬝ᵥ x' σ))) +
        2 * g * (e3Vec ⬝ᵥ (x' (t + T) - x' t)) + g ^ 2 * T := by
  unfold tensionSplineAction
  have h1 : IntervalIntegrable
      (fun σ ↦ x'' σ ⬝ᵥ x'' σ + τ * (x' σ ⬝ᵥ x' σ)) volume t (t + T) :=
    ((continuousOn_dotProduct hx'' hx'').add
      (continuousOn_const.mul (continuousOn_dotProduct hx' hx'))).intervalIntegrable
  have h2 : IntervalIntegrable (fun σ ↦ 2 * g * (e3Vec ⬝ᵥ x'' σ) + g ^ 2) volume t (t + T) :=
    ((continuousOn_const.mul (continuousOn_dotProduct continuousOn_const hx'')).add
      continuousOn_const).intervalIntegrable
  have hprim : ∀ σ ∈ Set.uIcc t (t + T),
      HasDerivAt (fun s ↦ 2 * g * (e3Vec ⬝ᵥ x' s) + g ^ 2 * s)
        (2 * g * (e3Vec ⬝ᵥ x'' σ) + g ^ 2) σ := fun σ hσ ↦ by
    have hd := Dynamics.hasDerivAt_dotProduct (hasDerivAt_const σ e3Vec) (hderiv σ hσ)
    rw [zero_dotProduct, zero_add] at hd
    exact (hd.const_mul (2 * g)).add (by simpa using (hasDerivAt_id σ).const_mul (g ^ 2))
  rw [intervalIntegral.integral_congr fun σ _ ↦ tensionSplineIntegrand_eq_hom_add g τ x' x'' σ,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim h2,
    dotProduct_sub]; ring
/-- Boundary primitive $\Phi(\sigma)$ for tension-spline integration by parts. -/
def tensionSplineIBPPrimitive (g τ : ℝ) (x' x'' x''' η η' : ℝ → Fin 3 → ℝ) (σ : ℝ) : ℝ :=
  (x'' σ + g • e3Vec) ⬝ᵥ η' σ - (x''' σ - τ • x' σ) ⬝ᵥ η σ
/-- Pointwise integration-by-parts derivative identity for the tension-spline first variation. -/
theorem hasDerivAt_tensionSplineIBPPrimitive (g τ : ℝ)
    (x' x'' x''' x'''' η η' η'' : ℝ → Fin 3 → ℝ) {σ : ℝ}
    (hx' : HasDerivAt x' (x'' σ) σ) (hx'' : HasDerivAt x'' (x''' σ) σ)
    (hx''' : HasDerivAt x''' (x'''' σ) σ)
    (hη : HasDerivAt η (η' σ) σ) (hη' : HasDerivAt η' (η'' σ) σ) :
    HasDerivAt (tensionSplineIBPPrimitive g τ x' x'' x''' η η')
      (((x'' σ + g • e3Vec) ⬝ᵥ η'' σ + τ * (x' σ ⬝ᵥ η' σ)) - (x'''' σ - τ • x'' σ) ⬝ᵥ η σ) σ := by
  unfold tensionSplineIBPPrimitive
  have h1 : HasDerivAt (fun s ↦ x'' s + g • e3Vec) (x''' σ) σ := by
    simpa using hx''.add_const (g • e3Vec)
  refine ((Dynamics.hasDerivAt_dotProduct h1 hη').sub
    (Dynamics.hasDerivAt_dotProduct (hx'''.sub (hx'.const_smul τ)) hη)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.smul_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
/-- First-variation vanishing identity for solutions of $x^{(4)} - \tau x^{(2)} = 0$. -/
theorem tensionSpline_firstVariation_eq_zero (t T g τ : ℝ)
    (x' x'' x''' x'''' η η' η'' : ℝ → Fin 3 → ℝ)
    (hx'c : ContinuousOn x' (Set.uIcc t (t + T))) (hx''c : ContinuousOn x'' (Set.uIcc t (t + T)))
    (hη'c : ContinuousOn η' (Set.uIcc t (t + T))) (hη''c : ContinuousOn η'' (Set.uIcc t (t + T)))
    (hx' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x' (x'' σ) σ)
    (hx'' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x'' (x''' σ) σ)
    (hx''' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x''' (x'''' σ) σ)
    (hη : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt η (η' σ) σ)
    (hη' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt η' (η'' σ) σ)
    (hode : ∀ σ ∈ Set.uIcc t (t + T), x'''' σ - τ • x'' σ = 0)
    (hηt : η t = 0) (hηT : η (t + T) = 0) (hη't : η' t = 0) (hη'T : η' (t + T) = 0) :
    (∫ σ in t..(t + T), ((x'' σ + g • e3Vec) ⬝ᵥ η'' σ + τ * (x' σ ⬝ᵥ η' σ))) = 0 := by
  have hint : IntervalIntegrable
      (fun σ ↦ (x'' σ + g • e3Vec) ⬝ᵥ η'' σ + τ * (x' σ ⬝ᵥ η' σ)) volume t (t + T) :=
    ((continuousOn_dotProduct (hx''c.add continuousOn_const) hη''c).add
      (continuousOn_const.mul (continuousOn_dotProduct hx'c hη'c))).intervalIntegrable
  have hprim : ∀ σ ∈ Set.uIcc t (t + T),
      HasDerivAt (tensionSplineIBPPrimitive g τ x' x'' x''' η η')
        ((x'' σ + g • e3Vec) ⬝ᵥ η'' σ + τ * (x' σ ⬝ᵥ η' σ)) σ := fun σ hσ ↦ by
    have hd := hasDerivAt_tensionSplineIBPPrimitive g τ x' x'' x''' x'''' η η' η''
      (hx' σ hσ) (hx'' σ hσ) (hx''' σ hσ) (hη σ hσ) (hη' σ hσ)
    rwa [hode σ hσ, zero_dotProduct, sub_zero] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  simp [tensionSplineIBPPrimitive, hηt, hηT, hη't, hη'T]
/-- Global optimality of solutions to $x^{(4)} - \tau x^{(2)} = 0$ for $\mathcal{A}_{\mathrm{TS}}$
when $\tau \ge 0$ and $T \ge 0$. -/
theorem tensionSplineAction_le_of_eulerLagrange {t T g τ : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (x' x'' x''' x'''' η η' η'' : ℝ → Fin 3 → ℝ)
    (hx'c : ContinuousOn x' (Set.uIcc t (t + T))) (hx''c : ContinuousOn x'' (Set.uIcc t (t + T)))
    (hη'c : ContinuousOn η' (Set.uIcc t (t + T))) (hη''c : ContinuousOn η'' (Set.uIcc t (t + T)))
    (hx' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x' (x'' σ) σ)
    (hx'' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x'' (x''' σ) σ)
    (hx''' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x''' (x'''' σ) σ)
    (hη : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt η (η' σ) σ)
    (hη' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt η' (η'' σ) σ)
    (hode : ∀ σ ∈ Set.uIcc t (t + T), x'''' σ - τ • x'' σ = 0)
    (hηt : η t = 0) (hηT : η (t + T) = 0) (hη't : η' t = 0) (hη'T : η' (t + T) = 0) :
    tensionSplineAction t T g τ x' x'' ≤
      tensionSplineAction t T g τ (fun σ ↦ x' σ + η' σ) (fun σ ↦ x'' σ + η'' σ) := by
  unfold tensionSplineAction
  have hexp : ∀ σ, tensionSplineIntegrand g τ (fun s ↦ x' s + η' s) (fun s ↦ x'' s + η'' s) σ =
      (tensionSplineIntegrand g τ x' x'' σ +
        2 * ((x'' σ + g • e3Vec) ⬝ᵥ η'' σ + τ * (x' σ ⬝ᵥ η' σ))) +
      (η'' σ ⬝ᵥ η'' σ + τ * (η' σ ⬝ᵥ η' σ)) := fun σ ↦ by
    unfold tensionSplineIntegrand
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (η'' σ), dotProduct_comm (η' σ)]
    ring
  have hI0 : IntervalIntegrable (tensionSplineIntegrand g τ x' x'') volume t (t + T) :=
    ((continuousOn_dotProduct (hx''c.add continuousOn_const) (hx''c.add continuousOn_const)).add
      (continuousOn_const.mul (continuousOn_dotProduct hx'c hx'c))).intervalIntegrable
  have hI1 : IntervalIntegrable
      (fun σ ↦ 2 * ((x'' σ + g • e3Vec) ⬝ᵥ η'' σ + τ * (x' σ ⬝ᵥ η' σ))) volume t (t + T) :=
    (continuousOn_const.mul ((continuousOn_dotProduct (hx''c.add continuousOn_const) hη''c).add
      (continuousOn_const.mul (continuousOn_dotProduct hx'c hη'c)))).intervalIntegrable
  have hI2 : IntervalIntegrable (fun σ ↦ η'' σ ⬝ᵥ η'' σ + τ * (η' σ ⬝ᵥ η' σ)) volume t (t + T) :=
    ((continuousOn_dotProduct hη''c hη''c).add
      (continuousOn_const.mul (continuousOn_dotProduct hη'c hη'c))).intervalIntegrable
  rw [intervalIntegral.integral_congr fun σ _ ↦ hexp σ,
    intervalIntegral.integral_add (hI0.add hI1) hI2,
    intervalIntegral.integral_add hI0 hI1, intervalIntegral.integral_const_mul,
    tensionSpline_firstVariation_eq_zero t T g τ x' x'' x''' x'''' η η' η''
      hx'c hx''c hη'c hη''c hx' hx'' hx''' hη hη' hode hηt hηT hη't hη'T, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ σ in t..(t + T), (η'' σ ⬝ᵥ η'' σ + τ * (η' σ ⬝ᵥ η' σ)) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
      add_nonneg (dotProduct_self_nonneg _) (mul_nonneg hτ (dotProduct_self_nonneg _))
  linarith
/-- Hyperbolic spline curve $c_0 + \sigma c_1 + \cosh(\sqrt{\tau}\,\sigma) c_2 +
\sinh(\sqrt{\tau}\,\sigma) c_3$ for positive tension $\tau > 0$. -/
def hyperbolicTensionCurve (τ : ℝ) (c₀ c₁ c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  c₀ + σ • c₁ + Real.cosh (Real.sqrt τ * σ) • c₂ + Real.sinh (Real.sqrt τ * σ) • c₃
/-- First derivative $x^{(1)}(\sigma)$ of `hyperbolicTensionCurve`. -/
def hyperbolicTensionCurveD1 (τ : ℝ) (c₁ c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  c₁ + (Real.sqrt τ * Real.sinh (Real.sqrt τ * σ)) • c₂ +
    (Real.sqrt τ * Real.cosh (Real.sqrt τ * σ)) • c₃
/-- Second derivative $x^{(2)}(\sigma)$ of `hyperbolicTensionCurve`. -/
def hyperbolicTensionCurveD2 (τ : ℝ) (c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  (τ * Real.cosh (Real.sqrt τ * σ)) • c₂ + (τ * Real.sinh (Real.sqrt τ * σ)) • c₃
/-- Third derivative $x^{(3)}(\sigma)$ of `hyperbolicTensionCurve`. -/
def hyperbolicTensionCurveD3 (τ : ℝ) (c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  (τ * Real.sqrt τ * Real.sinh (Real.sqrt τ * σ)) • c₂ +
    (τ * Real.sqrt τ * Real.cosh (Real.sqrt τ * σ)) • c₃
/-- Fourth derivative $x^{(4)}(\sigma)$ of `hyperbolicTensionCurve`. -/
def hyperbolicTensionCurveD4 (τ : ℝ) (c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  (τ ^ 2 * Real.cosh (Real.sqrt τ * σ)) • c₂ + (τ ^ 2 * Real.sinh (Real.sqrt τ * σ)) • c₃
/-- Derivative chain for `hyperbolicTensionCurve` ($\tau > 0$) and satisfaction of the
Euler–Lagrange equation $x^{(4)} - \tau x^{(2)} = 0$. -/
theorem hasDerivAt_hyperbolicTensionCurve_chain {τ : ℝ} (hτ : 0 < τ)
    (c₀ c₁ c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) :
    HasDerivAt (hyperbolicTensionCurve τ c₀ c₁ c₂ c₃) (hyperbolicTensionCurveD1 τ c₁ c₂ c₃ σ) σ ∧
      HasDerivAt (hyperbolicTensionCurveD1 τ c₁ c₂ c₃) (hyperbolicTensionCurveD2 τ c₂ c₃ σ) σ ∧
      HasDerivAt (hyperbolicTensionCurveD2 τ c₂ c₃) (hyperbolicTensionCurveD3 τ c₂ c₃ σ) σ ∧
      HasDerivAt (hyperbolicTensionCurveD3 τ c₂ c₃) (hyperbolicTensionCurveD4 τ c₂ c₃ σ) σ ∧
      hyperbolicTensionCurveD4 τ c₂ c₃ σ - τ • hyperbolicTensionCurveD2 τ c₂ c₃ σ = 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt τ * s) (Real.sqrt τ) σ := by
    simpa using (hasDerivAt_id σ).const_mul (Real.sqrt τ)
  have hcosh := (Real.hasDerivAt_cosh (Real.sqrt τ * σ)).comp σ hlin
  have hsinh := (Real.hasDerivAt_sinh (Real.sqrt τ * σ)).comp σ hlin
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
    hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
  · simp only [hyperbolicTensionCurve, hyperbolicTensionCurveD1, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ i + s * c₁ i) (c₁ i) σ := by
      simpa using ((hasDerivAt_id σ).mul_const (c₁ i)).const_add (c₀ i)
    exact ((h1.add (hcosh.mul_const (c₂ i))).add (hsinh.mul_const (c₃ i))).congr_deriv (by ring)
  · simp only [hyperbolicTensionCurveD1, hyperbolicTensionCurveD2, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine ((((hsinh.const_mul (Real.sqrt τ)).mul_const (c₂ i)).const_add (c₁ i)).add
      ((hcosh.const_mul (Real.sqrt τ)).mul_const (c₃ i))).congr_deriv ?_
    linear_combination
      (Real.cosh (Real.sqrt τ * σ) * c₂ i + Real.sinh (Real.sqrt τ * σ) * c₃ i) * hsq
  · simp only [hyperbolicTensionCurveD2, hyperbolicTensionCurveD3, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact (((hcosh.const_mul τ).mul_const (c₂ i)).add
      ((hsinh.const_mul τ).mul_const (c₃ i))).congr_deriv (by ring)
  · simp only [hyperbolicTensionCurveD3, hyperbolicTensionCurveD4, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine (((hsinh.const_mul (τ * Real.sqrt τ)).mul_const (c₂ i)).add
      ((hcosh.const_mul (τ * Real.sqrt τ)).mul_const (c₃ i))).congr_deriv ?_
    linear_combination
      τ * (Real.cosh (Real.sqrt τ * σ) * c₂ i + Real.sinh (Real.sqrt τ * σ) * c₃ i) * hsq
  · ext i; simp [hyperbolicTensionCurveD4, hyperbolicTensionCurveD2]; ring
/-- Cubic polynomial curve $c_0 + \sigma c_1 + \sigma^2 c_2 + \sigma^3 c_3$ for $\tau = 0$. -/
def cubicSplineCurve (c₀ c₁ c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  c₀ + σ • c₁ + (σ ^ 2) • c₂ + (σ ^ 3) • c₃
/-- First derivative $\dot{x}(\sigma)$ of `cubicSplineCurve`. -/
def cubicSplineCurveD1 (c₁ c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  c₁ + (2 * σ) • c₂ + (3 * σ ^ 2) • c₃
/-- Second derivative $\ddot{x}(\sigma)$ of `cubicSplineCurve`. -/
def cubicSplineCurveD2 (c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ := (2 : ℝ) • c₂ + (6 * σ) • c₃
/-- Third derivative $x^{(3)}(\sigma)$ of `cubicSplineCurve`. -/
def cubicSplineCurveD3 (c₃ : Fin 3 → ℝ) (_σ : ℝ) : Fin 3 → ℝ := (6 : ℝ) • c₃
/-- Fourth derivative $x^{(4)}(\sigma) = 0$ of `cubicSplineCurve`. -/
def cubicSplineCurveD4 (_σ : ℝ) : Fin 3 → ℝ := 0
/-- Derivative chain for `cubicSplineCurve` and satisfaction of the zero-tension Euler–Lagrange
equation $x^{(4)} = 0$. -/
theorem hasDerivAt_cubicSplineCurve_chain (c₀ c₁ c₂ c₃ : Fin 3 → ℝ) (σ : ℝ) :
    HasDerivAt (cubicSplineCurve c₀ c₁ c₂ c₃) (cubicSplineCurveD1 c₁ c₂ c₃ σ) σ ∧
      HasDerivAt (cubicSplineCurveD1 c₁ c₂ c₃) (cubicSplineCurveD2 c₂ c₃ σ) σ ∧
      HasDerivAt (cubicSplineCurveD2 c₂ c₃) (cubicSplineCurveD3 c₃ σ) σ ∧
      HasDerivAt (cubicSplineCurveD3 c₃) (cubicSplineCurveD4 σ) σ ∧
      cubicSplineCurveD4 σ - (0 : ℝ) • cubicSplineCurveD2 c₂ c₃ σ = 0 := by
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
    hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_const σ ((6 : ℝ) • c₃), by simp [cubicSplineCurveD4]⟩
  · simp only [cubicSplineCurve, cubicSplineCurveD1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ i + s * c₁ i) (c₁ i) σ := by
      simpa using ((hasDerivAt_id σ).mul_const (c₁ i)).const_add (c₀ i)
    exact ((h1.add (((hasDerivAt_pow 2 σ).mul_const (c₂ i)).congr_deriv (by ring))).add
      (((hasDerivAt_pow 3 σ).mul_const (c₃ i)).congr_deriv (by ring)))
  · simp only [cubicSplineCurveD1, cubicSplineCurveD2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((((((hasDerivAt_id σ).const_mul 2).mul_const (c₂ i)).const_add (c₁ i)).congr_deriv
      (by ring)).add ((((hasDerivAt_pow 2 σ).const_mul 3).mul_const (c₃ i)).congr_deriv (by ring)))
  · simp only [cubicSplineCurveD2, cubicSplineCurveD3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((((hasDerivAt_id σ).const_mul 6).mul_const (c₃ i)).const_add
      (2 * c₂ i)).congr_deriv (by ring)
/-! ## 2. Completeness of Solutions to the Tension-Spline ODE (Section III-A, Eq. (26)) -/
/-- Every $C^4$ solution of $x^{(4)} - \tau x^{(2)} = 0$ on $[t, t + T]$ with $\tau > 0$ is a
hyperbolic tension-spline curve `hyperbolicTensionCurve`. -/
theorem eq_hyperbolicTensionCurve_of_ode {t T τ : ℝ} (hτ : 0 < τ)
    (x x1 x2 x3 x4 : ℝ → Fin 3 → ℝ)
    (hx : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x (x1 σ) σ)
    (hx1 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x1 (x2 σ) σ)
    (hx2 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x2 (x3 σ) σ)
    (hx3 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x3 (x4 σ) σ)
    (hode : ∀ σ ∈ Set.Icc t (t + T), x4 σ - τ • x2 σ = 0) :
    ∃ c₀ c₁ c₂ c₃ : Fin 3 → ℝ,
      ∀ σ ∈ Set.Icc t (t + T), x σ = hyperbolicTensionCurve τ c₀ c₁ c₂ c₃ σ := by
  by_cases hT : 0 ≤ T
  · set κ := Real.sqrt τ
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hτ
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have hsq : κ * κ = τ := Real.mul_self_sqrt hτ.le
    have hf : ∀ s : ℝ, s * s = τ → ∀ σ ∈ Set.Icc t (t + T),
        HasDerivAt (fun r ↦ Real.exp (-s * r) • (x3 r + s • x2 r)) 0 σ := fun s hs σ hσ ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-s * r)) (-s * Real.exp (-s * σ)) σ :=
        ((by simpa using (hasDerivAt_id σ).const_mul (-s) :
          HasDerivAt (fun r ↦ -s * r) (-s) σ).exp).congr_deriv (by ring)
      refine (hexp.smul ((hx3 σ hσ).add ((hx2 σ hσ).const_smul s))).congr_deriv ?_
      ext i; have hi : x4 σ i - τ * x2 σ i = 0 := by simpa using congrFun (hode σ hσ) i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linear_combination Real.exp (-s * σ) * (hi - x2 σ i * hs)
    let fPos : ℝ → Fin 3 → ℝ := fun r ↦ Real.exp (-κ * r) • (x3 r + κ • x2 r)
    let fNeg : ℝ → Fin 3 → ℝ := fun r ↦ Real.exp (-(-κ) * r) • (x3 r + (-κ) • x2 r)
    let c₂ : Fin 3 → ℝ := (1 / (2 * κ * τ)) • (fPos t - fNeg t)
    let c₃ : Fin 3 → ℝ := (1 / (2 * κ * τ)) • (fPos t + fNeg t)
    have hx2_eq : ∀ σ ∈ Set.Icc t (t + T), x2 σ = hyperbolicTensionCurveD2 τ c₂ c₃ σ :=
      fun σ hσ ↦ by
        have hP := eq_const_of_hasDerivAt_zero_on_Icc (hf κ hsq) hσ
        have hN := eq_const_of_hasDerivAt_zero_on_Icc (hf (-κ) (by linarith)) hσ
        ext i
        have h1 : x3 σ i + κ * x2 σ i = Real.exp (κ * σ) * fPos t i := by
          have hPi : Real.exp (-κ * σ) * (x3 σ i + κ * x2 σ i) = fPos t i := congrFun hP i
          rw [← hPi, ← mul_assoc, ← Real.exp_add]; simp
        have h2 : x3 σ i - κ * x2 σ i = Real.exp (-(κ * σ)) * fNeg t i := by
          have hNi : Real.exp (-(-κ) * σ) * (x3 σ i + -κ * x2 σ i) = fNeg t i := congrFun hN i
          rw [← hNi, ← mul_assoc, ← Real.exp_add]; simp; ring
        have h3 : (2 * κ) * x2 σ i =
            Real.exp (κ * σ) * fPos t i - Real.exp (-(κ * σ)) * fNeg t i := by linarith
        have h4 : (2 * κ) * (hyperbolicTensionCurveD2 τ c₂ c₃ σ i) =
            Real.exp (κ * σ) * fPos t i - Real.exp (-(κ * σ)) * fNeg t i := by
          simp only [hyperbolicTensionCurveD2, c₂, c₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Real.cosh_eq, Real.sinh_eq, ← show Real.sqrt τ = κ from rfl]
          field_simp; ring
        exact mul_left_cancel₀ (by positivity : (2 * κ) ≠ 0) (h3.trans h4.symm)
    obtain ⟨c₁, hc₁⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx1
      (fun σ _ ↦ (hasDerivAt_hyperbolicTensionCurve_chain hτ 0 0 c₂ c₃ σ).2.1) hx2_eq
    have hx1_eq : ∀ σ ∈ Set.Icc t (t + T), x1 σ = hyperbolicTensionCurveD1 τ c₁ c₂ c₃ σ :=
      fun σ hσ ↦ by rw [hc₁ σ hσ]; ext i; simp [hyperbolicTensionCurveD1]; ring
    obtain ⟨c₀, hc₀⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx
      (fun σ _ ↦ (hasDerivAt_hyperbolicTensionCurve_chain hτ 0 c₁ c₂ c₃ σ).1) hx1_eq
    exact ⟨c₀, c₁, c₂, c₃, fun σ hσ ↦ by rw [hc₀ σ hσ]; ext i; simp [hyperbolicTensionCurve]; ring⟩
  · exact ⟨0, 0, 0, 0, fun σ hσ ↦ (hT (by linarith [hσ.1, hσ.2])).elim⟩
/-- Every $C^4$ solution of $x^{(4)} = 0$ on $[t, t + T]$ is a cubic polynomial curve
`cubicSplineCurve`. -/
theorem eq_cubicSplineCurve_of_ode {t T : ℝ} (x x1 x2 x3 x4 : ℝ → Fin 3 → ℝ)
    (hx : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x (x1 σ) σ)
    (hx1 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x1 (x2 σ) σ)
    (hx2 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x2 (x3 σ) σ)
    (hx3 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x3 (x4 σ) σ)
    (hode : ∀ σ ∈ Set.Icc t (t + T), x4 σ = 0) :
    ∃ c₀ c₁ c₂ c₃ : Fin 3 → ℝ,
      ∀ σ ∈ Set.Icc t (t + T), x σ = cubicSplineCurve c₀ c₁ c₂ c₃ σ := by
  let c₃ : Fin 3 → ℝ := (1 / 6 : ℝ) • x3 t
  have hx3_eq : ∀ σ ∈ Set.Icc t (t + T), x3 σ = cubicSplineCurveD3 c₃ σ := fun σ hσ ↦ by
    have h := eq_const_of_hasDerivAt_zero_on_Icc (fun s hs ↦ (hx3 s hs).congr_deriv (hode s hs)) hσ
    ext i; have hi := congrFun h i
    simp only [cubicSplineCurveD3, c₃, Pi.smul_apply, smul_eq_mul]; linarith
  obtain ⟨v₂, hv₂⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx2
    (fun σ _ ↦ (hasDerivAt_cubicSplineCurve_chain 0 0 0 c₃ σ).2.2.1) hx3_eq
  let c₂ : Fin 3 → ℝ := (1 / 2 : ℝ) • v₂
  have hx2_eq : ∀ σ ∈ Set.Icc t (t + T), x2 σ = cubicSplineCurveD2 c₂ c₃ σ := fun σ hσ ↦ by
    rw [hv₂ σ hσ]; ext i; simp [cubicSplineCurveD2, c₂]
  obtain ⟨c₁, hc₁⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx1
    (fun σ _ ↦ (hasDerivAt_cubicSplineCurve_chain 0 0 c₂ c₃ σ).2.1) hx2_eq
  have hx1_eq : ∀ σ ∈ Set.Icc t (t + T), x1 σ = cubicSplineCurveD1 c₁ c₂ c₃ σ := fun σ hσ ↦ by
    rw [hc₁ σ hσ]; ext i; simp [cubicSplineCurveD1]; ring
  obtain ⟨c₀, hc₀⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx
    (fun σ _ ↦ (hasDerivAt_cubicSplineCurve_chain 0 c₁ c₂ c₃ σ).1) hx1_eq
  exact ⟨c₀, c₁, c₂, c₃, fun σ hσ ↦ by rw [hc₀ σ hσ]; ext i; simp [cubicSplineCurve]; ring⟩
/-! ## 3. Net-Thrust OCP and Time-Varying Relative Mass-Rate (Section III-A, Eq. (27)) -/
/-- Net thrust vector $\mu(\sigma) = m_L(\ddot{x}_L + g e_3) + \dot{m}_L \dot{x}_L$. -/
def netThrustInput (g : ℝ) (mL mL' : ℝ → ℝ) (xL' xL'' : ℝ → Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  mL σ • (xL'' σ + g • e3Vec) + mL' σ • xL' σ
/-- Quadratic net-thrust optimal control effort $\mathcal{J}_{\mathrm{OCP}}$ over $[t, t + T]$. -/
def quadEffortOCP (t T g : ℝ) (mL mL' : ℝ → ℝ) (xL' xL'' : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ σ in t..(t + T), netThrustInput g mL mL' xL' xL'' σ ⬝ᵥ netThrustInput g mL mL' xL' xL'' σ
/-- Constant-mass reduction of `quadEffortOCP` to `m ^ 2 * tensionSplineAction` with $\tau = 0$. -/
theorem quadEffortOCP_constMass (t T g m : ℝ) (xL' xL'' : ℝ → Fin 3 → ℝ) :
    quadEffortOCP t T g (constMassModel m) (fun _ ↦ 0) xL' xL'' =
      m ^ 2 * tensionSplineAction t T g 0 xL' xL'' := by
  unfold quadEffortOCP tensionSplineAction; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [netThrustInput, constMassModel_apply, tensionSplineIntegrand, zero_smul, add_zero,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, zero_mul]; ring
/-- Specific mechanical energy $H(\sigma) := \frac{1}{2} \|\dot{x}_L\|^2 + g (e_3 \cdot x_L)$. -/
def loadSpecificEnergy (g : ℝ) (xL xL' : ℝ → Fin 3 → ℝ) (σ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (xL' σ ⬝ᵥ xL' σ) + g * (e3Vec ⬝ᵥ xL σ)
/-- Energy-rate identity $\dot{H}(\sigma) = (\ddot{x}_L + g e_3) \cdot \dot{x}_L$. -/
theorem hasDerivAt_loadSpecificEnergy (g : ℝ) (xL xL' xL'' : ℝ → Fin 3 → ℝ) {σ : ℝ}
    (hxL : HasDerivAt xL (xL' σ) σ) (hxL' : HasDerivAt xL' (xL'' σ) σ) :
    HasDerivAt (loadSpecificEnergy g xL xL') ((xL'' σ + g • e3Vec) ⬝ᵥ xL' σ) σ := by
  unfold loadSpecificEnergy
  refine (((Dynamics.hasDerivAt_dotProduct hxL' hxL').const_mul (1 / 2 : ℝ)).add
    ((Dynamics.hasDerivAt_dotProduct (hasDerivAt_const σ e3Vec) hxL).const_mul g)).congr_deriv ?_
  simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, zero_add, smul_eq_mul,
    dotProduct_comm (xL' σ) (xL'' σ)]; ring
/-- Factoring the net thrust vector via the relative mass-rate
$\alpha(\sigma) = \dot{m}_L(\sigma) / m_L(\sigma)$. -/
theorem netThrustInput_eq_smul_relativeMassRate (g : ℝ) (mL mL' α : ℝ → ℝ)
    (xL' xL'' : ℝ → Fin 3 → ℝ) {σ : ℝ} (hmL : mL σ ≠ 0) (hα : α σ = mL' σ / mL σ) :
    netThrustInput g mL mL' xL' xL'' σ = mL σ • (xL'' σ + g • e3Vec + α σ • xL' σ) := by
  ext i; simp only [netThrustInput, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα]; field_simp
/-- Time-varying relative mass-rate decomposition of the normalized quadratic thrust effort into
a tension-spline integral with $\tau(\sigma) = \alpha(\sigma)^2$, an endpoint energy boundary
term, and a remainder proportional to $\dot{\alpha}(\sigma) H(\sigma)$. -/
theorem normalizedQuadEffort_eq_tensionSplineAction_timeVarying (t T g : ℝ)
    (α α' : ℝ → ℝ) (xL xL' xL'' : ℝ → Fin 3 → ℝ)
    (hα'c : ContinuousOn α' (Set.uIcc t (t + T)))
    (hxL'c : ContinuousOn xL' (Set.uIcc t (t + T)))
    (hxL''c : ContinuousOn xL'' (Set.uIcc t (t + T)))
    (hα : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt α (α' σ) σ)
    (hxL : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt xL (xL' σ) σ)
    (hxL' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt xL' (xL'' σ) σ) :
    (∫ σ in t..(t + T),
        ((xL'' σ + g • e3Vec + α σ • xL' σ) ⬝ᵥ (xL'' σ + g • e3Vec + α σ • xL' σ))) =
      (∫ σ in t..(t + T),
        ((xL'' σ + g • e3Vec) ⬝ᵥ (xL'' σ + g • e3Vec) + (α σ) ^ 2 * (xL' σ ⬝ᵥ xL' σ))) +
      2 * (α (t + T) * loadSpecificEnergy g xL xL' (t + T) -
        α t * loadSpecificEnergy g xL xL' t) -
      2 * ∫ σ in t..(t + T), α' σ * loadSpecificEnergy g xL xL' σ := by
  have hαc : ContinuousOn α (Set.uIcc t (t + T)) :=
    fun σ hσ ↦ (hα σ hσ).continuousAt.continuousWithinAt
  have hxLc : ContinuousOn xL (Set.uIcc t (t + T)) :=
    fun σ hσ ↦ (hxL σ hσ).continuousAt.continuousWithinAt
  have hHc : ContinuousOn (loadSpecificEnergy g xL xL') (Set.uIcc t (t + T)) :=
    (continuousOn_const.mul (continuousOn_dotProduct hxL'c hxL'c)).add
      (continuousOn_const.mul (continuousOn_dotProduct continuousOn_const hxLc))
  have hexp : ∀ σ, (xL'' σ + g • e3Vec + α σ • xL' σ) ⬝ᵥ (xL'' σ + g • e3Vec + α σ • xL' σ) =
      ((xL'' σ + g • e3Vec) ⬝ᵥ (xL'' σ + g • e3Vec) + (α σ) ^ 2 * (xL' σ ⬝ᵥ xL' σ)) +
        2 * (α σ * ((xL'' σ + g • e3Vec) ⬝ᵥ xL' σ)) := fun σ ↦ by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (xL' σ)]; ring
  have hI1 : IntervalIntegrable
      (fun σ ↦ (xL'' σ + g • e3Vec) ⬝ᵥ (xL'' σ + g • e3Vec) + (α σ) ^ 2 * (xL' σ ⬝ᵥ xL' σ))
      volume t (t + T) :=
    ((continuousOn_dotProduct (hxL''c.add continuousOn_const) (hxL''c.add continuousOn_const)).add
      ((hαc.pow 2).mul (continuousOn_dotProduct hxL'c hxL'c))).intervalIntegrable
  have hI2 : IntervalIntegrable
      (fun σ ↦ α σ * ((xL'' σ + g • e3Vec) ⬝ᵥ xL' σ)) volume t (t + T) :=
    (hαc.mul (continuousOn_dotProduct (hxL''c.add continuousOn_const) hxL'c)).intervalIntegrable
  have hIrem : IntervalIntegrable
      (fun σ ↦ α' σ * loadSpecificEnergy g xL xL' σ) volume t (t + T) :=
    (hα'c.mul hHc).intervalIntegrable
  have hprim : ∀ σ ∈ Set.uIcc t (t + T),
      HasDerivAt (fun s ↦ α s * loadSpecificEnergy g xL xL' s)
        (α' σ * loadSpecificEnergy g xL xL' σ + α σ * ((xL'' σ + g • e3Vec) ⬝ᵥ xL' σ)) σ :=
    fun σ hσ ↦ (hα σ hσ).mul (hasDerivAt_loadSpecificEnergy g xL xL' xL'' (hxL σ hσ) (hxL' σ hσ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hIrem.add hI2)
  rw [intervalIntegral.integral_add hIrem hI2] at hftc
  rw [intervalIntegral.integral_congr fun σ _ ↦ hexp σ,
    intervalIntegral.integral_add hI1 (hI2.const_mul 2), intervalIntegral.integral_const_mul]
  linarith
/-- Normalized net-thrust effort decomposition for constant relative mass-rate $\alpha$. -/
theorem normalizedQuadEffort_eq_tensionSplineAction_add_boundary (t T g α : ℝ)
    (xL xL' xL'' : ℝ → Fin 3 → ℝ) (hxL'c : ContinuousOn xL' (Set.uIcc t (t + T)))
    (hxL''c : ContinuousOn xL'' (Set.uIcc t (t + T)))
    (hxL : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt xL (xL' σ) σ)
    (hxL' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt xL' (xL'' σ) σ) :
    (∫ σ in t..(t + T), ((xL'' σ + g • e3Vec + α • xL' σ) ⬝ᵥ (xL'' σ + g • e3Vec + α • xL' σ))) =
      tensionSplineAction t T g (α ^ 2) xL' xL'' +
        2 * α * (loadSpecificEnergy g xL xL' (t + T) - loadSpecificEnergy g xL xL' t) := by
  have h := normalizedQuadEffort_eq_tensionSplineAction_timeVarying t T g (fun _ ↦ α) (fun _ ↦ 0)
    xL xL' xL'' continuousOn_const hxL'c hxL''c (fun σ _ ↦ hasDerivAt_const σ α) hxL hxL'
  unfold tensionSplineAction tensionSplineIntegrand
  simp only [zero_mul, intervalIntegral.integral_zero, mul_zero, sub_zero] at h
  linarith
/-- First-order remainder bound showing that the time-varying relative mass-rate remainder is
bounded by $2 (\sup |\dot{\alpha}|) (\sup |H|) T$. -/
theorem abs_normalizedQuadEffort_remainder_le {t T g A' Hmax : ℝ} (hT : 0 ≤ T)
    (α' : ℝ → ℝ) (xL xL' : ℝ → Fin 3 → ℝ)
    (hα' : ∀ σ ∈ Set.Icc t (t + T), |α' σ| ≤ A')
    (hH : ∀ σ ∈ Set.Icc t (t + T), |loadSpecificEnergy g xL xL' σ| ≤ Hmax) :
    |2 * ∫ σ in t..(t + T), α' σ * loadSpecificEnergy g xL xL' σ| ≤ 2 * A' * Hmax * T := by
  have hbound : ∀ σ ∈ Set.uIoc t (t + T), ‖α' σ * loadSpecificEnergy g xL xL' σ‖ ≤ A' * Hmax := by
    intro σ hσ; rw [Set.uIoc_of_le (by linarith)] at hσ
    have hσ' : σ ∈ Set.Icc t (t + T) := ⟨hσ.1.le, hσ.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hα' σ hσ') (hH σ hσ') (abs_nonneg _)
      (le_trans (abs_nonneg _) (hα' σ hσ'))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hT] at hint
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]; linarith
/-- Exact normalized effort reduction for the viscous-leak mass model
$m_L(\sigma) = m_0 e^{-\lambda \sigma}$ with constant relative mass-rate $\alpha = -\lambda$. -/
theorem viscousLeak_normalizedQuadEffort_exact {t T g m₀ lam : ℝ} (hm₀ : m₀ ≠ 0)
    (xL xL' xL'' : ℝ → Fin 3 → ℝ)
    (hxL'c : ContinuousOn xL' (Set.uIcc t (t + T)))
    (hxL''c : ContinuousOn xL'' (Set.uIcc t (t + T)))
    (hxL : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt xL (xL' σ) σ)
    (hxL' : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt xL' (xL'' σ) σ) :
    (∫ σ in t..(t + T),
      let v := (viscousLeakMassModel m₀ lam σ)⁻¹ •
        netThrustInput g (viscousLeakMassModel m₀ lam) (viscousLeakMassRate m₀ lam) xL' xL'' σ
      v ⬝ᵥ v) =
    tensionSplineAction t T g (lam ^ 2) xL' xL'' -
      2 * lam * (loadSpecificEnergy g xL xL' (t + T) - loadSpecificEnergy g xL xL' t) := by
  have hcongr : ∀ σ ∈ Set.uIcc t (t + T),
      let v := (viscousLeakMassModel m₀ lam σ)⁻¹ •
        netThrustInput g (viscousLeakMassModel m₀ lam) (viscousLeakMassRate m₀ lam) xL' xL'' σ
      v ⬝ᵥ v =
        (xL'' σ + g • e3Vec + (-lam) • xL' σ) ⬝ᵥ (xL'' σ + g • e3Vec + (-lam) • xL' σ) := by
    intro σ _
    have hm_ne : viscousLeakMassModel m₀ lam σ ≠ 0 := mul_ne_zero hm₀ (Real.exp_ne_zero _)
    have hfac := netThrustInput_eq_smul_relativeMassRate g
      (viscousLeakMassModel m₀ lam) (viscousLeakMassRate m₀ lam) (fun _ ↦ -lam) xL' xL'' hm_ne
      (viscousLeak_relativeMassRate hm₀ lam σ).symm
    dsimp only; rw [hfac, inv_smul_smul₀ hm_ne]
  rw [intervalIntegral.integral_congr hcongr,
    normalizedQuadEffort_eq_tensionSplineAction_add_boundary t T g (-lam) xL xL' xL''
      hxL'c hxL''c hxL hxL']
  simp only [neg_sq]; ring
/-! ## 4. Minimum-Jerk Quintic Splines (Section III-B, line 685) -/
/-- Minimum-jerk action functional $\int_t^{t + T} \|\dddot{x}(\sigma)\|^2 \, d\sigma$. -/
def jerkAction (t T : ℝ) (x''' : ℝ → Fin 3 → ℝ) : ℝ := ∫ σ in t..(t + T), (x''' σ ⬝ᵥ x''' σ)
/-- Quintic polynomial curve $\sum_{k=0}^5 \sigma^k c_k$. -/
def quinticSplineCurve (c₀ c₁ c₂ c₃ c₄ c₅ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  c₀ + σ • c₁ + (σ ^ 2) • c₂ + (σ ^ 3) • c₃ + (σ ^ 4) • c₄ + (σ ^ 5) • c₅
/-- First derivative $x^{(1)}(\sigma)$ of `quinticSplineCurve`. -/
def quinticSplineCurveD1 (c₁ c₂ c₃ c₄ c₅ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  c₁ + (2 * σ) • c₂ + (3 * σ ^ 2) • c₃ + (4 * σ ^ 3) • c₄ + (5 * σ ^ 4) • c₅
/-- Second derivative $x^{(2)}(\sigma)$ of `quinticSplineCurve`. -/
def quinticSplineCurveD2 (c₂ c₃ c₄ c₅ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  (2 : ℝ) • c₂ + (6 * σ) • c₃ + (12 * σ ^ 2) • c₄ + (20 * σ ^ 3) • c₅
/-- Third derivative $x^{(3)}(\sigma)$ of `quinticSplineCurve`. -/
def quinticSplineCurveD3 (c₃ c₄ c₅ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ :=
  (6 : ℝ) • c₃ + (24 * σ) • c₄ + (60 * σ ^ 2) • c₅
/-- Fourth derivative $x^{(4)}(\sigma)$ of `quinticSplineCurve`. -/
def quinticSplineCurveD4 (c₄ c₅ : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℝ := (24 : ℝ) • c₄ + (120 * σ) • c₅
/-- Fifth derivative $x^{(5)}(\sigma)$ of `quinticSplineCurve`. -/
def quinticSplineCurveD5 (c₅ : Fin 3 → ℝ) (_σ : ℝ) : Fin 3 → ℝ := (120 : ℝ) • c₅
/-- Sixth derivative $x^{(6)}(\sigma) = 0$ of `quinticSplineCurve`. -/
def quinticSplineCurveD6 (_σ : ℝ) : Fin 3 → ℝ := 0
/-- Derivative chain for `quinticSplineCurve` and satisfaction of $x^{(6)} = 0$. -/
theorem hasDerivAt_quinticSplineCurve_chain (c₀ c₁ c₂ c₃ c₄ c₅ : Fin 3 → ℝ) (σ : ℝ) :
    HasDerivAt (quinticSplineCurve c₀ c₁ c₂ c₃ c₄ c₅) (quinticSplineCurveD1 c₁ c₂ c₃ c₄ c₅ σ) σ ∧
      HasDerivAt (quinticSplineCurveD1 c₁ c₂ c₃ c₄ c₅) (quinticSplineCurveD2 c₂ c₃ c₄ c₅ σ) σ ∧
      HasDerivAt (quinticSplineCurveD2 c₂ c₃ c₄ c₅) (quinticSplineCurveD3 c₃ c₄ c₅ σ) σ ∧
      HasDerivAt (quinticSplineCurveD3 c₃ c₄ c₅) (quinticSplineCurveD4 c₄ c₅ σ) σ ∧
      HasDerivAt (quinticSplineCurveD4 c₄ c₅) (quinticSplineCurveD5 c₅ σ) σ ∧
      HasDerivAt (quinticSplineCurveD5 c₅) (quinticSplineCurveD6 σ) σ ∧
      quinticSplineCurveD6 σ = 0 := by
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
    hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
    hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_const σ ((120 : ℝ) • c₅), rfl⟩
  · simp only [quinticSplineCurve, quinticSplineCurveD1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ i + s * c₁ i) (c₁ i) σ := by
      simpa using ((hasDerivAt_id σ).mul_const (c₁ i)).const_add (c₀ i)
    exact (((((h1.add ((hasDerivAt_pow 2 σ).mul_const (c₂ i))).add
      ((hasDerivAt_pow 3 σ).mul_const (c₃ i))).add
      ((hasDerivAt_pow 4 σ).mul_const (c₄ i))).add
      ((hasDerivAt_pow 5 σ).mul_const (c₅ i))).congr_deriv (by ring))
  · simp only [quinticSplineCurveD1, quinticSplineCurveD2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (((((((hasDerivAt_id σ).const_mul 2).mul_const (c₂ i)).const_add (c₁ i)).add
      (((hasDerivAt_pow 2 σ).const_mul 3).mul_const (c₃ i))).add
      (((hasDerivAt_pow 3 σ).const_mul 4).mul_const (c₄ i))).add
      (((hasDerivAt_pow 4 σ).const_mul 5).mul_const (c₅ i))).congr_deriv (by ring)
  · simp only [quinticSplineCurveD2, quinticSplineCurveD3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((((((hasDerivAt_id σ).const_mul 6).mul_const (c₃ i)).const_add (2 * c₂ i)).add
      (((hasDerivAt_pow 2 σ).const_mul 12).mul_const (c₄ i))).add
      (((hasDerivAt_pow 3 σ).const_mul 20).mul_const (c₅ i))).congr_deriv (by ring)
  · simp only [quinticSplineCurveD3, quinticSplineCurveD4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (((((hasDerivAt_id σ).const_mul 24).mul_const (c₄ i)).const_add (6 * c₃ i)).add
      (((hasDerivAt_pow 2 σ).const_mul 60).mul_const (c₅ i))).congr_deriv (by ring)
  · simp only [quinticSplineCurveD4, quinticSplineCurveD5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((((hasDerivAt_id σ).const_mul 120).mul_const (c₅ i)).const_add
      (24 * c₄ i)).congr_deriv (by ring)
/-- Three-fold integration-by-parts primitive
$x^{(3)} \cdot \eta^{(2)} - x^{(4)} \cdot \eta^{(1)} + x^{(5)} \cdot \eta$. -/
def jerkIBPPrimitive (x3 x4 x5 η η1 η2 : ℝ → Fin 3 → ℝ) (σ : ℝ) : ℝ :=
  x3 σ ⬝ᵥ η2 σ - x4 σ ⬝ᵥ η1 σ + x5 σ ⬝ᵥ η σ
/-- Pointwise derivative identity for the minimum-jerk integration-by-parts primitive. -/
theorem hasDerivAt_jerkIBPPrimitive (x3 x4 x5 x6 η η1 η2 η3 : ℝ → Fin 3 → ℝ) {σ : ℝ}
    (hx3 : HasDerivAt x3 (x4 σ) σ) (hx4 : HasDerivAt x4 (x5 σ) σ)
    (hx5 : HasDerivAt x5 (x6 σ) σ) (hη : HasDerivAt η (η1 σ) σ)
    (hη1 : HasDerivAt η1 (η2 σ) σ) (hη2 : HasDerivAt η2 (η3 σ) σ) :
    HasDerivAt (jerkIBPPrimitive x3 x4 x5 η η1 η2) (x3 σ ⬝ᵥ η3 σ + x6 σ ⬝ᵥ η σ) σ := by
  unfold jerkIBPPrimitive
  exact (((Dynamics.hasDerivAt_dotProduct hx3 hη2).sub
    (Dynamics.hasDerivAt_dotProduct hx4 hη1)).add
    (Dynamics.hasDerivAt_dotProduct hx5 hη)).congr_deriv (by ring)
/-- Global optimality of $C^6$ curves satisfying $x^{(6)} = 0$ for `jerkAction` against all
$C^3$ perturbations with vanishing position, velocity, and acceleration at $t$ and $t + T$. -/
theorem jerkAction_le_of_sixthDeriv_zero {t T : ℝ} (hT : 0 ≤ T)
    (x3 x4 x5 x6 η η1 η2 η3 : ℝ → Fin 3 → ℝ)
    (hx3c : ContinuousOn x3 (Set.uIcc t (t + T))) (hη3c : ContinuousOn η3 (Set.uIcc t (t + T)))
    (hx3 : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x3 (x4 σ) σ)
    (hx4 : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x4 (x5 σ) σ)
    (hx5 : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt x5 (x6 σ) σ)
    (hη : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt η (η1 σ) σ)
    (hη1 : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt η1 (η2 σ) σ)
    (hη2 : ∀ σ ∈ Set.uIcc t (t + T), HasDerivAt η2 (η3 σ) σ)
    (hode : ∀ σ ∈ Set.uIcc t (t + T), x6 σ = 0)
    (hηt : η t = 0) (hηT : η (t + T) = 0) (hη1t : η1 t = 0) (hη1T : η1 (t + T) = 0)
    (hη2t : η2 t = 0) (hη2T : η2 (t + T) = 0) :
    jerkAction t T x3 ≤ jerkAction t T (fun σ ↦ x3 σ + η3 σ) := by
  unfold jerkAction
  have hexp : ∀ σ, (x3 σ + η3 σ) ⬝ᵥ (x3 σ + η3 σ) =
      (x3 σ ⬝ᵥ x3 σ + 2 * (x3 σ ⬝ᵥ η3 σ)) + η3 σ ⬝ᵥ η3 σ := fun σ ↦ by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (η3 σ)]; ring
  have hI0 : IntervalIntegrable (fun σ ↦ x3 σ ⬝ᵥ x3 σ) volume t (t + T) :=
    (continuousOn_dotProduct hx3c hx3c).intervalIntegrable
  have hI1 : IntervalIntegrable (fun σ ↦ x3 σ ⬝ᵥ η3 σ) volume t (t + T) :=
    (continuousOn_dotProduct hx3c hη3c).intervalIntegrable
  have hI2 : IntervalIntegrable (fun σ ↦ η3 σ ⬝ᵥ η3 σ) volume t (t + T) :=
    (continuousOn_dotProduct hη3c hη3c).intervalIntegrable
  have hfirst : (∫ σ in t..(t + T), x3 σ ⬝ᵥ η3 σ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ hσ ↦ by
      have hd := hasDerivAt_jerkIBPPrimitive x3 x4 x5 x6 η η1 η2 η3
        (hx3 σ hσ) (hx4 σ hσ) (hx5 σ hσ) (hη σ hσ) (hη1 σ hσ) (hη2 σ hσ)
      rwa [hode σ hσ, zero_dotProduct, add_zero] at hd) hI1]
    simp [jerkIBPPrimitive, hηt, hηT, hη1t, hη1T, hη2t, hη2T]
  rw [intervalIntegral.integral_congr fun σ _ ↦ hexp σ,
    intervalIntegral.integral_add (hI0.add (hI1.const_mul 2)) hI2,
    intervalIntegral.integral_add hI0 (hI1.const_mul 2), intervalIntegral.integral_const_mul,
    hfirst, mul_zero, add_zero]
  linarith [intervalIntegral.integral_nonneg (μ := volume) (a := t) (b := t + T) (by linarith)
    fun σ _ ↦ dotProduct_self_nonneg (η3 σ)]
/-- Every $C^6$ solution of $x^{(6)} = 0$ on $[t, t + T]$ is a `quinticSplineCurve`. -/
theorem eq_quinticSplineCurve_of_sixthDeriv_zero {t T : ℝ} (x x1 x2 x3 x4 x5 x6 : ℝ → Fin 3 → ℝ)
    (hx : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x (x1 σ) σ)
    (hx1 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x1 (x2 σ) σ)
    (hx2 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x2 (x3 σ) σ)
    (hx3 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x3 (x4 σ) σ)
    (hx4 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x4 (x5 σ) σ)
    (hx5 : ∀ σ ∈ Set.Icc t (t + T), HasDerivAt x5 (x6 σ) σ)
    (hode : ∀ σ ∈ Set.Icc t (t + T), x6 σ = 0) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ : Fin 3 → ℝ,
      ∀ σ ∈ Set.Icc t (t + T), x σ = quinticSplineCurve c₀ c₁ c₂ c₃ c₄ c₅ σ := by
  let c₅ : Fin 3 → ℝ := (1 / 120 : ℝ) • x5 t
  have hx5_eq : ∀ σ ∈ Set.Icc t (t + T), x5 σ = quinticSplineCurveD5 c₅ σ := fun σ hσ ↦ by
    have h := eq_const_of_hasDerivAt_zero_on_Icc (fun s hs ↦ (hx5 s hs).congr_deriv (hode s hs)) hσ
    ext i; have hi := congrFun h i; simp only [quinticSplineCurveD5, c₅, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨v₄, hv₄⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx4
    (fun σ _ ↦ (hasDerivAt_quinticSplineCurve_chain 0 0 0 0 0 c₅ σ).2.2.2.2.1) hx5_eq
  let c₄ : Fin 3 → ℝ := (1 / 24 : ℝ) • v₄
  have hx4_eq : ∀ σ ∈ Set.Icc t (t + T), x4 σ = quinticSplineCurveD4 c₄ c₅ σ := fun σ hσ ↦ by
    rw [hv₄ σ hσ]; ext i; simp [quinticSplineCurveD4, c₄]
  obtain ⟨v₃, hv₃⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx3
    (fun σ _ ↦ (hasDerivAt_quinticSplineCurve_chain 0 0 0 0 c₄ c₅ σ).2.2.2.1) hx4_eq
  let c₃ : Fin 3 → ℝ := (1 / 6 : ℝ) • v₃
  have hx3_eq : ∀ σ ∈ Set.Icc t (t + T), x3 σ = quinticSplineCurveD3 c₃ c₄ c₅ σ := fun σ hσ ↦ by
    rw [hv₃ σ hσ]; ext i; simp [quinticSplineCurveD3, c₃]; ring
  obtain ⟨v₂, hv₂⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx2
    (fun σ _ ↦ (hasDerivAt_quinticSplineCurve_chain 0 0 0 c₃ c₄ c₅ σ).2.2.1) hx3_eq
  let c₂ : Fin 3 → ℝ := (1 / 2 : ℝ) • v₂
  have hx2_eq : ∀ σ ∈ Set.Icc t (t + T), x2 σ = quinticSplineCurveD2 c₂ c₃ c₄ c₅ σ :=
    fun σ hσ ↦ by rw [hv₂ σ hσ]; ext i; simp [quinticSplineCurveD2, c₂]; ring
  obtain ⟨c₁, hc₁⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx1
    (fun σ _ ↦ (hasDerivAt_quinticSplineCurve_chain 0 0 c₂ c₃ c₄ c₅ σ).2.1) hx2_eq
  have hx1_eq : ∀ σ ∈ Set.Icc t (t + T), x1 σ = quinticSplineCurveD1 c₁ c₂ c₃ c₄ c₅ σ :=
    fun σ hσ ↦ by rw [hc₁ σ hσ]; ext i; simp [quinticSplineCurveD1]; ring
  obtain ⟨c₀, hc₀⟩ := exists_add_const_of_hasDerivAt_eq_on_Icc hx
    (fun σ _ ↦ (hasDerivAt_quinticSplineCurve_chain 0 c₁ c₂ c₃ c₄ c₅ σ).1) hx1_eq
  exact ⟨c₀, c₁, c₂, c₃, c₄, c₅,
    fun σ hσ ↦ by rw [hc₀ σ hσ]; ext i; simp [quinticSplineCurve]; ring⟩
end Papers.arxiv_2602_24260
end
end
