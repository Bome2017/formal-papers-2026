module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael Lopez,
   "Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection",
   arXiv:2606.26864, https://arxiv.org/abs/2606.26864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Papers.arxiv_2606_26864.Basic
public import TauCeti.Analysis.Green.Jordan
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries on Generalized Curvatures and Total Curvature Integrals

Formalization of Section 2 of Muhittin Evren Aydin and Rafael López,
*Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection*
(`arXiv:2606.26864`), verified under standard Lean axioms (`0` sorrys).

## Main declarations

* `Papers.arxiv_2606_26864.tangentialCurvature_of_m_eq_zero`, `geodesicCurvature_of_m_eq_zero`,
  `tangentialCurvature_of_n_eq_zero`, `geodesicCurvature_of_n_eq_zero`: specialization of
  $\kappa_t$ and $\kappa_g$ when $m = 0$ or $n = 0$ (Proposition 2.1).
* `Papers.arxiv_2606_26864.CLConnection.translate`, `tangentialCurvature_translate`,
  `geodesicCurvature_translate`: translation covariance and invariance of $\kappa_t$ and
  $\kappa_g$.
* `Papers.arxiv_2606_26864.scaledCurve`, `isUnitSpeedOn_scaledCurve`,
  `unitTangent_scaledCurve`, `unitNormal_scaledCurve`, `frenetCurvature_scaledCurve`,
  `tangentialCurvature_scaledCurve`, `geodesicCurvature_sq_scaledCurve`: homothetic scaling laws
  under $\tilde{\gamma}(\tilde{s}) = c\gamma(\tilde{s}/c)$ for $c > 0$ (Proposition 2.2).
* `Papers.arxiv_2606_26864.toComplex`, `ofComplex`, `total_tangentialCurvature_eq_area_integral`,
  `total_tangentialCurvature_eq_zero_of_add_const`: Green's theorem area formula for the total
  tangential curvature $\oint_\gamma \kappa_t(s)\,ds$ and vanishing when $m + n$ is constant
  (Proposition 2.3).
* `Papers.arxiv_2606_26864.angleDeriv_toComplex_eq_frenetCurvature`,
  `total_frenetCurvature_eq_two_pi`, `total_geodesicCurvature_ge`,
  `total_geodesicCurvature_ge_of_m_eq_n`, `total_geodesicCurvature_unitCircle_eq`: Hopf's
  Umlaufsatz for unit-speed plane curves, the lower bound on total geodesic curvature
  $\oint_\gamma \kappa_g(s)\,ds$, and sharpness on the unit circle when $m = n = 0$
  (Proposition 2.4 and Remark 2.5).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_26864

/-! ### Vanishing of a Connection Coefficient (Proposition 2.1) -/

/-- Proposition 2.1(i), first identity: when $m(\gamma(s)) = 0$, the tangential curvature reduces to
$\kappa_t(s) = n(\gamma(s))\langle W, T(s)\rangle$. -/
theorem tangentialCurvature_of_m_eq_zero (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hm : conn.m (γ s) = 0) :
    tangentialCurvature conn γ s = conn.n (γ s) * ⟪conn.W, unitTangent γ s⟫ := by
  rw [tangentialCurvature_def, hm, zero_add]

/-- Proposition 2.1(i), second identity: when $m(\gamma(s)) = 0$, the geodesic curvature
reduces to
$\kappa_g(s) = \sqrt{(\kappa(s) + n(\gamma(s))\langle W, N(s)\rangle)^2 + \kappa(s)^2}$. -/
theorem geodesicCurvature_of_m_eq_zero (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hm : conn.m (γ s) = 0) :
    geodesicCurvature conn γ s =
      Real.sqrt ((frenetCurvature γ s +
        conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) ^ 2 +
        (frenetCurvature γ s) ^ 2) := by
  rw [geodesicCurvature_def, hm, zero_mul, zero_sub, neg_sq]

/-- Proposition 2.1(ii), first identity: when $n(\gamma(s)) = 0$, the tangential curvature
reduces to $\kappa_t(s) = m(\gamma(s))\langle W, T(s)\rangle$. -/
theorem tangentialCurvature_of_n_eq_zero (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hn : conn.n (γ s) = 0) :
    tangentialCurvature conn γ s = conn.m (γ s) * ⟪conn.W, unitTangent γ s⟫ := by
  rw [tangentialCurvature_def, hn, add_zero]

/-- Proposition 2.1(ii), second identity: when $n(\gamma(s)) = 0$, the geodesic curvature
reduces to
$\kappa_g(s) = \sqrt{\kappa(s)^2 + (m(\gamma(s))\langle W, N(s)\rangle - \kappa(s))^2}$. -/
theorem geodesicCurvature_of_n_eq_zero (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hn : conn.n (γ s) = 0) :
    geodesicCurvature conn γ s =
      Real.sqrt ((frenetCurvature γ s) ^ 2 +
        (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ -
          frenetCurvature γ s) ^ 2) := by
  rw [geodesicCurvature_def, hn, zero_mul, add_zero]

/-! ### Translation Invariance -/

/-- Translate a `CLConnection` by a vector $v_0 \in \mathbb{R}^2$, shifting the coefficient
functions to $m_{\mathrm{trans}}(p) = m(p - v_0)$ and $n_{\mathrm{trans}}(p) = n(p - v_0)$ while
preserving the constant unit vector field $W$. -/
def CLConnection.translate (conn : CLConnection) (v₀ : EuclideanSpace ℝ (Fin 2)) :
    CLConnection where
  W := conn.W
  hW := conn.hW
  m p := conn.m (p - v₀)
  n p := conn.n (p - v₀)

@[simp]
theorem CLConnection.translate_W (conn : CLConnection) (v₀ : EuclideanSpace ℝ (Fin 2)) :
    (conn.translate v₀).W = conn.W := rfl

@[simp]
theorem CLConnection.translate_m (conn : CLConnection) (v₀ p : EuclideanSpace ℝ (Fin 2)) :
    (conn.translate v₀).m p = conn.m (p - v₀) := rfl

@[simp]
theorem CLConnection.translate_n (conn : CLConnection) (v₀ p : EuclideanSpace ℝ (Fin 2)) :
    (conn.translate v₀).n p = conn.n (p - v₀) := rfl

theorem unitTangent_translate (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    unitTangent (fun t ↦ γ t + v₀) s = unitTangent γ s := by
  simp only [unitTangent_def]
  exact deriv_add_const v₀

theorem unitNormal_translate (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    unitNormal (fun t ↦ γ t + v₀) s = unitNormal γ s := by
  simp only [unitNormal_def, deriv_add_const]

theorem frenetCurvature_translate (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    frenetCurvature (fun t ↦ γ t + v₀) s = frenetCurvature γ s := by
  have hT : unitTangent (fun t ↦ γ t + v₀) = unitTangent γ :=
    funext (unitTangent_translate γ v₀)
  simp only [frenetCurvature_def, hT, unitNormal_translate]

/-- Translation invariance of tangential curvature: translating $\gamma$ by $v_0$ and shifting
$m, n$ by $-v_0$ leaves $\kappa_t$ unchanged. -/
theorem tangentialCurvature_translate (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    tangentialCurvature (conn.translate v₀) (fun t ↦ γ t + v₀) s =
      tangentialCurvature conn γ s := by
  simp only [tangentialCurvature_def, CLConnection.translate_W, CLConnection.translate_m,
    CLConnection.translate_n, add_sub_cancel_right, unitTangent_translate]

/-- Translation invariance of geodesic curvature: translating $\gamma$ by $v_0$ and shifting
$m, n$ by $-v_0$ leaves $\kappa_g$ unchanged. -/
theorem geodesicCurvature_translate (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    geodesicCurvature (conn.translate v₀) (fun t ↦ γ t + v₀) s =
      geodesicCurvature conn γ s := by
  simp only [geodesicCurvature_def, CLConnection.translate_W, CLConnection.translate_m,
    CLConnection.translate_n, add_sub_cancel_right, frenetCurvature_translate,
    unitNormal_translate]

/-- When $m$ and $n$ are constant, tangential curvature is invariant under translations of the
curve. -/
theorem tangentialCurvature_translate_of_const (conn : CLConnection)
    {m₀ n₀ : ℝ} (hm : ∀ p, conn.m p = m₀) (hn : ∀ p, conn.n p = n₀)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    tangentialCurvature conn (fun t ↦ γ t + v₀) s = tangentialCurvature conn γ s := by
  have hconn : conn.translate v₀ = conn := by
    ext p <;> simp [hm, hn]
  calc
    tangentialCurvature conn (fun t ↦ γ t + v₀) s
      = tangentialCurvature (conn.translate v₀) (fun t ↦ γ t + v₀) s := by rw [hconn]
    _ = tangentialCurvature conn γ s := tangentialCurvature_translate conn γ v₀ s

/-- When $m$ and $n$ are constant, geodesic curvature is invariant under translations of the
curve. -/
theorem geodesicCurvature_translate_of_const (conn : CLConnection)
    {m₀ n₀ : ℝ} (hm : ∀ p, conn.m p = m₀) (hn : ∀ p, conn.n p = n₀)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    geodesicCurvature conn (fun t ↦ γ t + v₀) s = geodesicCurvature conn γ s := by
  have hconn : conn.translate v₀ = conn := by
    ext p <;> simp [hm, hn]
  calc
    geodesicCurvature conn (fun t ↦ γ t + v₀) s
      = geodesicCurvature (conn.translate v₀) (fun t ↦ γ t + v₀) s := by rw [hconn]
    _ = geodesicCurvature conn γ s := geodesicCurvature_translate conn γ v₀ s

/-! ### Homothetic Scaling Laws (Proposition 2.2) -/

/-- Arc-length reparametrized homothetic rescaling
$\tilde{\gamma}(\tilde{s}) = c\,\gamma(\tilde{s}/c)$ of a plane curve $\gamma$ by
$c \in \mathbb{R}$. -/
def scaledCurve (c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  c • γ (s / c)

theorem scaledCurve_apply (c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    scaledCurve c γ s = c • γ (s / c) := rfl

theorem scaledCurve_mul {c : ℝ} (hc : c ≠ 0) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    scaledCurve c γ (c * s) = c • γ s := by
  simp [scaledCurve, mul_div_cancel_left₀ s hc]

private theorem deriv_scaledCurve_of_ne_zero {c : ℝ} (hc : c ≠ 0)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (scaledCurve c γ) t = deriv γ (t / c) := by
  by_cases hγ : DifferentiableAt ℝ γ (t / c)
  · have hdiv : HasDerivAt (fun u : ℝ ↦ u / c) c⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' t).div_const c
    have hcomp : HasDerivAt (fun u : ℝ ↦ γ (u / c)) (c⁻¹ • deriv γ (t / c)) t :=
      hγ.hasDerivAt.scomp t hdiv
    have hsmul : HasDerivAt (scaledCurve c γ) (c • (c⁻¹ • deriv γ (t / c))) t :=
      hcomp.const_smul c
    rw [hsmul.deriv, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rw [deriv_zero_of_not_differentiableAt hγ]
    refine deriv_zero_of_not_differentiableAt fun hd ↦ hγ ?_
    have hlin : DifferentiableAt ℝ (fun u : ℝ ↦ c * u) (t / c) :=
      differentiableAt_id.const_mul c
    have hd' : DifferentiableAt ℝ (scaledCurve c γ) (c * (t / c)) := by
      rwa [mul_div_cancel₀ t hc]
    have hcomp : DifferentiableAt ℝ (fun u : ℝ ↦ c⁻¹ • scaledCurve c γ (c * u)) (t / c) :=
      (hd'.comp (t / c) hlin).const_smul c⁻¹
    have heq : (fun u : ℝ ↦ c⁻¹ • scaledCurve c γ (c * u)) = γ := by
      ext u
      simp [scaledCurve, mul_div_cancel_left₀ u hc, smul_smul, inv_mul_cancel₀ hc]
    rwa [heq] at hcomp

/-- For $c > 0$, if $\gamma$ is unit-speed on $I$ and differentiable on $I$, then
$\tilde{\gamma}(\tilde{s}) = c\gamma(\tilde{s}/c)$ is unit-speed on $c I$. -/
theorem isUnitSpeedOn_scaledCurve {c : ℝ} (hc : 0 < c) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hspeed : IsUnitSpeedOn γ I) (hdiff : ∀ s ∈ I, DifferentiableAt ℝ γ s) :
    IsUnitSpeedOn (scaledCurve c γ) ((fun s ↦ c * s) '' I) := by
  rintro _ ⟨s, hs, rfl⟩
  have _ := hdiff s hs
  rw [deriv_scaledCurve_of_ne_zero hc.ne', mul_div_cancel_left₀ s hc.ne']
  exact hspeed s hs

/-- Invariance of the unit tangent vector under positive homothetic scaling:
$\tilde{T}(cs) = T(s)$. -/
theorem unitTangent_scaledCurve {c : ℝ} (hc : 0 < c)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    unitTangent (scaledCurve c γ) (c * s) = unitTangent γ s := by
  simp only [unitTangent_def]
  rw [deriv_scaledCurve_of_ne_zero hc.ne', mul_div_cancel_left₀ s hc.ne']

/-- Invariance of the unit normal vector under positive homothetic scaling:
$\tilde{N}(cs) = N(s)$. -/
theorem unitNormal_scaledCurve {c : ℝ} (hc : 0 < c)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    unitNormal (scaledCurve c γ) (c * s) = unitNormal γ s := by
  simp only [unitNormal_def]
  rw [deriv_scaledCurve_of_ne_zero hc.ne', mul_div_cancel_left₀ s hc.ne']

/-- Classical scaling law for the Frenet curvature under positive homothetic scaling:
$\tilde{\kappa}(cs) = \kappa(s) / c$. -/
theorem frenetCurvature_scaledCurve {c : ℝ} (hc : 0 < c)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    frenetCurvature (scaledCurve c γ) (c * s) = frenetCurvature γ s / c := by
  have hT_eq : unitTangent (scaledCurve c γ) = fun t ↦ unitTangent γ (t / c) := by
    ext t
    simp only [unitTangent_def]
    rw [deriv_scaledCurve_of_ne_zero hc.ne']
  have hdT : deriv (unitTangent (scaledCurve c γ)) (c * s) =
      c⁻¹ • deriv (unitTangent γ) s := by
    rw [hT_eq]
    by_cases hT : DifferentiableAt ℝ (unitTangent γ) s
    · have hdiv : HasDerivAt (fun u : ℝ ↦ u / c) c⁻¹ (c * s) := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' (c * s)).div_const c
      have hcomp : HasDerivAt (fun u : ℝ ↦ unitTangent γ (u / c))
          (c⁻¹ • deriv (unitTangent γ) s) (c * s) :=
        hT.hasDerivAt.scomp_of_eq (c * s) hdiv (mul_div_cancel_left₀ s hc.ne').symm
      exact hcomp.deriv
    · rw [deriv_zero_of_not_differentiableAt hT, smul_zero]
      refine deriv_zero_of_not_differentiableAt fun hd ↦ hT ?_
      have hlin : DifferentiableAt ℝ (fun u : ℝ ↦ c * u) s := differentiableAt_id.const_mul c
      have hcomp : DifferentiableAt ℝ (fun u : ℝ ↦ unitTangent γ ((c * u) / c)) s :=
        hd.comp s hlin
      have heq : (fun u : ℝ ↦ unitTangent γ ((c * u) / c)) = unitTangent γ := by
        ext u
        simp [mul_div_cancel_left₀ u hc.ne']
      rwa [heq] at hcomp
  rw [frenetCurvature_def, hdT, unitNormal_scaledCurve hc, inner_smul_left,
    RCLike.conj_to_real, frenetCurvature_def, inv_mul_eq_div]

/-- Proposition 2.2, first equation (`\eqref{eh}`): tangential curvature under homothetic
rescaling $\tilde{\gamma}(cs) = c\gamma(s)$ for $c > 0$. -/
theorem tangentialCurvature_scaledCurve (conn : CLConnection) {c : ℝ} (hc : 0 < c)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    tangentialCurvature conn (scaledCurve c γ) (c * s) =
      (conn.m (c • γ s) + conn.n (c • γ s)) * ⟪conn.W, unitTangent γ s⟫ := by
  rw [tangentialCurvature_def, scaledCurve_mul hc.ne', unitTangent_scaledCurve hc]

/-- Proposition 2.2, second equation (`\eqref{eh}`): squared geodesic curvature under homothetic
rescaling $\tilde{\gamma}(cs) = c\gamma(s)$ for $c > 0$. -/
theorem geodesicCurvature_sq_scaledCurve (conn : CLConnection) {c : ℝ} (hc : 0 < c)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (geodesicCurvature conn (scaledCurve c γ) (c * s)) ^ 2 =
      (frenetCurvature γ s / c + conn.n (c • γ s) * ⟪conn.W, unitNormal γ s⟫) ^ 2 +
        (conn.m (c • γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s / c) ^ 2 := by
  rw [geodesicCurvature_sq, scaledCurve_mul hc.ne', frenetCurvature_scaledCurve hc,
    unitNormal_scaledCurve hc]

/-! ### Complex Plane Identification and Total Tangential Curvature (Proposition 2.3) -/

/-- Identify a planar vector `v : EuclideanSpace ℝ (Fin 2)` with the complex number
`v 0 + v 1 * Complex.I`. -/
def toComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨v 0, v 1⟩

/-- Identify a complex number `z : ℂ` with the planar vector `vec2 z.re z.im`. -/
def ofComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 z.re z.im

@[simp]
theorem toComplex_re (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).re = v 0 := rfl

@[simp]
theorem toComplex_im (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).im = v 1 := rfl

@[simp]
theorem toComplex_vec2 (x y : ℝ) : toComplex (vec2 x y) = ⟨x, y⟩ := rfl

@[simp]
theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z :=
  Complex.ext rfl rfl

@[simp]
theorem ofComplex_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ofComplex (toComplex v) = v :=
  vec2_eta v

theorem toComplex_injective : Function.Injective toComplex :=
  Function.LeftInverse.injective ofComplex_toComplex

theorem ofComplex_injective : Function.Injective ofComplex :=
  Function.LeftInverse.injective toComplex_ofComplex

/-- `toComplex` as a continuous `ℝ`-linear map. -/
def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toComplex
      map_add' := fun _ _ ↦ Complex.ext rfl rfl
      map_smul' := fun _ _ ↦ by apply Complex.ext <;> simp [toComplex] }

/-- `ofComplex` as a continuous `ℝ`-linear map. -/
def ofComplexCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := ofComplex
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [ofComplex] }

@[simp]
theorem toComplexCLM_apply (v : EuclideanSpace ℝ (Fin 2)) : toComplexCLM v = toComplex v := by
  simp [toComplexCLM]

@[simp]
theorem ofComplexCLM_apply (z : ℂ) : ofComplexCLM z = ofComplex z := by
  simp [ofComplexCLM]

theorem norm_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ‖toComplex v‖ = ‖v‖ := by
  have hsq : ‖toComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_eq_coord]
    simp only [toComplex_re, toComplex_im]
    ring
  nlinarith [norm_nonneg (toComplex v), norm_nonneg v]

theorem deriv_toComplex_comp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    deriv (toComplex ∘ γ) s = toComplex (deriv γ s) := by
  have hfn : (⇑toComplexCLM ∘ γ) = toComplex ∘ γ :=
    funext fun t ↦ toComplexCLM_apply (γ t)
  by_cases hγ : DifferentiableAt ℝ γ s
  · rw [← hfn, ← toComplexCLM_apply]
    exact (toComplexCLM.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hγ, show toComplex 0 = 0 from Complex.ext rfl rfl]
    refine deriv_zero_of_not_differentiableAt fun hd ↦ hγ ?_
    have hcomp : DifferentiableAt ℝ (fun t ↦ ofComplexCLM (toComplex (γ t))) s :=
      ofComplexCLM.differentiableAt.comp s hd
    have heq : (fun t ↦ ofComplexCLM (toComplex (γ t))) = γ := by
      ext t
      rw [ofComplexCLM_apply, ofComplex_toComplex]
    rwa [heq] at hcomp

private theorem contDiff_one_ac_complex {η : ℝ → ℂ} {a b : ℝ} (hη : ContDiff ℝ 1 η) :
    AbsolutelyContinuousOnInterval η a b := by
  have hd_cont : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hex := isCompact_uIcc.exists_bound_of_continuousOn (s := Set.uIcc a b) hd_cont.continuousOn
  let C : ℝ := Classical.choose hex
  have hC : ∀ x ∈ Set.uIcc a b, ‖deriv η x‖ ≤ C := Classical.choose_spec hex
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K η (Set.uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hη.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

/-- Proposition 2.3 (`\label{totcu}`, `\eqref{k3}`): for a positively oriented $C^1$ unit-speed
simple closed curve $\gamma$ on $[0, L]$ ($0 < L$, $\gamma(0) = \gamma(L)$) and
$\nabla = (\cos\theta_0, \sin\theta_0; m, n)$ with $m, n$ of class $C^1$ on an open neighborhood $U$
of the bounded interior $\Omega$,
$$\int_0^L \kappa_t(s)\,ds = \iint_\Omega \left(\sin\theta_0\,\frac{\partial(m+n)}{\partial x} -
\cos\theta_0\,\frac{\partial(m+n)}{\partial y}\right)\,dx\,dy.$$ -/
theorem total_tangentialCurvature_eq_area_integral
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L θ₀ : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : 0 < L) (hγ : ContDiff ℝ 1 γ)
    (_hspeed : IsUnitSpeedOn γ (Set.Icc 0 L))
    (hclosed : γ 0 = γ L) (hinj : Set.InjOn γ (Set.Ico 0 L))
    (hsign : TauCeti.Contour.jordanSign (toComplex ∘ γ) 0 L = 1)
    (hU : IsOpen U)
    (hregion : ofComplex '' TauCeti.filledHull ((toComplex ∘ γ) '' Set.uIcc 0 L) ⊆ U)
    (hm : ContDiffOn ℝ 1 m U) (hn : ContDiffOn ℝ 1 n U) :
    ∫ s in (0 : ℝ)..L, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s =
      ∫ z in TauCeti.filledHull ((toComplex ∘ γ) '' Set.uIcc 0 L) \
          ((toComplex ∘ γ) '' Set.uIcc 0 L),
        (Real.sin θ₀ * fderiv ℝ (fun w ↦ (m + n) (ofComplex w)) z 1 -
          Real.cos θ₀ * fderiv ℝ (fun w ↦ (m + n) (ofComplex w)) z Complex.I) := by
  let η : ℝ → ℂ := toComplex ∘ γ
  let Uℂ : Set ℂ := ofComplex ⁻¹' U
  let P : ℂ → ℝ := fun z ↦ (m + n) (ofComplex z) * Real.cos θ₀
  let Q : ℂ → ℝ := fun z ↦ (m + n) (ofComplex z) * Real.sin θ₀
  have hη_fn : (⇑toComplexCLM ∘ γ) = η := funext fun t ↦ toComplexCLM_apply (γ t)
  have hη_cd : ContDiff ℝ 1 η := by
    rw [← hη_fn]
    exact toComplexCLM.contDiff.comp hγ
  have hη_ac : AbsolutelyContinuousOnInterval η 0 L := contDiff_one_ac_complex hη_cd
  have hη_closed : η 0 = η L := congrArg toComplex hclosed
  have hη_inj : Set.InjOn η (Set.Ico 0 L) :=
    toComplex_injective.injOn.comp hinj (Set.mapsTo_image γ (Set.Ico 0 L))
  have hUℂ : IsOpen Uℂ := hU.preimage ofComplexCLM.continuous
  have hregionℂ : TauCeti.filledHull (η '' Set.uIcc 0 L) ⊆ Uℂ :=
    Set.image_subset_iff.mp hregion
  have hmn_U : ContDiffOn ℝ 1 (m + n) U := hm.add hn
  have hof_fn : (⇑ofComplexCLM) = ofComplex := funext ofComplexCLM_apply
  have hmn_ℂ : ContDiffOn ℝ 1 (fun w ↦ (m + n) (ofComplex w)) Uℂ := by
    have hcomp := hmn_U.comp ofComplexCLM.contDiff.contDiffOn (Set.mapsTo_preimage ofComplex U)
    simpa only [hof_fn, Function.comp_def] using hcomp
  have hP : ContDiffOn ℝ 1 P Uℂ := hmn_ℂ.mul contDiffOn_const
  have hQ : ContDiffOn ℝ 1 Q Uℂ := hmn_ℂ.mul contDiffOn_const
  obtain ⟨_, _, hgreen⟩ :=
    TauCeti.Green.green_ac_jordan hL hη_ac hη_closed hη_inj hUℂ hregionℂ hP hQ
  have hcirc : ∀ s : ℝ,
      tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s =
        TauCeti.Green.circulationFun P Q η s := by
    intro s
    rw [tangentialCurvature_def, TauCeti.Green.circulationFun]
    have hdη : deriv η s = toComplex (deriv γ s) := deriv_toComplex_comp γ s
    simp only [CLConnection.ofAngle_W, CLConnection.ofAngle_m, CLConnection.ofAngle_n,
      unitTangent_def, inner_eq_coord, dirVec_apply_zero, dirVec_apply_one,
      P, Q, η, Function.comp_apply, ofComplex_toComplex, hdη, toComplex_re, toComplex_im,
      Pi.add_apply]
    ring
  have hD_meas : MeasurableSet (TauCeti.filledHull (η '' Set.uIcc 0 L) \ (η '' Set.uIcc 0 L)) :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hη_cd.continuous.continuousOn).isClosed).measurableSet
  have hcurl : Set.EqOn (TauCeti.Green.curl P Q)
      (fun z ↦ Real.sin θ₀ * fderiv ℝ (fun w ↦ (m + n) (ofComplex w)) z 1 -
        Real.cos θ₀ * fderiv ℝ (fun w ↦ (m + n) (ofComplex w)) z Complex.I)
      (TauCeti.filledHull (η '' Set.uIcc 0 L) \ (η '' Set.uIcc 0 L)) := by
    intro z hz
    have hzU : z ∈ Uℂ := hregionℂ hz.1
    have hdiff : DifferentiableAt ℝ (fun w ↦ (m + n) (ofComplex w)) z :=
      (hmn_ℂ.differentiableOn one_ne_zero z hzU).differentiableAt (hUℂ.mem_nhds hzU)
    have hfP : fderiv ℝ P z =
        Real.cos θ₀ • fderiv ℝ (fun w ↦ (m + n) (ofComplex w)) z :=
      (hdiff.hasFDerivAt.mul_const (Real.cos θ₀)).fderiv
    have hfQ : fderiv ℝ Q z =
        Real.sin θ₀ • fderiv ℝ (fun w ↦ (m + n) (ofComplex w)) z :=
      (hdiff.hasFDerivAt.mul_const (Real.sin θ₀)).fderiv
    rw [TauCeti.Green.curl, hfP, hfQ]
    simp only [smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_congr (fun s _ ↦ hcirc s), hgreen, hsign, Int.cast_one, one_mul,
    MeasureTheory.setIntegral_congr_fun hD_meas hcurl]

private theorem integral_tangentialCurvature_eq_zero_of_le (conn : CLConnection)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b lam : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (hclosed : γ a = γ b)
    (hconst : ∀ s ∈ Set.Icc a b, conn.m (γ s) + conn.n (γ s) = lam) :
    ∫ s in a..b, tangentialCurvature conn γ s = 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let F : ℝ → ℝ := fun s ↦ lam * ⟪conn.W, γ s⟫
    have hF_cont : ContinuousOn F (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_const.inner hγ.continuousOn)
    have hF_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt F (lam * ⟪conn.W, deriv γ s⟫) s := by
      intro s hs
      have hs_icc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
      have hnhds : Set.Icc a b ∈ nhds s :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Icc_self
      have hγs : DifferentiableAt ℝ γ s :=
        (hγ.differentiableOn one_ne_zero s hs_icc).differentiableAt hnhds
      have hinner := ((hasDerivAt_const s conn.W).inner ℝ hγs.hasDerivAt).const_mul lam
      simpa [F] using hinner
    have hint :
        IntervalIntegrable (fun s ↦ lam * ⟪conn.W, deriv γ s⟫) MeasureTheory.volume a b := by
      have hdw_cont : ContinuousOn (fun s ↦ lam * ⟪conn.W, derivWithin γ (Set.Icc a b) s⟫)
          (Set.Icc a b) :=
        continuousOn_const.mul (continuousOn_const.inner
          (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl))
      refine (hdw_cont.intervalIntegrable_of_Icc hab).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      have hne_end : ∀ᵐ s ∂MeasureTheory.volume, s ∉ ({a, b} : Set ℝ) := by
        simp only [MeasureTheory.ae_iff, not_not, Set.ofPred_mem_eq]
        exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero _
      filter_upwards [hne_end] with s hs_not hs_uIoc
      rw [Set.uIoc_of_le hab] at hs_uIoc
      have hs_icc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs_uIoc
      have hs_ioo : s ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hs_icc.1 (fun h ↦ hs_not (Or.inl h.symm)),
          lt_of_le_of_ne hs_uIoc.2 (fun h ↦ hs_not (Or.inr h))⟩
      have hnhds : Set.Icc a b ∈ nhds s :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_ioo) Set.Ioo_subset_Icc_self
      have hγs : DifferentiableAt ℝ γ s :=
        (hγ.differentiableOn one_ne_zero s hs_icc).differentiableAt hnhds
      rw [hγs.derivWithin ((uniqueDiffOn_Icc hlt) s hs_icc)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hF_deriv hint
      ((hF_cont a (Set.left_mem_Icc.mpr hab)).mono_left
        (nhdsWithin_le_of_mem
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hlt) Set.Ioo_subset_Icc_self)))
      ((hF_cont b (Set.right_mem_Icc.mpr hab)).mono_left
        (nhdsWithin_le_of_mem
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hlt) Set.Ioo_subset_Icc_self)))
    have hcongr : ∫ s in a..b, tangentialCurvature conn γ s =
        ∫ s in a..b, lam * ⟪conn.W, deriv γ s⟫ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab] at hs
      rw [tangentialCurvature_def, unitTangent_def, hconst s hs]
    rw [hcongr, hftc]
    simp [F, hclosed]

/-- Proposition 2.3, second part: if $m + n = \lambda \in \mathbb{R}$ is constant along a closed
$C^1$ curve $\gamma$ on $[0, L]$, then the total tangential curvature vanishes:
$\int_0^L \kappa_t(s)\,ds = 0$. -/
theorem total_tangentialCurvature_eq_zero_of_add_const (conn : CLConnection)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L lam : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.uIcc 0 L)) (hclosed : γ 0 = γ L)
    (hconst : ∀ s ∈ Set.uIcc 0 L, conn.m (γ s) + conn.n (γ s) = lam) :
    ∫ s in (0 : ℝ)..L, tangentialCurvature conn γ s = 0 := by
  rcases le_total 0 L with h0L | hL0
  · rw [Set.uIcc_of_le h0L] at hγ hconst
    exact integral_tangentialCurvature_eq_zero_of_le conn h0L hγ hclosed hconst
  · rw [Set.uIcc_of_ge hL0] at hγ hconst
    rw [intervalIntegral.integral_symm,
      integral_tangentialCurvature_eq_zero_of_le conn hL0 hγ hclosed.symm hconst, neg_zero]

/-! ### Hopf's Umlaufsatz and Lower Bound on Total Geodesic Curvature
(Proposition 2.4 & Remark 2.5) -/

/-- For a $C^2$ unit-speed curve $\gamma$, the complex angular velocity of $\gamma'$ equals the
signed Frenet curvature $\kappa$:
`TauCeti.angleDeriv (deriv (toComplex ∘ γ)) s = frenetCurvature γ s`. -/
theorem angleDeriv_toComplex_eq_frenetCurvature {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 2 γ) {s : ℝ} (hspeed : ‖deriv γ s‖ = 1) :
    TauCeti.angleDeriv (deriv (toComplex ∘ γ)) s = frenetCurvature γ s := by
  have hd_eq : deriv (toComplex ∘ γ) = fun t ↦ toComplex (unitTangent γ t) := by
    ext t
    rw [deriv_toComplex_comp, unitTangent_def]
  have hT_cd : ContDiff ℝ 1 (unitTangent γ) := by
    have hT_eq : unitTangent γ = deriv γ := funext (unitTangent_def γ)
    rw [hT_eq]
    exact (contDiff_succ_iff_deriv.mp hγ).2.2
  have hclm_fn : (⇑toComplexCLM ∘ unitTangent γ) = fun t ↦ toComplex (unitTangent γ t) :=
    funext fun t ↦ toComplexCLM_apply (unitTangent γ t)
  have hdd : deriv (deriv (toComplex ∘ γ)) s = toComplex (deriv (unitTangent γ) s) := by
    rw [hd_eq, ← hclm_fn, ← toComplexCLM_apply]
    exact (toComplexCLM.hasFDerivAt.comp_hasDerivAt s
      (hT_cd.differentiable one_ne_zero s).hasDerivAt).deriv
  have hnorm : ‖deriv (toComplex ∘ γ) s‖ = 1 := by
    rw [deriv_toComplex_comp, norm_toComplex, hspeed]
  rw [TauCeti.angleDeriv_apply, hnorm, one_pow, div_one, deriv_toComplex_comp, hdd,
    frenetCurvature_def, inner_eq_coord, unitNormal_def, rot90_apply_zero, rot90_apply_one]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, toComplex_re, toComplex_im]
  ring

private theorem isUnitSpeedOn_univ_of_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hper : Function.Periodic γ L) (hspeed : IsUnitSpeedOn γ (Set.Icc 0 L)) :
    IsUnitSpeedOn γ Set.univ := by
  intro s _
  let k : ℤ := ⌊s / L⌋
  have hmem : s - (k : ℝ) * L ∈ Set.Icc 0 L := by
    constructor
    · have hk : (k : ℝ) ≤ s / L := Int.floor_le (s / L)
      have := (le_div_iff₀ hL).mp hk
      linarith
    · have hk : s / L < (k : ℝ) + 1 := Int.lt_floor_add_one (s / L)
      have := (div_lt_iff₀ hL).mp hk
      linarith
  have hd_shift : deriv γ (s - (k : ℝ) * L) = deriv γ s := by
    have hper_k : (fun t ↦ γ (t - (k : ℝ) * L)) = γ := by
      refine funext fun t ↦ ?_
      have h := hper.int_mul (-k) t
      simpa [sub_eq_add_neg, neg_mul] using h
    have hlin : HasDerivAt (fun t : ℝ ↦ t - (k : ℝ) * L) 1 s := by
      simpa using (hasDerivAt_id' s).sub_const ((k : ℝ) * L)
    by_cases hγs : DifferentiableAt ℝ γ (s - (k : ℝ) * L)
    · have hc := (hγs.hasDerivAt.scomp s hlin).deriv
      change deriv (fun t ↦ γ (t - (k : ℝ) * L)) s = 1 • deriv γ (s - (k : ℝ) * L) at hc
      rw [one_smul, hper_k] at hc
      exact hc.symm
    · have hγs' : ¬ DifferentiableAt ℝ γ s := by
        intro hd
        have hlin' : DifferentiableAt ℝ (fun t : ℝ ↦ t + (k : ℝ) * L) (s - (k : ℝ) * L) :=
          differentiableAt_id.add_const _
        have hd' : DifferentiableAt ℝ γ ((s - (k : ℝ) * L) + (k : ℝ) * L) := by
          rwa [sub_add_cancel]
        have hc : DifferentiableAt ℝ (γ ∘ fun t : ℝ ↦ t + (k : ℝ) * L) (s - (k : ℝ) * L) :=
          hd'.comp (s - (k : ℝ) * L) hlin'
        have heq : (γ ∘ fun t : ℝ ↦ t + (k : ℝ) * L) = γ := funext (hper.int_mul k)
        exact hγs (heq ▸ hc)
      rw [deriv_zero_of_not_differentiableAt hγs, deriv_zero_of_not_differentiableAt hγs']
  rw [← hd_shift]
  exact hspeed _ hmem

/-- Hopf's Umlaufsatz for a positively oriented $L$-periodic $C^2$ unit-speed simple closed plane
curve: $\int_0^L \kappa(s)\,ds = 2\pi$. -/
theorem total_frenetCurvature_eq_two_pi {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ L)
    (hspeed : IsUnitSpeedOn γ (Set.Icc 0 L)) (hinj : Set.InjOn γ (Set.Ico 0 L))
    (hsign : TauCeti.Contour.jordanSign (toComplex ∘ γ) 0 L = 1) :
    ∫ s in (0 : ℝ)..L, frenetCurvature γ s = 2 * Real.pi := by
  have hspeed_all : IsUnitSpeedOn γ Set.univ := isUnitSpeedOn_univ_of_periodic hL hper hspeed
  have hη_fn : (⇑toComplexCLM ∘ γ) = toComplex ∘ γ :=
    funext fun t ↦ toComplexCLM_apply (γ t)
  have hη_cd : ContDiff ℝ 2 (toComplex ∘ γ) := by
    rw [← hη_fn]
    exact toComplexCLM.contDiff.comp hγ
  have hη_per : Function.Periodic (toComplex ∘ γ) L :=
    fun t ↦ congrArg toComplex (hper t)
  have hη_reg : ∀ t : ℝ, deriv (toComplex ∘ γ) t ≠ 0 := by
    intro t
    rw [← norm_ne_zero_iff, deriv_toComplex_comp, norm_toComplex, hspeed_all t (Set.mem_univ t)]
    exact one_ne_zero
  have hη_inj : Set.InjOn (toComplex ∘ γ) (Set.Ico 0 L) :=
    toComplex_injective.injOn.comp hinj (Set.mapsTo_image γ (Set.Ico 0 L))
  have hhopf := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign hL hη_cd hη_per hη_reg hη_inj
  rw [hsign, Int.cast_one, mul_one, TauCeti.turningIntegral_def] at hhopf
  have hcongr : ∫ s in (0 : ℝ)..L, frenetCurvature γ s =
      ∫ s in (0 : ℝ)..L, TauCeti.angleDeriv (deriv (toComplex ∘ γ)) s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact (angleDeriv_toComplex_eq_frenetCurvature hγ (hspeed_all s (Set.mem_univ s))).symm
  rw [hcongr, hhopf]

private theorem inv_sqrt_two_mul_abs_sub_le_sqrt_add_sq (A B : ℝ) :
    Real.sqrt 2⁻¹ * |A - B| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  rw [Real.sqrt_inv]
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlhs_nonneg : 0 ≤ (Real.sqrt 2)⁻¹ * |A - B| := by positivity
  have hrhs_nonneg : 0 ≤ Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_nonneg _
  have hsq_le : ((Real.sqrt 2)⁻¹ * |A - B|) ^ 2 ≤ (Real.sqrt (A ^ 2 + B ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, inv_pow, hsq2, sq_abs]
    nlinarith [sq_nonneg (A + B)]
  nlinarith

/-- Proposition 2.4, first inequality (`\eqref{eu}`): for a positively oriented $L$-periodic $C^2$
unit-speed simple closed curve $\gamma$ and a `CLConnection` with continuous coefficients $m, n$,
$$\int_0^L \kappa_g(s)\,ds \ge \frac{1}{\sqrt{2}}\left|4\pi + \int_0^L (n(\gamma(s)) -
m(\gamma(s)))\langle W, N(s)\rangle\,ds\right|.$$ -/
theorem total_geodesicCurvature_ge (conn : CLConnection)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ L)
    (hspeed : IsUnitSpeedOn γ (Set.Icc 0 L)) (hinj : Set.InjOn γ (Set.Ico 0 L))
    (hsign : TauCeti.Contour.jordanSign (toComplex ∘ γ) 0 L = 1)
    (hm : Continuous conn.m) (hn : Continuous conn.n) :
    Real.sqrt 2⁻¹ *
        |4 * Real.pi +
          ∫ s in (0 : ℝ)..L, (conn.n (γ s) - conn.m (γ s)) * ⟪conn.W, unitNormal γ s⟫| ≤
      ∫ s in (0 : ℝ)..L, geodesicCurvature conn γ s := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hT_cd : ContDiff ℝ 1 (unitTangent γ) := by
    have hT_eq : unitTangent γ = deriv γ := funext (unitTangent_def γ)
    rw [hT_eq]
    exact (contDiff_succ_iff_deriv.mp hγ).2.2
  have hN_cont : Continuous (unitNormal γ) :=
    rot90CLM.continuous.comp hT_cd.continuous
  have hk_cont : Continuous (frenetCurvature γ) :=
    (hT_cd.continuous_deriv le_rfl).inner hN_cont
  have hmγ : Continuous (fun s ↦ conn.m (γ s)) := hm.comp hγ1.continuous
  have hnγ : Continuous (fun s ↦ conn.n (γ s)) := hn.comp hγ1.continuous
  have hWN_cont : Continuous (fun s ↦ ⟪conn.W, unitNormal γ s⟫) :=
    continuous_const.inner hN_cont
  let rem : ℝ → ℝ := fun s ↦ (conn.n (γ s) - conn.m (γ s)) * ⟪conn.W, unitNormal γ s⟫
  let g : ℝ → ℝ := fun s ↦ 2 * frenetCurvature γ s + rem s
  have hrem_cont : Continuous rem := (hnγ.sub hmγ).mul hWN_cont
  have hg_cont : Continuous g := (continuous_const.mul hk_cont).add hrem_cont
  have hkg_cont : Continuous (geodesicCurvature conn γ) := by
    have hA : Continuous (fun s ↦ frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) :=
      hk_cont.add (hnγ.mul hWN_cont)
    have hB : Continuous (fun s ↦ conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s) :=
      (hmγ.mul hWN_cont).sub hk_cont
    exact ((hA.pow 2).add (hB.pow 2)).sqrt
  have hpt : ∀ s : ℝ, Real.sqrt 2⁻¹ * |g s| ≤ geodesicCurvature conn γ s := by
    intro s
    have hsub : (frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) -
        (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s) = g s := by
      dsimp only [g, rem]
      ring
    rw [geodesicCurvature_def, ← hsub]
    exact inv_sqrt_two_mul_abs_sub_le_sqrt_add_sq _ _
  have hlin : ∫ s in (0 : ℝ)..L, g s =
      4 * Real.pi + ∫ s in (0 : ℝ)..L, rem s := by
    have h1 : IntervalIntegrable (fun s ↦ 2 * frenetCurvature γ s) MeasureTheory.volume 0 L :=
      (continuous_const.mul hk_cont).intervalIntegrable 0 L
    have h2 : IntervalIntegrable rem MeasureTheory.volume 0 L := hrem_cont.intervalIntegrable 0 L
    dsimp only [g]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      total_frenetCurvature_eq_two_pi hL hγ hper hspeed hinj hsign]
    ring
  have habs_int : |∫ s in (0 : ℝ)..L, g s| ≤ ∫ s in (0 : ℝ)..L, |g s| :=
    intervalIntegral.abs_integral_le_integral_abs hL.le
  have hmono : ∫ s in (0 : ℝ)..L, Real.sqrt 2⁻¹ * |g s| ≤
      ∫ s in (0 : ℝ)..L, geodesicCurvature conn γ s :=
    intervalIntegral.integral_mono_on hL.le
      ((continuous_const.mul hg_cont.abs).intervalIntegrable 0 L)
      (hkg_cont.intervalIntegrable 0 L)
      (fun s _ ↦ hpt s)
  have hnonneg : (0 : ℝ) ≤ Real.sqrt 2⁻¹ := by positivity
  calc
    Real.sqrt 2⁻¹ * |4 * Real.pi + ∫ s in (0 : ℝ)..L, rem s|
      = Real.sqrt 2⁻¹ * |∫ s in (0 : ℝ)..L, g s| := by rw [hlin]
    _ ≤ Real.sqrt 2⁻¹ * ∫ s in (0 : ℝ)..L, |g s| :=
        mul_le_mul_of_nonneg_left habs_int hnonneg
    _ = ∫ s in (0 : ℝ)..L, Real.sqrt 2⁻¹ * |g s| :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in (0 : ℝ)..L, geodesicCurvature conn γ s := hmono

/-- Proposition 2.4, second inequality (`\eqref{eu2}`): when $m = n$ along a positively oriented
$L$-periodic $C^2$ unit-speed simple closed curve $\gamma$,
$$\int_0^L \kappa_g(s)\,ds \ge 2\sqrt{2}\pi.$$ -/
theorem total_geodesicCurvature_ge_of_m_eq_n (conn : CLConnection)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ L)
    (hspeed : IsUnitSpeedOn γ (Set.Icc 0 L)) (hinj : Set.InjOn γ (Set.Ico 0 L))
    (hsign : TauCeti.Contour.jordanSign (toComplex ∘ γ) 0 L = 1)
    (hm : Continuous conn.m) (hn : Continuous conn.n)
    (hmn : ∀ s ∈ Set.Icc 0 L, conn.m (γ s) = conn.n (γ s)) :
    2 * Real.sqrt 2 * Real.pi ≤ ∫ s in (0 : ℝ)..L, geodesicCurvature conn γ s := by
  have hge := total_geodesicCurvature_ge conn hL hγ hper hspeed hinj hsign hm hn
  have hrem_zero :
      ∫ s in (0 : ℝ)..L, (conn.n (γ s) - conn.m (γ s)) * ⟪conn.W, unitNormal γ s⟫ = 0 := by
    have hcongr :
        ∫ s in (0 : ℝ)..L, (conn.n (γ s) - conn.m (γ s)) * ⟪conn.W, unitNormal γ s⟫ =
          ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hs
      rw [hmn s hs, sub_self, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hrem_zero, add_zero, abs_of_pos (by positivity), Real.sqrt_inv] at hge
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (Real.sqrt 2)⁻¹ * (4 * Real.pi) = 2 * Real.sqrt 2 * Real.pi := by
    rw [inv_mul_eq_div, div_eq_iff hsqrt2_ne]
    calc
      4 * Real.pi = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by rw [hsq2]; ring
      _ = 2 * Real.sqrt 2 * Real.pi * Real.sqrt 2 := by ring
  linarith

private theorem deriv_dirVec (s : ℝ) : deriv (fun t ↦ dirVec t) s = rot90 (dirVec s) := by
  have hcos : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
  have hsin : HasDerivAt Real.sin (Real.cos s) s := Real.hasDerivAt_sin s
  have h1 : HasDerivAt (fun t ↦ (Real.cos t) • vec2 1 0) ((-Real.sin s) • vec2 1 0) s :=
    hcos.smul_const _
  have h2 : HasDerivAt (fun t ↦ (Real.sin t) • vec2 0 1) ((Real.cos s) • vec2 0 1) s :=
    hsin.smul_const _
  have hadd :
      HasDerivAt (fun t ↦ (Real.cos t) • vec2 1 0 + (Real.sin t) • vec2 0 1)
        ((-Real.sin s) • vec2 1 0 + (Real.cos s) • vec2 0 1) s :=
    h1.add h2
  have heq_fun : (fun t ↦ (Real.cos t) • vec2 1 0 + (Real.sin t) • vec2 0 1) = dirVec := by
    ext t i
    fin_cases i <;> simp
  have heq_val : (-Real.sin s) • vec2 1 0 + (Real.cos s) • vec2 0 1 = rot90 (dirVec s) := by
    ext i
    fin_cases i <;> simp
  rw [heq_fun, heq_val] at hadd
  exact hadd.deriv

/-- Remark 2.5 (sharpness of `\eqref{eu2}`): when $m = 0$ and $n = 0$ ($\nabla = \nabla^0$), the
unit circle $\gamma(s) = (\cos s, \sin s)$ on $[0, 2\pi]$ achieves equality in
`total_geodesicCurvature_ge_of_m_eq_n`: $\int_0^{2\pi} \kappa_g(s)\,ds = 2\sqrt{2}\pi$. -/
theorem total_geodesicCurvature_unitCircle_eq (conn : CLConnection)
    (hm : conn.m = 0) (hn : conn.n = 0) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), geodesicCurvature conn (fun s ↦ dirVec s) s =
      2 * Real.sqrt 2 * Real.pi := by
  have hT : unitTangent (fun s ↦ dirVec s) = fun s ↦ rot90 (dirVec s) :=
    funext deriv_dirVec
  have hdir_cd : ContDiff ℝ 1 dirVec :=
    (contDiff_vec2 Real.contDiff_cos Real.contDiff_sin).of_le le_top
  have hdir_diff : Differentiable ℝ dirVec := hdir_cd.differentiable one_ne_zero
  have hdT : ∀ s : ℝ, deriv (unitTangent (fun t ↦ dirVec t)) s = -dirVec s := by
    intro s
    rw [hT]
    have hd : deriv (fun t ↦ rot90 (dirVec t)) s = rot90 (deriv (fun t ↦ dirVec t) s) := by
      change deriv (⇑rot90CLM ∘ dirVec) s = rot90CLM (deriv dirVec s)
      exact (rot90CLM.hasFDerivAt.comp_hasDerivAt s (hdir_diff s).hasDerivAt).deriv
    rw [hd, deriv_dirVec, rot90_rot90]
  have hk : ∀ s : ℝ, frenetCurvature (fun t ↦ dirVec t) s = 1 := by
    intro s
    rw [frenetCurvature_def, hdT, unitNormal_def, deriv_dirVec, rot90_rot90, inner_neg_neg,
      inner_dirVec_self]
  have hkg : ∀ s : ℝ, geodesicCurvature conn (fun t ↦ dirVec t) s = Real.sqrt 2 := by
    intro s
    rw [geodesicCurvature_def, hm, hn, hk]
    norm_num
  have hcongr :
      ∫ s in (0 : ℝ)..(2 * Real.pi), geodesicCurvature conn (fun s ↦ dirVec s) s =
        ∫ _ in (0 : ℝ)..(2 * Real.pi), Real.sqrt 2 :=
    intervalIntegral.integral_congr (fun s _ ↦ hkg s)
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

end Papers.arxiv_2606_26864

end
