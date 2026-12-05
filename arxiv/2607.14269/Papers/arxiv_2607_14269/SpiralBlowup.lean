module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic
public import Papers.arxiv_2607_14269.PlanarFrame

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2607_14269.BlowupDirection
import Papers.arxiv_2607_14269.TmaxCriterion
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Planar Spiral Blow-up and the Floquet Exponent Criterion

Formalizes Section 5 ("Spiral Blow-up") and `fig:spiral-grid` of Graf, Kevrekidis, and Townsend,
*Blow-up Parameter Landscapes for Polynomial Dynamical Systems* (`arXiv:2607.14269v1`):
`circlePoint`, tangential speed `S(θ)`, Floquet exponent `Λ`, spiral blow-up (`Λ < 0`),
non-blow-up (`Λ > 0`, and `0 ≤ Λ` when homogeneous), a degree-5 non-homogeneous `Λ = 0`
counterexample, and the four cubic families of `fig:spiral-grid`.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Section 5 (`lines 445–497`) and `fig:spiral-grid`.
-/

public section

open Filter Function Metric MeasureTheory Set
open scoped RealInnerProductSpace Topology intervalIntegral
namespace Papers.arxiv_2607_14269
open Real (cos sin sqrt exp log arctan exp_pos exp_add exp_le_exp exp_log exp_zero exp_le_one_iff
  exp_nat_mul exp_sub cos_sq_add_sin_sq sqrt_sq sq_sqrt sqrt_pos sqrt_nonneg pi_pos norm_eq_abs
  norm_of_nonneg)
open intervalIntegral (integral_add_adjacent_intervals integral_mono_on integral_same integral_symm
  norm_integral_le_of_norm_le_const integral_hasDerivAt_right continuousOn_primitive_interval'
  continuous_primitive integral_comp_sub_left integral_comp_mul_deriv'
  integral_eq_sub_of_hasDerivAt)
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Circle Parametrization and Tangential Speed `S(θ)` -/
section CircleAndSpeed
/-- Unit circle parametrization `z(θ) = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circlePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cos θ, sin θ]
theorem circlePoint_def : circlePoint = fun θ ↦ WithLp.toLp 2 ![cos θ, sin θ] := (rfl)
@[simp] theorem circlePoint_zero (θ : ℝ) : circlePoint θ 0 = cos θ := (rfl)
@[simp] theorem circlePoint_one (θ : ℝ) : circlePoint θ 1 = sin θ := (rfl)
@[simp] theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 :=
  (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [cos_sq_add_sin_sq])
@[simp] theorem rot90_circlePoint (θ : ℝ) :
    rot90 (circlePoint θ) = circlePoint (θ + Real.pi / 2) :=
  (by ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two])
@[simp] theorem circlePoint_add_two_pi (θ : ℝ) : circlePoint (θ + 2 * Real.pi) = circlePoint θ :=
  (by ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi])
theorem circlePoint_periodic : Periodic circlePoint (2 * Real.pi) := circlePoint_add_two_pi
theorem hasDerivAt_circlePoint (θ : ℝ) : HasDerivAt circlePoint (rot90 (circlePoint θ)) θ :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_pi (φ' := ![-sin θ, cos θ])).mpr fun i ↦ by
      fin_cases i <;> [exact Real.hasDerivAt_cos θ; exact Real.hasDerivAt_sin θ])).congr_deriv
    (by ext i; fin_cases i <;> simp [-rot90_circlePoint])
private lemma hasDerivAt_circlePoint_comp {θ : ℝ → ℝ} {θ' τ : ℝ} (hθ : HasDerivAt θ θ' τ) :
    HasDerivAt (fun s ↦ circlePoint (θ s)) (θ' • rot90 (circlePoint (θ τ))) τ :=
  (hasDerivAt_circlePoint (θ τ)).scomp τ hθ
private lemma toComplex_circlePoint (θ : ℝ) :
    toComplex (circlePoint θ) = Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
private lemma circlePoint_arg_eq {z : R2} (hz : ‖z‖ = 1) : circlePoint (toComplex z).arg = z := by
  have hn : ‖toComplex z‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [← Complex.normSq_eq_norm_sq, normSq_toComplex, hz, one_pow])
  ext i; fin_cases i <;> [simpa [hn] using Complex.norm_mul_cos_arg (toComplex z);
    simpa [hn] using Complex.norm_mul_sin_arg (toComplex z)]
private lemma toComplex_eq_inner_mul (z v : R2) : (‖z‖ ^ 2 : ℂ) * toComplex v =
    ((⟪z, v⟫ : ℂ) + (⟪rot90 z, v⟫ : ℂ) * Complex.I) * toComplex z := by
  rw [show (‖z‖ ^ 2 : ℂ) = ((z 0 ^ 2 + z 1 ^ 2 : ℝ) : ℂ) by exact_mod_cast norm_sq_fin2 z]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, inner_fin2, sq] <;> ring
/-- Tangential speed `S(θ) = ⟨T(θ), fₙ(z(θ))⟩` along the unit circle at infinity. -/
noncomputable def spiralSpeed (f : PolyField 2) (n : ℕ) (θ : ℝ) : ℝ :=
  ⟪rot90 (circlePoint θ), evalPolyField (homogTerm f n) (circlePoint θ)⟫
theorem spiralSpeed_def (f : PolyField 2) (n : ℕ) : spiralSpeed f n =
    fun θ ↦ ⟪rot90 (circlePoint θ), evalPolyField (homogTerm f n) (circlePoint θ)⟫ := (rfl)
theorem spiralSpeed_eq_inner_infTangentialField (f : PolyField 2) (n : ℕ) (θ : ℝ) :
    spiralSpeed f n θ = ⟪rot90 (circlePoint θ), infTangentialField f n (circlePoint θ)⟫ := by
  rw [spiralSpeed_def, infTangentialField_apply, ODE.sphereProject_apply, inner_sub_right,
    inner_smul_right, inner_rot90_self, mul_zero, sub_zero]
theorem infTangentialField_circlePoint_eq (f : PolyField 2) (n : ℕ) (θ : ℝ) :
    infTangentialField f n (circlePoint θ) = spiralSpeed f n θ • rot90 (circlePoint θ) := by
  have hd := fin2_eq_inner_smul_add (norm_circlePoint θ) (infTangentialField f n (circlePoint θ))
  have hr : ⟪circlePoint θ, infTangentialField f n (circlePoint θ)⟫ = 0 :=
    infTangentialField_apply f n _ ▸ ODE.inner_sphereProject_self (norm_circlePoint θ) _
  rwa [hr, zero_smul, zero_add, ← spiralSpeed_eq_inner_infTangentialField] at hd
theorem abs_spiralSpeed_eq_norm_infTangentialField (f : PolyField 2) (n : ℕ) (θ : ℝ) :
    |spiralSpeed f n θ| = ‖infTangentialField f n (circlePoint θ)‖ := by
  rw [infTangentialField_circlePoint_eq, norm_smul, norm_eq_abs, norm_rot90, norm_circlePoint,
    mul_one]
theorem spiralSpeed_periodic (f : PolyField 2) (n : ℕ) : Periodic (spiralSpeed f n) (2 * Real.pi) :=
  fun θ ↦ by simp only [spiralSpeed_def, circlePoint_add_two_pi]
theorem forall_spiralSpeed_ne_zero_iff_no_eqAtInf (f : PolyField 2) (n : ℕ) :
    (∀ θ : ℝ, spiralSpeed f n θ ≠ 0) ↔ ¬ ∃ z, IsEquilibriumAtInf f n z := by
  refine ⟨fun hS ⟨z, hz⟩ ↦ ?_, fun hno θ h0 ↦ hno ⟨circlePoint θ, (isEquilibriumAtInf_iff f n _).mpr
    ⟨norm_circlePoint θ, by rw [infTangentialField_circlePoint_eq, h0, zero_smul]⟩⟩⟩
  have h0 := abs_spiralSpeed_eq_norm_infTangentialField f n (toComplex z).arg
  rw [circlePoint_arg_eq ((isEquilibriumAtInf_iff f n z).mp hz).1,
    ((isEquilibriumAtInf_iff f n z).mp hz).2, norm_zero, abs_eq_zero] at h0; exact hS _ h0
private lemma continuous_circlePoint : Continuous circlePoint :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_circlePoint θ).continuousAt
private lemma continuous_spiralSpeed (f : PolyField 2) (n : ℕ) : Continuous (spiralSpeed f n) :=
  (continuous_rot90.comp continuous_circlePoint).inner
    ((contDiff_evalPolyField (homogTerm f n) (k := 0)).continuous.comp continuous_circlePoint)
theorem spiralSpeed_pos_or_neg_of_forall_ne_zero {f : PolyField 2} {n : ℕ}
    (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0) :
    (∀ θ : ℝ, 0 < spiralSpeed f n θ) ∨ (∀ θ : ℝ, spiralSpeed f n θ < 0) :=
  ((isPreconnected_univ.image _ (continuous_spiralSpeed f n).continuousOn).subset_or_subset
    isOpen_Iio isOpen_Ioi (Set.disjoint_left.mpr fun _ ↦ lt_asymm)
    (by rintro _ ⟨θ, _, rfl⟩; exact ne_iff_lt_or_gt.mp (hS θ))).elim
    (fun h ↦ .inr fun θ ↦ h ⟨θ, mem_univ _, rfl⟩) fun h ↦ .inl fun θ ↦ h ⟨θ, mem_univ _, rfl⟩
/-- Equivalence between `θ̇ = S(θ)` and `ż = g̃(z)` for any `θ : ℝ → ℝ` continuous at `τ`. -/
theorem hasDerivAt_circlePoint_sol_iff (f : PolyField 2) (n : ℕ) {θ : ℝ → ℝ} {τ : ℝ}
    (hcont : ContinuousAt θ τ) : HasDerivAt θ (spiralSpeed f n (θ τ)) τ ↔
      HasDerivAt (fun s ↦ circlePoint (θ s)) (infTangentialField f n (circlePoint (θ τ))) τ := by
  refine ⟨fun hθ ↦ infTangentialField_circlePoint_eq f n (θ τ) ▸ hasDerivAt_circlePoint_comp hθ,
    fun hz ↦ ?_⟩
  let z₀ := toComplex (circlePoint (θ τ)); let u (s : ℝ) := toComplex (circlePoint (θ s)) / z₀
  have hz₀ : z₀ ≠ 0 := (toComplex_ne_zero_iff _).mpr fun h ↦ (by
    simpa [h] using norm_circlePoint (θ τ))
  have hrot : toComplex (rot90 (circlePoint (θ τ))) = Complex.I * z₀ :=
    (by apply Complex.ext <;> simp [-rot90_circlePoint, z₀])
  have hud : HasDerivAt u ((spiralSpeed f n (θ τ) : ℂ) * Complex.I) τ :=
    ((toComplex.hasFDerivAt.comp_hasDerivAt τ hz).div_const z₀).congr_deriv (by
      rw [infTangentialField_circlePoint_eq, map_smul, hrot, Complex.real_smul]
      change ((spiralSpeed f n (θ τ) : ℂ) * (Complex.I * z₀)) / z₀ = _; field_simp [hz₀])
  have him : HasDerivAt (fun s ↦ (Complex.log (u s)).im) (spiralSpeed f n (θ τ)) τ :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hud.clog_real (by
      dsimp [u]; rw [div_self hz₀]; exact Complex.one_mem_slitPlane))).congr_deriv (by
      dsimp [u, z₀]; rw [div_self hz₀]; simp)
  refine (him.const_add (θ τ)).congr_of_eventuallyEq ?_
  filter_upwards [(hcont.sub_const (θ τ)).abs.eventually
    (by simpa using gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))] with s hs
  rw [show u s = Complex.exp (((θ s - θ τ : ℝ) : ℂ) * Complex.I) by
      simp [u, z₀, toComplex_circlePoint, Complex.ofReal_sub, sub_mul, Complex.exp_sub],
    Complex.log_im, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I (θ := θ s - θ τ)
      ⟨by linarith [(abs_lt.mp hs).1, pi_pos], by linarith [(abs_lt.mp hs).2, pi_pos]⟩]; ring
end CircleAndSpeed

/-! ### 2. Floquet Exponent `Λ` and Spiral Blow-up -/
section FloquetAndSpiralDef
/-- Floquet exponent `Λ = ∫₀^{2π} μ_⊥(z(θ)) / |S(θ)| dθ` (`BlowupLandscapesarxiv.tex:454-456`). -/
noncomputable def spiralFloquetIntegral (f : PolyField 2) (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), radialEigenvalue f n (circlePoint θ) / |spiralSpeed f n θ|
theorem spiralFloquetIntegral_def (f : PolyField 2) (n : ℕ) : spiralFloquetIntegral f n =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      radialEigenvalue f n (circlePoint θ) / |spiralSpeed f n θ| := (rfl)
theorem spiralFloquetIntegrand_periodic (f : PolyField 2) (n : ℕ) :
    Periodic (fun θ ↦ radialEigenvalue f n (circlePoint θ) / |spiralSpeed f n θ|) (2 * Real.pi) :=
  fun θ ↦ by simp only [circlePoint_add_two_pi, spiralSpeed_periodic f n θ]
theorem spiralFloquetIntegral_eq_intervalIntegral_add (f : PolyField 2) (n : ℕ) (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi), radialEigenvalue f n (circlePoint θ) / |spiralSpeed f n θ| =
      spiralFloquetIntegral f n :=
  ((spiralFloquetIntegrand_periodic f n).intervalIntegral_add_eq a 0).trans
    (by simp [spiralFloquetIntegral_def])
/-- Trajectory starting at `x₀` blows up in finite time `t* > 0` without converging in
`poincareDir (x t)` (`BlowupLandscapesarxiv.tex:285, 458-461`). -/
def HasSpiralBlowup (f : PolyField 2) (x₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
    x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧ Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop ∧
      ∀ zStar : EuclideanSpace ℝ (Fin 2),
        ¬ Tendsto (fun t ↦ ODE.poincareDir (x t)) (𝓝[<] tStar) (𝓝 zStar)
theorem hasSpiralBlowup_iff (f : PolyField 2) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasSpiralBlowup f x₀ ↔
      ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧ Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop ∧
          ∀ zStar : EuclideanSpace ℝ (Fin 2),
            ¬ Tendsto (fun t ↦ ODE.poincareDir (x t)) (𝓝[<] tStar) (𝓝 zStar) := Iff.rfl
theorem hasFiniteTimeBlowup_of_hasSpiralBlowup {f : PolyField 2} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (h : HasSpiralBlowup f x₀) : HasFiniteTimeBlowup f x₀ :=
  let ⟨t, ht, x, h0, hs, hn, _⟩ := (hasSpiralBlowup_iff f x₀).mp h
  (hasFiniteTimeBlowup_iff f x₀).mpr ⟨t, ht, x, h0, hs, hn⟩
/-- Any finite-time blow-up of a `2D` system (`deg f ≤ n`, `S(θ) ≠ 0`) is non-directional. -/
theorem hasSpiralBlowup_of_forall_spiralSpeed_ne_zero {f : PolyField 2} {n : ℕ}
    (hdeg : polyFieldDeg f ≤ n) (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hblow : HasFiniteTimeBlowup f x₀) : HasSpiralBlowup f x₀ :=
  let ⟨t, ht, x, h0, hs, hn⟩ := (hasFiniteTimeBlowup_iff f x₀).mp hblow
  (hasSpiralBlowup_iff f x₀).mpr ⟨t, ht, x, h0, hs, hn, fun zStar hd ↦
    (forall_spiralSpeed_ne_zero_iff_no_eqAtInf f n).mp hS ⟨zStar,
      isEquilibriumAtInf_of_directional_blowup hdeg ht hs hn
        ((ODE.tendsto_poincareDir_iff_of_tendsto_norm_atTop hn).mp hd)⟩⟩
end FloquetAndSpiralDef

/-! ### 3. Polar `(θ, y)` Lifting, Cycle Estimates, and Floquet Criterion -/
section PolarCycle
private abbrev SolOn (f : PolyField 2) (n : ℕ) (z : ℝ → R2) (y : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Ici 0,
    HasDerivWithinAt (fun s ↦ (z s, y s)) (compactifiedField f n (z τ, y τ)) (Ici 0) τ
private noncomputable def angVel (f : PolyField 2) (n : ℕ) (z : R2) (y : ℝ) : ℝ :=
  ⟪rot90 z, tangentialField f n (z, y)⟫ / ‖z‖ ^ 2
private noncomputable def floquetQ (f : PolyField 2) (n : ℕ) (u : ℝ) : ℝ :=
  radialEigenvalue f n (circlePoint u) / |spiralSpeed f n u|
private lemma rot90_smul (c : ℝ) (z : R2) : rot90 (c • z) = c • rot90 z := by
  ext i; fin_cases i <;> simp
private noncomputable def rot90CLM : R2 →L[ℝ] R2 :=
  ⟨⟨⟨rot90, fun _ _ ↦ by ext i; (fin_cases i <;> simp); ring⟩, rot90_smul⟩, continuous_rot90⟩
private lemma sol_cont {f : PolyField 2} {n : ℕ} {z : ℝ → R2} {y : ℝ → ℝ} (h : SolOn f n z y)
    {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn (fun s ↦ (z s, y s)) (Icc a b) :=
  fun s hs ↦ (h s (ha.trans hs.1)).continuousWithinAt.mono fun _ h' ↦ ha.trans h'.1
private lemma sol_deriv_fst {f : PolyField 2} {n : ℕ} {z : ℝ → R2} {y : ℝ → ℝ}
    (h : SolOn f n z y) {a τ : ℝ} (ha : 0 ≤ a) (hτ : a < τ) :
    HasDerivAt z (tangentialField f n (z τ, y τ)) τ :=
  ((ContinuousLinearMap.fst ℝ R2 ℝ).hasFDerivAt.comp_hasDerivAt τ ((h τ (ha.trans hτ.le)).hasDerivAt
    (Ici_mem_nhds (ha.trans_lt hτ)))).congr_deriv (compactifiedField_fst f n _)
private lemma sol_deriv_snd {f : PolyField 2} {n : ℕ} {z : ℝ → R2} {y : ℝ → ℝ}
    (h : SolOn f n z y) {a τ : ℝ} (ha : 0 ≤ a) (hτ : a < τ) :
    HasDerivAt y (-y τ * ⟪z τ, rescaledField f n (z τ, y τ)⟫) τ :=
  ((ContinuousLinearMap.snd ℝ R2 ℝ).hasFDerivAt.comp_hasDerivAt τ ((h τ (ha.trans hτ.le)).hasDerivAt
    (Ici_mem_nhds (ha.trans_lt hτ)))).congr_deriv (compactifiedField_snd f n _)
private lemma mem_ball1 {z : R2} {y : ℝ} (h : ‖z‖ ^ 2 + y ^ 2 = 1) :
    (z, y) ∈ closedBall (0 : R2 × ℝ) 1 := mem_closedBall_zero_iff.mpr <| Prod.norm_def (z, y) ▸
  max_le (by nlinarith [norm_nonneg z, sq_nonneg y])
    (norm_eq_abs y ▸ abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
private lemma norm_inv_smul {z : R2} (hz : 0 < ‖z‖) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
private lemma ball_inv {z : R2} (hz : 0 < ‖z‖) : (‖z‖⁻¹ • z, (0 : ℝ)) ∈ closedBall 0 1 :=
  mem_closedBall_zero_iff.mpr (by simp [Prod.norm_def, norm_inv_smul hz])
private lemma sub_inv_le {z : R2} {y : ℝ} (hs : ‖z‖ ^ 2 + y ^ 2 = 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1 / 2) : 1 / 2 ≤ ‖z‖ ^ 2 ∧ 0 < ‖z‖ ∧ ‖z - ‖z‖⁻¹ • z‖ ≤ y := by
  have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg y]
  have hzp : 0 < ‖z‖ := by nlinarith [norm_nonneg z]
  refine ⟨by nlinarith, hzp, ?_⟩
  rw [show z - ‖z‖⁻¹ • z = (‖z‖ - 1) • (‖z‖⁻¹ • z) by rw [sub_smul, one_smul, smul_smul,
    mul_inv_cancel₀ hzp.ne', one_smul], norm_smul, norm_eq_abs, norm_inv_smul hzp, mul_one]
  exact abs_le.mpr ⟨by nlinarith [norm_nonneg z], by nlinarith [norm_nonneg z]⟩
private lemma lip_sphere {G : R2 × ℝ → ℝ} {l : NNReal} (hG : LipschitzOnWith l G (closedBall 0 1))
    {z : R2} {y : ℝ} (hs : ‖z‖ ^ 2 + y ^ 2 = 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    |G (z, y) - G (‖z‖⁻¹ • z, 0)| ≤ (l : ℝ) * y := by
  obtain ⟨_, hzn, hzu⟩ := sub_inv_le hs hy0 hy1
  have h := hG.dist_le_mul _ (mem_ball1 hs) _ (ball_inv hzn)
  rw [Real.dist_eq, Prod.dist_eq, dist_eq_norm, dist_zero_right, norm_eq_abs, abs_of_nonneg hy0]
    at h; exact h.trans (mul_le_mul_of_nonneg_left (max_le hzu le_rfl) l.2)
private lemma sub_le_deriv {F F' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t) (hb : ∀ t ∈ Ioo a b, |F' t| ≤ C) :
    |F b - F a| ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt; · simp
  obtain ⟨c, hc', h⟩ := exists_hasDerivAt_eq_slope F F' hlt hc hd
  rw [show F b - F a = F' c * (b - a) by rw [h, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
    abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_mul_of_nonneg_right (hb c hc') (sub_pos.mpr hlt).le
private lemma eq_of_deriv0 {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F 0 t) : F b = F a := sub_eq_zero.mp (abs_nonpos_iff.mp
  ((sub_le_deriv hab hc hd fun _ _ ↦ by simp).trans_eq (zero_mul _)))
private lemma int_deriv {g : ℝ → ℝ} {a b τ : ℝ} (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b)
    (hτ : τ ∈ Ioo a b) : HasDerivAt (fun s ↦ ∫ r in a..s, g r) (g τ) τ :=
  integral_hasDerivAt_right ((hg.intervalIntegrable_of_Icc (μ := volume) hab).mono_set
    (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hab] using Ioo_subset_Icc_self hτ)))
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
    ((hg.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hτ))
private lemma exp_bnds {a b L ε : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |log b - log a - L| ≤ ε) :
    a * exp (L - ε) ≤ b ∧ b ≤ a * exp (L + ε) := by
  rw [← exp_log ha, ← exp_log hb, ← exp_add, ← exp_add]
  exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp h).1]),
    exp_le_exp.mpr (by linarith [(abs_le.mp h).2])⟩
private lemma sph_inv {f : PolyField 2} {n : ℕ} {p : ℝ → R2 × ℝ} {T : ℝ}
    (hs0 : ‖(p 0).1‖ ^ 2 + (p 0).2 ^ 2 = 1) (hc : ContinuousOn p (Icc 0 T))
    (hd : ∀ τ ∈ Ioo 0 T, HasDerivAt p (compactifiedField f n (p τ)) τ) :
    ∀ τ ∈ Icc 0 T, ‖(p τ).1‖ ^ 2 + (p τ).2 ^ 2 = 1 := fun _ hτ ↦ by
  let E (τ : ℝ) := (‖(p τ).1‖ ^ 2 + (p τ).2 ^ 2 - 1) ^ 2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_fst.inner ℝ (contDiff_rescaledField f n) (n := 0)).continuous.comp_continuousOn
      hc)
  have hEd (s) (hs : s ∈ Ioo 0 T) :
      HasDerivAt E (-4 * ⟪(p s).1, rescaledField f n (p s)⟫ * E s) s :=
    (((((hasFDerivAt_fst.comp_hasDerivAt s (hd s hs)).congr_deriv
      (compactifiedField_fst f n _)).norm_sq.add (((hasFDerivAt_snd.comp_hasDerivAt s
      (hd s hs)).congr_deriv (compactifiedField_snd f n _)).pow 2)).sub_const 1).pow 2).congr_deriv
      (by dsimp only [Function.comp_def]; rw [tangentialField_apply, ODE.sphereProject_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; simp [E]; ring)
  refine sub_eq_zero.mp (sq_eq_zero_iff.mp (TauCeti.eq_zero_on_interval_of_deriv_le_mul
    (C := 4 * max M 0) (E := E) ((((continuous_fst.norm.pow 2).add (continuous_snd.pow 2)).sub
      continuous_const).pow 2 |>.comp_continuousOn hc) (fun s hs ↦ (hEd s hs).differentiableAt)
    (by simp [E, hs0]) (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ by
      have hb := hM s (Ioo_subset_Icc_self hs); dsimp only [Function.comp_def] at hb
      rw [norm_eq_abs] at hb; rw [(hEd s hs).deriv]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hb).1, le_max_left M 0])
        (sq_nonneg _)) hτ))
private lemma global_sol {f : PolyField 2} {n : ℕ} {z₀ : R2} {y₀ : ℝ} (h0 : ‖z₀‖ ^ 2 + y₀ ^ 2 = 1) :
    ∃ z : ℝ → R2, ∃ y : ℝ → ℝ, z 0 = z₀ ∧ y 0 = y₀ ∧
      (∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1) ∧ SolOn f n z y := by
  obtain ⟨p, hp, _, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (fun _ hx ↦ (contDiff_compactifiedField f n (k := 1)).locallyLipschitz.locallyLipschitzOn hx)
    (isCompact_closedBall 0 1) (subset_univ _) (mem_ball1 h0) fun T _ p hp τ hτ ↦
      mem_ball1 (sph_inv (hp.apply_zero ▸ h0) hp.continuousOn (fun _ hs ↦ hp.hasDerivAt hs) τ hτ)
  exact ⟨_, _, congrArg Prod.fst hp.apply_zero, congrArg Prod.snd hp.apply_zero, fun τ hτ ↦
    sph_inv (hp.apply_zero ▸ h0) (hp.continuousOn.mono Icc_subset_Ici_self)
      (fun _ hs ↦ hp.hasDerivAt hs.1) τ ⟨hτ, le_rfl⟩, fun _ hτ ↦ hp.hasDerivWithinAt hτ⟩
private lemma y_exp {f : PolyField 2} {n : ℕ} {z : ℝ → R2} {y : ℝ → ℝ} (hsol : SolOn f n z y)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    y b = y a * exp (-∫ s in a..b, ⟪z s, rescaledField f n (z s, y s)⟫) := by
  have hp := sol_cont hsol (b := b) ha
  have hg : ContinuousOn (fun s ↦ ⟪z s, rescaledField f n (z s, y s)⟫) (Icc a b) :=
    (contDiff_fst.inner ℝ (contDiff_rescaledField f n) (n := 0)).continuous.comp_continuousOn hp
  have heq := eq_of_deriv0 hab ((continuous_snd.comp_continuousOn hp).mul
    (Real.continuous_exp.comp_continuousOn (uIcc_of_le hab ▸ continuousOn_primitive_interval'
      (hg.intervalIntegrable_of_Icc (μ := volume) hab) left_mem_uIcc))) fun τ hτ ↦
      ((sol_deriv_snd hsol ha hτ.1).mul (int_deriv hg hab hτ).exp).congr_deriv (by ring)
  simp only [Function.comp_def, Pi.mul_apply, integral_same, exp_zero, mul_one] at heq
  rw [← heq, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
private lemma lift_θ {f : PolyField 2} {n : ℕ} {z : ℝ → R2} {y : ℝ → ℝ} (hsol : SolOn f n z y)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hz2 : ∀ τ ∈ Icc a b, 1 / 2 ≤ ‖z τ‖) :
    let ω := fun τ ↦ angVel f n (z τ) (y τ)
    let θ := fun τ ↦ (toComplex (‖z a‖⁻¹ • z a)).arg + ∫ s in a..τ, ω s
    ContinuousOn ω (Icc a b) ∧ ContinuousOn θ (Icc a b) ∧ (∀ τ ∈ Ioo a b, HasDerivAt θ (ω τ) τ) ∧
      ∀ τ ∈ Icc a b, ‖z τ‖⁻¹ • z τ = circlePoint (θ τ) := by
  let ω (τ : ℝ) := angVel f n (z τ) (y τ); let θ₀ := (toComplex (‖z a‖⁻¹ • z a)).arg
  let θ (τ : ℝ) := θ₀ + ∫ s in a..τ, ω s; have hp := sol_cont hsol (b := b) ha
  have hzc : ContinuousOn z (Icc a b) := continuous_fst.comp_continuousOn hp
  have hωc : ContinuousOn ω (Icc a b) := ((continuous_rot90.comp_continuousOn hzc).inner
    ((contDiff_tangentialField f n (k := 0)).continuous.comp_continuousOn hp)).div
    (hzc.norm.pow 2) fun τ hτ ↦ pow_ne_zero 2 (by linarith [hz2 τ hτ])
  have hθc : ContinuousOn θ (Icc a b) := continuousOn_const.add (uIcc_of_le hab ▸
    continuousOn_primitive_interval' (hωc.intervalIntegrable_of_Icc (μ := volume) hab)
      left_mem_uIcc)
  have hθd (τ) (hτ : τ ∈ Ioo a b) : HasDerivAt θ (ω τ) τ :=
    ((hasDerivAt_const τ θ₀).add (int_deriv hωc hab hτ)).congr_deriv (zero_add _)
  refine ⟨hωc, hθc, hθd, fun τ hτ ↦ ?_⟩
  let q (s : ℝ) := ((‖z s‖⁻¹ : ℝ) : ℂ) * toComplex (z s) * Complex.exp (-(θ s : ℂ) * Complex.I)
  have hqc : ContinuousOn q (Icc a b) := ((Complex.continuous_ofReal.comp_continuousOn
    (hzc.norm.inv₀ fun s hs ↦ by linarith [hz2 s hs])).mul (toComplex.continuous.comp_continuousOn
    hzc)).mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hθc).neg.mul continuousOn_const))
  have hqd (s) (hs : s ∈ Ioo a τ) : HasDerivAt q 0 s := by
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le hτ.2⟩; have hz' := sol_deriv_fst hsol ha hs'.1
    have hzn : 0 < ‖z s‖ := by linarith [hz2 s (Ioo_subset_Icc_self hs')]
    have hinv' : HasDerivAt (fun t ↦ ‖z t‖⁻¹) (-⟪z s, tangentialField f n (z s, y s)⟫ /
        ‖z s‖ ^ 3) s := (((hz'.norm_sq.sqrt (pow_pos hzn 2).ne').inv
      (by rw [sqrt_sq hzn.le]; exact hzn.ne')).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        by dsimp; rw [sqrt_sq (norm_nonneg _)])).congr_deriv (by
      simp only [sqrt_sq hzn.le]; field_simp [hzn.ne'])
    refine (((hinv'.ofReal_comp.mul (toComplex.hasFDerivAt.comp_hasDerivAt s hz')).mul
      (((hθd s hs').ofReal_comp.neg).mul_const Complex.I).cexp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hmul := toComplex_eq_inner_mul (z s) (tangentialField f n (z s, y s))
    rw [show ⟪rot90 (z s), tangentialField f n (z s, y s)⟫ = ‖z s‖ ^ 2 * ω s by
      dsimp [ω, angVel]; field_simp [hzn.ne']] at hmul
    simp only [Function.comp_def, Pi.mul_apply, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_inv]
    simp only [Complex.ofReal_pow, Complex.ofReal_mul] at hmul
    field_simp [Complex.ofReal_ne_zero.mpr hzn.ne']
    linear_combination Complex.exp (-(θ s : ℂ) * Complex.I) * hmul
  have hL (L : ℂ →L[ℝ] ℝ) : L (q τ) = L (q a) := eq_of_deriv0 hτ.1 (L.continuous.comp_continuousOn
    (hqc.mono (Icc_subset_Icc_right hτ.2))) fun t ht ↦ (L.hasFDerivAt.comp_hasDerivAt t
      (hqd t ht)).congr_deriv (by simp)
  have hqm : q τ = 1 := (Complex.ext (hL Complex.reCLM) (hL Complex.imCLM)).trans (by
    simp only [θ, integral_same, add_zero, Complex.ofReal_inv]
    rw [show (‖z a‖ : ℂ)⁻¹ * toComplex (z a) = toComplex (‖z a‖⁻¹ • z a) by
        simp [Complex.real_smul], ← circlePoint_arg_eq (norm_inv_smul (by
        linarith [hz2 a (left_mem_Icc.mpr hab)])), toComplex_circlePoint, ← Complex.exp_add]
    simp [θ₀])
  exact toComplex_inj <| by
    rw [toComplex_circlePoint, ← one_mul (Complex.exp ((θ τ : ℂ) * Complex.I)), ← hqm]
    simp [q, Complex.real_smul, mul_assoc, ← Complex.exp_add]
private lemma cont_q {f : PolyField 2} {n : ℕ} (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0) :
    Continuous (floquetQ f n) := ((continuous_circlePoint.inner ((contDiff_evalPolyField
  (homogTerm f n) (k := 0)).continuous.comp continuous_circlePoint)).neg.div
  (continuous_spiralSpeed f n).abs fun θ ↦ abs_ne_zero.mpr (hS θ)).congr fun θ ↦ by
    simp [floquetQ, radialEigenvalue_apply]
private lemma abs_S_sg {f : PolyField 2} {n : ℕ} {σ c₀ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc₀ : 0 < c₀)
    (hS : ∀ θ, c₀ ≤ σ * spiralSpeed f n θ) (θ : ℝ) :
    c₀ ≤ |spiralSpeed f n θ| ∧ |spiralSpeed f n θ| = σ * spiralSpeed f n θ := by
  rcases hσ with rfl | rfl <;> [rw [abs_of_pos (by linarith [hS θ]), one_mul];
    rw [abs_of_neg (by linarith [hS θ]), neg_one_mul]] <;> exact ⟨by linarith [hS θ], rfl⟩
private lemma step_sg {q : ℝ → ℝ} {σ L : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hper : ∀ a, ∫ u in a..(a + 2 * Real.pi), q u = L) (a : ℝ) :
    σ * ∫ u in a..(a + σ * (2 * Real.pi)), q u = L := by
  rcases hσ with rfl | rfl; · simpa using hper a
  · rw [show a + -1 * (2 * Real.pi) = a - 2 * Real.pi by ring, integral_symm, neg_one_mul, neg_neg]
    simpa only [sub_add_cancel] using hper (a - 2 * Real.pi)
private lemma sg_q_ge {f : PolyField 2} {n : ℕ} {σ c₀ M_μ θ₀ θ₁ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hc₀ : 0 < c₀) (hM : 0 ≤ M_μ) (hΛ : 0 ≤ spiralFloquetIntegral f n)
    (hS : ∀ u, c₀ ≤ σ * spiralSpeed f n u) (hμ : ∀ u, |radialEigenvalue f n (circlePoint u)| ≤ M_μ)
    (hm : 0 ≤ σ * (θ₁ - θ₀)) : -(2 * Real.pi * (M_μ / c₀)) ≤ σ * ∫ u in θ₀..θ₁, floquetQ f n u := by
  have hq := cont_q (f := f) (n := n) fun u h0 ↦ by
    have := hS u; rw [h0, mul_zero] at this; linarith
  have ⟨hσ1, hσ2⟩ : |σ| = 1 ∧ σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let m := ⌊σ * (θ₁ - θ₀) / (2 * Real.pi)⌋₊; let θm := θ₀ + σ * ((m : ℝ) * (2 * Real.pi))
  have hnat (k : ℕ) : σ * ∫ u in θ₀..(θ₀ + σ * ((k : ℝ) * (2 * Real.pi))), floquetQ f n u =
      (k : ℝ) * spiralFloquetIntegral f n := Nat.rec (by simp) (fun k ih ↦ by
    rw [show θ₀ + σ * (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = (θ₀ + σ * ((k : ℝ) * (2 * Real.pi))) +
        σ * (2 * Real.pi) by push_cast; ring, ← integral_add_adjacent_intervals
        (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _), mul_add, ih,
      step_sg hσ (q := floquetQ f n) (spiralFloquetIntegral_eq_intervalIntegral_add f n) _]
    push_cast; ring) k
  have hd : |θ₁ - θm| ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
      (Nat.lt_floor_add_one (σ * (θ₁ - θ₀) / (2 * Real.pi)))
    have := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
      (Nat.floor_le (div_nonneg hm (by positivity)))
    have : σ * (θ₁ - θm) = σ * (θ₁ - θ₀) - (m : ℝ) * (2 * Real.pi) := by
      dsimp [θm]; linear_combination -(m : ℝ) * (2 * Real.pi) * hσ2
    rw [← one_mul |θ₁ - θm|, ← hσ1, ← abs_mul, abs_of_nonneg (by linarith)]; linarith
  have hr : |σ * ∫ u in θm..θ₁, floquetQ f n u| ≤ 2 * Real.pi * (M_μ / c₀) := by
    rw [abs_mul, hσ1, one_mul, ← norm_eq_abs]
    exact ((norm_integral_le_of_norm_le_const fun u _ ↦ by
      simpa [norm_eq_abs, floquetQ, abs_div] using div_le_div₀ hM (hμ u) hc₀
        (abs_S_sg hσ hc₀ hS u).1).trans (mul_le_mul_of_nonneg_left hd
      (div_nonneg hM hc₀.le))).trans_eq (mul_comm _ _)
  rw [← integral_add_adjacent_intervals (hq.intervalIntegrable θ₀ θm) (hq.intervalIntegrable θm θ₁),
    mul_add, hnat m]; linarith [mul_nonneg (Nat.cast_nonneg m) hΛ, (abs_le.mp hr).1]
private lemma sr_bounds {f : PolyField 2} {n : ℕ} (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0) :
    ∃ σ c₀ M_μ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < c₀ ∧ (∀ θ, c₀ ≤ σ * spiralSpeed f n θ) ∧
      0 ≤ M_μ ∧ (∀ θ, |radialEigenvalue f n (circlePoint θ)| ≤ M_μ) := by
  let σ : ℝ := if 0 < spiralSpeed f n 0 then 1 else -1
  have hSp (θ) : 0 < σ * spiralSpeed f n θ := by
    rcases spiralSpeed_pos_or_neg_of_forall_ne_zero hS with hp | hn <;> dsimp [σ]
    · simp only [hp 0, ↓reduceIte, one_mul]; exact hp θ
    · simp only [(hn 0).asymm, ↓reduceIte]; linarith [hn θ]
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere (0 : R2) 1).exists_isMinOn
    ⟨circlePoint 0, mem_sphere_zero_iff_norm.mpr (norm_circlePoint 0)⟩
    ((continuous_const (y := σ)).mul (continuous_rot90.inner
      (contDiff_evalPolyField (homogTerm f n) (k := 0)).continuous)).continuousOn
  obtain ⟨mμ, hmμ⟩ := (isCompact_sphere (0 : R2) 1).exists_bound_of_continuousOn
    ((contDiff_id.inner ℝ
      (contDiff_evalPolyField (homogTerm f n) (k := 0))).neg.continuous.continuousOn)
  have hσs : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hc0 : 0 < σ * ⟪rot90 zm, evalPolyField (homogTerm f n) zm⟫ := by
    simpa [spiralSpeed, circlePoint_arg_eq (mem_sphere_zero_iff_norm.mp hzm)] using
      hSp (toComplex zm).arg
  exact ⟨σ, _, mμ, hσs, hc0, fun θ ↦ hmin (mem_sphere_zero_iff_norm.mpr (norm_circlePoint θ)),
    (norm_nonneg _).trans (hmμ _ (mem_sphere_zero_iff_norm.mpr (norm_circlePoint 0))), fun θ ↦
      radialEigenvalue_apply f n _ ▸ hmμ _ (mem_sphere_zero_iff_norm.mpr (norm_circlePoint θ))⟩
private lemma deriv_sq {f : PolyField 2} {n : ℕ} {σ c₀ θ₀ ωτ τ : ℝ} {θ : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hc₀ : 0 < c₀) (hS : ∀ u, c₀ ≤ σ * spiralSpeed f n u)
    (hθ : HasDerivAt θ ωτ τ) : HasDerivAt (fun s ↦ σ * ∫ u in θ₀..(θ s), floquetQ f n u)
      ((radialEigenvalue f n (circlePoint (θ τ)) / spiralSpeed f n (θ τ)) * ωτ) τ := by
  have hS0 (u) : spiralSpeed f n u ≠ 0 := fun h0 ↦ by
    have := hS u; rw [h0, mul_zero] at this; linarith
  have hσn : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num;
  have hq := cont_q hS0
  refine (((integral_hasDerivAt_right (hq.intervalIntegrable θ₀ (θ τ))
    ⟨univ, Filter.univ_mem, hq.aestronglyMeasurable⟩ hq.continuousAt).comp τ hθ).const_mul
    σ).congr_deriv ?_
  dsimp [floquetQ]; rw [(abs_S_sg hσ hc₀ hS (θ τ)).2]; field_simp [hσn, hS0 (θ τ)]
private lemma lip_ball {G : R2 × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ∃ l : NNReal, LipschitzOnWith l G (closedBall 0 1) :=
  (hG.locallyLipschitz.locallyLipschitzOn.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 1)
private lemma cycle_step {f : PolyField 2} {n : ℕ} (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ y₁ T Mω : ℝ, 0 < y₁ ∧ y₁ ≤ 1 / 2 ∧ 0 < T ∧ 0 < Mω ∧
      ∀ {z : ℝ → R2} {y : ℝ → ℝ}, SolOn f n z y → (∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1) →
        (∀ τ ≥ 0, 0 < y τ) → ∀ a ≥ 0, (∀ τ ∈ Icc a (a + T), y τ ≤ y₁) → ∃ b ∈ Icc a (a + T),
          2 * Real.pi / Mω ≤ b - a ∧ |log (y b) - log (y a) - spiralFloquetIntegral f n| ≤ ε := by
  obtain ⟨σ, c₀, M_μ, hσ, hc₀, hSl, hMμ, hμb⟩ := sr_bounds hS
  let Φ (p : R2 × ℝ) := ⟪rot90 p.1, tangentialField f n p⟫
  let Ψ (p : R2 × ℝ) := -⟪p.1, rescaledField f n p⟫
  have hΦ : ContDiff ℝ 1 Φ := (rot90CLM.contDiff.comp contDiff_fst).inner ℝ
    (contDiff_tangentialField f n)
  obtain ⟨mΦ, hmΦ⟩ := (isCompact_closedBall (0 : R2 × ℝ) 1).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  obtain ⟨lΦ, hlΦ⟩ := lip_ball hΦ
  obtain ⟨lΨ, hlΨ⟩ := lip_ball ((contDiff_fst.inner ℝ (contDiff_rescaledField f n)).neg)
  have hmΦ0 : 0 ≤ mΦ := (norm_nonneg _).trans (hmΦ 0 (mem_closedBall_self zero_le_one))
  let Cω := 2 * ((lΦ : ℝ) + mΦ); let T := 4 * Real.pi / c₀; let Mω := max (2 * mΦ) 1
  let C := (lΨ : ℝ) + (M_μ / c₀) * Cω; have hT : 0 < T := div_pos (by positivity) hc₀
  let y₁ := min (1 / 2) (min (c₀ / (2 * (Cω + 1))) (ε / ((C + 1) * T)))
  have hy1p : 0 < y₁ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hy1w : Cω * y₁ ≤ c₀ / 2 := by
    have h : y₁ ≤ c₀ / (2 * (Cω + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hy1e : C * y₁ * T ≤ ε := by
    have h : y₁ ≤ ε / ((C + 1) * T) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  refine ⟨y₁, T, Mω, hy1p, min_le_left _ _, hT, by positivity, fun {z y} hsol hsph hyp a ha
    hyb ↦ ?_⟩
  let ω (τ : ℝ) := angVel f n (z τ) (y τ); let θ₀ := (toComplex (‖z a‖⁻¹ • z a)).arg
  let θ (τ : ℝ) := θ₀ + ∫ s in a..τ, ω s; let μ (u : ℝ) := radialEigenvalue f n (circlePoint u)
  have hy1t {τ} (hτ : τ ∈ Icc a (a + T)) : y τ ≤ 1 / 2 := (hyb τ hτ).trans (min_le_left _ _)
  have hbnd {τ} (hτ : τ ∈ Icc a (a + T)) := sub_inv_le (hsph τ (ha.trans hτ.1))
    (hyp τ (ha.trans hτ.1)).le (hy1t hτ)
  obtain ⟨hωc, hθc, hθd, hu⟩ := lift_θ hsol ha (le_add_of_nonneg_right hT.le) fun τ hτ ↦ by
    have := (hbnd hτ).1; nlinarith [norm_nonneg (z τ)]
  have hωt {τ} (hτ : τ ∈ Icc a (a + T)) : |ω τ - spiralSpeed f n (θ τ)| ≤ Cω * y τ := by
    obtain ⟨hz2, hzn, _⟩ := hbnd hτ; let u := ‖z τ‖⁻¹ • z τ
    have hd : |(Φ (z τ, y τ) - Φ (u, 0)) + Φ (u, 0) * y τ ^ 2| ≤ (↑lΦ + mΦ) * y τ :=
      (abs_add_le _ _).trans <| by
        have := lip_sphere hlΦ (hsph τ (ha.trans hτ.1)) (hyp τ (ha.trans hτ.1)).le (hy1t hτ)
        have := mul_le_mul (norm_eq_abs _ ▸ hmΦ _ (ball_inv hzn)) (by
          have := hy1t hτ; have := (hyp τ (ha.trans hτ.1)).le; nlinarith : y τ ^ 2 ≤ y τ)
          (sq_nonneg _) hmΦ0
        rw [abs_mul, abs_of_nonneg (sq_nonneg (y τ))]; linarith
    rw [show ω τ = Φ (z τ, y τ) / ‖z τ‖ ^ 2 from rfl, show spiralSpeed f n (θ τ) = Φ (u, 0) by
        dsimp [Φ, u]; rw [tangentialField_zero_right, hu τ hτ,
          ← spiralSpeed_eq_inner_infTangentialField], show Φ (z τ, y τ) / ‖z τ‖ ^ 2 - Φ (u, 0) =
        ((Φ (z τ, y τ) - Φ (u, 0)) + Φ (u, 0) * y τ ^ 2) / ‖z τ‖ ^ 2 by
        field_simp [hzn.ne']; linear_combination -Φ (u, 0) * hsph τ (ha.trans hτ.1), abs_div,
      abs_of_pos (by linarith : 0 < ‖z τ‖ ^ 2)]
    exact (div_le_div₀ (mul_nonneg (add_nonneg lΦ.2 hmΦ0) (hyp τ (ha.trans hτ.1)).le) hd
      (by norm_num) hz2).trans_eq (by dsimp [Cω]; ring)
  have ⟨hσ1, hσ2⟩ : |σ| = 1 ∧ σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hθT : 2 * Real.pi ≤ σ * (θ (a + T) - θ a) := by
    have hi := integral_mono_on (by linarith) (intervalIntegrable_const (c := c₀ / 2))
      ((hωc.const_mul σ).intervalIntegrable_of_Icc (μ := volume) (by linarith)) fun τ hτ ↦ by
        have he := (hωt hτ).trans ((mul_le_mul_of_nonneg_left (hyb τ hτ) (by positivity)).trans
          hy1w)
        rw [← one_mul |ω τ - spiralSpeed f n (θ τ)|, ← hσ1, ← abs_mul] at he
        linarith [(abs_le.mp he).1, hSl (θ τ), show σ * (ω τ - spiralSpeed f n (θ τ)) =
          σ * ω τ - σ * spiralSpeed f n (θ τ) by ring]
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show (a + T - a) * (c₀ / 2) = 2 * Real.pi by dsimp [T]; field_simp [hc₀.ne']; ring,
      ← show θ (a + T) - θ a = ∫ s in a..(a + T), ω s by simp [θ]] at hi
  obtain ⟨τ₁, hτ₁, hθ1⟩ := intermediate_value_Icc (by linarith : a ≤ a + T)
    ((hθc.sub continuousOn_const).const_mul σ) ⟨by dsimp; rw [sub_self, mul_zero]; positivity, hθT⟩
  have hθdf : θ τ₁ = θ a + σ * (2 * Real.pi) := by
    dsimp at hθ1; linear_combination σ * hθ1 - (θ τ₁ - θ a) * hσ2
  have hF0 := sub_le_deriv (F := fun τ ↦ log (y τ) - σ * ∫ u in (θ a)..(θ τ), floquetQ f n u)
    (F' := fun τ ↦ (-⟪z τ, rescaledField f n (z τ, y τ)⟫ - μ (θ τ)) -
      (μ (θ τ) / spiralSpeed f n (θ τ)) * (ω τ - spiralSpeed f n (θ τ))) (C := C * y₁) hτ₁.1
    (((continuous_snd.comp_continuousOn (sol_cont hsol ha)).log fun τ hτ ↦
      (hyp τ (ha.trans hτ.1)).ne').sub (continuousOn_const.mul ((continuous_primitive (fun x y ↦
        (cont_q hS).intervalIntegrable x y) (θ a)).comp_continuousOn
        (hθc.mono (Icc_subset_Icc_right hτ₁.2))))) (fun τ hτ ↦ by
      have hne := (hyp τ (ha.trans hτ.1.le)).ne'
      refine (((sol_deriv_snd hsol ha hτ.1).log hne).sub (deriv_sq hσ hc₀ hSl
        (hθd τ ⟨hτ.1, hτ.2.trans_le hτ₁.2⟩))).congr_deriv ?_; dsimp only [ω, angVel, μ, θ, θ₀]
      rw [mul_sub, div_mul_cancel₀ _ (hS _), neg_mul, neg_div, mul_div_cancel_left₀ _ hne]; ring)
    fun τ hτ ↦ by
      have hm : τ ∈ Icc a (a + T) := ⟨hτ.1.le, hτ.2.le.trans hτ₁.2⟩
      have h1 := lip_sphere hlΨ (hsph τ (ha.trans hm.1)) (hyp τ (ha.trans hm.1)).le (hy1t hm)
      dsimp only [Ψ] at h1; rw [rescaledField_zero_right, hu τ hm, ← radialEigenvalue_apply] at h1
      have h2 := mul_le_mul (show |μ (θ τ) / spiralSpeed f n (θ τ)| ≤ M_μ / c₀ by
        rw [abs_div]; exact div_le_div₀ hMμ (hμb _) hc₀ (abs_S_sg hσ hc₀ hSl _).1)
        (hωt hm) (abs_nonneg _) (div_nonneg hMμ hc₀.le)
      have := mul_le_mul_of_nonneg_left (hyb τ hm) (by positivity : 0 ≤ C)
      refine (abs_sub _ _).trans ?_; rw [abs_mul]
      linarith [show C * y τ = (lΨ : ℝ) * y τ + (M_μ / c₀) * (Cω * y τ) by dsimp [C]; ring]
  dsimp only [floquetQ] at hF0; rw [integral_same, mul_zero, sub_zero, hθdf,
    step_sg hσ (spiralFloquetIntegral_eq_intervalIntegral_add f n), sub_right_comm] at hF0
  have hθe : |∫ s in a..τ₁, ω s| = 2 * Real.pi := by
    rw [show ∫ s in a..τ₁, ω s = θ τ₁ - θ a by simp [θ], ← one_mul |θ τ₁ - θ a|, ← hσ1, ← abs_mul]
    dsimp at hθ1; rw [hθ1, abs_of_pos (by positivity)]
  have hi := norm_integral_le_of_norm_le_const (a := a) (b := τ₁) (C := Mω) (f := ω) fun s hs ↦ by
    have hsm : s ∈ Icc a τ₁ := (uIcc_of_le hτ₁.1) ▸ uIoc_subset_uIcc hs; dsimp [ω, angVel]
    rw [abs_div, abs_of_pos (by linarith [(hbnd ⟨hsm.1, hsm.2.trans hτ₁.2⟩).1] : 0 < ‖z s‖ ^ 2)]
    exact ((div_le_div₀ (by positivity) (norm_eq_abs _ ▸ hmΦ _ (mem_ball1
      (hsph s (ha.trans hsm.1)))) (by norm_num) (hbnd ⟨hsm.1, hsm.2.trans hτ₁.2⟩).1).trans_eq
      (by ring)).trans (le_max_left _ _)
  rw [norm_eq_abs, hθe, abs_of_nonneg (sub_nonneg.mpr hτ₁.1)] at hi
  exact ⟨τ₁, hτ₁, (div_le_iff₀' (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mpr hi, hF0.trans
    ((mul_le_mul_of_nonneg_left (by linarith [hτ₁.2]) (mul_nonneg (by positivity) hy1p.le)).trans
      hy1e)⟩
/-- **Floquet spiral blow-up criterion (`Λ < 0`)** (`BlowupLandscapesarxiv.tex:458-461`). -/
theorem exists_spiralBlowup_of_spiralFloquetIntegral_neg {f : PolyField 2} {n : ℕ}
    (hn : 1 < n) (hdeg : polyFieldDeg f ≤ n) (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0)
    (hΛ : spiralFloquetIntegral f n < 0) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2), HasSpiralBlowup f x₀ := by
  let Λ := spiralFloquetIntegral f n; have hΛ2 : 0 < -Λ / 2 := by linarith
  obtain ⟨y₁, T, Mω, hy1p, _, hT, _, hstep⟩ := cycle_step hS hΛ2
  obtain ⟨M, hM₀⟩ := exists_bound_inner_rescaledField f n
  have hM : 0 ≤ M := (abs_nonneg _).trans (hM₀ 0 0 (by simp) le_rfl zero_le_one)
  let δ₀ := y₁ * exp (-M * T); have hδp : 0 < δ₀ := mul_pos hy1p (exp_pos _)
  have hs0 : ‖√(1 - δ₀ ^ 2) • circlePoint 0‖ ^ 2 + δ₀ ^ 2 = 1 := by
    have : δ₀ < 1 := by nlinarith [exp_le_one_iff.mpr (by nlinarith : -M * T ≤ 0)]
    rw [norm_smul, norm_of_nonneg (sqrt_nonneg _), norm_circlePoint, mul_one,
      sq_sqrt (by nlinarith)]; ring
  obtain ⟨z, y, _, hy0, hsph, hsol⟩ := global_sol (f := f) (n := n) hs0
  have hy_pos (τ) (hτ : 0 ≤ τ) : 0 < y τ :=
    (y_exp hsol le_rfl hτ).symm ▸ hy0.symm ▸ mul_pos hδp (exp_pos _)
  have hyg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hba : b - a ≤ T) : y b ≤ y a * exp (M * T) := by
    rw [y_exp hsol ha hab]; have h1 := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
      (f := fun s ↦ ⟪z s, rescaledField f n (z s, y s)⟫) fun s hs ↦ by
        rw [uIoc_of_le hab] at hs; have hs0' := ha.trans hs.1.le; have := hsph s hs0'
        exact hM₀ _ _ (by nlinarith [norm_nonneg (z s), sq_nonneg (y s)]) (hy_pos s hs0').le
          (by nlinarith [sq_nonneg ‖z s‖])
    rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((neg_le_abs _).trans
      (h1.trans (mul_le_mul_of_nonneg_left hba hM)))) (hy_pos a ha).le
  have hδm : δ₀ * exp (M * T) = y₁ := by dsimp [δ₀]; rw [mul_assoc, ← exp_add]; simp
  have hst (a : ℝ) (ha : 0 ≤ a) (hya : y a ≤ δ₀) :
      ∃ b ∈ Icc a (a + T), 2 * Real.pi / Mω ≤ b - a ∧ y b ≤ y a * exp (Λ / 2) := by
    obtain ⟨b, hbm, hdt, hlb⟩ := hstep hsol hsph hy_pos a ha fun τ hτ ↦ (hyg ha hτ.1
      (by linarith [hτ.2])).trans ((mul_le_mul_of_nonneg_right hya (exp_pos _).le).trans hδm.le)
    exact ⟨b, hbm, hdt, (exp_bnds (hy_pos a ha) (hy_pos b (ha.trans hbm.1)) hlb).2.trans_eq
      (by rw [show Λ + -Λ / 2 = Λ / 2 by ring])⟩
  classical
  let τs : ℕ → {a : ℝ // 0 ≤ a ∧ y a ≤ δ₀} := Nat.rec ⟨0, le_rfl, hy0.le⟩ fun _ p ↦
    let hb := Classical.choose_spec (hst p.1 p.2.1 p.2.2)
    ⟨_, p.2.1.trans hb.1.1, hb.2.2.trans ((mul_le_of_le_one_right (hy_pos p.1 p.2.1).le
      (exp_le_one_iff.mpr (by linarith : Λ / 2 ≤ 0))).trans p.2.2)⟩
  have hτs (k : ℕ) := Classical.choose_spec (hst (τs k).1 (τs k).2.1 (τs k).2.2)
  have hτp (k : ℕ) : y (τs k).1 ≤ δ₀ * exp (Λ / 2) ^ k ∧ (τs k).1 ≤ (k : ℝ) * T ∧
      (k : ℝ) * (2 * Real.pi / Mω) ≤ (τs k).1 := Nat.rec (by simp [τs, hy0]) (fun k ih ↦ by
    obtain ⟨hm, hdt, hys⟩ := hτs k
    exact ⟨hys.trans ((mul_le_mul_of_nonneg_right ih.1 (exp_pos _).le).trans_eq
      (by rw [pow_succ, ← mul_assoc])), by push_cast; linarith [ih.2.1, hm.2],
      by push_cast; linarith [ih.2.2, hdt]⟩) k
  let α := (-Λ / 2) / T; have hα : 0 < α := div_pos hΛ2 hT
  have hdec (τ) (hτ : 0 ≤ τ) : y τ ≤ (y₁ * exp (-Λ / 2)) * exp (-α * τ) := by
    have hex : ∃ m : ℕ, τ < (τs (m + 1)).1 :=
      let ⟨m, hm⟩ := exists_nat_gt (τ / (2 * Real.pi / Mω))
      ⟨m, lt_of_lt_of_le (by rw [div_lt_iff₀ (by positivity)] at hm; push_cast; nlinarith)
        (hτp (m + 1)).2.2⟩
    let k := Nat.find hex
    have hk_lo : (τs k).1 ≤ τ := Nat.eq_zero_or_pos k |>.elim (fun h ↦ by simpa [h, τs] using hτ)
      fun hp ↦ not_lt.mp (Nat.sub_add_cancel hp ▸ Nat.find_min hex (Nat.sub_lt hp zero_lt_one))
    have hy_bd : y τ ≤ y₁ * exp ((k : ℝ) * (Λ / 2)) := (hyg (τs k).2.1 hk_lo
      (by linarith [Nat.find_spec hex, (hτs k).1.2])).trans ((mul_le_mul_of_nonneg_right
        (hτp k).1 (exp_pos _).le).trans_eq (by rw [mul_right_comm, hδm, ← exp_nat_mul]))
    have hexp : (k : ℝ) * (Λ / 2) ≤ (τ / T - 1) * (Λ / 2) := mul_le_mul_of_nonpos_right
      (by linarith [(div_le_iff₀ hT).mpr (by linarith [(Nat.find_spec hex).le, (hτs k).1.2,
        (hτp k).2.1] : τ ≤ ((k : ℝ) + 1) * T)]) (by linarith)
    exact (hy_bd.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) hy1p.le)).trans_eq
      (by rw [show (τ / T - 1) * (Λ / 2) = -Λ / 2 + (-α * τ) by
        dsimp [α]; field_simp [hT.ne']; ring, exp_add]; ring)
  have hy_zero : Tendsto y atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (y₁ * exp (-Λ / 2)))
    ((eventually_ge_atTop 0).mono fun τ hτ ↦ (hy_pos τ hτ).le) ((eventually_ge_atTop 0).mono hdec)
  exact ⟨ODE.poincareInv (z 0), hasSpiralBlowup_of_forall_spiralSpeed_ne_zero hdeg hS
    (hasFiniteTimeBlowup_of_tmaxIntegral_lt_top hn.le hdeg hsol hsph hy_pos hy_zero
      (tmaxIntegral_lt_top_of_exp_decay hn hα hsph hy_pos hdec))⟩
private lemma blowup_tail {f : PolyField 2} {n : ℕ} (hdeg : polyFieldDeg f ≤ n)
    (hblow : SystemHasBlowup f) : ∃ (z : ℝ → R2) (y : ℝ → ℝ), (∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1) ∧
      (∀ τ ≥ 0, 0 < y τ) ∧ Tendsto y atTop (𝓝 0) ∧ SolOn f n z y := by
  obtain ⟨_, h0⟩ := (systemHasBlowup_iff f).mp hblow
  obtain ⟨tStar, htStar, _, _, hsol, hnorm⟩ := (hasFiniteTimeBlowup_iff _ _).mp h0
  obtain ⟨_, _, _, _, _, _, _, htend, _, hc⟩ := exists_compactified_reparam_Ico hdeg htStar hsol
    hnorm
  exact ⟨_, _, fun _ _ ↦ ODE.norm_poincareDir_sq_add_poincareRad_sq _, fun _ _ ↦
    ODE.poincareRad_pos _, (ODE.tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr hnorm).comp
    htend, hc⟩
/-- **Floquet non-blow-up criterion (`Λ > 0`)**. -/
theorem not_systemHasBlowup_of_spiralFloquetIntegral_pos {f : PolyField 2} {n : ℕ}
    (hdeg : polyFieldDeg f ≤ n) (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0)
    (hΛ : 0 < spiralFloquetIntegral f n) : ¬ SystemHasBlowup f := by
  intro hblow; obtain ⟨z, y, hsph, hy_pos, hy_zero, hc⟩ := blowup_tail hdeg hblow
  let Λ := spiralFloquetIntegral f n
  obtain ⟨y₁, _, _, hy1p, _, _, _, hstep⟩ := cycle_step hS (by linarith : 0 < Λ / 2)
  obtain ⟨T₀, hT₀⟩ := mem_atTop_sets.mp (hy_zero.eventually (ge_mem_nhds hy1p))
  let τ₀ := max T₀ 0; have hτ₀ : 0 ≤ τ₀ := le_max_right _ _
  have hy_tail (τ) (hτ : τ₀ ≤ τ) : y τ ≤ y₁ := hT₀ τ ((le_max_left _ _).trans hτ)
  have hgrow : ∀ k : ℕ, ∃ τ ≥ τ₀, y τ₀ * exp (Λ / 2) ^ k ≤ y τ := Nat.rec ⟨τ₀, le_rfl, by simp⟩
    fun k ⟨τk, hτk, hyk⟩ ↦ by
      obtain ⟨τn, hnm, _, hlb⟩ :=
        hstep hc hsph hy_pos _ (hτ₀.trans hτk) fun τ hτ ↦ hy_tail τ (hτk.trans hτ.1)
      have hb := (exp_bnds (hy_pos τk (hτ₀.trans hτk))
        (hy_pos τn (hτ₀.trans (hτk.trans hnm.1))) hlb).1
      refine ⟨τn, hτk.trans hnm.1, ?_⟩; rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hyk (exp_pos _).le).trans
        (by simpa [Λ, show Λ - Λ / 2 = Λ / 2 by ring] using hb)
  obtain ⟨k, _⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr
    (by linarith : 0 < Λ / 2))).const_mul_atTop (hy_pos τ₀ hτ₀)).eventually
      (eventually_gt_atTop y₁)).exists
  obtain ⟨τk, hτk, _⟩ := hgrow k; linarith [hy_tail τk hτk]
private lemma inner_homog_smul (f : PolyField 2) (n : ℕ) (r : ℝ) (w u : R2) :
    ⟪r • w, evalPolyField (homogTerm f n) (r • u)⟫ =
      r ^ (n + 1) * ⟪w, evalPolyField (homogTerm f n) u⟫ := by
  rw [evalPolyField_homogTerm_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
/-- **Sharp homogeneous non-blow-up criterion (`0 ≤ Λ`)** (`BlowupLandscapesarxiv.tex:460-464`). -/
theorem not_systemHasBlowup_of_isHomog_of_spiralFloquetIntegral_nonneg {f : PolyField 2} {n : ℕ}
    (hn : 1 ≤ n) (hdeg : polyFieldDeg f ≤ n) (hhom : ∀ k < n, homogTerm f k = 0)
    (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0) (hΛ : 0 ≤ spiralFloquetIntegral f n) :
    ¬ SystemHasBlowup f := by
  intro hblow; obtain ⟨z, y, hsph, hy_pos, hy_zero, hc⟩ := blowup_tail hdeg hblow
  let Fn := evalPolyField (homogTerm f n)
  have hres (z' y') : rescaledField f n (z', y') = Fn z' := by
    rw [rescaledField_apply, Finset.sum_eq_single n (fun k hk hne ↦ by
      simp [hhom k (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne)]) (by simp)]
    simp [Fn]
  obtain ⟨σ, c₀, M_μ, hσ, hc₀, hSl, hMμ, hμb⟩ := sr_bounds hS
  obtain ⟨T₀, hT₀⟩ := mem_atTop_sets.mp (hy_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  let τ₀ := max T₀ 0; have hτ₀ : 0 ≤ τ₀ := le_max_right _ _
  have hy2 {τ} (hτ : τ₀ ≤ τ) : y τ ≤ 1 / 2 := hT₀ τ ((le_max_left _ _).trans hτ)
  have hz2 {τ} (hτ : τ₀ ≤ τ) : 1 / 2 ≤ ‖z τ‖ := by
    have := hsph τ (hτ₀.trans hτ); have := hy2 hτ
    nlinarith [norm_nonneg (z τ), hy_pos τ (hτ₀.trans hτ)]
  have hzn₀ : 0 < ‖z τ₀‖ := by linarith [hz2 le_rfl]
  let L₀ := (y τ₀ / ‖z τ₀‖) / exp (2 * Real.pi * (M_μ / c₀))
  obtain ⟨T₁, hT₁⟩ := mem_atTop_sets.mp (hy_zero.eventually (gt_mem_nhds
    (half_pos (div_pos (div_pos (hy_pos τ₀ hτ₀) hzn₀) (exp_pos (2 * Real.pi * (M_μ / c₀)))))))
  let τ₁ := max τ₀ T₁; have hτ01 : τ₀ ≤ τ₁ := le_max_left _ _
  let ω (s : ℝ) := angVel f n (z s) (y s); let θ₀ := (toComplex (‖z τ₀‖⁻¹ • z τ₀)).arg
  let θ (s : ℝ) := θ₀ + ∫ r in τ₀..s, ω r
  obtain ⟨_, hθc, hθd, hu⟩ := lift_θ hc hτ₀ hτ01 fun s hs ↦ hz2 hs.1
  have hω {s} (hs : s ∈ Icc τ₀ τ₁) : ω s = ‖z s‖ ^ (n - 1) * spiralSpeed f n (θ s) := by
    have hzn : 0 < ‖z s‖ := by linarith [hz2 hs.1]
    have hnum : ⟪rot90 (z s), Fn (z s)⟫ = ‖z s‖ ^ (n + 1) * spiralSpeed f n (θ s) := by
      dsimp only [Fn]; conv_lhs => rw [show z s = ‖z s‖ • circlePoint (θ s) by
        rw [← hu s hs, smul_inv_smul₀ hzn.ne'], rot90_smul, inner_homog_smul]
      rw [spiralSpeed_def]
    dsimp [ω, angVel]; rw [tangentialField_apply, ODE.sphereProject_apply, inner_sub_right,
      inner_smul_right, inner_rot90_self, mul_zero, sub_zero, hres, hnum, show n + 1 = 2 + (n - 1)
      by omega, pow_add, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hzn.ne')]
  have hyc : ContinuousOn y (Icc τ₀ τ₁) := continuous_snd.comp_continuousOn (sol_cont hc hτ₀)
  have h1y_ne {s} (hs : s ∈ Icc τ₀ τ₁) : 1 - y s ^ 2 ≠ 0 := by
    have := hy2 hs.1; have := hy_pos s (hτ₀.trans hs.1)
    exact (by nlinarith [hsph s (hτ₀.trans hs.1)] : 0 < 1 - y s ^ 2).ne'
  have hG := eq_of_deriv0 hτ01 (((hyc.log fun s hs ↦ (hy_pos s (hτ₀.trans hs.1)).ne').sub
    (continuousOn_const.mul ((continuousOn_const.sub (hyc.pow 2)).log fun _ hs ↦ h1y_ne hs))).sub
    (continuousOn_const.mul ((continuous_primitive (fun x y ↦ (cont_q hS).intervalIntegrable x y)
      θ₀).comp_continuousOn hθc))) fun s hs ↦ by
    have hms := Ioo_subset_Icc_self hs; have hys := hy_pos s (hτ₀.trans hms.1)
    set J := ⟪z s, Fn (z s)⟫; have hzs : 0 < ‖z s‖ := by linarith [hz2 hms.1]
    have hy' : HasDerivAt y (-y s * J) s := by simpa [hres, J] using sol_deriv_snd hc hτ₀ hs.1
    have h1y' : HasDerivAt (fun t ↦ 1 - y t ^ 2) (2 * y s ^ 2 * J) s :=
      ((hasDerivAt_const s 1).sub (hy'.pow 2)).congr_deriv (by norm_num; ring)
    refine (((hy'.log hys.ne').sub ((h1y'.log (h1y_ne hms)).const_mul (1 / 2 : ℝ))).sub
      (deriv_sq hσ hc₀ hSl (hθd s hs))).congr_deriv ?_
    have hr : -J = ‖z s‖ ^ (n + 1) * radialEigenvalue f n (circlePoint (θ s)) := by
      conv_lhs => rw [show J = ⟪z s, Fn (z s)⟫ from rfl, show z s = ‖z s‖ • circlePoint (θ s) by
        rw [← hu s hms, smul_inv_smul₀ hzs.ne']]
      rw [inner_homog_smul, radialEigenvalue_apply]; ring
    rw [show (-y s * J) / y s - (1 / 2) * ((2 * y s ^ 2 * J) / (1 - y s ^ 2)) = (-J) / ‖z s‖ ^ 2
        from by
      rw [show 1 - y s ^ 2 = ‖z s‖ ^ 2 by linarith [hsph s (hτ₀.trans hms.1)]]
      field_simp [hys.ne', hzs.ne']; linear_combination -J * hsph s (hτ₀.trans hms.1),
      hr, show n + 1 = 2 + (n - 1) by omega, pow_add, mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hzs.ne')]
    change ‖z s‖ ^ (n - 1) * radialEigenvalue f n (circlePoint (θ s)) -
      (radialEigenvalue f n (circlePoint (θ s)) / spiralSpeed f n (θ s)) * ω s = 0
    rw [hω hms]; field_simp [hS (θ s)]; ring
  have hld (s : ℝ) (hs : τ₀ ≤ s) : log (y s) - (1 / 2 : ℝ) * log (1 - y s ^ 2) =
      log (y s / ‖z s‖) := by
    have hzn : 0 < ‖z s‖ := by linarith [hz2 hs]
    rw [show 1 - y s ^ 2 = ‖z s‖ ^ 2 by linarith [hsph s (hτ₀.trans hs)], Real.log_pow,
      Nat.cast_ofNat, Real.log_div (hy_pos s (hτ₀.trans hs)).ne' hzn.ne']; ring
  have hge := sg_q_ge hσ hc₀ hMμ hΛ hSl hμb (by
    rw [show θ τ₁ - θ τ₀ = ∫ s in τ₀..τ₁, ω s by simp [θ], ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_nonneg hτ01 fun s hs ↦ by
      rw [hω hs]; nlinarith [hSl (θ s), pow_nonneg (norm_nonneg (z s)) (n - 1)])
  change (log (y τ₁) - (1 / 2 : ℝ) * log (1 - y τ₁ ^ 2)) - σ * ∫ u in θ₀..(θ τ₁), floquetQ f n u =
    (log (y τ₀) - (1 / 2 : ℝ) * log (1 - y τ₀ ^ 2)) - σ * ∫ u in θ₀..(θ τ₀), floquetQ f n u at hG
  simp only [θ, integral_same, add_zero, mul_zero, sub_zero, hld τ₀ le_rfl, hld τ₁ hτ01] at hG hge
  have hlb := exp_le_exp.mpr (by linarith : log (y τ₀ / ‖z τ₀‖) - 2 * Real.pi * (M_μ / c₀) ≤
    log (y τ₁ / ‖z τ₁‖))
  rw [exp_sub, exp_log (div_pos (hy_pos τ₀ hτ₀) hzn₀),
    exp_log (div_pos (hy_pos τ₁ (hτ₀.trans hτ01)) (by linarith [hz2 hτ01]))] at hlb
  have hdiv := div_le_div_of_nonneg_left (hy_pos τ₁ (hτ₀.trans hτ01)).le (by norm_num : (0:ℝ) < 1/2)
    (hz2 hτ01)
  have hyτ₁ : y τ₁ < L₀ / 2 := hT₁ τ₁ (le_max_right _ _)
  linarith [show y τ₁ / (1 / 2) = 2 * y τ₁ by ring]
/-- **Homogeneous Floquet biconditional** (`BlowupLandscapesarxiv.tex:460-464`). -/
theorem spiralFloquetIntegral_neg_iff_of_isHomog {f : PolyField 2} {n : ℕ}
    (hn : 1 < n) (hdeg : polyFieldDeg f ≤ n) (hhom : ∀ k < n, homogTerm f k = 0)
    (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0) :
    spiralFloquetIntegral f n < 0 ↔ ∃ x₀ : EuclideanSpace ℝ (Fin 2), HasSpiralBlowup f x₀ :=
  ⟨exists_spiralBlowup_of_spiralFloquetIntegral_neg hn hdeg hS, fun ⟨x₀, hx₀⟩ ↦ by
    by_contra hge; exact not_systemHasBlowup_of_isHomog_of_spiralFloquetIntegral_nonneg hn.le
      hdeg hhom hS (not_lt.mp hge)
      ((systemHasBlowup_iff f).mpr ⟨x₀, hasFiniteTimeBlowup_of_hasSpiralBlowup hx₀⟩)⟩
theorem spiralFloquetIntegral_neg_iff_systemHasBlowup_of_isHomog {f : PolyField 2} {n : ℕ}
    (hn : 1 < n) (hdeg : polyFieldDeg f ≤ n) (hhom : ∀ k < n, homogTerm f k = 0)
    (hS : ∀ θ : ℝ, spiralSpeed f n θ ≠ 0) :
    spiralFloquetIntegral f n < 0 ↔ SystemHasBlowup f := by
  rw [spiralFloquetIntegral_neg_iff_of_isHomog hn hdeg hhom hS, systemHasBlowup_iff]
  exact ⟨fun ⟨x₀, h⟩ ↦ ⟨x₀, hasFiniteTimeBlowup_of_hasSpiralBlowup h⟩,
    fun ⟨x₀, h⟩ ↦ ⟨x₀, hasSpiralBlowup_of_forall_spiralSpeed_ne_zero hdeg hS h⟩⟩
end PolarCycle

/-! ### 4. Non-Homogeneous `Λ = 0` Counterexample (`n = 5`) -/
section ZeroFloquetCounterexample
open MvPolynomial (X isHomogeneous_X homogeneousComponent_eq_zero homogeneousComponent_eq_self
  totalDegree_pow totalDegree_add totalDegree_mul totalDegree_neg eval_X)
/-- Non-homogeneous degree-5 planar system
`ẋ₁ = -x₂ (x₁² + x₂²)² + x₁ (x₁² + x₂²)`, `ẋ₂ = x₁ (x₁² + x₂²)² + x₂ (x₁² + x₂²)`,
having `S(θ) = 1`, `Λ = 0`, yet finite-time spiral blow-up along `r(t) = (1 - 2t)^{-1/2}`. -/
noncomputable def spiralZeroFloquetCounterexample : PolyField 2 :=
  let r2 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
  ![-X 1 * r2 ^ 2 + X 0 * r2, X 0 * r2 ^ 2 + X 1 * r2]
theorem spiralZeroFloquetCounterexample_def : spiralZeroFloquetCounterexample =
    let r2 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
    ![-X 1 * r2 ^ 2 + X 0 * r2, X 0 * r2 ^ 2 + X 1 * r2] := (rfl)
private lemma isHomog_r2 : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
  ((isHomogeneous_X ℝ 0).pow 2).add ((isHomogeneous_X ℝ 1).pow 2)
private lemma homog5_ce : homogTerm spiralZeroFloquetCounterexample 5 =
    let r2 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2; ![-X 1 * r2 ^ 2, X 0 * r2 ^ 2] := by
  ext1 i; rw [homogTerm_apply, spiralZeroFloquetCounterexample_def]; fin_cases i <;> dsimp <;>
    rw [map_add, homogeneousComponent_eq_zero 5 _ (((isHomogeneous_X ℝ _).mul
      isHomog_r2).totalDegree_le.trans_lt (by norm_num)), add_zero,
      homogeneousComponent_eq_self] <;>
    [simpa using (isHomogeneous_X ℝ 1).neg.mul (isHomog_r2.pow 2);
      simpa using (isHomogeneous_X ℝ 0).mul (isHomog_r2.pow 2)]
theorem polyFieldDeg_spiralZeroFloquetCounterexample :
    polyFieldDeg spiralZeroFloquetCounterexample = 5 := by
  have hr2 := isHomog_r2.totalDegree_le; have hr4 := (totalDegree_pow _ 2).trans (by omega :
    2 * (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4)
  have hle : polyFieldDeg spiralZeroFloquetCounterexample ≤ 5 := polyFieldDeg_def _ ▸ Finset.sup_le
    fun i _ ↦ by rw [spiralZeroFloquetCounterexample_def]; fin_cases i <;> dsimp <;> exact
      (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by
        simp [totalDegree_neg]; omega)) ((totalDegree_mul _ _).trans (by simp; omega)))
  by_contra hne; have hev := congr_arg (MvPolynomial.eval ![1, 0])
    (congr_fun (homogTerm_eq_zero_of_lt le_rfl (lt_of_le_of_ne hle hne)) 1)
  rw [homog5_ce] at hev; simp at hev
theorem spiralSpeed_spiralZeroFloquetCounterexample (θ : ℝ) :
    spiralSpeed spiralZeroFloquetCounterexample 5 θ = 1 := by
  simp [spiralSpeed_def, inner_fin2, evalPolyField_apply, homog5_ce, -rot90_circlePoint]
  linarith [cos_sq_add_sin_sq θ]
theorem spiralFloquetIntegral_spiralZeroFloquetCounterexample :
    spiralFloquetIntegral spiralZeroFloquetCounterexample 5 = 0 := by
  simp [spiralFloquetIntegral_def, show ∀ θ, radialEigenvalue spiralZeroFloquetCounterexample 5
    (circlePoint θ) / |spiralSpeed spiralZeroFloquetCounterexample 5 θ| = 0 from fun θ ↦ by
    rw [spiralSpeed_spiralZeroFloquetCounterexample, abs_one, div_one, radialEigenvalue_apply,
      inner_fin2]; simp [evalPolyField_apply, homog5_ce]; ring]
theorem hasSpiralBlowup_spiralZeroFloquetCounterexample :
    HasSpiralBlowup spiralZeroFloquetCounterexample (WithLp.toLp 2 ![1, 0]) := by
  refine hasSpiralBlowup_of_forall_spiralSpeed_ne_zero
    polyFieldDeg_spiralZeroFloquetCounterexample.le
    (fun θ ↦ (spiralSpeed_spiralZeroFloquetCounterexample θ).symm ▸ one_ne_zero) ?_
  let r (t : ℝ) := (√(1 - 2 * t))⁻¹; let φ (t : ℝ) := t / (1 - 2 * t)
  refine (hasFiniteTimeBlowup_iff _ _).mpr ⟨1 / 2, by norm_num, fun t ↦ r t • circlePoint (φ t),
    by ext i; fin_cases i <;> simp [r, φ], (isSolutionOn_iff _ _ _).mpr fun t ht ↦ ?_, ?_⟩
  · have hden : 0 < 1 - 2 * t := by linarith [ht.2]
    have hsq := sqrt_pos.mpr hden
    have hl : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t :=
      (((hasDerivAt_id t).const_mul 2).const_sub 1).congr_deriv (by norm_num)
    have hr' : HasDerivAt r (r t ^ 3) t := ((hl.sqrt hden.ne').inv hsq.ne').congr_deriv
      (by dsimp [r]; field_simp [hsq.ne', hden.ne'])
    have hφ' : HasDerivAt φ (r t ^ 4) t := ((hasDerivAt_id t).div hl hden.ne').congr_deriv (by
      dsimp [r]; rw [inv_pow, show √(1 - 2 * t) ^ 4 = (√(1 - 2 * t) ^ 2) ^ 2 by ring,
        sq_sqrt hden.le]; ring)
    have hrr : (r t * cos (φ t)) ^ 2 + (r t * sin (φ t)) ^ 2 = r t ^ 2 := by
      linear_combination r t ^ 2 * cos_sq_add_sin_sq (φ t)
    have hxe : evalPolyField spiralZeroFloquetCounterexample (r t • circlePoint (φ t)) =
        r t ^ 3 • circlePoint (φ t) + r t ^ 5 • rot90 (circlePoint (φ t)) := by
      ext i; fin_cases i <;> simp [evalPolyField_apply, spiralZeroFloquetCounterexample_def,
        -rot90_circlePoint, hrr] <;> ring
    exact hxe ▸ ((hr'.smul (hasDerivAt_circlePoint_comp hφ')).congr_deriv
      (by rw [smul_smul, show r t * r t ^ 4 = r t ^ 5 by ring, add_comm])).hasDerivWithinAt
  · exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num] using
        ((by continuity : Continuous fun t : ℝ ↦ √(1 - 2 * t)).tendsto (1 / 2)).mono_left
          nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : t < 1 / 2) ↦ sqrt_pos.mpr (by linarith)⟩)).congr'
      (eventually_nhdsWithin_of_forall fun t _ ↦ by
        simp [r, norm_smul, norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))])
end ZeroFloquetCounterexample

/-! ### 5. `fig:spiral-grid` (a)–(d) Cubic Families -/
section SpiralGridCubics
open MvPolynomial (C X isHomogeneous_C isHomogeneous_X homogeneousComponent_eq_zero'
  homogeneousComponent_eq_self eval_C eval_X)
private noncomputable def cubicTerm (a b c d : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C d * X 1 ^ 3
private lemma homog_cub (a b c d : ℝ) : (cubicTerm a b c d).IsHomogeneous 3 := by
  have h0 := isHomogeneous_X ℝ (0 : Fin 2); have h1 := isHomogeneous_X ℝ (1 : Fin 2)
  have hc := isHomogeneous_C (R := ℝ) (Fin 2)
  exact ((((hc a).mul (h0.pow 3)).add (by simpa using ((hc b).mul (h0.pow 2)).mul h1)).add
    (by simpa using ((hc c).mul h0).mul (h1.pow 2))).add (by simpa using (hc d).mul (h1.pow 3))
private lemma deg_cub {f : PolyField 2} (hf : ∀ i, ∃ a b c d, f i = cubicTerm a b c d) :
    polyFieldDeg f ≤ 3 := polyFieldDeg_def f ▸ Finset.sup_le fun i _ ↦
  let ⟨a, b, c, d, hi⟩ := hf i; hi ▸ (homog_cub a b c d).totalDegree_le
private lemma hlt_cub {f : PolyField 2} (hf : ∀ i, ∃ a b c d, f i = cubicTerm a b c d) {k : ℕ}
    (hk : k < 3) : homogTerm f k = 0 := funext fun i ↦ let ⟨a, b, c, d, hi⟩ := hf i
  (homogTerm_apply f k i).trans <| hi ▸ homogeneousComponent_eq_zero' k _ fun _ hm h ↦
    (MvPolynomial.mem_support_iff.mp hm) ((homog_cub a b c d).coeff_eq_zero (by rw [h]; omega))
private lemma h3_cub {f : PolyField 2} (hf : ∀ i, ∃ a b c d, f i = cubicTerm a b c d) :
    homogTerm f 3 = f := funext fun i ↦ let ⟨a, b, c, d, hi⟩ := hf i
  (homogTerm_apply f 3 i).trans <| hi ▸ homogeneousComponent_eq_self (homog_cub a b c d)
/-- `fig:spiral-grid` panel (a) cubic system (`BlowupLandscapesarxiv.tex:471`). -/
noncomputable def spiralCubicFieldA : ParamPolyField 2 2 :=
  let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
  ![(C (-1/12)*l1 + C (-2/3)*l2)*u*v^2 + (C (-5/6)*l1 + C (-1/2)*l2)*v^3,
    C (5/12)*l1*u^3 + C (-2/3)*l2*u^2*v + C (-2/3)*l1*u*v^2 + C (-1/3)*l2*v^3]
theorem spiralCubicFieldA_def : spiralCubicFieldA =
    let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
    ![(C (-1/12)*l1 + C (-2/3)*l2)*u*v^2 + (C (-5/6)*l1 + C (-1/2)*l2)*v^3,
      C (5/12)*l1*u^3 + C (-2/3)*l2*u^2*v + C (-2/3)*l1*u*v^2 + C (-1/3)*l2*v^3] := (rfl)
/-- `fig:spiral-grid` panel (b) cubic system (`BlowupLandscapesarxiv.tex:477`). -/
noncomputable def spiralCubicFieldB : ParamPolyField 2 2 :=
  let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
  ![C (-1/6)*l2*u^3 + C (-7/12)*l1*u*v^2 + C (7/12)*l1*v^3,
    (C (1/4)*l1 + C (2/3)*l2)*u^3 + C (7/12)*l2*u^2*v + C (-1/2)*l2*u*v^2 + C (-1/4)*l2*v^3]
theorem spiralCubicFieldB_def : spiralCubicFieldB =
    let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
    ![C (-1/6)*l2*u^3 + C (-7/12)*l1*u*v^2 + C (7/12)*l1*v^3, (C (1/4)*l1 + C (2/3)*l2)*u^3 +
      C (7/12)*l2*u^2*v + C (-1/2)*l2*u*v^2 + C (-1/4)*l2*v^3] := (rfl)
/-- `fig:spiral-grid` panel (c) cubic system (`BlowupLandscapesarxiv.tex:483`). -/
noncomputable def spiralCubicFieldC : ParamPolyField 2 2 :=
  let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
  ![(C (1/2)*l1 + C (2/3)*l2)*u^3 + (C (-1/3)*l1 - l2)*u^2*v + (C (11/12)*l1 + C (-1/4)*l2)*u*v^2 +
      C (2/3)*l1*v^3, (C (-5/12)*l1 + C (1/3)*l2)*u^3 + (C (1/12)*l1 + C (1/12)*l2)*u^2*v +
      (C (1/3)*l1 + C (3/4)*l2)*u*v^2]
theorem spiralCubicFieldC_def : spiralCubicFieldC =
    let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
    ![(C (1/2)*l1 + C (2/3)*l2)*u^3 + (C (-1/3)*l1 - l2)*u^2*v + (C (11/12)*l1 + C (-1/4)*l2)*u*v^2
        + C (2/3)*l1*v^3, (C (-5/12)*l1 + C (1/3)*l2)*u^3 + (C (1/12)*l1 + C (1/12)*l2)*u^2*v +
        (C (1/3)*l1 + C (3/4)*l2)*u*v^2] := (rfl)
/-- `fig:spiral-grid` panel (d) cubic system (`BlowupLandscapesarxiv.tex:489`). -/
noncomputable def spiralCubicFieldD : ParamPolyField 2 2 :=
  let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
  ![(C (-1/6)*l1 + C (3/4)*l2)*u^3 + (C (1/2)*l1 + C (-1/6)*l2)*u^2*v +
      (C (-7/12)*l1 + C (-1/4)*l2)*u*v^2 + C (5/6)*l1*v^3, (C (-2/3)*l1 + C (1/4)*l2)*u^3 +
      C (-1/12)*l2*u^2*v + C (-5/12)*l1*u*v^2 + C (-1/4)*l2*v^3]
theorem spiralCubicFieldD_def : spiralCubicFieldD =
    let u := X (Sum.inl 0); let v := X (Sum.inl 1); let l1 := X (Sum.inr 0); let l2 := X (Sum.inr 1)
    ![(C (-1/6)*l1 + C (3/4)*l2)*u^3 + (C (1/2)*l1 + C (-1/6)*l2)*u^2*v +
        (C (-7/12)*l1 + C (-1/4)*l2)*u*v^2 + C (5/6)*l1*v^3, (C (-2/3)*l1 + C (1/4)*l2)*u^3 +
        C (-1/12)*l2*u^2*v + C (-5/12)*l1*u*v^2 + C (-1/4)*l2*v^3] := (rfl)
private lemma cubA (l : Fin 2 → ℝ) (i : Fin 2) :
    ∃ a b c d, specializeParam spiralCubicFieldA l i = cubicTerm a b c d := by
  fin_cases i <;> [refine ⟨0, 0, (-1/12)*l 0 + (-2/3)*l 1, (-5/6)*l 0 + (-1/2)*l 1, ?_⟩;
    refine ⟨5/12*l 0, (-2/3)*l 1, (-2/3)*l 0, (-1/3)*l 1, ?_⟩] <;>
    simp [specializeParam_apply, spiralCubicFieldA_def, cubicTerm]
private lemma cubB (l : Fin 2 → ℝ) (i : Fin 2) :
    ∃ a b c d, specializeParam spiralCubicFieldB l i = cubicTerm a b c d := by
  fin_cases i <;> [refine ⟨(-1/6)*l 1, 0, (-7/12)*l 0, 7/12*l 0, ?_⟩;
    refine ⟨1/4*l 0 + 2/3*l 1, 7/12*l 1, (-1/2)*l 1, (-1/4)*l 1, ?_⟩] <;>
    simp [specializeParam_apply, spiralCubicFieldB_def, cubicTerm]
private lemma cubC (l : Fin 2 → ℝ) (i : Fin 2) :
    ∃ a b c d, specializeParam spiralCubicFieldC l i = cubicTerm a b c d := by
  fin_cases i <;> [refine ⟨1/2*l 0 + 2/3*l 1, (-1/3)*l 0 - l 1, 11/12*l 0 + (-1/4)*l 1, 2/3*l 0,
    ?_⟩; refine ⟨(-5/12)*l 0 + 1/3*l 1, 1/12*l 0 + 1/12*l 1, 1/3*l 0 + 3/4*l 1, 0, ?_⟩] <;>
    simp [specializeParam_apply, spiralCubicFieldC_def, cubicTerm]
private lemma cubD (l : Fin 2 → ℝ) (i : Fin 2) :
    ∃ a b c d, specializeParam spiralCubicFieldD l i = cubicTerm a b c d := by
  fin_cases i <;> [refine ⟨(-1/6)*l 0 + 3/4*l 1, 1/2*l 0 + (-1/6)*l 1, (-7/12)*l 0 + (-1/4)*l 1,
    5/6*l 0, ?_⟩; refine ⟨(-2/3)*l 0 + 1/4*l 1, (-1/12)*l 1, (-5/12)*l 0, (-1/4)*l 1, ?_⟩] <;>
    simp [specializeParam_apply, spiralCubicFieldD_def, cubicTerm]
theorem polyFieldDeg_spiralCubicFieldA_le (lam : Fin 2 → ℝ) :
    polyFieldDeg (specializeParam spiralCubicFieldA lam) ≤ 3 := deg_cub (cubA lam)
theorem homogTerm_spiralCubicFieldA_eq_zero (lam : Fin 2 → ℝ) {k : ℕ} (hk : k < 3) :
    homogTerm (specializeParam spiralCubicFieldA lam) k = 0 := hlt_cub (cubA lam) hk
theorem polyFieldDeg_spiralCubicFieldB_le (lam : Fin 2 → ℝ) :
    polyFieldDeg (specializeParam spiralCubicFieldB lam) ≤ 3 := deg_cub (cubB lam)
theorem homogTerm_spiralCubicFieldB_eq_zero (lam : Fin 2 → ℝ) {k : ℕ} (hk : k < 3) :
    homogTerm (specializeParam spiralCubicFieldB lam) k = 0 := hlt_cub (cubB lam) hk
theorem polyFieldDeg_spiralCubicFieldC_le (lam : Fin 2 → ℝ) :
    polyFieldDeg (specializeParam spiralCubicFieldC lam) ≤ 3 := deg_cub (cubC lam)
theorem homogTerm_spiralCubicFieldC_eq_zero (lam : Fin 2 → ℝ) {k : ℕ} (hk : k < 3) :
    homogTerm (specializeParam spiralCubicFieldC lam) k = 0 := hlt_cub (cubC lam) hk
theorem polyFieldDeg_spiralCubicFieldD_le (lam : Fin 2 → ℝ) :
    polyFieldDeg (specializeParam spiralCubicFieldD lam) ≤ 3 := deg_cub (cubD lam)
theorem homogTerm_spiralCubicFieldD_eq_zero (lam : Fin 2 → ℝ) {k : ℕ} (hk : k < 3) :
    homogTerm (specializeParam spiralCubicFieldD lam) k = 0 := hlt_cub (cubD lam) hk
private lemma speedA10 (θ : ℝ) : spiralSpeed (specializeParam spiralCubicFieldA ![1, 0]) 3 θ =
    (5 * cos θ ^ 4 - 8 * cos θ ^ 2 * sin θ ^ 2 + 10 * sin θ ^ 4 + cos θ * sin θ ^ 3) / 12 := by
  rw [spiralSpeed_def, h3_cub (cubA _)]; simp [inner_fin2, evalPolyField_apply,
    eval_specializeParam, spiralCubicFieldA_def, -rot90_circlePoint]; ring
private lemma radA10 (θ : ℝ) :
    radialEigenvalue (specializeParam spiralCubicFieldA ![1, 0]) 3 (circlePoint θ) =
      (-5 * cos θ ^ 3 * sin θ + cos θ ^ 2 * sin θ ^ 2 + 18 * cos θ * sin θ ^ 3) / 12 := by
  rw [radialEigenvalue_apply, h3_cub (cubA _)]; simp [inner_fin2, evalPolyField_apply,
    eval_specializeParam, spiralCubicFieldA_def]; ring
theorem spiralSpeed_spiralCubicFieldA_pos (θ : ℝ) :
    0 < spiralSpeed (specializeParam spiralCubicFieldA ![1, 0]) 3 θ := by
  rw [speedA10]; set c := cos θ; set s := sin θ
  rw [show 5 * c ^ 4 - 8 * c ^ 2 * s ^ 2 + 10 * s ^ 4 + c * s ^ 3 = 4 * (c ^ 2 - s ^ 2) ^ 2 +
    (c ^ 2 - s ^ 2 / 4) ^ 2 + (c * s + s ^ 2) ^ 2 / 2 + 87 / 16 * (s ^ 2) ^ 2 by ring]
  have := cos_sq_add_sin_sq θ; by_cases hs : s = 0 <;> [nlinarith; have := sq_pos_of_ne_zero hs]
  positivity
private lemma evalA_neg (θ : ℝ) :
    evalPolyField (homogTerm (specializeParam spiralCubicFieldA ![-1, 0]) 3) (circlePoint θ) =
      -evalPolyField (homogTerm (specializeParam spiralCubicFieldA ![1, 0]) 3) (circlePoint θ) := by
  have h : specializeParam spiralCubicFieldA ![-1, 0] =
      -specializeParam spiralCubicFieldA ![1, 0] := by
    ext1 i; fin_cases i <;> simp [specializeParam_apply, spiralCubicFieldA_def] <;> ring
  ext i; simp [h, evalPolyField_apply, homogTerm_apply]
theorem spiralSpeed_spiralCubicFieldA_neg (θ : ℝ) :
    spiralSpeed (specializeParam spiralCubicFieldA ![-1, 0]) 3 θ < 0 := by
  rw [spiralSpeed_def]; dsimp only; rw [evalA_neg, inner_neg_right]
  exact neg_lt_zero.mpr (spiralSpeed_spiralCubicFieldA_pos θ)
private noncomputable def spD1 (u : ℝ) : ℝ := (5 - 8 * u + 10 * u ^ 2) ^ 2 - u ^ 3
private noncomputable def spD2 (u : ℝ) : ℝ := (5 * u ^ 2 - 8 * u + 10) ^ 2 - u
private noncomputable def spRat (t : ℝ) : ℝ :=
  2 * t ^ 2 * ((5 - 8 * t ^ 2) / spD1 (t ^ 2) + (5 * t ^ 2 - 8) / spD2 (t ^ 2))
private lemma spD1_pos (u : ℝ) : 0 < spD1 u := by
  rcases le_or_gt u 0 with hu | hu <;> dsimp [spD1] <;>
    nlinarith [sq_nonneg (u - 1/2), sq_nonneg (u - 8/19), (by ring : u ^ 3 = u * u ^ 2)]
private lemma spD2_pos (u : ℝ) : 0 < spD2 u := by
  dsimp [spD2]; nlinarith [sq_nonneg (u - 4/5), sq_nonneg (u - 9/10)]
private lemma div_le_nonpos {a b c : ℝ} (ha : a ≤ 0) (hb : 0 < b) (hbc : b ≤ c) : a / b ≤ a / c :=
  neg_le_neg_iff.mp (by simpa [neg_div] using div_le_div_of_nonneg_left (neg_nonneg.mpr ha) hb hbc)
private lemma int_spRat_le (a b d1 d2 : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 5 * b ^ 2 ≤ 8)
    (h1 : ∀ u, a ^ 2 ≤ u → u ≤ b ^ 2 → (5 - 8 * u) / spD1 u ≤ (5 - 8 * u) / d1)
    (h2 : ∀ u, a ^ 2 ≤ u → u ≤ b ^ 2 → spD2 u ≤ d2) (hc : Continuous spRat) :
    ∫ t in a..b, spRat t ≤ 2 * (5 / 3 * (b ^ 3 - a ^ 3) - 8 / 5 * (b ^ 5 - a ^ 5)) / d1 +
      2 * (b ^ 5 - a ^ 5 - 8 / 3 * (b ^ 3 - a ^ 3)) / d2 := by
  let g (t : ℝ) := 2 * t ^ 2 * ((5 - 8 * t ^ 2) / d1 + (5 * t ^ 2 - 8) / d2)
  have hg : Continuous g := by unfold g; continuity
  refine (integral_mono_on hab (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun t ht ↦
    mul_le_mul_of_nonneg_left (add_le_add (h1 (t^2) (by nlinarith [ht.1]) (by nlinarith [ht.1,
    ht.2])) (div_le_nonpos (by nlinarith [ht.1, ht.2, hb]) (spD2_pos _) (h2 (t^2)
    (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2])))) (by positivity)).trans_eq
    ((integral_eq_sub_of_hasDerivAt (fun t _ ↦ (((((hasDerivAt_pow 3 t).const_mul (5/3)).sub
      ((hasDerivAt_pow 5 t).const_mul (8/5))).const_mul 2).div_const d1).add
      ((((hasDerivAt_pow 5 t).sub ((hasDerivAt_pow 3 t).const_mul (8/3))).const_mul 2).div_const
      d2) |>.congr_deriv (by dsimp [g]; norm_num; ring)) (hg.intervalIntegrable a b)).trans
      (by dsimp; ring))
private lemma int_spRat_neg : ∫ t in (0 : ℝ)..1, spRat t < 0 := by
  have hc : Continuous spRat := (by continuity : Continuous fun t : ℝ ↦ 2 * t ^ 2).mul
    (((by continuity : Continuous fun t : ℝ ↦ 5 - 8 * t ^ 2).div (by unfold spD1; continuity)
      fun _ ↦ (spD1_pos _).ne').add ((by continuity : Continuous fun t : ℝ ↦ 5 * t ^ 2 - 8).div
      (by unfold spD2; continuity) fun _ ↦ (spD2_pos _).ne'))
  have hd2 {u ul Q : ℝ} (hu : ul ≤ u) (hQ : 5*u^2 - 8*u + 10 ≤ Q) : spD2 u ≤ Q^2 - ul := by
    have := pow_le_pow_left₀ (by nlinarith [sq_nonneg (u - 4/5)]) hQ 2; dsimp [spD2]; linarith
  have h11 {u : ℝ} (h0 : 0 ≤ u) (h16 : u ≤ 16/25) : 11 ≤ spD1 u := by
    have := pow_le_pow_left₀ h0 h16 3; have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17/5)
      (by nlinarith [sq_nonneg (u - 2/5)] : 17/5 ≤ 5 - 8*u + 10*u^2) 2; dsimp [spD1]; linarith
  have hi0 := int_spRat_le 0 (1/2) 11 100 le_rfl (by norm_num) (by norm_num) (fun u ha hb ↦
    div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (h11 (by nlinarith) (by nlinarith)))
    (fun u ha hb ↦ (hd2 (ul := 0) (Q := 10) (by linarith) (by nlinarith)).trans (by norm_num)) hc
  have hi1 := int_spRat_le (1/2) (3/4) 11 69 (by norm_num) (by norm_num) (by norm_num)
    (fun u ha hb ↦ div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (h11 (by nlinarith)
      (by nlinarith))) (fun u ha hb ↦ (hd2 (ul := 1/4) (Q := 133/16) (by linarith)
      (by nlinarith)).trans (by norm_num)) hc
  have hi2 : ∫ t in (3/4 : ℝ)..(4/5 : ℝ), spRat t ≤ 0 := by
    refine (integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := 0)) fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos
      (by positivity) ?_).trans_eq (by simp)
    have hu1 : 9 / 16 ≤ t ^ 2 := by nlinarith [ht.1]
    have hu2 : t ^ 2 ≤ 16 / 25 := by nlinarith [ht.1, ht.2]
    have h1 := (div_le_div_of_nonneg_right (by linarith : 5 - 8*t^2 ≤ 1/2) (spD1_pos _).le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (h11 (sq_nonneg t) hu2))
    have h2' := (div_le_nonpos (by linarith : 5*t^2 - 8 ≤ 0) (spD2_pos _) (hd2 (u := t^2)
      (ul := 9/16) (Q := 8) hu1 (by nlinarith [hu1, hu2]))).trans (div_le_div_of_nonneg_right
      (by linarith : 5*t^2 - 8 ≤ -24/5) (by norm_num))
    norm_num at h1 h2'; linarith
  have hi3 := int_spRat_le (4/5) 1 49 49 (by norm_num) (by norm_num) (by norm_num) (fun u ha hb ↦
    div_le_nonpos (by linarith) (spD1_pos u) (by
      have := pow_le_pow_left₀ (by nlinarith [sq_nonneg (u - 2/5)])
        (by nlinarith : 5 - 8*u + 10*u^2 ≤ 7) 2
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16/25) (by linarith : 16/25 ≤ u) 3
      dsimp [spD1]; linarith))
    (fun u ha hb ↦ (hd2 (ul := 16/25) (Q := 7) (by linarith) (by nlinarith)).trans (by norm_num)) hc
  have h01 := hc.intervalIntegrable (μ := volume)
  rw [← integral_add_adjacent_intervals (h01 0 (1/2)) (h01 (1/2) 1),
    ← integral_add_adjacent_intervals (h01 (1/2) (3/4)) (h01 (3/4) 1),
    ← integral_add_adjacent_intervals (h01 (3/4) (4/5)) (h01 (4/5) 1)]
  norm_num at hi0 hi1 hi3; linarith
private lemma pair12 (t c : ℝ) (hc : c ≠ 0) : let f1 := fun x y ↦ (-5 * x ^ 3 * y + x ^ 2 * y ^ 2
    + 18 * x * y ^ 3) / 12 / ((5 * x ^ 4 - 8 * x ^ 2 * y ^ 2 + 10 * y ^ 4 + x * y ^ 3) / 12)
    f1 c (t * c) + f1 c (-(t * c)) + (f1 (t * c) c + f1 (t * c) (-c)) = (1 + t ^ 2) * spRat t := by
  have hk {x y a p : ℝ} (hx : x = a * c ^ 4) (hy : y = p * c ^ 4) : (x/12)/(y/12) = a / p := by
    rw [hx, hy, div_div_div_cancel_right₀ (by norm_num), mul_div_mul_right _ _ (pow_ne_zero 4 hc)]
  have rp (a b p q : ℝ) (h : p^2 - q^2 ≠ 0) : (a+b)/(p+q) + (a-b)/(p-q) = 2*(a*p-b*q)/(p^2-q^2) :=
    by obtain ⟨hp, hq⟩ := mul_ne_zero_iff.mp (fun h0 ↦ h (by linear_combination h0) :
      (p + q) * (p - q) ≠ 0); field_simp [hp, hq]; ring
  dsimp only; rw [hk (a := t^2 + (-5*t + 18*t^3)) (p := 5 - 8*t^2 + 10*t^4 + t^3) (by ring)
    (by ring), hk (a := t^2 - (-5*t + 18*t^3)) (p := 5 - 8*t^2 + 10*t^4 - t^3) (by ring) (by ring),
    hk (a := t^2 + (18*t - 5*t^3)) (p := 5*t^4 - 8*t^2 + 10 + t) (by ring) (by ring), hk (a := t^2 -
    (18*t - 5*t^3)) (p := 5*t^4 - 8*t^2 + 10 - t) (by ring) (by ring), rp _ _ _ (t^3) fun h0 ↦
    (spD1_pos (t^2)).ne' (by dsimp [spD1]; linear_combination h0), rp _ _ _ t fun h0 ↦
    (spD2_pos (t^2)).ne' (by dsimp [spD2]; linear_combination h0)]
  dsimp [spRat, spD1, spD2]; ring
private lemma fold_int {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * c), g x = ∫ x in (0 : ℝ)..c, g x + g (2 * c - x) := by
  have hs := integral_comp_sub_left g (2 * c) (a := 0) (b := c)
  rw [show 2 * c - c = c by ring, sub_zero] at hs
  have h2 : Continuous (fun x ↦ g (2 * c - x)) := hg.comp (continuous_const.sub continuous_id)
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable 0 c) (hg.intervalIntegrable c _),
    ← hs, intervalIntegral.integral_add (hg.intervalIntegrable 0 c) (h2.intervalIntegrable 0 c)]
theorem spiralFloquetIntegral_spiralCubicFieldA_neg :
    spiralFloquetIntegral (specializeParam spiralCubicFieldA ![1, 0]) 3 < 0 := by
  let F := specializeParam spiralCubicFieldA ![1, 0]
  let g (θ : ℝ) := radialEigenvalue F 3 (circlePoint θ) / spiralSpeed F 3 θ
  have hgc : Continuous g := ((continuous_circlePoint.inner ((contDiff_evalPolyField (homogTerm F 3)
    (k := 0)).continuous.comp continuous_circlePoint)).neg.div (continuous_spiralSpeed F 3) fun θ ↦
    (spiralSpeed_spiralCubicFieldA_pos θ).ne').congr fun θ ↦ by simp [g, radialEigenvalue_apply]
  have hg_per : Periodic g Real.pi := fun θ ↦ by
    dsimp [g, F]; simp only [radA10, speedA10, Real.cos_add_pi, Real.sin_add_pi]; ring
  let Q (θ : ℝ) := g θ + g (-θ) + g (Real.pi / 2 - θ) + g (θ - Real.pi / 2)
  have hp : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [show (2 : ℝ) * Real.pi = Real.pi + Real.pi by ring, ← integral_add_adjacent_intervals
      (hgc.intervalIntegrable 0 _) (hgc.intervalIntegrable _ _),
      (by simpa using hg_per.intervalIntegral_add_eq Real.pi 0 :
        ∫ θ in Real.pi..(Real.pi + Real.pi), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ), two_mul]
  have hhalf : ∫ θ in (0 : ℝ)..Real.pi, g θ = ∫ θ in (0 : ℝ)..(Real.pi / 4), Q θ := by
    conv_lhs => rw [show Real.pi = 2 * (Real.pi / 2) by ring, fold_int hgc]
    rw [intervalIntegral.integral_congr fun θ _ ↦ by rw [show 2 * (Real.pi / 2) - θ = -θ + Real.pi
        by ring, hg_per (-θ)], show Real.pi / 2 = 2 * (Real.pi / 4) by ring, fold_int (g := fun θ ↦
        g θ + g (-θ)) (hgc.add (hgc.comp continuous_neg))]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [Q]; rw [show 2 * (Real.pi / 4) - θ =
      Real.pi / 2 - θ by ring, show -(Real.pi / 2 - θ) = θ - Real.pi / 2 by ring]; ring
  have harctan : ∫ θ in (0 : ℝ)..(Real.pi / 4), Q θ = ∫ t in (0 : ℝ)..1, spRat t := by
    have hQ : Continuous Q := ((hgc.add (hgc.comp continuous_neg)).add (hgc.comp
      (continuous_const.sub continuous_id))).add (hgc.comp (continuous_id.sub continuous_const))
    have hsub := integral_comp_mul_deriv' (a := 0) (b := 1) (f := arctan)
      (f' := fun t ↦ (1 + t^2)⁻¹) (g := Q) (fun x _ ↦ Real.hasDerivAt_arctan' x)
      ((continuousOn_const.add (continuousOn_pow 2)).inv₀ fun t _ ↦ by dsimp; positivity)
      hQ.continuousOn
    rw [Real.arctan_zero, Real.arctan_one] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [Function.comp_def, Q, g, F]
    let c := cos (arctan t); have hc_pos : 0 < c := by dsimp [c]; rw [Real.cos_arctan]; positivity
    have hs_eq : sin (arctan t) = t * c := by simp only [c, Real.sin_arctan, Real.cos_arctan]; ring
    simp only [radA10, speedA10, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hs_eq]
    change (((_ + _) + _) + _) * (1 + t ^ 2)⁻¹ = _
    rw [add_assoc (_ + _), pair12 t c hc_pos.ne', mul_right_comm, mul_inv_cancel₀ (by positivity),
      one_mul]
  rw [spiralFloquetIntegral_def, intervalIntegral.integral_congr fun θ _ ↦ by
    rw [abs_of_pos (spiralSpeed_spiralCubicFieldA_pos θ)], hp, hhalf, harctan]
  linarith [int_spRat_neg]
theorem spiralFloquetIntegral_spiralCubicFieldA_pos :
    0 < spiralFloquetIntegral (specializeParam spiralCubicFieldA ![-1, 0]) 3 := by
  have heq : spiralFloquetIntegral (specializeParam spiralCubicFieldA ![-1, 0]) 3 =
      -spiralFloquetIntegral (specializeParam spiralCubicFieldA ![1, 0]) 3 := by
    rw [spiralFloquetIntegral_def, spiralFloquetIntegral_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [radialEigenvalue_apply,
      radialEigenvalue_apply, abs_of_neg (spiralSpeed_spiralCubicFieldA_neg θ), abs_of_pos
      (spiralSpeed_spiralCubicFieldA_pos θ), spiralSpeed_def, spiralSpeed_def]
    dsimp only; simp_rw [evalA_neg, inner_neg_right, neg_div, neg_neg]
  linarith [heq, spiralFloquetIntegral_spiralCubicFieldA_neg]
theorem exists_spiralBlowup_spiralCubicFieldA : ∃ x₀ : EuclideanSpace ℝ (Fin 2),
    HasSpiralBlowup (specializeParam spiralCubicFieldA ![1, 0]) x₀ :=
  exists_spiralBlowup_of_spiralFloquetIntegral_neg (by norm_num)
    (polyFieldDeg_spiralCubicFieldA_le _) (fun θ ↦ (spiralSpeed_spiralCubicFieldA_pos θ).ne')
    spiralFloquetIntegral_spiralCubicFieldA_neg
theorem not_systemHasBlowup_spiralCubicFieldA :
    ¬ SystemHasBlowup (specializeParam spiralCubicFieldA ![-1, 0]) :=
  not_systemHasBlowup_of_spiralFloquetIntegral_pos (polyFieldDeg_spiralCubicFieldA_le _)
    (fun θ ↦ (spiralSpeed_spiralCubicFieldA_neg θ).ne) spiralFloquetIntegral_spiralCubicFieldA_pos
end SpiralGridCubics

end Papers.arxiv_2607_14269
