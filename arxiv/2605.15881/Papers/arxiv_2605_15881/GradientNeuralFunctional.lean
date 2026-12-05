module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeang Makara, Yusuke Tanaka, Takashi
   Matsubara, Takaharu Yaguchi, "Symplectic Neural Operators for Learning Infinite Dimensional
   Hamiltonian Systems", arXiv:2605.15881 (v1), https://arxiv.org/abs/2605.15881v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import PaperLib.Geometry.Symplectic.HilbertPhaseSpace
public import Papers.arxiv_2605_15881.SelfAdjointFNO

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Gradient Neural Functionals and Self-Adjoint Linearizations on the $n$-Torus

Hilbert gradients and self-adjoint Jacobians, neural energy functionals on
$L^2(\mathbb{T}^n; \mathbb{R}^d)$, unconditional Fréchet gradients, bounded self-adjoint Hessian
linearizations, Gâteaux differentiability, a counterexample to unconditional $L^2 \to L^2$ Fréchet
differentiability, and the sharp $L^2 \to L^\infty$ smoothing repair, under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2605_15881`)
* `hasGradientAt_hilbertGradient`, `inner_hilbertGradient_eq_fderiv`,
  `inner_fderiv_hilbertGradient_symm`, `adjoint_fderiv_hilbertGradient`.
* `hessianNormSup`, `exists_lipschitz_gradient`, `norm_gradient_le_linear`,
  `abs_le_quadratic_hessianNormSup`, `integrable_comp_apply_torusL2Real`, `torusPointwiseGrad`.
* `neuralEnergyFunctional`, `neuralGradientOperator`, `hasGradientAt_neuralEnergyFunctional`,
  `gradient_neuralEnergyFunctional`, `hessianMultCLM`, `neuralLinearizationCLM`,
  `adjoint_neuralLinearizationCLM`, `hasLineDerivAt_neuralGradientOperator`.
* `cosPotential`, `not_differentiableAt_neuralGradientOperator_cosPotential`,
  `hasFDerivAt_neuralGradientOperator_of_ae_norm_le`,
  `contDiff_two_neuralEnergyFunctional_of_ae_norm_le`,
  `hasFDerivAt_neuralGradientOperator_realFiniteModeFNO`,
  `contDiff_two_neuralEnergyFunctional_realFiniteModeFNO`.

## Source correspondence
* `arXiv:2605.15881v1`, Section 4.3 (`\subsection{Gradient Neural Functional}`, `template.tex`
  lines 711–815) and Appendix A.6 (lines 1353–1488):
  `hasGradientAt_hilbertGradient`, `adjoint_fderiv_hilbertGradient`, `neuralEnergyFunctional`,
  `neuralGradientOperator`, `hasGradientAt_neuralEnergyFunctional`,
  `gradient_neuralEnergyFunctional`, `hessianMultCLM`, `neuralLinearizationCLM`,
  `adjoint_neuralLinearizationCLM`, `isSelfAdjoint_neuralLinearizationCLM`,
  `hasLineDerivAt_neuralGradientOperator`,
  `not_differentiableAt_neuralGradientOperator_cosPotential`,
  `hasFDerivAt_neuralGradientOperator_of_ae_norm_le`,
  `contDiff_one_neuralGradientOperator_of_ae_norm_le`,
  `contDiff_two_neuralEnergyFunctional_of_ae_norm_le`,
  `hasFDerivAt_neuralGradientOperator_realFiniteModeFNO`,
  `contDiff_two_neuralEnergyFunctional_realFiniteModeFNO`.

## Formalization Notes
In `arXiv:2605.15881v1` (`template.tex` lines 801–815, Step 3 lines 1430–1449),
$\nabla \mathcal{E}_\theta(u) = K^*(\nabla \Phi_\theta(Ku))$, bounded self-adjointness of
$K^* M_{H_\theta(u)} K$, and Gâteaux differentiability of $\mathcal{G}_\theta$ hold for every
bounded linear $K$, whereas Fréchet differentiability fails in general (`cosPotential`, $K = I$,
`not_differentiableAt_neuralGradientOperator_cosPotential`). Under the $L^2 \to L^\infty$
smoothing bound $\exists C \ge 0,\; \forall h,\; \|(Kh)(x)\| \le C \|h\|_{L^2}$ a.e. (satisfied by
every `realFiniteModeFNOCLM`), compact-ball uniform continuity of $D^2 \Phi_\theta$ restores
`HasFDerivAt`, $C^1$ for $\mathcal{G}_\theta$, and $C^2$ for $\mathcal{E}_\theta$.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_15881
open UnitAddTorus MeasureTheory Filter Set SymplecticGeometry
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. General Hilbert Gradient Operator and Self-Adjoint Jacobian -/
section HilbertGradient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- A functional `E : H → ℝ` differentiable at `u` has Hilbert gradient `gradient E u` at `u`. -/
theorem hasGradientAt_hilbertGradient {E : H → ℝ} {u : H} (hE : DifferentiableAt ℝ E u) :
    HasGradientAt E (gradient E u) u := hE.hasGradientAt
/-- Riesz representation `⟪gradient E u, h⟫_ℝ = fderiv ℝ E u h` on a real Hilbert space. -/
theorem inner_hilbertGradient_eq_fderiv (E : H → ℝ) (u h : H) :
    ⟪gradient E u, h⟫_ℝ = fderiv ℝ E u h := inner_gradient_left
/-- Uniqueness of the Riesz Hilbert gradient via inner products against all `h : H`. -/
theorem eq_hilbertGradient_iff_forall_inner {E : H → ℝ} {u g : H} :
    g = gradient E u ↔ ∀ h : H, ⟪g, h⟫_ℝ = fderiv ℝ E u h :=
  ⟨by rintro rfl h; exact inner_gradient_left,
    fun hg ↦ ext_inner_right ℝ fun h ↦ (hg h).trans inner_gradient_left.symm⟩
/-- Symmetry of the Jacobian of the Hilbert gradient for a `C²` functional `E : H → ℝ`. -/
theorem inner_fderiv_hilbertGradient_symm {E : H → ℝ} (hE : ContDiff ℝ 2 E) (u h k : H) :
    ⟪fderiv ℝ (gradient E) u h, k⟫_ℝ = ⟪h, fderiv ℝ (gradient E) u k⟫_ℝ :=
  SymplecticGeometry.inner_fderiv_gradient_symm hE.contDiffAt h k
/-- Self-adjointness `(fderiv ℝ (gradient E) u)† = fderiv ℝ (gradient E) u` for `C²` `E`. -/
theorem adjoint_fderiv_hilbertGradient {E : H → ℝ} (hE : ContDiff ℝ 2 E) (u : H) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient E) u) = fderiv ℝ (gradient E) u :=
  SymplecticGeometry.isSelfAdjoint_fderiv_gradient hE.contDiffAt
end HilbertGradient

/-! ### 2. Pointwise Lipschitz Bounds, Growth Estimates, and $L^2$ Nemytskii Lift -/
section PointwiseNemytskii
variable {n d m : ℕ}
private lemma contDiff_one_gradient_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 1 (gradient Φ) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (contDiff_succ_iff_fderiv.mp (hΦ : ContDiff ℝ ((1 : ℕ∞ω) + 1) Φ)).2.2
private lemma integral_norm_sq_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : Lp E 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    ∫ x : UnitAddTorus (Fin n), ‖w x‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun y ↦
    (real_inner_self_eq_norm_sq (w y)).symm
private lemma lp_two_norm_le_of_ae_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {w : Lp E 2 (volume : Measure (UnitAddTorus (Fin n)))}
    {v : Lp F 2 (volume : Measure (UnitAddTorus (Fin n)))} {c : ℝ} (hc : 0 ≤ c)
    (hae : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖w x‖ ≤ c * ‖v x‖) :
    ‖w‖ ≤ c * ‖v‖ := by
  have hsq : ∫ x : UnitAddTorus (Fin n), ‖w x‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    calc ∫ x, ‖w x‖ ^ 2 ≤ ∫ x, c ^ 2 * ‖v x‖ ^ 2 :=
          integral_mono_ae (Lp.memLp w).norm.integrable_sq
            ((Lp.memLp v).norm.integrable_sq.const_mul _)
            (hae.mono fun _ hx ↦ by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2)
      _ = (c * ‖v‖) ^ 2 := by rw [integral_const_mul, integral_norm_sq_eq_norm_sq v, mul_pow]
  rw [integral_norm_sq_eq_norm_sq w] at hsq
  by_contra! hlt; nlinarith [mul_nonneg hc (norm_nonneg v)]
/-- Canonical nonnegative supremum `sup_z ‖D(∇Φ)(z)‖` of the Hessian operator norm. -/
def hessianNormSup {m : ℕ} (Φ : EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  ⨆ z : EuclideanSpace ℝ (Fin m), ‖fderiv ℝ (gradient Φ) z‖
/-- Nonnegativity of `hessianNormSup Φ`. -/
theorem hessianNormSup_nonneg {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) : 0 ≤ hessianNormSup Φ :=
  (norm_nonneg (fderiv ℝ (gradient Φ) 0)).trans (le_ciSup hBdd 0)
/-- Pointwise Hessian operator-norm bound `‖fderiv ℝ (gradient Φ) z‖ ≤ hessianNormSup Φ`. -/
theorem norm_fderiv_gradient_le_hessianNormSup {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (z : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (gradient Φ) z‖ ≤ hessianNormSup Φ := le_ciSup hBdd z
/-- Pointwise global Lipschitz bound for `gradient Φ` with constant `hessianNormSup Φ`. -/
theorem norm_gradient_sub_le_hessianNormSup {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (z₁ z₂ : EuclideanSpace ℝ (Fin m)) :
    ‖gradient Φ z₁ - gradient Φ z₂‖ ≤ hessianNormSup Φ * ‖z₁ - z₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_one_gradient_of_contDiff_two hΦ).differentiable one_ne_zero z)
    (fun z _ ↦ norm_fderiv_gradient_le_hessianNormSup hBdd z) (mem_univ z₂) (mem_univ z₁)
/-- Existential global Lipschitz bound `∃ M ≥ 0, ∀ z₁ z₂, ‖∇Φ(z₁) - ∇Φ(z₂)‖ ≤ M * ‖z₁ - z₂‖`. -/
theorem exists_lipschitz_gradient {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) :
    ∃ M ≥ 0, ∀ z₁ z₂, ‖gradient Φ z₁ - gradient Φ z₂‖ ≤ M * ‖z₁ - z₂‖ :=
  ⟨hessianNormSup Φ, hessianNormSup_nonneg hBdd, norm_gradient_sub_le_hessianNormSup hΦ hBdd⟩
/-- Linear growth bound `‖gradient Φ z‖ ≤ ‖gradient Φ 0‖ + hessianNormSup Φ * ‖z‖`. -/
theorem norm_gradient_le_linear {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (z : EuclideanSpace ℝ (Fin m)) :
    ‖gradient Φ z‖ ≤ ‖gradient Φ 0‖ + hessianNormSup Φ * ‖z‖ := by
  have hsub := norm_gradient_sub_le_hessianNormSup hΦ hBdd z 0; rw [sub_zero] at hsub
  calc ‖gradient Φ z‖ = ‖gradient Φ 0 + (gradient Φ z - gradient Φ 0)‖ := by abel_nf
    _ ≤ ‖gradient Φ 0‖ + ‖gradient Φ z - gradient Φ 0‖ := norm_add_le _ _
    _ ≤ ‖gradient Φ 0‖ + hessianNormSup Φ * ‖z‖ := add_le_add_right hsub _
private lemma abs_sub_inner_gradient_le_half_sq {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (v w : EuclideanSpace ℝ (Fin m)) :
    |Φ (v + w) - Φ v - ⟪gradient Φ v, w⟫_ℝ| ≤ (hessianNormSup Φ / 2) * ‖w‖ ^ 2 := by
  have hdiff : Differentiable ℝ Φ := hΦ.differentiable (by decide)
  let ψ : ℝ → ℝ := fun t ↦ Φ (v + t • w)
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient Φ (v + t • w), w⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    simpa only [Function.comp_def, ψ, ψ', inner_gradient_left] using
      (hdiff (v + t • w)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const w).const_add v)
  have hint_ψ' : IntervalIntegrable ψ' volume 0 1 :=
    ((((contDiff_one_gradient_of_contDiff_two hΦ).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ψ'
  rw [show ψ 1 = Φ (v + w) by simp [ψ], show ψ 0 = Φ v by simp [ψ]] at hftc
  let g : ℝ → ℝ := fun t ↦ ⟪gradient Φ (v + t • w) - gradient Φ v, w⟫_ℝ
  have hsub : Φ (v + w) - Φ v - ⟪gradient Φ v, w⟫_ℝ = ∫ t in (0 : ℝ)..1, g t := by
    have hconst : ∫ _ in (0 : ℝ)..1, ⟪gradient Φ v, w⟫_ℝ ∂volume = ⟪gradient Φ v, w⟫_ℝ := by simp
    rw [← hftc, ← hconst, ← intervalIntegral.integral_sub hint_ψ' intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [g, ψ', inner_sub_left]
  rw [hsub, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ hessianNormSup Φ * ‖w‖ ^ 2 * t := fun t ht ↦ by
    rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc ‖⟪gradient Φ (v + t • w) - gradient Φ v, w⟫_ℝ‖
        ≤ ‖gradient Φ (v + t • w) - gradient Φ v‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ (hessianNormSup Φ * ‖v + t • w - v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_gradient_sub_le_hessianNormSup hΦ hBdd _ _)
            (norm_nonneg _)
      _ = hessianNormSup Φ * ‖w‖ ^ 2 * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht.1)]; ring
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ hessianNormSup Φ * ‖w‖ ^ 2 * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) hint_rhs
  have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (t * t) / 2) (f' := fun t : ℝ ↦ t)
      (fun t _ ↦ by
        convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2 using 1; ring)
      (continuous_id.intervalIntegrable 0 1)
    norm_num at h1; exact h1
  rwa [intervalIntegral.integral_const_mul, hid,
    show hessianNormSup Φ * ‖w‖ ^ 2 * (1 / 2) = (hessianNormSup Φ / 2) * ‖w‖ ^ 2 by ring] at hle
/-- Quadratic growth `|Φ z| ≤ |Φ 0| + ‖gradient Φ 0‖ * ‖z‖ + (hessianNormSup Φ / 2) * ‖z‖ ^ 2`. -/
theorem abs_le_quadratic_hessianNormSup {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (z : EuclideanSpace ℝ (Fin m)) :
    |Φ z| ≤ |Φ 0| + ‖gradient Φ 0‖ * ‖z‖ + (hessianNormSup Φ / 2) * ‖z‖ ^ 2 := by
  have hrem := abs_sub_inner_gradient_le_half_sq hΦ hBdd 0 z; rw [zero_add] at hrem
  have hcs : |⟪gradient Φ 0, z⟫_ℝ| ≤ ‖gradient Φ 0‖ * ‖z‖ := abs_real_inner_le_norm _ _
  calc |Φ z| = |Φ 0 + ⟪gradient Φ 0, z⟫_ℝ + (Φ z - Φ 0 - ⟪gradient Φ 0, z⟫_ℝ)| := by ring_nf
    _ ≤ |Φ 0 + ⟪gradient Φ 0, z⟫_ℝ| + |Φ z - Φ 0 - ⟪gradient Φ 0, z⟫_ℝ| := abs_add_le _ _
    _ ≤ |Φ 0| + |⟪gradient Φ 0, z⟫_ℝ| + |Φ z - Φ 0 - ⟪gradient Φ 0, z⟫_ℝ| :=
          add_le_add_left (abs_add_le _ _) _
    _ ≤ |Φ 0| + ‖gradient Φ 0‖ * ‖z‖ + (hessianNormSup Φ / 2) * ‖z‖ ^ 2 := by linarith
/-- Unconditional integrability of `x ↦ Φ((K u)(x))` for every bounded linear `K`. -/
theorem integrable_comp_apply_torusL2Real (K : TorusL2Real n d →L[ℝ] TorusL2Real n m)
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (u : TorusL2Real n d) :
    Integrable (fun x : UnitAddTorus (Fin n) ↦ Φ (K u x)) volume :=
  (((integrable_const |Φ 0|).add (((Lp.memLp (K u)).norm.integrable one_le_two).const_mul _)).add
    ((Lp.memLp (K u)).norm.integrable_sq.const_mul _)).mono'
    (hΦ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (K u)))
    (Filter.Eventually.of_forall fun x ↦
      Real.norm_eq_abs _ ▸ abs_le_quadratic_hessianNormSup hΦ hBdd (K u x))
/-- Square-integrability of `x ↦ gradient Φ (v x)` for every `v : TorusL2Real n m`. -/
theorem memLp_gradient_comp_torusL2Real {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v : TorusL2Real n m) :
    MemLp (fun x : UnitAddTorus (Fin n) ↦ gradient Φ (v x)) 2 volume :=
  ((memLp_const ‖gradient Φ 0‖).add ((Lp.memLp v).norm.const_mul (hessianNormSup Φ))).mono'
    ((contDiff_one_gradient_of_contDiff_two hΦ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v))
    (Filter.Eventually.of_forall fun x ↦ norm_gradient_le_linear hΦ hBdd (v x))
/-- Nemytskii superposition operator $F(v)(x) = \nabla \Phi(v(x))$ on `TorusL2Real n m`. -/
def torusPointwiseGrad (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (v : TorusL2Real n m) : TorusL2Real n m :=
  (memLp_gradient_comp_torusL2Real hΦ hBdd v).toLp fun x ↦ gradient Φ (v x)
/-- Definitional unfolding of `torusPointwiseGrad`. -/
theorem torusPointwiseGrad_def (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v : TorusL2Real n m) :
    torusPointwiseGrad Φ hΦ hBdd v =
      (memLp_gradient_comp_torusL2Real hΦ hBdd v).toLp fun x ↦ gradient Φ (v x) := by rfl
/-- Almost-everywhere evaluation of `torusPointwiseGrad Φ hΦ hBdd v`. -/
theorem coeFn_torusPointwiseGrad (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v : TorusL2Real n m) :
    (torusPointwiseGrad Φ hΦ hBdd v :
        UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume]
      fun x ↦ gradient Φ (v x) := (memLp_gradient_comp_torusL2Real hΦ hBdd v).coeFn_toLp
/-- Global $L^2$ Lipschitz bound for `torusPointwiseGrad`. -/
theorem norm_torusPointwiseGrad_sub_le (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v₁ v₂ : TorusL2Real n m) :
    ‖torusPointwiseGrad Φ hΦ hBdd v₁ - torusPointwiseGrad Φ hΦ hBdd v₂‖ ≤
      hessianNormSup Φ * ‖v₁ - v₂‖ := by
  refine lp_two_norm_le_of_ae_le (hessianNormSup_nonneg hBdd) ?_
  filter_upwards [Lp.coeFn_sub (torusPointwiseGrad Φ hΦ hBdd v₁)
      (torusPointwiseGrad Φ hΦ hBdd v₂), coeFn_torusPointwiseGrad Φ hΦ hBdd v₁,
    coeFn_torusPointwiseGrad Φ hΦ hBdd v₂, Lp.coeFn_sub v₁ v₂] with x hsub hg1 hg2 hvsub
  simp only [Pi.sub_apply] at hsub hvsub; rw [hsub, hg1, hg2, hvsub]
  exact norm_gradient_sub_le_hessianNormSup hΦ hBdd (v₁ x) (v₂ x)
/-- $L^2$ norm growth bound `‖torusPointwiseGrad Φ hΦ hBdd v‖ ≤ ‖gradient Φ 0‖ + M * ‖v‖`. -/
theorem norm_torusPointwiseGrad_le (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v : TorusL2Real n m) :
    ‖torusPointwiseGrad Φ hΦ hBdd v‖ ≤ ‖gradient Φ 0‖ + hessianNormSup Φ * ‖v‖ := by
  have hnorm0 : ‖torusPointwiseGrad Φ hΦ hBdd (0 : TorusL2Real n m)‖ ≤ ‖gradient Φ 0‖ := by
    have hvol : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
    have hae : (fun x : UnitAddTorus (Fin n) ↦
        ‖(torusPointwiseGrad Φ hΦ hBdd (0 : TorusL2Real n m)) x‖ ^ 2) =ᵐ[volume]
        fun _ ↦ ‖gradient Φ 0‖ ^ 2 := by
      filter_upwards [coeFn_torusPointwiseGrad Φ hΦ hBdd 0,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin n)))]
        with x hg h0
      rw [hg, h0, Pi.zero_apply]
    have hsq := integral_norm_sq_eq_norm_sq (torusPointwiseGrad Φ hΦ hBdd (0 : TorusL2Real n m))
    rw [integral_congr_ae hae, integral_const] at hsq; simp at hsq
    by_contra! hlt; nlinarith [norm_nonneg (gradient Φ 0), hsq]
  have hsub := norm_torusPointwiseGrad_sub_le Φ hΦ hBdd v 0; rw [sub_zero] at hsub
  calc ‖torusPointwiseGrad Φ hΦ hBdd v‖
      = ‖torusPointwiseGrad Φ hΦ hBdd 0 +
          (torusPointwiseGrad Φ hΦ hBdd v - torusPointwiseGrad Φ hΦ hBdd 0)‖ := by abel_nf
    _ ≤ ‖torusPointwiseGrad Φ hΦ hBdd 0‖ +
          ‖torusPointwiseGrad Φ hΦ hBdd v - torusPointwiseGrad Φ hΦ hBdd 0‖ := norm_add_le _ _
    _ ≤ ‖gradient Φ 0‖ + hessianNormSup Φ * ‖v‖ := add_le_add hnorm0 hsub
end PointwiseNemytskii

/-! ### 3. Neural Energy Functional and Unconditional Fréchet Gradient -/
section NeuralEnergy
variable {n d m : ℕ} (K : TorusL2Real n d →L[ℝ] TorusL2Real n m)
  (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
/-- Neural energy functional $\mathcal{E}_\theta(u) = \int \Phi((Ku)(x))\,\mathrm{d}x$ on
`TorusL2Real n d`. -/
def neuralEnergyFunctional (u : TorusL2Real n d) : ℝ := ∫ x : UnitAddTorus (Fin n), Φ (K u x)
/-- Unapplied definitional unfolding of `neuralEnergyFunctional`. -/
theorem neuralEnergyFunctional_def :
    neuralEnergyFunctional K Φ = fun u ↦ ∫ x : UnitAddTorus (Fin n), Φ (K u x) := by rfl
/-- Pointwise evaluation of `neuralEnergyFunctional K Φ u`. -/
@[simp, grind =]
theorem neuralEnergyFunctional_apply (u : TorusL2Real n d) :
    neuralEnergyFunctional K Φ u = ∫ x : UnitAddTorus (Fin n), Φ (K u x) := by rfl
/-- Neural gradient operator $K^*(\nabla \Phi(Ku))$ on `TorusL2Real n d`. -/
def neuralGradientOperator (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (u : TorusL2Real n d) : TorusL2Real n d :=
  ContinuousLinearMap.adjoint K (torusPointwiseGrad Φ hΦ hBdd (K u))
/-- Unapplied definitional unfolding of `neuralGradientOperator`. -/
theorem neuralGradientOperator_def (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) :
    neuralGradientOperator K Φ hΦ hBdd =
      fun u ↦ ContinuousLinearMap.adjoint K (torusPointwiseGrad Φ hΦ hBdd (K u)) := by rfl
/-- Evaluation of `neuralGradientOperator K Φ hΦ hBdd u`. -/
@[simp, grind =]
theorem neuralGradientOperator_apply (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (u : TorusL2Real n d) :
    neuralGradientOperator K Φ hΦ hBdd u =
      ContinuousLinearMap.adjoint K (torusPointwiseGrad Φ hΦ hBdd (K u)) := by rfl
/-- Quadratic Taylor remainder bound for `neuralEnergyFunctional` unconditionally for all `K`. -/
theorem abs_neuralEnergyFunctional_sub_inner_le (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (u h : TorusL2Real n d) :
    |neuralEnergyFunctional K Φ (u + h) - neuralEnergyFunctional K Φ u -
        ⟪neuralGradientOperator K Φ hΦ hBdd u, h⟫_ℝ| ≤
      (hessianNormSup Φ / 2) * ‖K‖ ^ 2 * ‖h‖ ^ 2 := by
  have hint_uh := integrable_comp_apply_torusL2Real K hΦ hBdd (u + h)
  have hint_u := integrable_comp_apply_torusL2Real K hΦ hBdd u
  have hint_in : Integrable
      (fun x : UnitAddTorus (Fin n) ↦ ⟪gradient Φ (K u x), K h x⟫_ℝ) volume := by
    refine (L2.integrable_inner (torusPointwiseGrad Φ hΦ hBdd (K u)) (K h)).congr ?_
    filter_upwards [coeFn_torusPointwiseGrad Φ hΦ hBdd (K u)] with x hx; rw [hx]
  have hint_sub : Integrable (fun x ↦ Φ (K (u + h) x) - Φ (K u x)) volume := hint_uh.sub hint_u
  have hinner : ⟪neuralGradientOperator K Φ hΦ hBdd u, h⟫_ℝ =
      ∫ x : UnitAddTorus (Fin n), ⟪gradient Φ (K u x), K h x⟫_ℝ := by
    rw [neuralGradientOperator_apply, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_torusPointwiseGrad Φ hΦ hBdd (K u)] with x hx; rw [hx]
  have hadd_ae : (K (u + h) : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume]
      fun x ↦ K u x + K h x := K.map_add u h ▸ Lp.coeFn_add (K u) (K h)
  have hdiff_int : neuralEnergyFunctional K Φ (u + h) - neuralEnergyFunctional K Φ u -
      ⟪neuralGradientOperator K Φ hΦ hBdd u, h⟫_ℝ =
      ∫ x, (Φ (K u x + K h x) - Φ (K u x) - ⟪gradient Φ (K u x), K h x⟫_ℝ) := by
    rw [neuralEnergyFunctional_apply, neuralEnergyFunctional_apply, hinner,
      ← integral_sub hint_uh hint_u, ← integral_sub hint_sub hint_in]
    refine integral_congr_ae ?_; filter_upwards [hadd_ae] with x hx; rw [hx]
  have hint_rem : Integrable (fun x : UnitAddTorus (Fin n) ↦
      |Φ (K u x + K h x) - Φ (K u x) - ⟪gradient Φ (K u x), K h x⟫_ℝ|) volume := by
    refine Integrable.norm ((hint_sub.sub hint_in).congr ?_)
    filter_upwards [hadd_ae] with x hx; simp only [Pi.sub_apply]; rw [hx]
  rw [hdiff_int]
  have hKh : ‖K h‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖h‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm h) 2
  calc |∫ x, (Φ (K u x + K h x) - Φ (K u x) - ⟪gradient Φ (K u x), K h x⟫_ℝ)|
      ≤ ∫ x, |Φ (K u x + K h x) - Φ (K u x) - ⟪gradient Φ (K u x), K h x⟫_ℝ| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (hessianNormSup Φ / 2) * ‖K h x‖ ^ 2 :=
        integral_mono_ae hint_rem ((Lp.memLp (K h)).norm.integrable_sq.const_mul _)
          (Filter.Eventually.of_forall fun x ↦
            abs_sub_inner_gradient_le_half_sq hΦ hBdd (K u x) (K h x))
    _ = (hessianNormSup Φ / 2) * ‖K h‖ ^ 2 := by
        rw [integral_const_mul, integral_norm_sq_eq_norm_sq (K h)]
    _ ≤ (hessianNormSup Φ / 2) * (‖K‖ ^ 2 * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hKh (div_nonneg (hessianNormSup_nonneg hBdd) zero_le_two)
    _ = (hessianNormSup Φ / 2) * ‖K‖ ^ 2 * ‖h‖ ^ 2 := by ring
/-- Unconditional Hilbert gradient of `neuralEnergyFunctional` for every bounded linear `K`. -/
theorem hasGradientAt_neuralEnergyFunctional (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (u : TorusL2Real n d) :
    HasGradientAt (neuralEnergyFunctional K Φ) (neuralGradientOperator K Φ hΦ hBdd u) u := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let C : ℝ := (hessianNormSup Φ / 2) * ‖K‖ ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (div_nonneg (hessianNormSup_nonneg hBdd) zero_le_two) (sq_nonneg _)
  have hpos : 0 < c / (C + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : TorusL2Real n d) hpos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_eq_abs]
  have hCh : C * ‖h‖ ≤ c := by
    have h1 := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hh; nlinarith [norm_nonneg h]
  calc |neuralEnergyFunctional K Φ (u + h) - neuralEnergyFunctional K Φ u -
          ⟪neuralGradientOperator K Φ hΦ hBdd u, h⟫_ℝ|
      ≤ (C * ‖h‖) * ‖h‖ := by
        simpa [C, sq, mul_assoc] using abs_neuralEnergyFunctional_sub_inner_le K Φ hΦ hBdd u h
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)
/-- Unconditional Fréchet derivative of `neuralEnergyFunctional` for every bounded linear `K`. -/
theorem hasFDerivAt_neuralEnergyFunctional (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (u : TorusL2Real n d) :
    HasFDerivAt (neuralEnergyFunctional K Φ)
      (InnerProductSpace.toDual ℝ (TorusL2Real n d) (neuralGradientOperator K Φ hΦ hBdd u)) u :=
  (hasGradientAt_neuralEnergyFunctional K Φ hΦ hBdd u).hasFDerivAt
/-- Unconditional Fréchet differentiability of `neuralEnergyFunctional` on `TorusL2Real n d`. -/
theorem differentiable_neuralEnergyFunctional (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) :
    Differentiable ℝ (neuralEnergyFunctional K Φ) :=
  fun u ↦ (hasFDerivAt_neuralEnergyFunctional K Φ hΦ hBdd u).differentiableAt
/-- Exact Hilbert gradient formula $\nabla \mathcal{E}_\theta(u) = K^*(\nabla \Phi(Ku))$
unconditionally for every bounded linear `K` and every `u : TorusL2Real n d`. -/
@[simp, grind =]
theorem gradient_neuralEnergyFunctional (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (u : TorusL2Real n d) :
    gradient (neuralEnergyFunctional K Φ) u = neuralGradientOperator K Φ hΦ hBdd u :=
  (hasGradientAt_neuralEnergyFunctional K Φ hΦ hBdd u).gradient
end NeuralEnergy

/-! ### 4. Self-Adjoint Hessian Multiplication, Linearization, and Gâteaux Differentiability -/
section HessianAndGateaux
variable {n d m : ℕ}
private lemma memLp_hessianMult {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v φ : TorusL2Real n m) :
    MemLp (fun x : UnitAddTorus (Fin n) ↦ fderiv ℝ (gradient Φ) (v x) (φ x)) 2 volume :=
  ((Lp.memLp φ).norm.const_mul (hessianNormSup Φ)).mono'
    (((contDiff_one_gradient_of_contDiff_two hΦ).continuous_fderiv_apply
      one_ne_zero).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable v).prodMk (Lp.aestronglyMeasurable φ)))
    (Filter.Eventually.of_forall fun x ↦
      ((fderiv ℝ (gradient Φ) (v x)).le_opNorm (φ x)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_gradient_le_hessianNormSup hBdd (v x))
          (norm_nonneg _)))
private abbrev hessianMultRaw (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v φ : TorusL2Real n m) :
    TorusL2Real n m :=
  (memLp_hessianMult hΦ hBdd v φ).toLp fun x ↦ fderiv ℝ (gradient Φ) (v x) (φ x)
private lemma norm_hessianMultRaw_le {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (v φ : TorusL2Real n m) :
    ‖hessianMultRaw Φ hΦ hBdd v φ‖ ≤ hessianNormSup Φ * ‖φ‖ := by
  refine lp_two_norm_le_of_ae_le (hessianNormSup_nonneg hBdd) ?_
  filter_upwards [(memLp_hessianMult hΦ hBdd v φ).coeFn_toLp] with x hx
  rw [hx]; exact ((fderiv ℝ (gradient Φ) (v x)).le_opNorm (φ x)).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_gradient_le_hessianNormSup hBdd (v x))
      (norm_nonneg _))

variable (K : TorusL2Real n d →L[ℝ] TorusL2Real n m) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
  (hΦ : ContDiff ℝ 2 Φ) (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))

/-- Bounded Hessian multiplication operator $M_{D^2\Phi(v)}$ on `TorusL2Real n m`. -/
def hessianMultCLM (v : TorusL2Real n m) : TorusL2Real n m →L[ℝ] TorusL2Real n m :=
  LinearMap.mkContinuous
    { toFun := hessianMultRaw Φ hΦ hBdd v
      map_add' := fun φ₁ φ₂ ↦ by
        ext1
        filter_upwards [(memLp_hessianMult hΦ hBdd v (φ₁ + φ₂)).coeFn_toLp,
          Lp.coeFn_add (hessianMultRaw Φ hΦ hBdd v φ₁) (hessianMultRaw Φ hΦ hBdd v φ₂),
          (memLp_hessianMult hΦ hBdd v φ₁).coeFn_toLp,
          (memLp_hessianMult hΦ hBdd v φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂] with x h12 ha h1 h2 hφ
        simp only [Pi.add_apply] at ha hφ; rw [h12, hφ, map_add, ha, h1, h2]
      map_smul' := fun c φ ↦ by
        ext1
        filter_upwards [(memLp_hessianMult hΦ hBdd v (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c (hessianMultRaw Φ hΦ hBdd v φ),
          (memLp_hessianMult hΦ hBdd v φ).coeFn_toLp, Lp.coeFn_smul c φ] with x hc hs h1 hφ
        simp only [RingHom.id_apply, Pi.smul_apply] at hs hφ ⊢; rw [hc, hφ, map_smul, hs, h1] }
    (hessianNormSup Φ) (norm_hessianMultRaw_le hΦ hBdd v)
/-- Almost-everywhere evaluation of `hessianMultCLM Φ hΦ hBdd v φ`. -/
theorem coeFn_hessianMultCLM (v φ : TorusL2Real n m) :
    (hessianMultCLM Φ hΦ hBdd v φ : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume]
      fun x ↦ fderiv ℝ (gradient Φ) (v x) (φ x) := (memLp_hessianMult hΦ hBdd v φ).coeFn_toLp
/-- Operator-norm bound `‖hessianMultCLM Φ hΦ hBdd v‖ ≤ hessianNormSup Φ`. -/
theorem norm_hessianMultCLM_le (v : TorusL2Real n m) :
    ‖hessianMultCLM Φ hΦ hBdd v‖ ≤ hessianNormSup Φ :=
  LinearMap.mkContinuous_norm_le _ (hessianNormSup_nonneg hBdd) _
/-- Inner-product symmetry of `hessianMultCLM` via pointwise symmetry of $D^2 \Phi(v(x))$. -/
theorem inner_hessianMultCLM_eq (v φ₁ φ₂ : TorusL2Real n m) :
    ⟪hessianMultCLM Φ hΦ hBdd v φ₁, φ₂⟫_ℝ = ⟪φ₁, hessianMultCLM Φ hΦ hBdd v φ₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_hessianMultCLM Φ hΦ hBdd v φ₁,
    coeFn_hessianMultCLM Φ hΦ hBdd v φ₂] with x h1 h2
  rw [h1, h2]; exact inner_fderiv_hilbertGradient_symm hΦ (v x) (φ₁ x) (φ₂ x)
/-- Self-adjointness of `hessianMultCLM`: `(M_{D^2\Phi(v)})^* = M_{D^2\Phi(v)}`. -/
@[simp, grind =]
theorem adjoint_hessianMultCLM (v : TorusL2Real n m) :
    ContinuousLinearMap.adjoint (hessianMultCLM Φ hΦ hBdd v) = hessianMultCLM Φ hΦ hBdd v := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; exact inner_hessianMultCLM_eq Φ hΦ hBdd v
/-- Self-adjoint neural linearization operator $K^* M_{H_\theta(u)} K$ on `TorusL2Real n d`. -/
def neuralLinearizationCLM (u : TorusL2Real n d) : TorusL2Real n d →L[ℝ] TorusL2Real n d :=
  ContinuousLinearMap.adjoint K ∘L hessianMultCLM Φ hΦ hBdd (K u) ∘L K
/-- Unapplied definitional unfolding of `neuralLinearizationCLM`. -/
theorem neuralLinearizationCLM_def (u : TorusL2Real n d) :
    neuralLinearizationCLM K Φ hΦ hBdd u =
      ContinuousLinearMap.adjoint K ∘L hessianMultCLM Φ hΦ hBdd (K u) ∘L K := by rfl
/-- Evaluation of `neuralLinearizationCLM K Φ hΦ hBdd u` on `h : TorusL2Real n d`. -/
@[simp, grind =]
theorem neuralLinearizationCLM_apply (u h : TorusL2Real n d) :
    neuralLinearizationCLM K Φ hΦ hBdd u h =
      ContinuousLinearMap.adjoint K (hessianMultCLM Φ hΦ hBdd (K u) (K h)) := by rfl
private lemma norm_adjoint_comp_comp_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (L : H₁ →L[ℝ] H₂) (M : H₂ →L[ℝ] H₂)
    {c : ℝ} (hc : ‖M‖ ≤ c) : ‖ContinuousLinearMap.adjoint L ∘L M ∘L L‖ ≤ c * ‖L‖ ^ 2 := by
  have hadj : ‖ContinuousLinearMap.adjoint L‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ L
  calc ‖ContinuousLinearMap.adjoint L ∘L M ∘L L‖
      ≤ ‖ContinuousLinearMap.adjoint L‖ * ‖M ∘L L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖ * (‖M‖ * ‖L‖) := by
        rw [hadj]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg L)
    _ ≤ ‖L‖ * (c * ‖L‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (norm_nonneg L)) (norm_nonneg L)
    _ = c * ‖L‖ ^ 2 := by ring
/-- Uniform operator-norm bound `‖neuralLinearizationCLM K Φ hΦ hBdd u‖ ≤ M * ‖K‖ ^ 2`. -/
theorem norm_neuralLinearizationCLM_le (u : TorusL2Real n d) :
    ‖neuralLinearizationCLM K Φ hΦ hBdd u‖ ≤ hessianNormSup Φ * ‖K‖ ^ 2 :=
  norm_adjoint_comp_comp_le K _ (norm_hessianMultCLM_le Φ hΦ hBdd (K u))
/-- Inner-product symmetry of `neuralLinearizationCLM` for every bounded linear `K`. -/
theorem inner_neuralLinearizationCLM_eq (u h₁ h₂ : TorusL2Real n d) :
    ⟪neuralLinearizationCLM K Φ hΦ hBdd u h₁, h₂⟫_ℝ =
      ⟪h₁, neuralLinearizationCLM K Φ hΦ hBdd u h₂⟫_ℝ := by
  rw [neuralLinearizationCLM_apply, neuralLinearizationCLM_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    inner_hessianMultCLM_eq]
/-- Self-adjointness of `neuralLinearizationCLM` unconditionally for every bounded linear `K`. -/
@[simp, grind =]
theorem adjoint_neuralLinearizationCLM (u : TorusL2Real n d) :
    ContinuousLinearMap.adjoint (neuralLinearizationCLM K Φ hΦ hBdd u) =
      neuralLinearizationCLM K Φ hΦ hBdd u := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact inner_neuralLinearizationCLM_eq K Φ hΦ hBdd u
/-- `IsSelfAdjoint` predicate for `neuralLinearizationCLM K Φ hΦ hBdd u`. -/
theorem isSelfAdjoint_neuralLinearizationCLM (u : TorusL2Real n d) :
    IsSelfAdjoint (neuralLinearizationCLM K Φ hΦ hBdd u) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_neuralLinearizationCLM]
/-- Unconditional Gâteaux (line) differentiability of `torusPointwiseGrad` along every `w`. -/
theorem hasLineDerivAt_torusPointwiseGrad (v w : TorusL2Real n m) :
    HasLineDerivAt ℝ (torusPointwiseGrad Φ hΦ hBdd) (hessianMultCLM Φ hΦ hBdd v w) v w := by
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero]; rw [tendsto_iff_norm_sub_tendsto_zero]
  let F : ℝ → UnitAddTorus (Fin n) → ℝ := fun t x ↦
    ‖t⁻¹ • (gradient Φ (v x + t • w x) - gradient Φ (v x)) -
      fderiv ℝ (gradient Φ) (v x) (w x)‖ ^ 2
  have hg1 := contDiff_one_gradient_of_contDiff_two hΦ
  have hdiff_grad := hg1.differentiable one_ne_zero
  have hF_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t ↦
      (((((hdiff_grad.continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable v).add ((Lp.aestronglyMeasurable w).const_smul t))).sub
        (hdiff_grad.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v))).const_smul t⁻¹).sub
        ((hg1.continuous_fderiv_apply one_ne_zero).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable v).prodMk (Lp.aestronglyMeasurable w)))).norm.pow 2)
  let dom : UnitAddTorus (Fin n) → ℝ := fun x ↦ (2 * hessianNormSup Φ) ^ 2 * ‖w x‖ ^ 2
  have hF_bound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂volume, ‖F t x‖ ≤ dom x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq1 : ‖t⁻¹ • (gradient Φ (v x + t • w x) - gradient Φ (v x))‖ ≤
        hessianNormSup Φ * ‖w x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |t|⁻¹ * ‖gradient Φ (v x + t • w x) - gradient Φ (v x)‖
          ≤ |t|⁻¹ * (hessianNormSup Φ * ‖v x + t • w x - v x‖) :=
            mul_le_mul_of_nonneg_left (norm_gradient_sub_le_hessianNormSup hΦ hBdd _ _)
              (by positivity)
        _ = hessianNormSup Φ * ‖w x‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            have habs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne; field_simp [habs]
    have hq2 : ‖fderiv ℝ (gradient Φ) (v x) (w x)‖ ≤ hessianNormSup Φ * ‖w x‖ :=
      ((fderiv ℝ (gradient Φ) (v x)).le_opNorm (w x)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_gradient_le_hessianNormSup hBdd (v x))
          (norm_nonneg _))
    have hsum : ‖t⁻¹ • (gradient Φ (v x + t • w x) - gradient Φ (v x)) -
        fderiv ℝ (gradient Φ) (v x) (w x)‖ ≤ 2 * hessianNormSup Φ * ‖w x‖ := by
      linarith [norm_sub_le (t⁻¹ • (gradient Φ (v x + t • w x) - gradient Φ (v x)))
        (fderiv ℝ (gradient Φ) (v x) (w x))]
    simpa [F, dom, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hF_lim : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))),
      Tendsto (fun t : ℝ ↦ F t x) (𝓝[≠] 0) (𝓝 0) :=
    Filter.Eventually.of_forall fun x ↦ by
      have hslope := ((hdiff_grad (v x)).hasFDerivAt.hasLineDerivAt (w x)).tendsto_slope_zero
      simpa [F] using (tendsto_iff_norm_sub_tendsto_zero.mp hslope).pow 2
  have hint_lim := tendsto_integral_filter_of_dominated_convergence dom hF_meas hF_bound
    ((Lp.memLp w).norm.integrable_sq.const_mul _) hF_lim
  simp only [integral_zero] at hint_lim
  have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hint_lim
  rw [Real.sqrt_zero] at hsqrt_lim
  refine hsqrt_lim.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
  let g1 := torusPointwiseGrad Φ hΦ hBdd (v + t • w)
  let g0 := torusPointwiseGrad Φ hΦ hBdd v
  let hw := hessianMultCLM Φ hΦ hBdd v w
  let diffLp : TorusL2Real n m := t⁻¹ • (g1 - g0) - hw
  have hae_eq : (fun x : UnitAddTorus (Fin n) ↦ ‖diffLp x‖ ^ 2) =ᵐ[volume] F t := by
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (g1 - g0)) hw, Lp.coeFn_smul t⁻¹ (g1 - g0),
      Lp.coeFn_sub g1 g0, coeFn_torusPointwiseGrad Φ hΦ hBdd (v + t • w),
      coeFn_torusPointwiseGrad Φ hΦ hBdd v, coeFn_hessianMultCLM Φ hΦ hBdd v w,
      Lp.coeFn_add v (t • w), Lp.coeFn_smul t w] with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at h1 h2 h3 h7 h8
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
  change Real.sqrt (∫ x, F t x) = ‖diffLp‖
  rw [← integral_congr_ae hae_eq, integral_norm_sq_eq_norm_sq diffLp,
    Real.sqrt_sq (norm_nonneg diffLp)]
/-- Unconditional Gâteaux (line) differentiability of `neuralGradientOperator` for all `K`. -/
theorem hasLineDerivAt_neuralGradientOperator (u h : TorusL2Real n d) :
    HasLineDerivAt ℝ (neuralGradientOperator K Φ hΦ hBdd)
      (neuralLinearizationCLM K Φ hΦ hBdd u h) u h := by
  rw [HasLineDerivAt]
  have hcomp := (ContinuousLinearMap.adjoint K).hasFDerivAt.comp_hasDerivAt 0
    (hasLineDerivAt_torusPointwiseGrad Φ hΦ hBdd (K u) (K h))
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def]; rw [neuralGradientOperator_apply, map_add, map_smul]
end HessianAndGateaux

/-! ### 5. Counterexample to Unconditional $L^2 \to L^2$ Fréchet Differentiability -/
section Counterexample
/-- Smooth bounded-Hessian scalar potential $\Phi(z) = \cos(z_0)$ on $\mathbb{R}^1$. -/
def cosPotential (z : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.cos (z 0)
/-- Unapplied definitional unfolding of `cosPotential`. -/
theorem cosPotential_def : cosPotential = fun z ↦ Real.cos (z 0) := by rfl
/-- Pointwise evaluation of `cosPotential`. -/
@[simp, grind =]
theorem cosPotential_apply (z : EuclideanSpace ℝ (Fin 1)) : cosPotential z = Real.cos (z 0) := by
  rfl
/-- `cosPotential` is `C²` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_cosPotential : ContDiff ℝ 2 cosPotential :=
  Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
private lemma gradient_cosPotential_eq (z : EuclideanSpace ℝ (Fin 1)) :
    gradient cosPotential z = (-Real.sin (z 0)) • EuclideanSpace.single 0 1 := by
  have hf := (Real.hasDerivAt_cos (z 0)).comp_hasFDerivAt z
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_))
  ext w; simp [EuclideanSpace.single, PiLp.inner_apply, mul_comm]
private lemma fderiv_gradient_cosPotential_eq (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (gradient cosPotential) z =
      (-Real.cos (z 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    -((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1))
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hgrad_fun : gradient cosPotential = S ∘ Real.sin ∘ p0 := by
    ext y i; fin_cases i; simp [gradient_cosPotential_eq, S, p0]
  have hcomp : HasFDerivAt (gradient cosPotential) (S.comp (Real.cos (p0 z) • p0)) z := by
    rw [hgrad_fun]
    exact S.hasFDerivAt.comp z ((Real.hasDerivAt_sin (p0 z)).comp_hasFDerivAt z p0.hasFDerivAt)
  rw [hcomp.fderiv]; ext w i; fin_cases i; simp [S, p0, mul_comm]
/-- Uniform Hessian operator-norm bound for `cosPotential`. -/
theorem bddAbove_hessian_cosPotential :
    BddAbove (range fun z ↦ ‖fderiv ℝ (gradient cosPotential) z‖) := by
  refine ⟨1, ?_⟩; rintro _ ⟨z, rfl⟩; change ‖fderiv ℝ (gradient cosPotential) z‖ ≤ 1
  rw [fderiv_gradient_cosPotential_eq, norm_smul, Real.norm_eq_abs, abs_neg]
  calc |Real.cos (z 0)| * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖
      ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one (z 0)) ContinuousLinearMap.norm_id_le
                   (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1
/-- Counterexample on genuine carriers (`TorusL2Real 1 1`): for $K = I$ and $\Phi(z) = \cos(z_0)$,
`neuralGradientOperator` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_neuralGradientOperator_cosPotential :
    ¬ DifferentiableAt ℝ
      (neuralGradientOperator (ContinuousLinearMap.id ℝ (TorusL2Real 1 1))
        cosPotential contDiff_cosPotential bddAbove_hessian_cosPotential) 0 := by
  set K_id := ContinuousLinearMap.id ℝ (TorusL2Real 1 1)
  set G := neuralGradientOperator K_id cosPotential
    contDiff_cosPotential bddAbove_hessian_cosPotential
  set L₀ := neuralLinearizationCLM K_id cosPotential
    contDiff_cosPotential bddAbove_hessian_cosPotential 0
  intro hd
  have h0_ae :=
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 (volume : Measure (UnitAddTorus (Fin 1)))
  have hG_id : ∀ u, G u = torusPointwiseGrad cosPotential contDiff_cosPotential
      bddAbove_hessian_cosPotential u := fun u ↦ by
    dsimp only [G, K_id]
    simp only [neuralGradientOperator_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
  have hG0 : G 0 = 0 := by
    rw [hG_id]; ext1
    filter_upwards [coeFn_torusPointwiseGrad cosPotential
      contDiff_cosPotential bddAbove_hessian_cosPotential 0, h0_ae] with x hx h0
    rw [hx, h0, Pi.zero_apply, gradient_cosPotential_eq]; simp
  have hL0 : ∀ w : TorusL2Real 1 1, L₀ w = -w := fun w ↦ by
    dsimp only [L₀, K_id]
    simp only [neuralLinearizationCLM_apply, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]; ext1
    filter_upwards [coeFn_hessianMultCLM cosPotential
      contDiff_cosPotential bddAbove_hessian_cosPotential 0 w, h0_ae, Lp.coeFn_neg w]
      with x hx h0 hneg
    rw [hx, h0, Pi.zero_apply, fderiv_gradient_cosPotential_eq, hneg]; simp
  let r : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 2))
  let S : ℕ → Set (UnitAddTorus (Fin 1)) :=
    fun k ↦ Set.pi Set.univ fun _ : Fin 1 ↦ Metric.closedBall (0 : AddCircle (1 : ℝ)) (r k)
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) :=
    fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
  let c₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 Real.pi
  let wseq : ℕ → TorusL2Real 1 1 :=
    fun k ↦ indicatorConstLp 2 (hS_meas k) (measure_ne_top volume (S k)) c₀
  have hvol_S : ∀ k : ℕ, volume.real (S k) = 1 / ((k : ℝ) + 2) := fun k ↦ by
    have h2r : 2 * r k = 1 / ((k : ℝ) + 2) := by dsimp [r]; field_simp
    have h2r_le : 2 * r k ≤ 1 := h2r ▸ div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    rw [Measure.real, volume_pi, Measure.pi_pi, Fin.prod_univ_one, AddCircle.volume_closedBall,
      min_eq_right h2r_le, ENNReal.toReal_ofReal (by positivity), h2r]
  have hw_norm : ∀ k : ℕ, ‖wseq k‖ = Real.pi * Real.sqrt (1 / ((k : ℝ) + 2)) := fun k ↦ by
    have hc₀ : ‖c₀‖ = Real.pi := by simp [c₀, Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, hc₀, hvol_S k,
      Real.sqrt_eq_rpow]; norm_num
  have hw_tendsto : Tendsto wseq atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero, hw_norm]
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hinv
    simpa [mul_zero] using hsq.const_mul Real.pi
  have hGw : ∀ k : ℕ, G (wseq k) = 0 := fun k ↦ by
    rw [hG_id]; ext1
    filter_upwards [coeFn_torusPointwiseGrad cosPotential
        contDiff_cosPotential bddAbove_hessian_cosPotential (wseq k),
      indicatorConstLp_coeFn (p := 2) (hs := hS_meas k)
        (hμs := measure_ne_top volume (S k)) (c := c₀), h0_ae] with x hg hind h0
    rw [hg, hind, h0, Pi.zero_apply, gradient_cosPotential_eq]
    by_cases hx : x ∈ S k <;> simp [hx, c₀, Real.sin_pi]
  have hfd : ∀ w : TorusL2Real 1 1, fderiv ℝ G 0 w = -w := fun w ↦
    ((hd.hasFDerivAt.hasLineDerivAt w).unique
      (hasLineDerivAt_neuralGradientOperator K_id cosPotential
        contDiff_cosPotential bddAbove_hessian_cosPotential 0 w)).trans (hL0 w)
  obtain ⟨k, hk⟩ := (hw_tendsto.eventually (Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt)
    (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [zero_add, hGw k, hG0, hfd (wseq k), sub_zero, zero_sub, neg_neg] at hk
  have hw_pos : 0 < ‖wseq k‖ := by
    rw [hw_norm k]; exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  linarith
end Counterexample

/-! ### 6. Sharp $L^2 \to L^\infty$ Smoothing Repair and Finite-Mode SAFNO Regularity -/
section SmoothingRepair
variable {n d m : ℕ}
private lemma exists_delta_hessian_step (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    {C : ℝ} (hC0 : 0 ≤ C) (u : TorusL2Real n d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {v : TorusL2Real n d}, ‖v‖ < δ → ‖v‖ ≤ 1 ∧
      ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (C * (‖u‖ + 1)),
        ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (C * (‖u‖ + 1)),
          dist z₁ z₂ ≤ C * ‖v‖ → ‖fderiv ℝ (gradient Φ) z₁ - fderiv ℝ (gradient Φ) z₂‖ ≤ ε := by
  let R : ℝ := C * (‖u‖ + 1)
  have huc : UniformContinuousOn (fderiv ℝ (gradient Φ)) (Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).uniformContinuousOn_of_continuous
      ((contDiff_one_gradient_of_contDiff_two hΦ).continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min 1 (δ₁ / (C + 1)), lt_min zero_lt_one (div_pos hδ₁ (by linarith)), ?_⟩
  intro v hv
  have hv1 : ‖v‖ ≤ 1 := le_of_lt (hv.trans_le (min_le_left 1 (δ₁ / (C + 1))))
  have hCv : C * ‖v‖ < δ₁ := by
    have hm := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp
      (hv.trans_le (min_le_right 1 (δ₁ / (C + 1))))
    nlinarith [norm_nonneg v]
  exact ⟨hv1, fun z₁ hz₁ z₂ hz₂ hd ↦
    le_of_lt (by simpa [dist_eq_norm] using huc_δ z₁ hz₁ z₂ hz₂ (hd.trans_lt hCv))⟩
/-- Sharp repaired Fréchet derivative of `neuralGradientOperator` under an $L^2 \to L^\infty$
smoothing bound `∃ C ≥ 0, ∀ h, ∀ᵐ x, ‖K h x‖ ≤ C * ‖h‖`. -/
theorem hasFDerivAt_neuralGradientOperator_of_ae_norm_le
    (K : TorusL2Real n d →L[ℝ] TorusL2Real n m) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (hSmooth : ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K h x‖ ≤ C * ‖h‖)
    (u : TorusL2Real n d) :
    HasFDerivAt (neuralGradientOperator K Φ hΦ hBdd)
      (neuralLinearizationCLM K Φ hΦ hBdd u) u := by
  obtain ⟨C, hC0, hK_ae⟩ := hSmooth
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let ε : ℝ := c / (‖K‖ ^ 2 + 1)
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨δ, hδ, hstep⟩ := exists_delta_hessian_step Φ hΦ hC0 u hε
  have hdiff_grad := (contDiff_one_gradient_of_contDiff_two hΦ).differentiable one_ne_zero
  filter_upwards [Metric.ball_mem_nhds (0 : TorusL2Real n d) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  obtain ⟨hh1, huc_δ⟩ := hstep hh
  let g1 := torusPointwiseGrad Φ hΦ hBdd (K (u + h))
  let g0 := torusPointwiseGrad Φ hΦ hBdd (K u)
  let hw := hessianMultCLM Φ hΦ hBdd (K u) (K h)
  let remLp : TorusL2Real n m := g1 - g0 - hw
  have hrem_norm : ‖remLp‖ ≤ ε * ‖K h‖ := by
    refine lp_two_norm_le_of_ae_le hε.le ?_
    filter_upwards [hK_ae u, hK_ae h, K.map_add u h ▸ Lp.coeFn_add (K u) (K h),
      Lp.coeFn_sub (g1 - g0) hw, Lp.coeFn_sub g1 g0,
      coeFn_torusPointwiseGrad Φ hΦ hBdd (K (u + h)), coeFn_torusPointwiseGrad Φ hΦ hBdd (K u),
      coeFn_hessianMultCLM Φ hΦ hBdd (K u) (K h)] with x hKu hKh hKadd hsub1 hsub2 hg1 hg2 hhess
    simp only [Pi.add_apply, Pi.sub_apply] at hKadd hsub1 hsub2
    have hKu_mem : K u x ∈ Metric.closedBall 0 (C * (‖u‖ + 1)) := by
      rw [Metric.mem_closedBall, dist_zero_right]; nlinarith
    have hseg_bound : ∀ z ∈ segment ℝ (K u x) (K u x + K h x),
        ‖fderiv ℝ (gradient Φ) z - fderiv ℝ (gradient Φ) (K u x)‖ ≤ ε := by
      intro z hz; rw [segment_eq_image] at hz; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      have hz_eq : (1 - t) • K u x + t • (K u x + K h x) = K u x + t • K h x := by module
      change ‖fderiv ℝ (gradient Φ) ((1 - t) • K u x + t • (K u x + K h x)) -
        fderiv ℝ (gradient Φ) (K u x)‖ ≤ ε
      rw [hz_eq]
      have htn : ‖t • K h x‖ ≤ C * ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        simpa using mul_le_mul ht1 hKh (norm_nonneg _) zero_le_one
      have hz_mem : K u x + t • K h x ∈ Metric.closedBall 0 (C * (‖u‖ + 1)) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖K u x + t • K h x‖ ≤ ‖K u x‖ + ‖t • K h x‖ := norm_add_le _ _
          _ ≤ C * (‖u‖ + 1) := by nlinarith
      exact huc_δ _ hz_mem _ hKu_mem (by rw [dist_eq_norm, add_sub_cancel_left]; exact htn)
    have hmvt := (convex_segment (K u x) (K u x + K h x)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ hdiff_grad z) hseg_bound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left] at hmvt; change ‖(g1 - g0 - hw) x‖ ≤ ε * ‖K h x‖
    rw [hsub1, hsub2, hg1, hKadd, hg2, hhess]; exact hmvt
  have hG_eq : neuralGradientOperator K Φ hΦ hBdd (u + h) -
      neuralGradientOperator K Φ hΦ hBdd u -
      neuralLinearizationCLM K Φ hΦ hBdd u h = ContinuousLinearMap.adjoint K remLp := by
    simp [remLp, g1, g0, hw, neuralGradientOperator_apply, neuralLinearizationCLM_apply, map_sub]
  have hadj : ‖ContinuousLinearMap.adjoint K‖ = ‖K‖ := LinearIsometryEquiv.norm_map _ K
  have hεK : ε * ‖K‖ ^ 2 ≤ c := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hc.le]
  rw [hG_eq]
  calc ‖ContinuousLinearMap.adjoint K remLp‖
      ≤ ‖ContinuousLinearMap.adjoint K‖ * ‖remLp‖ := (ContinuousLinearMap.adjoint K).le_opNorm _
    _ ≤ ‖K‖ * (ε * (‖K‖ * ‖h‖)) := by
        rw [hadj]; exact mul_le_mul_of_nonneg_left
          (hrem_norm.trans (mul_le_mul_of_nonneg_left (K.le_opNorm h) hε.le)) (norm_nonneg K)
    _ = (ε * ‖K‖ ^ 2) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hεK (norm_nonneg h)
/-- Operator-norm continuity of `neuralLinearizationCLM` under $L^2 \to L^\infty$ smoothing. -/
theorem continuous_neuralLinearizationCLM_of_ae_norm_le
    (K : TorusL2Real n d →L[ℝ] TorusL2Real n m) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (hSmooth : ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K h x‖ ≤ C * ‖h‖) :
    Continuous (neuralLinearizationCLM K Φ hΦ hBdd) := by
  obtain ⟨C, hC0, hK_ae⟩ := hSmooth
  rw [continuous_iff_continuousAt]; intro u; rw [Metric.continuousAt_iff]; intro c hc
  let ε : ℝ := c / (‖K‖ ^ 2 + 1)
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨δ, hδ, hstep⟩ := exists_delta_hessian_step Φ hΦ hC0 u hε
  refine ⟨δ, hδ, fun u' hu' ↦ ?_⟩
  rw [dist_eq_norm] at hu' ⊢
  obtain ⟨hu'1, huc_δ⟩ := hstep hu'
  have hM_diff : ‖hessianMultCLM Φ hΦ hBdd (K u') - hessianMultCLM Φ hΦ hBdd (K u)‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun φ ↦ lp_two_norm_le_of_ae_le hε.le ?_
    filter_upwards [hK_ae u, hK_ae (u' - u), K.map_sub u' u ▸ Lp.coeFn_sub (K u') (K u),
      Lp.coeFn_sub (hessianMultCLM Φ hΦ hBdd (K u') φ) (hessianMultCLM Φ hΦ hBdd (K u) φ),
      coeFn_hessianMultCLM Φ hΦ hBdd (K u') φ, coeFn_hessianMultCLM Φ hΦ hBdd (K u) φ]
      with x hKu hKsub hsub_eq hsub h1 h2
    simp only [Pi.sub_apply] at hsub_eq hsub
    have hKu_mem : K u x ∈ Metric.closedBall 0 (C * (‖u‖ + 1)) := by
      rw [Metric.mem_closedBall, dist_zero_right]; nlinarith
    have hKu'_mem : K u' x ∈ Metric.closedBall 0 (C * (‖u‖ + 1)) := by
      rw [Metric.mem_closedBall, dist_zero_right,
        show K u' x = K u x + K (u' - u) x by rw [hsub_eq]; abel]
      calc ‖K u x + K (u' - u) x‖ ≤ ‖K u x‖ + ‖K (u' - u) x‖ := norm_add_le _ _
        _ ≤ C * (‖u‖ + 1) := by nlinarith
    have hH : ‖fderiv ℝ (gradient Φ) (K u' x) - fderiv ℝ (gradient Φ) (K u x)‖ ≤ ε :=
      huc_δ _ hKu'_mem _ hKu_mem (by rw [dist_eq_norm, ← hsub_eq]; exact hKsub)
    change ‖(hessianMultCLM Φ hΦ hBdd (K u') φ - hessianMultCLM Φ hΦ hBdd (K u) φ) x‖ ≤ ε * ‖φ x‖
    rw [hsub, h1, h2, ← sub_apply]
    exact ((fderiv ℝ (gradient Φ) (K u' x) -
      fderiv ℝ (gradient Φ) (K u x)).le_opNorm (φ x)).trans
      (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  have hL_sub : neuralLinearizationCLM K Φ hΦ hBdd u' - neuralLinearizationCLM K Φ hΦ hBdd u =
      ContinuousLinearMap.adjoint K ∘L
        (hessianMultCLM Φ hΦ hBdd (K u') - hessianMultCLM Φ hΦ hBdd (K u)) ∘L K := by
    ext h : 1; simp [neuralLinearizationCLM_apply]
  have hεK_lt : ε * ‖K‖ ^ 2 < c := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hc]
  rw [hL_sub]; exact (norm_adjoint_comp_comp_le K _ hM_diff).trans_lt hεK_lt
/-- $C^1$ regularity of `neuralGradientOperator` under $L^2 \to L^\infty$ smoothing of `K`. -/
theorem contDiff_one_neuralGradientOperator_of_ae_norm_le
    (K : TorusL2Real n d →L[ℝ] TorusL2Real n m) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (hSmooth : ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K h x‖ ≤ C * ‖h‖) :
    ContDiff ℝ 1 (neuralGradientOperator K Φ hΦ hBdd) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦
    (hasFDerivAt_neuralGradientOperator_of_ae_norm_le K Φ hΦ hBdd hSmooth u).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (neuralGradientOperator K Φ hΦ hBdd) = neuralLinearizationCLM K Φ hΦ hBdd :=
    funext fun u ↦ (hasFDerivAt_neuralGradientOperator_of_ae_norm_le K Φ hΦ hBdd hSmooth u).fderiv
  rw [hfd]; exact continuous_neuralLinearizationCLM_of_ae_norm_le K Φ hΦ hBdd hSmooth
/-- $C^2$ regularity of `neuralEnergyFunctional` under $L^2 \to L^\infty$ smoothing of `K`. -/
theorem contDiff_two_neuralEnergyFunctional_of_ae_norm_le
    (K : TorusL2Real n d →L[ℝ] TorusL2Real n m) (Φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖))
    (hSmooth : ∃ C ≥ 0, ∀ h : TorusL2Real n d,
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin n))), ‖K h x‖ ≤ C * ‖h‖) :
    ContDiff ℝ 2 (neuralEnergyFunctional K Φ) := by
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (neuralEnergyFunctional K Φ)
  rw [contDiff_succ_iff_fderiv]
  refine ⟨differentiable_neuralEnergyFunctional K Φ hΦ hBdd, by simp, ?_⟩
  let D :=
    (InnerProductSpace.toDual ℝ (TorusL2Real n d)).toContinuousLinearEquiv.toContinuousLinearMap
  have hfd : fderiv ℝ (neuralEnergyFunctional K Φ) = D ∘ neuralGradientOperator K Φ hΦ hBdd :=
    funext fun u ↦ (hasFDerivAt_neuralEnergyFunctional K Φ hΦ hBdd u).fderiv
  rw [hfd]
  exact D.contDiff.comp (contDiff_one_neuralGradientOperator_of_ae_norm_le K Φ hΦ hBdd hSmooth)
/-- Unconditional Fréchet differentiability of `neuralGradientOperator` for every finite-mode
SAFNO `realFiniteModeFNOCLM S A`. -/
theorem hasFDerivAt_neuralGradientOperator_realFiniteModeFNO (S : Finset (Fin n → ℤ))
    (A : (Fin n → ℤ) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) (u : TorusL2Real n d) :
    HasFDerivAt (neuralGradientOperator (realFiniteModeFNOCLM S A) Φ hΦ hBdd)
      (neuralLinearizationCLM (realFiniteModeFNOCLM S A) Φ hΦ hBdd u) u :=
  hasFDerivAt_neuralGradientOperator_of_ae_norm_le (realFiniteModeFNOCLM S A) Φ hΦ hBdd
    (exists_ae_norm_realFiniteModeFNOCLM_le S A) u
/-- Unconditional $C^1$ regularity of `neuralGradientOperator` for `realFiniteModeFNOCLM S A`. -/
theorem contDiff_one_neuralGradientOperator_realFiniteModeFNO (S : Finset (Fin n → ℤ))
    (A : (Fin n → ℤ) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) :
    ContDiff ℝ 1 (neuralGradientOperator (realFiniteModeFNOCLM S A) Φ hΦ hBdd) :=
  contDiff_one_neuralGradientOperator_of_ae_norm_le (realFiniteModeFNOCLM S A) Φ hΦ hBdd
    (exists_ae_norm_realFiniteModeFNOCLM_le S A)
/-- Unconditional $C^2$ regularity of `neuralEnergyFunctional` for `realFiniteModeFNOCLM S A`. -/
theorem contDiff_two_neuralEnergyFunctional_realFiniteModeFNO (S : Finset (Fin n → ℤ))
    (A : (Fin n → ℤ) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hBdd : BddAbove (range fun z ↦ ‖fderiv ℝ (gradient Φ) z‖)) :
    ContDiff ℝ 2 (neuralEnergyFunctional (realFiniteModeFNOCLM S A) Φ) :=
  contDiff_two_neuralEnergyFunctional_of_ae_norm_le (realFiniteModeFNOCLM S A) Φ hΦ hBdd
    (exists_ae_norm_realFiniteModeFNOCLM_le S A)
/-- Concrete non-vacuity witness: for the non-zero smoothing SAFNO `torusRealSmoothingSAFNO` and
`cosPotential` on `TorusL2Real 1 1`, `neuralEnergyFunctional` is `C²`. -/
theorem contDiff_two_neuralEnergyFunctional_torusRealSmoothingSAFNO_cosPotential :
    ContDiff ℝ 2 (neuralEnergyFunctional torusRealSmoothingSAFNO cosPotential) :=
  contDiff_two_neuralEnergyFunctional_of_ae_norm_le torusRealSmoothingSAFNO cosPotential
    contDiff_cosPotential bddAbove_hessian_cosPotential exists_ae_norm_torusRealSmoothingSAFNO_le
end SmoothingRepair
end Papers.arxiv_2605_15881
