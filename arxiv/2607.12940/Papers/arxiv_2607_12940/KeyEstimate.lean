module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Cristofaro-Gardiner, "The symplectic
   Hadamard question", arXiv:2607.12940, https://arxiv.org/abs/2607.12940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CartanHadamardExt
public import Papers.arxiv_2607_12940.LeviHessian

/-!
# Plurisubharmonicity of squared distance and the key estimate

This module formalizes Lemma 2.1.1 (`lem:key`, `\eqref{eqn:keyestimate}`) and its immediate
consequences from Dan Cristofaro-Gardiner's *The symplectic Hadamard question* (`arXiv:2607.12940`,
single staged version): on a simply connected complete almost Kähler manifold `(M, ω, J, g)` of
nonpositive sectional curvature, the squared distance function `r² = dist p · ^ 2` from a fixed
basepoint `p ∈ M` is globally smooth, strictly plurisubharmonic, and its exact Levi two-form
`Ω = -d(dr² ∘ J)` satisfies the quantitative estimate `Ω(v, J v) ≥ 4 ‖v‖²` and is therefore a
symplectic form taming `J`.

## Main declarations

* `Papers.arxiv_2607_12940.contMDiff_distSq`: global `C^∞` smoothness of `r² = dist p · ^ 2`.
* `Papers.arxiv_2607_12940.distSqPrimitive`: the twisted one-form `θ = -(dr² ∘ J)`.
* `Papers.arxiv_2607_12940.distSqLeviTwoForm`: the exact Levi two-form `Ω = dθ = -d(dr² ∘ J)`.
* `Papers.arxiv_2607_12940.distSqLeviTwoForm_eval₂_J_eq_hessian_add`: the Levi–Hessian identity
  `\eqref{eqn:levi}` specialized to `r²`.
* `Papers.arxiv_2607_12940.harveyLawsonRealForm_distSq_eq`: the Harvey–Lawson dictionary
  `\eqref{eqn:language}` specialized to `r²`.
* `Papers.arxiv_2607_12940.distSqLeviTwoForm_ge_four_mul_norm_sq`: Lemma `lem:key`
  (`\eqref{eqn:keyestimate}`): `4 * ‖v‖ ^ 2 ≤ Ω(v, J v)`.
* `Papers.arxiv_2607_12940.isStrictlyPlurisubharmonic_distSq`,
  `Papers.arxiv_2607_12940.tames_distSqLeviTwoForm`,
  `Papers.arxiv_2607_12940.isNondegenerate_distSqLeviTwoForm`,
  `Papers.arxiv_2607_12940.isSymplectic_distSqLeviTwoForm`: strict plurisubharmonicity of `r²`,
  tameness of `Ω`, and symplecticity of `Ω`.
* `Papers.arxiv_2607_12940.norm_mgradient_distSq`,
  `Papers.arxiv_2607_12940.abs_mvfderiv_distSq_le`,
  `Papers.arxiv_2607_12940.abs_distSqPrimitive_le`,
  `Papers.arxiv_2607_12940.mvfderiv_distSq_eq_zero_iff`: exact gradient norm `‖∇(r²)‖ = 2r`,
  pointwise bound `|θ_x(v)| ≤ 2 r ‖v‖`, and uniqueness of the critical point `p` of `r²`.

## Source correspondence

* Section 2.1 (L502–539 of `hadamard_arxiv.tex`), `\eqref{eqn:levi}`, Lemma `lem:key`
  (`\eqref{eqn:keyestimate}`): `contMDiff_distSq`, `distSqPrimitive`, `distSqLeviTwoForm`,
  `distSqLeviTwoForm_eval₂_J_eq_hessian_add`, `distSqLeviTwoForm_ge_four_mul_norm_sq`,
  `isStrictlyPlurisubharmonic_distSq`.
* Section 2.1.1 (L557–562), `\eqref{eqn:language}`: `harveyLawsonRealForm_distSq_eq`.
* Section 2.2.1 (L583, L600, L603) and Section 2.3 (L649): `isSymplectic_distSqLeviTwoForm`,
  `abs_distSqPrimitive_le`, `mvfderiv_distSq_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold RiemannianGeometry TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2607_12940

section HadamardKeyEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- On a complete simply connected Riemannian manifold of nonpositive sectional curvature, the
squared distance function `r² = dist p · ^ 2` from any basepoint `p` is globally `C^∞`. -/
theorem contMDiff_distSq
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ContMDiff I 𝓘(ℝ) ∞ (distSq p) := by
  rw [distSq_def]
  exact contMDiff_dist_sq_of_sectionalCurvature_nonpos hK p

/-- The primitive one-form `θ = -(dr² ∘ J)` associated to the squared distance function `r²` from
`p` on a Hadamard manifold. -/
def distSqPrimitive (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) : SmoothForm I M ℝ 1 :=
  twistOneForm J (contMDiff_distSq hK p)

/-- Definitional characterization of `distSqPrimitive` as `twistOneForm` of `distSq p`. -/
theorem distSqPrimitive_def (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    distSqPrimitive J hK p = twistOneForm J (contMDiff_distSq hK p) :=
  (rfl)

/-- Pointwise evaluation of `θ = -(dr² ∘ J)` on a tangent vector. -/
@[simp]
theorem distSqPrimitive_apply (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    (distSqPrimitive J hK p).1 x ![v] = -mvfderiv I (distSq p) x (J x v) :=
  twistOneForm_apply J (contMDiff_distSq hK p) x v

/-- Pointwise evaluation of `θ = -(dr² ∘ J)` on an arbitrary `Fin 1`-tuple of tangent vectors. -/
theorem distSqPrimitive_eval (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : Fin 1 → TangentSpace I x) :
    (distSqPrimitive J hK p).1 x v = -mvfderiv I (distSq p) x (J x (v 0)) :=
  twistOneForm_eval J (contMDiff_distSq hK p) x v

/-- The exact Levi two-form `Ω = -d(dr² ∘ J) = dθ` of the squared distance function `r²` from `p`
on a Hadamard manifold. -/
def distSqLeviTwoForm (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) : SmoothTwoForm I M :=
  leviTwoForm J (contMDiff_distSq hK p)

/-- Definitional characterization of `Ω` as the exterior derivative of `θ`. -/
theorem distSqLeviTwoForm_def (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    distSqLeviTwoForm J hK p = mextDerivₗ I 1 (distSqPrimitive J hK p) :=
  leviTwoForm_def J (contMDiff_distSq hK p)

/-- `distSqLeviTwoForm` coincides with `leviTwoForm` applied to `distSq p`. -/
theorem distSqLeviTwoForm_eq_leviTwoForm (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    distSqLeviTwoForm J hK p = leviTwoForm J (contMDiff_distSq hK p) :=
  (rfl)

/-- The exact Levi two-form `Ω = dθ` is closed. -/
theorem isClosed_distSqLeviTwoForm (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    (distSqLeviTwoForm J hK p).IsClosed :=
  isClosed_leviTwoForm J (contMDiff_distSq hK p)

/-- The Harvey–Lawson complex Hessian real form of the squared distance function `r²` coincides
with the Levi form: `H(r²)(v, v) = Ω(v, J v)`. -/
theorem harveyLawsonRealForm_distSq_eq (J : SmoothAlmostComplexStructure I M)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    harveyLawsonRealForm J (contMDiff_distSq hK p) x v =
      ((distSqLeviTwoForm J hK p).eval₂ x v (J x v) : ℂ) := by
  rw [harveyLawsonRealForm_eq_leviForm, leviForm_apply]
  rfl

/-- Exact Riemannian gradient norm of the squared distance function: `‖∇(r²)(x)‖ = 2 * dist p x`. -/
theorem norm_mgradient_distSq
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    ‖mgradient I (distSq p) x‖ = 2 * dist p x := by
  rw [distSq_def]
  exact norm_mgradient_dist_sq_of_sectionalCurvature_nonpos hK p x

/-- Pointwise differential bound `|d(r²)_x(v)| ≤ 2 * dist p x * ‖v‖`. -/
theorem abs_mvfderiv_distSq_le
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    |mvfderiv I (distSq p) x v| ≤ 2 * dist p x * ‖v‖ := by
  rw [← inner_mgradient, ← norm_mgradient_distSq hK p x]
  exact abs_real_inner_le_norm (mgradient I (distSq p) x) v

/-- The basepoint `p` is the unique critical point of `r² = dist p · ^ 2`:
`d(r²)_x = 0` if and only if `x = p`. -/
theorem mvfderiv_distSq_eq_zero_iff
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    mvfderiv I (distSq p) x = 0 ↔ x = p := by
  constructor
  · intro h0
    have hgrad : mgradient I (distSq p) x = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_mgradient, h0, zero_apply, inner_zero_left]
    have hnorm := norm_mgradient_distSq hK p x
    rw [hgrad, norm_zero] at hnorm
    have hdist : dist p x = 0 := by linarith
    exact (dist_eq_zero.mp hdist).symm
  · rintro rfl
    ext v
    have hle := abs_mvfderiv_distSq_le hK x x v
    rw [dist_self, mul_zero, zero_mul, abs_nonpos_iff] at hle
    simpa only [zero_apply] using hle

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Pointwise norm estimate `|θ_x(v)| ≤ 2 * dist p x * ‖v‖` for `θ = -(dr² ∘ J)`. -/
theorem abs_distSqPrimitive_le
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    |(distSqPrimitive J hK p).1 x ![v]| ≤ 2 * dist p x * ‖v‖ := by
  rw [distSqPrimitive_apply, abs_neg]
  simpa only [norm_J hcompat x v] using abs_mvfderiv_distSq_le hK p x (J x v)

/-- The Levi–Hessian identity specialized to the squared distance function `r² = dist p · ^ 2`:
`Ω(v, J v) = Hess_g(r²)(v, v) + Hess_g(r²)(J v, J v)`. -/
theorem distSqLeviTwoForm_eval₂_J_eq_hessian_add
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    (distSqLeviTwoForm J hK p).eval₂ x v (J x v) =
      hessian I (distSq p) x v v + hessian I (distSq p) x (J x v) (J x v) := by
  rw [distSqLeviTwoForm_eq_leviTwoForm, ← leviForm_apply]
  exact leviForm_self_eq_hessian_add hσ hcompat (contMDiff_distSq hK p) x v

/-- **Quantitative Levi estimate.** On a simply connected complete almost Kähler manifold
`(M, σ, J, g)` of nonpositive sectional curvature, the Levi two-form `Ω = -d(dr² ∘ J)` of the
squared distance function from `p` satisfies `4 * ‖v‖ ^ 2 ≤ Ω(v, J v)` for every `x ∈ M` and
`v ∈ T_x M`. -/
theorem distSqLeviTwoForm_ge_four_mul_norm_sq
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    4 * ‖v‖ ^ 2 ≤ (distSqLeviTwoForm J hK p).eval₂ x v (J x v) := by
  rw [distSqLeviTwoForm_eval₂_J_eq_hessian_add hσ hcompat hK p x v, distSq_def]
  have h1 : 2 * ‖v‖ ^ 2 ≤ hessian I (fun y ↦ dist p y ^ 2) x v v :=
    hessian_dist_sq_ge_two_mul_norm_sq hK p x v
  have h2 : 2 * ‖J x v‖ ^ 2 ≤ hessian I (fun y ↦ dist p y ^ 2) x (J x v) (J x v) :=
    hessian_dist_sq_ge_two_mul_norm_sq hK p x (J x v)
  rw [norm_J hcompat x v] at h2
  linarith

/-- The squared distance function `r²` is strictly plurisubharmonic with respect to `J`. -/
theorem isStrictlyPlurisubharmonic_distSq
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsStrictlyPlurisubharmonic J (contMDiff_distSq hK p) := by
  rw [isStrictlyPlurisubharmonic_iff]
  intro x v hv
  rw [leviForm_apply]
  have hpos : 0 < 4 * ‖v‖ ^ 2 := by positivity
  exact hpos.trans_le (distSqLeviTwoForm_ge_four_mul_norm_sq hσ hcompat hK p x v)

/-- The Levi two-form `Ω = -d(dr² ∘ J)` tames the almost complex structure `J`. -/
theorem tames_distSqLeviTwoForm
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    (distSqLeviTwoForm J hK p).Tames J := by
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  have hpos : 0 < 4 * ‖v‖ ^ 2 := by positivity
  exact hpos.trans_le (distSqLeviTwoForm_ge_four_mul_norm_sq hσ hcompat hK p x v)

/-- The Levi two-form `Ω = -d(dr² ∘ J)` is fiberwise nondegenerate. -/
theorem isNondegenerate_distSqLeviTwoForm
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    (distSqLeviTwoForm J hK p).IsNondegenerate :=
  (tames_distSqLeviTwoForm hσ hcompat hK p).isNondegenerate

/-- The Levi two-form `Ω = -d(dr² ∘ J)` is a symplectic form on `M`. -/
theorem isSymplectic_distSqLeviTwoForm
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    (distSqLeviTwoForm J hK p).IsSymplectic :=
  ⟨isClosed_distSqLeviTwoForm J hK p, isNondegenerate_distSqLeviTwoForm hσ hcompat hK p⟩

end HadamardKeyEstimate

end Papers.arxiv_2607_12940
