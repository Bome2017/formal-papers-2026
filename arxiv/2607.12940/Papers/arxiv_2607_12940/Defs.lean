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

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# Definitions and almost Kähler algebra for the symplectic Hadamard question

This module introduces the basic differential-geometric objects and pointwise almost Kähler
identities used in the formalization of Dan Cristofaro-Gardiner's *The symplectic Hadamard
question* (`arXiv:2607.12940`, single staged version).

## Main declarations

* `Papers.arxiv_2607_12940.compatible_of_inner_eq_eval₂`: a smooth almost complex structure
  inducing a Riemannian metric via `g(u, v) = ω(u, J v)` is compatible with `ω`.
* `Papers.arxiv_2607_12940.inner_J_J`, `Papers.arxiv_2607_12940.norm_J`,
  `Papers.arxiv_2607_12940.eval₂_eq_inner_J_left`, `Papers.arxiv_2607_12940.inner_J_right`,
  `Papers.arxiv_2607_12940.inner_J_skew`,
  `Papers.arxiv_2607_12940.abs_eval₂_le_norm_mul_norm`: basic pointwise almost Kähler
  identities and the Cauchy–Schwarz bound `|ω(u, v)| ≤ ‖u‖ ‖v‖`.
* `Papers.arxiv_2607_12940.twistOneForm`: the twisted one-form `-(df ∘ J)` of a smooth real
  function `f`.
* `Papers.arxiv_2607_12940.leviTwoForm` and `Papers.arxiv_2607_12940.isClosed_leviTwoForm`:
  the exact Levi two-form `-d(df ∘ J)` and its closedness.
* `Papers.arxiv_2607_12940.leviForm` and
  `Papers.arxiv_2607_12940.IsStrictlyPlurisubharmonic`: the Levi form
  `L_f(v, w) = -d(df ∘ J)(v, J w)` and strict plurisubharmonicity.
* `Papers.arxiv_2607_12940.distSq`: the squared distance function `x ↦ dist p x ^ 2`.
* `Papers.arxiv_2607_12940.harveyLawsonRealForm`: the real form
  `H(f)(v, v) = 2i (∂ ∂bar f)(v, J v)` of the Harvey–Lawson complex Hessian.

## Source correspondence

* Introduction (p. 1, L472 of `hadamard_arxiv.tex`): compatible almost complex structures,
  `J`-invariance of `g`, and recovery `ω(u, v) = g(J u, v)`.
* Section 2.1 (L498–508): the Levi form `L_f(X, Y) = -d(df ∘ J)(X, J Y)`, strict
  plurisubharmonicity, the squared distance function `r²`, and the two-form `Ω = -d(dr² ∘ J)`.
* Section 2.1.1 (L548–551): the real form `H(f)(v, v) = 2i ∂ ∂bar f(v, J v)` of the
  Harvey–Lawson complex Hessian.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2607_12940

/-! ### Pointwise almost Kähler algebra -/

section AlmostKahler

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- If a smooth almost complex structure `J` induces the Riemannian metric via
`⟪u, v⟫_ℝ = σ(u, J v)`, then `J` is compatible with `σ`. -/
theorem compatible_of_inner_eq_eval₂
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v)) :
    σ.Compatible J :=
  SmoothTwoForm.compatible_of_inner_eq hcompat

/-- For a compatible triple `(σ, J, g)` satisfying `⟪u, v⟫_ℝ = σ(u, J v)`, the almost complex
structure `J` acts by linear isometries on every tangent space: `⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ`. -/
theorem inner_J_J
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (x : M) (u v : TangentSpace I x) :
    ⟪J x u, J x v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [hcompat, SmoothAlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_right,
    ← SmoothBundleForm.eval₂_swap, ← hcompat, real_inner_comm]

/-- For a compatible triple `(σ, J, g)` satisfying `⟪u, v⟫_ℝ = σ(u, J v)`, the almost complex
structure `J` preserves tangent norms: `‖J u‖ = ‖u‖`. -/
theorem norm_J
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (x : M) (u : TangentSpace I x) :
    ‖J x u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_J_J hcompat]

/-- For a compatible triple `(σ, J, g)` satisfying `⟪u, v⟫_ℝ = σ(u, J v)`, the two-form `σ` is
recovered from the metric and `J` by `σ(u, v) = ⟪J u, v⟫_ℝ`. -/
theorem eval₂_eq_inner_J_left
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (x : M) (u v : TangentSpace I x) :
    σ.eval₂ x u v = ⟪J x u, v⟫_ℝ := by
  rw [← inner_J_J hcompat x (J x u) v, SmoothAlmostComplexStructure.apply_apply,
    inner_neg_left, hcompat x u (J x v), SmoothAlmostComplexStructure.apply_apply,
    SmoothBundleForm.eval₂_neg_right, neg_neg]

/-- For a compatible triple `(σ, J, g)` satisfying `⟪u, v⟫_ℝ = σ(u, J v)`, pairing with `J` in
the right slot gives `⟪u, J v⟫_ℝ = -σ(u, v)`. -/
theorem inner_J_right
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (x : M) (u v : TangentSpace I x) :
    ⟪u, J x v⟫_ℝ = -σ.eval₂ x u v := by
  rw [hcompat, SmoothAlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_right]

/-- For a compatible triple `(σ, J, g)` satisfying `⟪u, v⟫_ℝ = σ(u, J v)`, the almost complex
structure `J` is skew-adjoint for the inner product: `⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ`. -/
theorem inner_J_skew
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (x : M) (u v : TangentSpace I x) :
    ⟪J x u, v⟫_ℝ = -⟪u, J x v⟫_ℝ := by
  rw [inner_J_right hcompat, neg_neg, eval₂_eq_inner_J_left hcompat]

/-- Cauchy–Schwarz bound for a compatible triple `(σ, J, g)`: `|σ(u, v)| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_eval₂_le_norm_mul_norm
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (x : M) (u v : TangentSpace I x) :
    |σ.eval₂ x u v| ≤ ‖u‖ * ‖v‖ := by
  rw [eval₂_eq_inner_J_left hcompat, ← norm_J hcompat x u]
  exact abs_real_inner_le_norm (J x u) v

end AlmostKahler

/-! ### Twisted one-form, Levi form, and Harvey–Lawson complex Hessian -/

section LeviForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The twisted one-form `-(df ∘ J)` associated to a smooth real function `f` and a smooth
almost complex structure `J`. -/
def twistOneForm (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) : SmoothForm I M ℝ 1 :=
  -SmoothForm.mapCoeff Complex.reCLM
    (J.toEndomorphism.alternatingDerivation
      (SmoothForm.mapCoeff Complex.ofRealCLM
        (mextDerivₗ I 0 (SmoothForm.ofFunction ⟨f, hf⟩))))

/-- Pointwise evaluation of the twisted one-form `-(df ∘ J)` on a tangent vector. -/
@[simp]
theorem twistOneForm_apply (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    (twistOneForm J hf).1 x ![v] = -mvfderiv I f x (J x v) := by
  have h0 : (fun y ↦ (SmoothForm.ofFunction (I := I) (F := ℝ) ⟨f, hf⟩).1 y 0) = f :=
    SmoothForm.ofFunction_apply_zero ⟨f, hf⟩
  rw [twistOneForm, SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContMDiffSection.coe_alternatingDerivation,
    ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, mextDerivₗ_zero_apply, h0]
  simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]

/-- Pointwise evaluation of the twisted one-form `-(df ∘ J)` on an arbitrary `Fin 1`-tuple of
tangent vectors. -/
theorem twistOneForm_eval (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : Fin 1 → TangentSpace I x) :
    (twistOneForm J hf).1 x v = -mvfderiv I f x (J x (v 0)) := by
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  nth_rw 1 [hv]
  exact twistOneForm_apply J hf x (v 0)

/-- The exact Levi two-form `-d(df ∘ J) = d(-(df ∘ J))` associated to a smooth real function `f`
and a smooth almost complex structure `J`. -/
def leviTwoForm (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) : SmoothTwoForm I M :=
  mextDerivₗ I 1 (twistOneForm J hf)

/-- Definitional characterization of `leviTwoForm` as the exterior derivative of
`twistOneForm`. -/
theorem leviTwoForm_def (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    leviTwoForm J hf = mextDerivₗ I 1 (twistOneForm J hf) :=
  (rfl)

/-- The rough two-form underlying `leviTwoForm` is `mextDeriv` of `twistOneForm`. -/
theorem leviTwoForm_toRoughForm (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (leviTwoForm J hf).1 = mextDeriv (twistOneForm J hf).1 := by
  rw [leviTwoForm_def, mextDerivₗ_apply]

/-- The Levi two-form `-d(df ∘ J)` is closed, being exact. -/
theorem isClosed_leviTwoForm (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (leviTwoForm J hf).IsClosed :=
  SmoothForm.isClosed_mextDerivₗ (twistOneForm J hf)

/-- The Levi form `L_f(v, w) = -d(df ∘ J)(v, J w)` of a smooth real function `f` with respect to
a smooth almost complex structure `J`. -/
def leviForm (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v w : TangentSpace I x) : ℝ :=
  (leviTwoForm J hf).eval₂ x v (J x w)

/-- Definitional formula for the Levi form as a function on tangent pairs. -/
theorem leviForm_def (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    leviForm J hf = fun x v w ↦ (leviTwoForm J hf).eval₂ x v (J x w) :=
  (rfl)

/-- Pointwise evaluation of the Levi form on tangent vectors `v` and `w`. -/
@[simp]
theorem leviForm_apply (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v w : TangentSpace I x) :
    leviForm J hf x v w = (leviTwoForm J hf).eval₂ x v (J x w) :=
  (rfl)

/-- A smooth real function `f` is strictly plurisubharmonic with respect to `J` if its Levi
quadratic form `L_f(v, v)` is strictly positive on every nonzero tangent vector `v`. -/
def IsStrictlyPlurisubharmonic (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < leviForm J hf x v v

/-- Characterization of strict plurisubharmonicity via positivity of the diagonal Levi form. -/
@[simp]
theorem isStrictlyPlurisubharmonic_iff (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IsStrictlyPlurisubharmonic J hf ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < leviForm J hf x v v :=
  Iff.rfl

/-- The real form `H(f)(v, v) = 2i (∂ ∂bar f)(v, J v)` of the Harvey–Lawson complex Hessian of
a smooth real function `f`, expressed via the Dolbeault operators of `J`. -/
def harveyLawsonRealForm (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) : ℂ :=
  (2 * Complex.I) *
    (J.del (J.delBar (SmoothForm.ofFunction
      ⟨fun y ↦ (f y : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf⟩))).eval₂ x v (J x v)

/-- Definitional formula for the Harvey–Lawson real form `H(f)(v, v)`. -/
theorem harveyLawsonRealForm_def (J : SmoothAlmostComplexStructure I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    harveyLawsonRealForm J hf x v =
      (2 * Complex.I) *
        (J.del (J.delBar (SmoothForm.ofFunction
          ⟨fun y ↦ (f y : ℂ),
            Complex.ofRealCLM.contDiff.contMDiff.comp hf⟩))).eval₂ x v (J x v) :=
  (rfl)

end LeviForm

/-! ### Squared distance function -/

section Distance

variable {M : Type*} [MetricSpace M]

/-- The squared distance function `x ↦ dist p x ^ 2` from a basepoint `p`. -/
def distSq (p : M) (x : M) : ℝ :=
  dist p x ^ 2

/-- Definitional formula for `distSq p` as a function on `M`. -/
theorem distSq_def (p : M) : distSq p = fun x ↦ dist p x ^ 2 :=
  (rfl)

/-- Pointwise evaluation of the squared distance function `distSq`. -/
@[simp]
theorem distSq_apply (p x : M) : distSq p x = dist p x ^ 2 :=
  (rfl)

end Distance

end Papers.arxiv_2607_12940
