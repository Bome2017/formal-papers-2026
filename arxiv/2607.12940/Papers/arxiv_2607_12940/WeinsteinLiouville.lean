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

public import PaperLib.Geometry.Riemannian.LinearGrowthFlow
public import Papers.arxiv_2607_12940.KeyEstimate
public import TauCeti.Geometry.Symplectic.Liouville.VectorField
public import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# The Liouville vector field of the squared-distance Levi form

This module constructs and analyzes the global Liouville vector field `Z` associated to the exact
Levi two-form `Ω = dθ` (`θ = -(dr² ∘ J)`) from the proof of Proposition 2.2.1 (`prop:weinstein`,
L590–602 of `hadamard_arxiv.tex`) in Dan Cristofaro-Gardiner's *The symplectic Hadamard question*
(`arXiv:2607.12940`, single staged version).

Given a complete simply connected almost Kähler manifold `(M, σ, J, g)` of nonpositive sectional
curvature and a basepoint `p ∈ M`, we define `Z` as the unique smooth vector field satisfying
`ι_Z Ω = θ`, obtained via `(isNondegenerate_distSqLeviTwoForm hσ hcompat hK p).interiorEquiv.symm`.
We prove:

1. `Z` is a Liouville vector field for `Ω` (`L_Z Ω = Ω`).
2. `Z` is the gradient of `r²` with respect to the positive-definite bilinear pairing
   `Ω^s(v, w) = Ω(v, J w)`, i.e., `Ω(Z x, J x v) = d(r²)_x(v)` (L594).
3. `Z` is gradient-like for `r²` with quantitative coercivity `4 * ‖Z x‖ ^ 2 ≤ d(r²)_x(Z x)` and
   strict radial increase `0 < d(r²)_x(Z x)` away from the unique zero `p` (L594–597, L603).
4. `Z` satisfies the linear Riemannian norm bound `‖Z x‖ ≤ (1 / 2) * dist p x` (L599–600) and is
   therefore globally complete (`IsCompleteVectorField Z`, L601).

## Main declarations

* `Papers.arxiv_2607_12940.liouvilleVectorFieldSection`: `Z` bundled as a `C^∞` section of `TM`.
* `Papers.arxiv_2607_12940.liouvilleVectorField`: `Z` as a smooth vector field
  `(x : M) → TangentSpace I x`.
* `Papers.arxiv_2607_12940.contMDiff_liouvilleVectorField`: `C^∞` smoothness of `Z`.
* `Papers.arxiv_2607_12940.interior_distSqLeviTwoForm_liouvilleVectorField`: `ι_Z Ω = θ`.
* `Papers.arxiv_2607_12940.isLiouvilleVectorField_liouvilleVectorField`:
  `IsLiouvilleVectorField Ω.1 Z`.
* `Papers.arxiv_2607_12940.distSqLeviTwoForm_liouvilleVectorField_J`:
  `Ω(Z x, J x v) = d(r²)_x(v)` (paper L594).
* `Papers.arxiv_2607_12940.mvfderiv_distSq_liouvilleVectorField` and
  `Papers.arxiv_2607_12940.four_mul_norm_sq_liouvilleVectorField_le`:
  `d(r²)_x(Z x) = Ω(Z x, J x (Z x))` and `4 * ‖Z x‖ ^ 2 ≤ d(r²)_x(Z x)`.
* `Papers.arxiv_2607_12940.norm_liouvilleVectorField_le`:
  `‖Z x‖ ≤ (1 / 2) * dist p x` (paper L600).
* `Papers.arxiv_2607_12940.isCompleteVectorField_liouvilleVectorField`:
  `IsCompleteVectorField Z` (paper L601).
* `Papers.arxiv_2607_12940.liouvilleVectorField_eq_zero_iff` and
  `Papers.arxiv_2607_12940.mvfderiv_distSq_liouvilleVectorField_pos`:
  `Z x = 0 ↔ x = p` and `x ≠ p → 0 < d(r²)_x(Z x)` (paper L596–597, L603).

## Source correspondence

* Section 2.2.1 (L592–603 of `hadamard_arxiv.tex`), proof of Proposition `prop:weinstein`:
  construction of `Z`, `Ω^s`-gradient identity, norm bound `|Z| ≤ (1/2) r`, global flow
  completeness via Grönwall's inequality, and uniqueness of the critical point / zero `p`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold RiemannianGeometry TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2607_12940

section LiouvilleVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- The Liouville vector field `Z` of `θ = -(dr² ∘ J)` with respect to `Ω = dθ`, bundled as a
smooth section of the tangent bundle `TM`. -/
def liouvilleVectorFieldSection
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  (isNondegenerate_distSqLeviTwoForm hσ hcompat hK p).interiorEquiv.symm
    (distSqPrimitive J hK p)

/-- The Liouville vector field `Z : (x : M) → TangentSpace I x` obtained by reflecting the
primitive `θ = -(dr² ∘ J)` via the symplectic Levi two-form `Ω = dθ`, satisfying `ι_Z Ω = θ`. -/
def liouvilleVectorField
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (x : M) : TangentSpace I x :=
  liouvilleVectorFieldSection hσ hcompat hK p x

/-- Pointwise coercion of `liouvilleVectorFieldSection` to `liouvilleVectorField`. -/
@[simp]
theorem coe_liouvilleVectorFieldSection
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ⇑(liouvilleVectorFieldSection hσ hcompat hK p) = liouvilleVectorField hσ hcompat hK p :=
  (rfl)

/-- The Liouville vector field `Z` is globally `C^∞` as a section of `TangentBundle I M`. -/
theorem contMDiff_liouvilleVectorField
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ContMDiff I I.tangent ∞
      (fun x ↦ (⟨x, liouvilleVectorField hσ hcompat hK p x⟩ : TangentBundle I M)) :=
  (liouvilleVectorFieldSection hσ hcompat hK p).contMDiff

/-- Contracting `Ω = distSqLeviTwoForm J hK p` with `Z = liouvilleVectorField hσ hcompat hK p`
recovers the primitive `θ = distSqPrimitive J hK p`: `ι_Z Ω = θ`. -/
theorem interior_distSqLeviTwoForm_liouvilleVectorField
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    RoughForm.interior (liouvilleVectorField hσ hcompat hK p)
      (distSqLeviTwoForm J hK p).1 = (distSqPrimitive J hK p).1 := by
  have h : ((distSqLeviTwoForm J hK p).interiorₗ
      (liouvilleVectorFieldSection hσ hcompat hK p)).1 = (distSqPrimitive J hK p).1 :=
    congrArg Subtype.val
      ((isNondegenerate_distSqLeviTwoForm hσ hcompat hK p).interiorₗ_interiorEquiv_symm
        (distSqPrimitive J hK p))
  rwa [SmoothTwoForm.coe_interiorₗ, coe_liouvilleVectorFieldSection] at h

/-- Pointwise contraction identity `Ω_x(Z x, w) = θ_x(w)` for `Z = liouvilleVectorField`. -/
theorem distSqLeviTwoForm_liouvilleVectorField_apply
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (w : TangentSpace I x) :
    (distSqLeviTwoForm J hK p).eval₂ x (liouvilleVectorField hσ hcompat hK p x) w =
      (distSqPrimitive J hK p).1 x ![w] := by
  rw [SmoothBundleForm.eval₂_apply]
  have h := congrArg (fun α : RoughForm I M ℝ 1 ↦ α x ![w])
    (interior_distSqLeviTwoForm_liouvilleVectorField hσ hcompat hK p)
  simpa only [RoughForm.interior_apply] using h

/-- `Z = liouvilleVectorField hσ hcompat hK p` is a Liouville vector field for `Ω = dθ`,
i.e., `L_Z Ω = Ω`. -/
theorem isLiouvilleVectorField_liouvilleVectorField
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsLiouvilleVectorField (distSqLeviTwoForm J hK p).1
      (liouvilleVectorField hσ hcompat hK p) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hd : (distSqLeviTwoForm J hK p).1 = mextDeriv (distSqPrimitive J hK p).1 := by
    rw [distSqLeviTwoForm_def, mextDerivₗ_apply]
  rw [hd]
  refine isLiouvilleVectorField_mextDeriv_of_interior_eq
    ((distSqPrimitive J hK p).isSmoothForm.of_le (by simp))
    ((contMDiff_liouvilleVectorField hσ hcompat hK p).mdifferentiable (by simp)) ?_
  rw [← hd]
  exact interior_distSqLeviTwoForm_liouvilleVectorField hσ hcompat hK p

/-- **`Ω^s`-gradient identity.** Pairing `Z` against `J v` via `Ω` recovers the differential of
`r² = distSq p`: `Ω(Z x, J x v) = d(r²)_x(v)`. -/
theorem distSqLeviTwoForm_liouvilleVectorField_J
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    (distSqLeviTwoForm J hK p).eval₂ x (liouvilleVectorField hσ hcompat hK p x) (J x v) =
      mvfderiv I (distSq p) x v := by
  rw [distSqLeviTwoForm_liouvilleVectorField_apply, distSqPrimitive_apply,
    SmoothAlmostComplexStructure.apply_apply, map_neg, neg_neg]

/-- Evaluating `d(r²)` on `Z` gives `Ω(Z, J Z)` and satisfies the quantitative coercivity bound
`4 * ‖Z x‖ ^ 2 ≤ d(r²)_x(Z x)`. -/
theorem mvfderiv_distSq_liouvilleVectorField
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    mvfderiv I (distSq p) x (liouvilleVectorField hσ hcompat hK p x) =
        (distSqLeviTwoForm J hK p).eval₂ x (liouvilleVectorField hσ hcompat hK p x)
          (J x (liouvilleVectorField hσ hcompat hK p x)) ∧
      4 * ‖liouvilleVectorField hσ hcompat hK p x‖ ^ 2 ≤
        mvfderiv I (distSq p) x (liouvilleVectorField hσ hcompat hK p x) := by
  have heq := (distSqLeviTwoForm_liouvilleVectorField_J hσ hcompat hK p x
    (liouvilleVectorField hσ hcompat hK p x)).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  exact distSqLeviTwoForm_ge_four_mul_norm_sq hσ hcompat hK p x
    (liouvilleVectorField hσ hcompat hK p x)

/-- Quantitative gradient-like lower bound `4 * ‖Z x‖ ^ 2 ≤ d(r²)_x(Z x)` for `Z`. -/
theorem four_mul_norm_sq_liouvilleVectorField_le
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    4 * ‖liouvilleVectorField hσ hcompat hK p x‖ ^ 2 ≤
      mvfderiv I (distSq p) x (liouvilleVectorField hσ hcompat hK p x) :=
  (mvfderiv_distSq_liouvilleVectorField hσ hcompat hK p x).2

/-- **Linear Riemannian norm bound on `Z`.** For every `x ∈ M`,
`‖Z x‖ ≤ (1 / 2) * dist p x`. -/
theorem norm_liouvilleVectorField_le
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    ‖liouvilleVectorField hσ hcompat hK p x‖ ≤ (1 / 2 : ℝ) * dist p x := by
  set Zx := liouvilleVectorField hσ hcompat hK p x
  by_cases hZ0 : Zx = 0
  · simp [hZ0, dist_nonneg]
  · have hZpos : 0 < ‖Zx‖ := norm_pos_iff.mpr hZ0
    have hlow : 4 * ‖Zx‖ ^ 2 ≤ mvfderiv I (distSq p) x Zx :=
      four_mul_norm_sq_liouvilleVectorField_le hσ hcompat hK p x
    have hupp : mvfderiv I (distSq p) x Zx ≤ 2 * dist p x * ‖Zx‖ :=
      (le_abs_self _).trans (abs_mvfderiv_distSq_le hK p x Zx)
    have hmul : ‖Zx‖ * (4 * ‖Zx‖) ≤ ‖Zx‖ * (2 * dist p x) := by nlinarith
    have h4 : 4 * ‖Zx‖ ≤ 2 * dist p x := le_of_mul_le_mul_left hmul hZpos
    linarith

/-- **Global flow completeness of `Z`.** Since `‖Z x‖ ≤ (1 / 2) * dist p x` and `M` is complete,
`Z` generates a global flow for all time. -/
theorem isCompleteVectorField_liouvilleVectorField
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsCompleteVectorField (liouvilleVectorField hσ hcompat hK p) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact isCompleteVectorField_of_norm_le_mul_dist
    ((contMDiff_liouvilleVectorField hσ hcompat hK p).of_le (by simp))
    (p := p) (A := 1 / 2) (by norm_num) (norm_liouvilleVectorField_le hσ hcompat hK p)

/-- The Liouville vector field `Z` vanishes at `x` if and only if `x = p`. -/
theorem liouvilleVectorField_eq_zero_iff
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    liouvilleVectorField hσ hcompat hK p x = 0 ↔ x = p := by
  constructor
  · intro h0
    refine (mvfderiv_distSq_eq_zero_iff hK p x).mp ?_
    ext v
    rw [← distSqLeviTwoForm_liouvilleVectorField_J hσ hcompat hK p x v, h0,
      SmoothBundleForm.eval₂_zero_left, zero_apply]
  · rintro rfl
    have hle := norm_liouvilleVectorField_le hσ hcompat hK x x
    rw [dist_self, mul_zero] at hle
    exact norm_le_zero_iff.mp hle

/-- Away from the basepoint `p`, `r²` strictly increases along `Z`: `0 < d(r²)_x(Z x)`. -/
theorem mvfderiv_distSq_liouvilleVectorField_pos
    (hσ : σ.IsClosed)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {x : M} (hx : x ≠ p) :
    0 < mvfderiv I (distSq p) x (liouvilleVectorField hσ hcompat hK p x) := by
  have hZne : liouvilleVectorField hσ hcompat hK p x ≠ 0 :=
    mt (liouvilleVectorField_eq_zero_iff hσ hcompat hK p x).mp hx
  have hpos : 0 < 4 * ‖liouvilleVectorField hσ hcompat hK p x‖ ^ 2 := by positivity
  exact hpos.trans_le (four_mul_norm_sq_liouvilleVectorField_le hσ hcompat hK p x)

end LiouvilleVectorField

end Papers.arxiv_2607_12940
