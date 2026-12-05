module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Bayour Benaoumeur,
   Bouzir Habib, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TorseForming.Basic

/-!
# $\mathcal{D}$-Isometric Deformation of Torse-Forming Vector Fields

This module formalizes Section 2.2 of Beldjilali Gherici, Bayour Benaoumeur, and Bouzir Habib,
*Torse-forming vector field with certain deformations* (`arXiv:2602.00112v1`), under standard Lean
axioms. Given a smooth torse-forming vector field `V` on a finite-dimensional Riemannian manifold
`(M, g)` with dual one-form `ω = g.flat V` satisfying `ω_x(V_x) = e^{2 ρ(x)}`, the rank-one covector
deformation `ḡ = g.addFlatSq V hV = g + ω ⊗ ω` preserves `g` along the codimension-one orthogonal
distribution `𝒟 = ker ω` while rescaling the squared norm of `V` to `e^{2ρ} + e^{4ρ}`.

We derive the Levi-Civita connection `∇̄` of `ḡ` in terms of `∇`, `f`, `ω`, `ρ`, and `grad_g ρ`
(Proposition 2.3), specialize `∇̄_X V` along `V`, prove the necessity and sufficiency of
`V(ρ) V - e^{2ρ} grad_g ρ = 0` for `V` to be torse-forming on `(M, ḡ)` (Eq. `\label{Eq245}` and
Theorem 2.4), and provide `IsProperTorseFormingWith` and `V(ρ) = 0` specializations. Concrete
three-dimensional counterexamples and non-vacuity witnesses on `EuclideanSpace ℝ (Fin 3)` are
provided in `Papers.arxiv_2602_00112.DIsometricCounterexamples`.

## Main declarations

- `Papers.arxiv_2602_00112.addFlatSq_inner_self_exp`: squared norm
  `ḡ_x(V_x, V_x) = e^{2ρ} + e^{4ρ}`.
- `Papers.arxiv_2602_00112.addFlatSq_inner_orthogonal`:
  `ḡ_x(u, u) = g_x(u, u)` on `𝒟_x = ker ω_x`.
- `Papers.arxiv_2602_00112.leviCivitaConnection_addFlatSq_apply`: Proposition 2.3 formula for
  `∇̄_u Y(x)`.
- `Papers.arxiv_2602_00112.leviCivitaConnection_addFlatSq_self`: specialization `∇̄_u V(x)`.
- `Papers.arxiv_2602_00112.grad_eq_of_isTorseForming_addFlatSq`: necessity
  `V(ρ) V - e^{2ρ} grad_g ρ = 0` when `V` is torse-forming on `(M, ḡ)`.
- `Papers.arxiv_2602_00112.mvfderiv_eq_exp_neg_two_mul_of_grad_eq`: proportionality
  `dρ_x(u) = e^{-2 ρ(x)} dρ_x(V_x) ω_x(u)` when `V(ρ) V - e^{2ρ} grad_g ρ = 0`.
- `Papers.arxiv_2602_00112.leviCivitaConnection_addFlatSq_self_of_grad_eq`: simplified `∇̄_u V(x)`
  under `V(ρ) V - e^{2ρ} grad_g ρ = 0`.
- `Papers.arxiv_2602_00112.isTorseFormingWith_addFlatSq_of_grad_eq`,
  `Papers.arxiv_2602_00112.isTorseForming_addFlatSq_of_proper_of_grad_eq`: Theorem 2.4, Part 1
  (`V` is torse-forming on `(M, ḡ)`).
- `Papers.arxiv_2602_00112.isConcircularWith_addFlatSq_of_grad_eq`,
  `Papers.arxiv_2602_00112.isConcircularWith_addFlatSq_of_proper_of_grad_eq`,
  `Papers.arxiv_2602_00112.isConcircular_addFlatSq_of_proper_of_grad_eq`: Theorem 2.4, Part 2
  (`V` is concircular on `(M, ḡ)` when `f = ((1 + 2 e^{2ρ}) / (1 + e^{2ρ})) V(ρ)`).
- `Papers.arxiv_2602_00112.isParallelVectorField_addFlatSq_of_grad_eq`: Theorem 2.4, Part 3 (`V`
  is parallel on `(M, ḡ)` when additionally `V(ρ) = 0`).
- `Papers.arxiv_2602_00112.isTorseFormingWith_addFlatSq_of_grad_eq_of_mvfderiv_self_eq_zero`,
  `Papers.arxiv_2602_00112.isTorquedWith_addFlatSq_of_grad_eq_of_mvfderiv_self_eq_zero`:
  specialization when `V(ρ) = 0`.
- `Papers.arxiv_2602_00112.not_isProperTorseFormingWith_of_eq_of_mvfderiv_eq_zero`: formal check
  that `f = ((1 + 2 e^{2ρ}) / (1 + e^{2ρ})) V(ρ)` and `V(ρ) = 0` together force `f = 0`.

## Source correspondence

- `TorseForming_Deformation.tex` (`arXiv:2602.00112v1`), Section 2.2:
  - Eq. `\label{TildeMetric}` and unnumbered norm equations (lines 237–242):
    `addFlatSq_inner_self_exp`, `addFlatSq_inner_orthogonal`.
  - Proposition 2.3: `leviCivitaConnection_addFlatSq_apply`.
  - Eq. `\label{Eq240}`: `leviCivitaConnection_addFlatSq_self` (with the literal coefficient
    refuted in `DIsometricCounterexamples`).
  - Eq. `\label{Eq245}`: `grad_eq_of_isTorseForming_addFlatSq`.
  - Eq. `\label{Eq250}` and Eq. `\label{Eq255}`: `mvfderiv_eq_exp_neg_two_mul_of_grad_eq`,
    `leviCivitaConnection_addFlatSq_self_of_grad_eq`.
  - Theorem 2.4: `isTorseFormingWith_addFlatSq_of_grad_eq`,
    `isTorseForming_addFlatSq_of_proper_of_grad_eq`, `isConcircularWith_addFlatSq_of_grad_eq`,
    `isConcircularWith_addFlatSq_of_proper_of_grad_eq`,
    `isConcircular_addFlatSq_of_proper_of_grad_eq`, `isParallelVectorField_addFlatSq_of_grad_eq`,
    `isTorseFormingWith_addFlatSq_of_grad_eq_of_mvfderiv_self_eq_zero`,
    `isTorquedWith_addFlatSq_of_grad_eq_of_mvfderiv_self_eq_zero` (counterexamples and witnesses
    in `DIsometricCounterexamples`).

## Formalization notes

- In Eq. `\label{Eq240}` (`TorseForming_Deformation.tex:326`, `arXiv:2602.00112v1`), substituting
  `Y = V` into Proposition 2.3 yields a `dρ(X)` contribution both from
  `∇_X V = f X + (dρ(X) - f e^{-2ρ} ω(X)) V` and from the `(1 + e^{2ρ})^{-1}` deformation term,
  so the combined coefficient on `dρ(X)` is `1 + e^{2ρ}/(1 + e^{2ρ}) = (1 + 2 e^{2ρ})/(1 + e^{2ρ})`
  rather than `e^{2ρ}/(1 + e^{2ρ})`. `DIsometricCounterexamples` exhibits a proper torse-forming
  witness on `EuclideanSpace ℝ (Fin 3)` refuting the literal coefficient; Eq. `\label{Eq255}` and
  Theorem 2.4 already use the exact combined coefficient `(1 + 2 e^{2ρ})/(1 + e^{2ρ})`.
- In Theorem 2.4's final remark (`TorseForming_Deformation.tex:350`, `arXiv:2602.00112v1`: "In
  addition, if `V(ρ) = 0` then `V` is parallel on `(M, ḡ)`"), combining
  `f = ((1 + 2 e^{2ρ}) / (1 + e^{2ρ})) V(ρ)` with `V(ρ) = 0` forces `f = 0`
  (`not_isProperTorseFormingWith_of_eq_of_mvfderiv_eq_zero`), so the parallel specialization applies
  to general torse-forming fields (`IsTorseFormingWith`), while proper torse-forming fields with
  `V(ρ) = 0` need not become parallel (witnessed in `DIsometricCounterexamples`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- Squared norm of `V` under the $\mathcal{D}$-isometric deformation
$\bar{g} = g + \omega \otimes \omega$ when $\omega(V) = e^{2\rho}$:
$\bar{g}_x(V_x, V_x) = e^{2\rho(x)} + e^{4\rho(x)}$. -/
theorem addFlatSq_inner_self_exp
    {ρ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x)) (x : M) :
    (g.addFlatSq V hV).inner x (V x) (V x) = Real.exp (2 * ρ x) + Real.exp (4 * ρ x) := by
  rw [g.addFlatSq_inner, ← g.flat_apply V x (V x), hρ x, ← Real.exp_add,
    show 2 * ρ x + 2 * ρ x = 4 * ρ x by ring]

/-- $\mathcal{D}$-isometry property of $\bar{g} = g + \omega \otimes \omega$: for every tangent
vector `u` in the orthogonal distribution $\mathcal{D}_x = \ker \omega_x$,
$\bar{g}_x(u, u) = g_x(u, u)$. -/
theorem addFlatSq_inner_orthogonal
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    {x : M} {u : TangentSpace I x} (hu : u ∈ g.orthogonalDistribution V x) :
    (g.addFlatSq V hV).inner x u u = g.inner x u u :=
  g.addFlatSq_inner_self_of_mem_orthogonalDistribution V hV hu

private theorem addFlatSq_inner_self_left
    {ρ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (x : M) (z : TangentSpace I x) :
    (g.addFlatSq V hV).inner x (V x) z = (1 + Real.exp (2 * ρ x)) * g.flat V x z := by
  rw [g.addFlatSq_inner, hρ x, flat_apply]
  ring

private theorem contMDiff_smul_oneForm
    {c : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hc : ContMDiff I 𝓘(ℝ) ∞ c)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (α x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (c x • α x)) := by
  intro x
  have hx := hα x
  rw [contMDiffAt_section_iff] at hx ⊢
  refine ((hc x).smul hx).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  ext u
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

end BasicProperties

section LeviCivitaDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

private def addFlatSqDiffTensor
    (f ρ : M → ℝ) (V : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (TangentSpace I x) := e.toLinearEquiv.symm.finiteDimensional
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦
            -(g.flat V x w * g.flat V x v) • g.mgradient ρ x +
              (1 + Real.exp (2 * ρ x))⁻¹ •
                ((f x * g.inner x w v + mvfderiv I ρ x w * g.flat V x v +
                    g.flat V x w * mvfderiv I ρ x v +
                    (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
                      (g.flat V x w * g.flat V x v)) • V x)
          map_add' := fun w₁ w₂ ↦ by
            simp only [map_add, add_apply]
            module
          map_smul' := fun r w ↦ by
            simp only [map_smul, smul_apply, RingHom.id_apply, smul_eq_mul]
            module }
      map_add' := fun v₁ v₂ ↦ by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, map_add]
        module
      map_smul' := fun r v ↦ by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, RingHom.id_apply, map_smul, smul_eq_mul]
        module }

private theorem addFlatSqDiffTensor_apply
    (f ρ : M → ℝ) (V : Π x : M, TangentSpace I x) (x : M) (v w : TangentSpace I x) :
    addFlatSqDiffTensor g f ρ V x v w =
      -(g.flat V x w * g.flat V x v) • g.mgradient ρ x +
        (1 + Real.exp (2 * ρ x))⁻¹ •
          ((f x * g.inner x w v + mvfderiv I ρ x w * g.flat V x v +
              g.flat V x w * mvfderiv I ρ x v +
              (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
                (g.flat V x w * g.flat V x v)) • V x) := by
  simp only [addFlatSqDiffTensor, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

private theorem addFlatSqDiffTensor_symm
    (f ρ : M → ℝ) (V : Π x : M, TangentSpace I x) (x : M) (v w : TangentSpace I x) :
    addFlatSqDiffTensor g f ρ V x v w = addFlatSqDiffTensor g f ρ V x w v := by
  simp only [addFlatSqDiffTensor_apply, g.symm x w v]
  congr 1
  · congr 1; ring
  · congr 2; ring

private theorem addFlatSq_inner_mgradient_left
    {ρ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (z : TangentSpace I x) :
    (g.addFlatSq V hV).inner x (g.mgradient ρ x) z =
      mvfderiv I ρ x z + mvfderiv I ρ x (V x) * g.flat V x z := by
  rw [g.addFlatSq_inner, g.inner_mgradient, flat_apply, g.inner_mgradient_right]

private theorem addFlatSq_inner_diffTensor_left
    {f ρ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (x : M) (v u z : TangentSpace I x) :
    (g.addFlatSq V hV).inner x (addFlatSqDiffTensor g f ρ V x v u) z =
      -(g.flat V x u * g.flat V x v) * mvfderiv I ρ x z +
        f x * g.inner x u v * g.flat V x z +
        mvfderiv I ρ x u * g.flat V x v * g.flat V x z +
        g.flat V x u * mvfderiv I ρ x v * g.flat V x z -
        f x * Real.exp (-2 * ρ x) * (g.flat V x u * g.flat V x v) * g.flat V x z := by
  have hpos : 1 + Real.exp (2 * ρ x) ≠ 0 :=
    (add_pos zero_lt_one (Real.exp_pos (2 * ρ x))).ne'
  rw [addFlatSqDiffTensor_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    addFlatSq_inner_mgradient_left g hV, map_smul, smul_apply, smul_eq_mul,
    map_smul, smul_apply, smul_eq_mul, addFlatSq_inner_self_left g hV hρ]
  have hcancel : (1 + Real.exp (2 * ρ x))⁻¹ * ((1 + Real.exp (2 * ρ x)) * g.flat V x z) =
      g.flat V x z := by
    rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  rw [neg_mul]
  calc -(g.flat V x u * g.flat V x v *
          (mvfderiv I ρ x z + mvfderiv I ρ x (V x) * g.flat V x z)) +
        (1 + Real.exp (2 * ρ x))⁻¹ *
          ((f x * g.inner x u v + mvfderiv I ρ x u * g.flat V x v +
              g.flat V x u * mvfderiv I ρ x v +
              (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
                (g.flat V x u * g.flat V x v)) *
            ((1 + Real.exp (2 * ρ x)) * g.flat V x z))
      = -(g.flat V x u * g.flat V x v *
            (mvfderiv I ρ x z + mvfderiv I ρ x (V x) * g.flat V x z)) +
          (f x * g.inner x u v + mvfderiv I ρ x u * g.flat V x v +
            g.flat V x u * mvfderiv I ρ x v +
            (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
              (g.flat V x u * g.flat V x v)) *
          ((1 + Real.exp (2 * ρ x))⁻¹ * ((1 + Real.exp (2 * ρ x)) * g.flat V x z)) := by ring
    _ = -(g.flat V x u * g.flat V x v *
            (mvfderiv I ρ x z + mvfderiv I ρ x (V x) * g.flat V x z)) +
          (f x * g.inner x u v + mvfderiv I ρ x u * g.flat V x v +
            g.flat V x u * mvfderiv I ρ x v +
            (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
              (g.flat V x u * g.flat V x v)) * g.flat V x z := by rw [hcancel]
    _ = -(g.flat V x u * g.flat V x v) * mvfderiv I ρ x z +
          f x * g.inner x u v * g.flat V x z +
          mvfderiv I ρ x u * g.flat V x v * g.flat V x z +
          g.flat V x u * mvfderiv I ρ x v * g.flat V x z -
          f x * Real.exp (-2 * ρ x) * (g.flat V x u * g.flat V x v) * g.flat V x z := by ring

private theorem mvfderiv_flat_apply_of_isTorseFormingWith
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    {X σ : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hσ : MDiffAt (T% σ) x) :
    mvfderiv I (fun y ↦ g.flat V y (σ y)) x (X x) =
      f x * g.inner x (X x) (σ x) +
        (mvfderiv I ρ x (X x) - f x * Real.exp (-2 * ρ x) * g.flat V x (X x)) * g.flat V x (σ x) +
        g.flat V x (g.leviCivitaConnection σ x (X x)) := by
  have hVx : MDiffAt (T% V) x := h.mdifferentiableAt x
  have hfun : (fun y ↦ g.flat V y (σ y)) = (fun y ↦ g.inner y (V y) (σ y)) :=
    funext fun y ↦ g.flat_apply V y (σ y)
  rw [hfun, g.mvfderiv_inner_eq_leviCivitaConnection hX hVx hσ, h.leviCivitaConnection_eq x (X x),
    g.generatingForm_apply_of_isTorseFormingWith h hρ x (X x)]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, flat_apply]

private theorem mvfderiv_addFlatSq_inner_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    {x : M} {X σ τ : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    mvfderiv I (fun y ↦ (g.addFlatSq V hV).inner y (σ y) (τ y)) x (X x) =
      (g.addFlatSq V hV).inner x
        (g.leviCivitaConnection σ x (X x) + addFlatSqDiffTensor g f ρ V x (σ x) (X x)) (τ x) +
      (g.addFlatSq V hV).inner x (σ x)
        (g.leviCivitaConnection τ x (X x) + addFlatSqDiffTensor g f ρ V x (τ x) (X x)) := by
  have hVx : MDiffAt (T% V) x := h.mdifferentiableAt x
  have hdσ : MDiffAt (fun y ↦ g.flat V y (σ y)) x := by
    simpa only [g.flat_apply] using g.mdifferentiableAt_inner hVx hσ
  have hdτ : MDiffAt (fun y ↦ g.flat V y (τ y)) x := by
    simpa only [g.flat_apply] using g.mdifferentiableAt_inner hVx hτ
  have hfun : (fun y ↦ (g.addFlatSq V hV).inner y (σ y) (τ y)) =
      (fun y ↦ g.inner y (σ y) (τ y)) +
        (fun y ↦ g.flat V y (σ y)) * (fun y ↦ g.flat V y (τ y)) := by
    ext y; simp [g.addFlatSq_inner]
  rw [hfun, mvfderiv_add (g.mdifferentiableAt_inner hσ hτ) (hdσ.mul hdτ),
    add_apply, mvfderiv_mul hdσ hdτ, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    g.mvfderiv_inner_eq_leviCivitaConnection hX hσ hτ,
    mvfderiv_flat_apply_of_isTorseFormingWith g h hρ hX hσ,
    mvfderiv_flat_apply_of_isTorseFormingWith g h hρ hX hτ,
    map_add, add_apply, (g.addFlatSq V hV).symm x (σ x), map_add, add_apply,
    addFlatSq_inner_diffTensor_left g hV hρ x (σ x) (X x) (τ x),
    addFlatSq_inner_diffTensor_left g hV hρ x (τ x) (X x) (σ x),
    g.addFlatSq_inner, g.addFlatSq_inner,
    g.symm x (σ x) (g.leviCivitaConnection τ x (X x))]
  ring

/-- **Proposition 2.3.** Levi-Civita connection $\overline{\nabla}$ of
the $\mathcal{D}$-isometric deformation $\bar{g} = g + \omega \otimes \omega$ for a torse-forming
vector field `V` with `(f, θ)` satisfying $\omega(V) = e^{2\rho}$. -/
theorem leviCivitaConnection_addFlatSq_apply
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    (g.addFlatSq V hV).leviCivitaConnection Y x u =
      g.leviCivitaConnection Y x u - (g.flat V x u * g.flat V x (Y x)) • g.mgradient ρ x +
        (1 + Real.exp (2 * ρ x))⁻¹ •
          ((f x * g.inner x u (Y x) + mvfderiv I ρ x u * g.flat V x (Y x) +
              g.flat V x u * mvfderiv I ρ x (Y x) +
              (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
                (g.flat V x u * g.flat V x (Y x))) • V x) := by
  rw [g.leviCivitaConnection_eq_addOneForm_of_symm_of_mvfderiv_inner (g.addFlatSq V hV)
        (addFlatSqDiffTensor g f ρ V) (addFlatSqDiffTensor_symm g f ρ V)
        (fun _ _ _ _ hX hσ hτ ↦ mvfderiv_addFlatSq_inner_eq g hV h hρ hX hσ hτ) hY u,
    addFlatSqDiffTensor_apply]
  module

/-- **Equation `\label{Eq240}` (corrected).** Specializing Proposition 2.3 to `Y = V` yields
$\overline{\nabla}_u V(x)$ in terms of `u`, `V_x`, and
$V(\rho) V - e^{2\rho}\mathrm{grad}\rho$. The combined coefficient on `dρ_x(u)` is
`(1 + 2 e^{2ρ}) / (1 + e^{2ρ})`. -/
theorem leviCivitaConnection_addFlatSq_self
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (x : M) (u : TangentSpace I x) :
    (g.addFlatSq V hV).leviCivitaConnection V x u =
      f x • u +
        (((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u -
            f x * Real.exp (-2 * ρ x) * g.flat V x u) • V x +
        g.flat V x u • (mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x) := by
  have hpos : 1 + Real.exp (2 * ρ x) ≠ 0 :=
    (add_pos zero_lt_one (Real.exp_pos (2 * ρ x))).ne'
  have hexp : Real.exp (-2 * ρ x) * Real.exp (2 * ρ x) = 1 := by
    rw [← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero]
  have hcoeff : (1 : ℝ) + Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x)) =
      (1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x)) := by
    field_simp [hpos]
    ring
  rw [leviCivitaConnection_addFlatSq_apply g hV h hρ (h.mdifferentiableAt x) u,
    h.leviCivitaConnection_eq x u, g.generatingForm_apply_of_isTorseFormingWith h hρ x u,
    g.flat_apply_comm V x u, hρ x]
  have hsc : (1 + Real.exp (2 * ρ x))⁻¹ *
      (f x * g.flat V x u + mvfderiv I ρ x u * Real.exp (2 * ρ x) +
        g.flat V x u * mvfderiv I ρ x (V x) +
        (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
          (g.flat V x u * Real.exp (2 * ρ x))) =
      (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u +
        g.flat V x u * mvfderiv I ρ x (V x) := by
    calc (1 + Real.exp (2 * ρ x))⁻¹ *
          (f x * g.flat V x u + mvfderiv I ρ x u * Real.exp (2 * ρ x) +
            g.flat V x u * mvfderiv I ρ x (V x) +
            (mvfderiv I ρ x (V x) - f x * Real.exp (-2 * ρ x)) *
              (g.flat V x u * Real.exp (2 * ρ x)))
        = (1 + Real.exp (2 * ρ x))⁻¹ *
            (mvfderiv I ρ x u * Real.exp (2 * ρ x) +
              (1 + Real.exp (2 * ρ x)) * (g.flat V x u * mvfderiv I ρ x (V x)) +
              f x * g.flat V x u * (1 - Real.exp (-2 * ρ x) * Real.exp (2 * ρ x))) := by ring
      _ = (1 + Real.exp (2 * ρ x))⁻¹ *
            (mvfderiv I ρ x u * Real.exp (2 * ρ x) +
              (1 + Real.exp (2 * ρ x)) * (g.flat V x u * mvfderiv I ρ x (V x))) := by
            rw [hexp]; ring
      _ = (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u +
            ((1 + Real.exp (2 * ρ x))⁻¹ * (1 + Real.exp (2 * ρ x))) *
              (g.flat V x u * mvfderiv I ρ x (V x)) := by
            rw [div_eq_mul_inv]; ring
      _ = (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u +
            g.flat V x u * mvfderiv I ρ x (V x) := by
            rw [inv_mul_cancel₀ hpos, one_mul]
  rw [smul_smul, hsc, ← hcoeff]
  module

end LeviCivitaDeformation

section Theorem24

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- **Equation `\label{Eq245}` (necessity).** For a torse-forming vector field `V` with
$\omega(V) = e^{2\rho}$ to remain torse-forming on $(M, \bar{g})$, it is necessary that
$V(\rho) V - e^{2\rho}\mathrm{grad}\rho = 0$. -/
theorem grad_eq_of_isTorseForming_addFlatSq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hbar : (g.addFlatSq V hV).IsTorseForming V) :
    ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0 := by
  rw [isTorseForming_iff] at hbar
  obtain ⟨fbar, θbar, hbar'⟩ := hbar
  intro x
  set W : TangentSpace I x :=
    mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x
  have horth : g.inner x (V x) W = 0 := by
    simp only [W, map_sub, map_smul, smul_eq_mul,
      ← g.flat_apply V x (V x), hρ x, g.inner_mgradient_right]
    ring
  have heq := (hbar'.leviCivitaConnection_eq x (V x)).symm.trans
    (leviCivitaConnection_addFlatSq_self g hV h hρ x (V x))
  rw [hρ x] at heq
  set c : ℝ := ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x) -
    f x * Real.exp (-2 * ρ x) * Real.exp (2 * ρ x)
  have hW : Real.exp (2 * ρ x) • W = (fbar x + θbar x (V x) - f x - c) • V x := by
    have h1 : f x • V x + c • V x + Real.exp (2 * ρ x) • W =
        (fbar x + θbar x (V x)) • V x := by
      rw [add_smul]; exact heq.symm
    calc Real.exp (2 * ρ x) • W
        = (f x • V x + c • V x + Real.exp (2 * ρ x) • W) - f x • V x - c • V x := by abel
      _ = (fbar x + θbar x (V x)) • V x - f x • V x - c • V x := by rw [h1]
      _ = (fbar x + θbar x (V x) - f x - c) • V x := by module
  have hinner0 : Real.exp (2 * ρ x) * g.inner x W W = 0 := by
    have hpair := congrArg (fun z ↦ g.inner x z W) hW
    simp only [map_smul, smul_apply, smul_eq_mul, horth, mul_zero] at hpair
    exact hpair
  have hWW : g.inner x W W = 0 :=
    (mul_eq_zero.mp hinner0).resolve_left (Real.exp_pos _).ne'
  by_contra hne
  exact (g.pos x W hne).ne' hWW

/-- **Equation `\label{Eq250}`.** Under $V(\rho) V - e^{2\rho}\mathrm{grad}\rho = 0$, the
differential of $\rho$ is proportional to $\omega = V^\flat$:
`dρ_x(u) = e^{-2 ρ(x)} dρ_x(V_x) ω_x(u)`. -/
theorem mvfderiv_eq_exp_neg_two_mul_of_grad_eq
    {ρ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I ρ x u = Real.exp (-2 * ρ x) * mvfderiv I ρ x (V x) * g.flat V x u := by
  have hexp : Real.exp (-2 * ρ x) * Real.exp (2 * ρ x) = 1 := by
    rw [← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero]
  have hpair := congrArg (fun w ↦ g.inner x w u) (hgrad x)
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, g.inner_mgradient,
    map_zero, zero_apply, sub_eq_zero] at hpair
  calc mvfderiv I ρ x u
      = (Real.exp (-2 * ρ x) * Real.exp (2 * ρ x)) * mvfderiv I ρ x u := by rw [hexp, one_mul]
    _ = Real.exp (-2 * ρ x) * (Real.exp (2 * ρ x) * mvfderiv I ρ x u) := by ring
    _ = Real.exp (-2 * ρ x) * (mvfderiv I ρ x (V x) * g.inner x (V x) u) := by rw [← hpair]
    _ = Real.exp (-2 * ρ x) * mvfderiv I ρ x (V x) * g.flat V x u := by rw [flat_apply]; ring

/-- **Equation `\label{Eq255}`.** Reduced formula for $\overline{\nabla}_u V(x)$ under the
gradient alignment condition $V(\rho) V - e^{2\rho}\mathrm{grad}\rho = 0$. -/
theorem leviCivitaConnection_addFlatSq_self_of_grad_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (x : M) (u : TangentSpace I x) :
    (g.addFlatSq V hV).leviCivitaConnection V x u =
      f x • u +
        (Real.exp (-2 * ρ x) *
            (((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x) -
              f x) * g.flat V x u) • V x := by
  rw [leviCivitaConnection_addFlatSq_self g hV h hρ x u, hgrad x, smul_zero, add_zero,
    mvfderiv_eq_exp_neg_two_mul_of_grad_eq g hgrad x u]
  congr 2
  ring

/-- **Theorem 2.4, Part 1.** If `V` is torse-forming with `(f, θ)` on `(M, g)`,
$\omega(V) = e^{2\rho}$, and $V(\rho) V - e^{2\rho}\mathrm{grad}\rho = 0$, then `V` is
torse-forming on $(M, \bar{g})$ with conformal scalar `f` and generating one-form
$\bar{\theta}_x = e^{-2\rho(x)}\bigl(\frac{1 + 2e^{2\rho(x)}}{1 + e^{2\rho(x)}} V(\rho)(x) -
f(x)\bigr)\omega_x$. -/
theorem isTorseFormingWith_addFlatSq_of_grad_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0) :
    (g.addFlatSq V hV).IsTorseFormingWith f
      (fun x ↦
        (Real.exp (-2 * ρ x) *
          (((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x) -
            f x)) • g.flat V x) V := by
  rw [isTorseFormingWith_iff]
  have hρ_smooth : ContMDiff I 𝓘(ℝ) ∞ ρ := g.contMDiff_of_flat_self_eq_exp_two_mul hV hρ
  have hexp_pos : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * ρ x)) :=
    Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (2 : ℝ))).mul hρ_smooth)
  have hexp_neg : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * ρ x)) :=
    Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (-2 : ℝ))).mul hρ_smooth)
  have hinv : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (1 + Real.exp (2 * ρ x))⁻¹) :=
    (contMDiff_const.add hexp_pos).inv₀
      fun x ↦ (add_pos zero_lt_one (Real.exp_pos (2 * ρ x))).ne'
  have hratio : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ (1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) := by
    have hprod :=
      ((contMDiff_const (c := (1 : ℝ))).add ((contMDiff_const (c := (2 : ℝ))).mul hexp_pos)).mul
        hinv
    refine hprod.congr fun x ↦ ?_
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [div_eq_mul_inv]
  have hVρ_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I ρ x (V x)) :=
    (g.contMDiff_inner hV (g.contMDiff_mgradient hρ_smooth)).congr
      fun x ↦ (g.inner_mgradient_right ρ x (V x)).symm
  have hc : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ Real.exp (-2 * ρ x) *
        (((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x) -
          f x)) :=
    hexp_neg.mul ((hratio.mul hVρ_smooth).sub h.contMDiff_scalar)
  refine ⟨hV, h.contMDiff_scalar, contMDiff_smul_oneForm hc (g.contMDiff_flat hV), fun x u ↦ ?_⟩
  rw [leviCivitaConnection_addFlatSq_self_of_grad_eq g hV h hρ hgrad x u, smul_apply, smul_eq_mul]

/-- **Theorem 2.4, Part 1 (`IsProperTorseFormingWith` form).** If `V` is proper torse-forming
with `(f, θ)` on `(M, g)`, $\omega(V) = e^{2\rho}$, and
$V(\rho) V - e^{2\rho}\mathrm{grad}\rho = 0$, then `V` is torse-forming on $(M, \bar{g})$. -/
theorem isTorseForming_addFlatSq_of_proper_of_grad_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0) :
    (g.addFlatSq V hV).IsTorseForming V :=
  (isTorseFormingWith_addFlatSq_of_grad_eq g hV hp.isTorseFormingWith hρ hgrad).isTorseForming

/-- **Theorem 2.4, Part 2.** Under the hypotheses of Part 1, if additionally
$f = \frac{1 + 2e^{2\rho}}{1 + e^{2\rho}} V(\rho)$, then `V` is concircular with factor `f` on
$(M, \bar{g})$. -/
theorem isConcircularWith_addFlatSq_of_grad_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (hf : ∀ x : M,
      f x = ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)) :
    (g.addFlatSq V hV).IsConcircularWith f V := by
  rw [(g.addFlatSq V hV).isConcircularWith_def]
  have htf := isTorseFormingWith_addFlatSq_of_grad_eq g hV h hρ hgrad
  refine ((g.addFlatSq V hV).isTorseFormingWith_congr_scalar_form (fun _ ↦ rfl) fun x u ↦ ?_).mp htf
  simp [hf x]

/-- **Theorem 2.4, Part 2 (`IsProperTorseFormingWith` form).** Under the hypotheses of Part 1 for
a proper torse-forming field `V`, if additionally
$f = \frac{1 + 2e^{2\rho}}{1 + e^{2\rho}} V(\rho)$, then `V` is concircular with factor `f` on
$(M, \bar{g})$. -/
theorem isConcircularWith_addFlatSq_of_proper_of_grad_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (hf : ∀ x : M,
      f x = ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)) :
    (g.addFlatSq V hV).IsConcircularWith f V :=
  isConcircularWith_addFlatSq_of_grad_eq g hV hp.isTorseFormingWith hρ hgrad hf

/-- Existential form of Theorem 2.4, Part 2 for a proper torse-forming vector field `V`. -/
theorem isConcircular_addFlatSq_of_proper_of_grad_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (hf : ∀ x : M,
      f x = ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)) :
    (g.addFlatSq V hV).IsConcircular V := by
  rw [(g.addFlatSq V hV).isConcircular_iff]
  exact ⟨f, isConcircularWith_addFlatSq_of_proper_of_grad_eq g hV hp hρ hgrad hf⟩

/-- **Theorem 2.4, Part 3.** Under the hypotheses of Part 2, if additionally $V(\rho) = 0$, then
`V` is parallel on $(M, \bar{g})$. -/
theorem isParallelVectorField_addFlatSq_of_grad_eq
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (hf : ∀ x : M,
      f x = ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x))
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0) :
    (g.addFlatSq V hV).IsParallelVectorField V := by
  rw [(g.addFlatSq V hV).isParallelVectorField_def]
  have hconc := isConcircularWith_addFlatSq_of_grad_eq g hV h hρ hgrad hf
  rw [(g.addFlatSq V hV).isConcircularWith_def] at hconc
  refine ((g.addFlatSq V hV).isTorseFormingWith_congr_scalar_form
    (fun x ↦ by simp [hf x, hVρ x]) (fun _ _ ↦ rfl)).mp hconc

/-- Specialization of Theorem 2.4, Part 1 when $V(\rho) = 0$: `V` is torse-forming on
$(M, \bar{g})$ with `(f, fun x ↦ (-f x * Real.exp (-2 * ρ x)) • g.flat V x)`. -/
theorem isTorseFormingWith_addFlatSq_of_grad_eq_of_mvfderiv_self_eq_zero
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0) :
    (g.addFlatSq V hV).IsTorseFormingWith f
      (fun x ↦ (-f x * Real.exp (-2 * ρ x)) • g.flat V x) V := by
  have htf := isTorseFormingWith_addFlatSq_of_grad_eq g hV h hρ hgrad
  refine ((g.addFlatSq V hV).isTorseFormingWith_congr_scalar_form (fun _ ↦ rfl) fun x u ↦ ?_).mp htf
  rw [hVρ x]
  simp [mul_comm]

/-- Under $V(\rho) V - e^{2\rho}\mathrm{grad}\rho = 0$ and $V(\rho) = 0$, `V` is torqued on
$(M, \bar{g})$ with `(f, fun x ↦ (-f x * Real.exp (-2 * ρ x)) • g.flat V x)` when `f = 0`
(since evaluating the generating form on `V` gives `-f x`). -/
theorem isTorquedWith_addFlatSq_of_grad_eq_of_mvfderiv_self_eq_zero
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, mvfderiv I ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0)
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0)
    (hf0 : ∀ x : M, f x = 0) :
    (g.addFlatSq V hV).IsTorquedWith f
      (fun x ↦ (-f x * Real.exp (-2 * ρ x)) • g.flat V x) V := by
  rw [(g.addFlatSq V hV).isTorquedWith_iff]
  refine ⟨isTorseFormingWith_addFlatSq_of_grad_eq_of_mvfderiv_self_eq_zero g hV h hρ hgrad hVρ,
    fun x ↦ ?_⟩
  simp [hf0 x]

/-- **Formalization note for Theorem 2.4.** Assuming both
$f = \frac{1 + 2e^{2\rho}}{1 + e^{2\rho}} V(\rho)$ and $V(\rho) = 0$ forces $f = 0$, which rules
out proper torse-forming fields (`f ≠ 0`). -/
theorem not_isProperTorseFormingWith_of_eq_of_mvfderiv_eq_zero
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x}
    (hf : ∀ x : M,
      f x = ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x))
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0) :
    ¬ g.IsProperTorseFormingWith f θ V := by
  intro hp
  have hf0 : f = 0 := funext fun x ↦ by simp [hf x, hVρ x]
  exact hp.scalar_ne_zero hf0

end Theorem24

end Papers.arxiv_2602_00112
