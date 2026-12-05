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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2607_12940.Moser
public import Papers.arxiv_2607_12940.Weinstein
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Symplectic.Finrank

/-!
# The Symplectic Hadamard Theorem

This module proves Theorem 1.0.2 (`thm:main`, `hadamard_arxiv.tex` L467–470, L655–657) of Dan
Cristofaro-Gardiner's *The symplectic Hadamard question* (`arXiv:2607.12940`, single staged
version), resolving McDuff–Salamon's Symplectic Hadamard Question affirmatively:

> Let `(M, ω, J, g)` be a simply connected symplectic manifold with compatible almost complex
> structure `J` inducing a complete Riemannian metric `g` of nonpositive sectional curvature. Then
> `(M, ω)` is symplectomorphic to `(ℝ^{2n}, ω_std)`.

The proof composes Proposition 2.3.1 (`exists_symplectomorphism_distSqLeviTwoForm`, Moser
deformation from `ω` to the Levi two-form `Ω = -d(dr² ∘ J)`) with Proposition 2.2.1
(`exists_symplectomorphism_distSqLeviTwoForm_std`, global symplectomorphism from `(M, Ω)` to
`(ℝ^{2n}, ω_std)`).

To certify joint intended-domain non-vacuity of the main theorem's hypotheses, the module also
instantiates `symplectic_hadamard` on the flat Euclidean almost Kähler space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` equipped with the standard
symplectic form, product complex structure, and Euclidean Riemannian metric for every `n : ℕ`
(and explicitly for `n = 1`, i.e. flat `ℝ²`).

## Main declarations

* `Papers.arxiv_2607_12940.symplectic_hadamard`: Theorem `thm:main` at fixed dimension
  `Module.finrank ℝ E = 2 * n`.
* `Papers.arxiv_2607_12940.symplectic_hadamard_exists_dim`: existential-dimension version of
  Theorem `thm:main`, deducing `∃ n, Module.finrank ℝ E = 2 * n` directly from the almost complex
  structure `J` without an extra dimension binder.
* `Papers.arxiv_2607_12940.euclStdSymplecticForm`,
  `Papers.arxiv_2607_12940.euclStdAlmostComplex`,
  `Papers.arxiv_2607_12940.euclStd_isSymplectic`,
  `Papers.arxiv_2607_12940.euclStd_compat`,
  `Papers.arxiv_2607_12940.euclStd_sectionalCurvature_nonpos`, and
  `Papers.arxiv_2607_12940.symplectic_hadamard_euclStd_witness`: joint non-vacuity witness
  verifying all hypotheses of `symplectic_hadamard` on flat `(ℝ^{2n}, ω_std, J_std, g_std)`.

## Source correspondence

* Theorem `thm:main` (`hadamard_arxiv.tex` L467–470, proof L655–657): `symplectic_hadamard` and
  `symplectic_hadamard_exists_dim`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold RiemannianGeometry TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2607_12940

/-! ### Theorem `thm:main`: The Symplectic Hadamard Theorem -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Symplectic Hadamard Theorem (fixed dimension `2n`).** Let `(M, σ, J, g)` be a simply
connected symplectic manifold of real dimension `2n` with compatible almost complex structure `J`
inducing a complete Riemannian metric `g(u, v) = σ(u, J v)` of nonpositive sectional curvature.
Then `(M, σ)` is globally symplectomorphic to `(ℝ^{2n}, ω_std)`. -/
theorem symplectic_hadamard
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsSymplectic)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    ∃ Φ : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      SmoothForm.mpullback Φ Φ.contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth = σ := by
  obtain ⟨p⟩ := (inferInstance : PathConnectedSpace M).nonempty
  obtain ⟨Φ₁, hΦ₁⟩ := exists_symplectomorphism_distSqLeviTwoForm hσ.isClosed hcompat hK p
  obtain ⟨Φ₂, hΦ₂⟩ := exists_symplectomorphism_distSqLeviTwoForm_std hσ.isClosed hcompat hK p hn
  refine ⟨Φ₁.trans Φ₂, Subtype.ext ?_⟩
  rw [SmoothForm.coe_mpullback]
  have hcomp : mpullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (⇑Φ₂ ∘ ⇑Φ₁) (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 = σ.1 := by
    rw [mpullback_comp (I := I) (I' := I)
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (Φ₁.contMDiff.mdifferentiable (by simp)) (Φ₂.contMDiff.mdifferentiable (by simp))]
    have h2 : mpullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ⇑Φ₂
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 =
        (distSqLeviTwoForm J hK p).1 := by
      rw [← SmoothForm.coe_mpullback Φ₂ Φ₂.contMDiff]
      exact congrArg Subtype.val hΦ₂
    have h1 : mpullback I I ⇑Φ₁ (distSqLeviTwoForm J hK p).1 = σ.1 := by
      rw [← SmoothForm.coe_mpullback Φ₁ Φ₁.contMDiff]
      exact congrArg Subtype.val hΦ₁
    rw [h2, h1]
  exact hcomp

/-- **Symplectic Hadamard Theorem (existential dimension).** Let `(M, σ, J, g)` be a simply
connected symplectic manifold with compatible almost complex structure `J` inducing a complete
Riemannian metric `g(u, v) = σ(u, J v)` of nonpositive sectional curvature. Then there exists
`n : ℕ` (with `dim ℝ M = 2n`) such that `(M, σ)` is globally symplectomorphic to
`(ℝ^{2n}, ω_std)`. -/
theorem symplectic_hadamard_exists_dim
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.IsSymplectic)
    (hcompat : ∀ (x : M) (u v : TangentSpace I x), ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v))
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0) :
    ∃ (n : ℕ)
      (Φ : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      SmoothForm.mpullback Φ Φ.contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth = σ := by
  obtain ⟨p⟩ := (inferInstance : PathConnectedSpace M).nonempty
  let Jp : AlmostComplexStructure (TangentSpace I p) := J.almostComplexStructureAt p
  have hn : Module.finrank ℝ E = 2 * Jp.complexFinrank :=
    Jp.finrank_real_eq_two_mul_complexFinrank
  obtain ⟨Φ, hΦ⟩ := symplectic_hadamard hσ hcompat hK hn
  exact ⟨Jp.complexFinrank, Φ, hΦ⟩

end MainTheorem

/-! ### Joint Intended-Domain Non-Vacuity Witness on Flat `(ℝ^{2n}, ω_std, J_std, g_std)` -/

section FlatWitness

/-- The `2n`-dimensional Euclidean space `ℝ^n × ℝ^n` endowed with its `ℓ²` inner product
(`WithLp 2`), serving as a concrete complete flat simply connected almost Kähler manifold. -/
abbrev EuclSymp (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The standard symplectic form transported onto `EuclSymp n`. -/
def euclStdLinearSymplecticForm (n : ℕ) : SymplecticForm (EuclSymp n) :=
  (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).transport
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).symm

/-- Pointwise evaluation of `euclStdLinearSymplecticForm n`. -/
@[simp]
theorem euclStdLinearSymplecticForm_apply (n : ℕ) (u v : EuclSymp n) :
    euclStdLinearSymplecticForm n u v =
      ⟪(WithLp.ofLp u).1, (WithLp.ofLp v).2⟫_ℝ -
        ⟪(WithLp.ofLp u).2, (WithLp.ofLp v).1⟫_ℝ := by
  simp [euclStdLinearSymplecticForm]

/-- The standard constant smooth symplectic form on `EuclSymp n`. -/
def euclStdSymplecticForm (n : ℕ) :
    SmoothTwoForm 𝓘(ℝ, EuclSymp n) (EuclSymp n) :=
  (euclStdLinearSymplecticForm n).constSmooth

/-- The standard product almost complex structure `(x, y) ↦ (-y, x)` transported onto
`EuclSymp n`. -/
def euclStdLinearAlmostComplex (n : ℕ) : AlmostComplexStructure (EuclSymp n) where
  toLinearMap :=
    ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
      (AlmostComplexStructure.product (EuclideanSpace ℝ (Fin n))).toLinearMap).comp
      (WithLp.linearEquiv 2 ℝ _).toLinearMap
  square_neg := by
    ext u
    apply (WithLp.linearEquiv 2 ℝ _).injective
    apply Prod.ext <;> simp [AlmostComplexStructure.product]

/-- Pointwise evaluation of `euclStdLinearAlmostComplex n`. -/
@[simp]
theorem euclStdLinearAlmostComplex_apply (n : ℕ) (u : EuclSymp n) :
    WithLp.ofLp (euclStdLinearAlmostComplex n u) = (-(WithLp.ofLp u).2, (WithLp.ofLp u).1) := by
  simp [euclStdLinearAlmostComplex, AlmostComplexStructure.product]

/-- The standard constant smooth almost complex structure on `EuclSymp n`. -/
def euclStdAlmostComplex (n : ℕ) :
    SmoothAlmostComplexStructure 𝓘(ℝ, EuclSymp n) (EuclSymp n) :=
  (euclStdLinearAlmostComplex n).constSmooth

/-- `euclStdSymplecticForm n` is a symplectic form on `EuclSymp n`. -/
theorem euclStd_isSymplectic (n : ℕ) :
    (euclStdSymplecticForm n).IsSymplectic :=
  (euclStdLinearSymplecticForm n).isSymplectic_constSmooth

/-- On `EuclSymp n`, the Euclidean inner product is induced by the standard compatible pair
`(ω_std, J_std)`: `⟪u, v⟫_ℝ = ω_std(u, J_std v)`. -/
theorem euclStd_compat (n : ℕ) (x : EuclSymp n)
    (u v : TangentSpace 𝓘(ℝ, EuclSymp n) x) :
    ⟪u, v⟫_ℝ = (euclStdSymplecticForm n).eval₂ x u (euclStdAlmostComplex n x v) := by
  let u' : EuclSymp n := NormedSpace.fromTangentSpace x u
  let v' : EuclSymp n := NormedSpace.fromTangentSpace x v
  have hJ : NormedSpace.fromTangentSpace x (euclStdAlmostComplex n x v) =
      euclStdLinearAlmostComplex n v' := by
    simp [euclStdAlmostComplex, v']
  have hL : ⟪u, v⟫_ℝ = ⟪u', v'⟫_ℝ := rfl
  have hR : (euclStdSymplecticForm n).eval₂ x u (euclStdAlmostComplex n x v) =
      euclStdLinearSymplecticForm n u' (euclStdLinearAlmostComplex n v') := by
    change (euclStdLinearSymplecticForm n).constSmooth.eval₂ x u (euclStdAlmostComplex n x v) = _
    rw [SymplecticForm.fromTangentSpace_constSmooth_apply, hJ]
  rw [hL, hR, euclStdLinearSymplecticForm_apply, euclStdLinearAlmostComplex_apply,
    WithLp.prod_inner_apply]
  simp only [inner_neg_right, sub_neg_eq_add]

/-- Every sectional curvature of the flat Euclidean metric on `EuclSymp n` vanishes and is hence
nonpositive. -/
theorem euclStd_sectionalCurvature_nonpos (n : ℕ) (x : EuclSymp n)
    (u v : TangentSpace 𝓘(ℝ, EuclSymp n) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclSymp n) (EuclSymp n)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclSymp n)) x u v ≤ 0 := by
  rw [CovariantDerivative.sectionalCurvature_apply,
    curvatureTensor_leviCivitaConnection_model_space x]
  simp

/-- The real dimension of `EuclSymp n` is `2 * n`. -/
theorem finrank_euclSymp (n : ℕ) :
    Module.finrank ℝ (EuclSymp n) = 2 * n := by
  rw [(WithLp.linearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, two_mul]

/-- **Joint intended-domain non-vacuity witness.** For every `n : ℕ` (in particular `n = 1`,
`ℝ²`), the flat Euclidean almost Kähler manifold `(EuclSymp n, ω_std, J_std, g_std)` jointly
satisfies every hypothesis of `symplectic_hadamard` and `symplectic_hadamard_exists_dim`. -/
theorem symplectic_hadamard_euclStd_witness (n : ℕ) :
    ∃ Φ : EuclSymp n ≃ₘ⟮𝓘(ℝ, EuclSymp n),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      SmoothForm.mpullback Φ Φ.contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth =
        euclStdSymplecticForm n :=
  symplectic_hadamard (euclStd_isSymplectic n) (euclStd_compat n)
    (fun x u v _ ↦ euclStd_sectionalCurvature_nonpos n x u v) (finrank_euclSymp n)

end FlatWitness

end Papers.arxiv_2607_12940
