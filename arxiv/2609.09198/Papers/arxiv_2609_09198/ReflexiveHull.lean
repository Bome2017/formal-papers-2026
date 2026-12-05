module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import Papers.arxiv_2609_09198.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Reflexive Hulls, Matrix Exponentials, and the Normalizer Lemma

Formalization of Section 2.1 of Zeyu Hao and Liangyun Chen,
*Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J. Math., 2026):
conjugation invariance of the algebraic reflexive hull (Bračič), the adjoint exponential formula
$e^{tX} Y e^{-tX} = e^{t\,\mathrm{ad}_X}(Y)$ and its derivative at $t = 0$ (Hall), and the key
normalizer inclusion $N(E) \subseteq N(\mathrm{Ref}_a(E))$ for every linear subspace
$E \subseteq \mathrm{End}_{\mathbb{C}}(V)$ of a finite-dimensional complex vector space $V$.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.linearEquiv_conj_mem_reflexiveHull_iff`
- `Papers.arxiv_2609_09198.conj_reflexiveHull_subset`
- `Papers.arxiv_2609_09198.conj_reflexiveHull_eq`
- `Papers.arxiv_2609_09198.adCLM`
- `Papers.arxiv_2609_09198.exp_conj_eq_exp_ad`
- `Papers.arxiv_2609_09198.endCLM_exp_conj_eq_exp_ad`
- `Papers.arxiv_2609_09198.hasDerivAt_exp_conj_zero`
- `Papers.arxiv_2609_09198.deriv_exp_conj_zero`
- `Papers.arxiv_2609_09198.deriv_endCLM_exp_conj_zero`
- `Papers.arxiv_2609_09198.endNormalizer_le_endNormalizer_reflexiveHull_normed`
- `Papers.arxiv_2609_09198.endNormalizer_le_endNormalizer_reflexiveHull`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Lemma — `conj_reflexiveHull_subset`, `conj_reflexiveHull_eq`,
    `linearEquiv_conj_mem_reflexiveHull_iff`
  - Lemma — `exp_conj_eq_exp_ad`, `endCLM_exp_conj_eq_exp_ad`
  - Lemma — `hasDerivAt_exp_conj_zero`, `deriv_exp_conj_zero`,
    `deriv_endCLM_exp_conj_zero`
  - Lemma — `endNormalizer_le_endNormalizer_reflexiveHull_normed`,
    `endNormalizer_le_endNormalizer_reflexiveHull`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Conjugation invariance of the algebraic reflexive hull -/

section ConjugationInvariance

/-- Transport of membership in the algebraic reflexive hull along conjugation by a linear
equivalence `e : V ≃ₗ[R] W`. -/
theorem linearEquiv_conj_mem_reflexiveHull_iff {R V W : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (e : V ≃ₗ[R] W) (E : Set (Module.End R V)) (f : Module.End R V) :
    e.conj f ∈ reflexiveHull (e.conj '' E) ↔ f ∈ reflexiveHull E := by
  simp only [mem_reflexiveHull_iff, Set.mem_image]
  constructor
  · intro hf v
    obtain ⟨h', ⟨h, hh, rfl⟩, hEq⟩ := hf (e v)
    refine ⟨h, hh, ?_⟩
    apply e.injective
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] using hEq
  · intro hf w
    obtain ⟨h, hh, hEq⟩ := hf (e.symm w)
    refine ⟨e.conj h, ⟨h, hh, rfl⟩, ?_⟩
    simp only [LinearEquiv.conj_apply_apply, hEq]

/-- If an invertible linear transformation `g : V ≃ₗ[R] V` satisfies $g E g^{-1} \subseteq E$,
then $g \mathrm{Ref}_a(E) g^{-1} \subseteq \mathrm{Ref}_a(E)$. -/
theorem conj_reflexiveHull_subset {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {E : Set (Module.End R V)} (g : V ≃ₗ[R] V)
    (hg : ∀ h ∈ E, g.conj h ∈ E) :
    ∀ f ∈ reflexiveHull E, g.conj f ∈ reflexiveHull E := by
  intro f hf
  have hsub : g.conj '' E ⊆ E := by
    rintro _ ⟨h, hh, rfl⟩
    exact hg h hh
  exact reflexiveHull_mono hsub ((linearEquiv_conj_mem_reflexiveHull_iff g E f).mpr hf)

/-- If $g E g^{-1} = E$ for `g : V ≃ₗ[R] V`, then
$g \mathrm{Ref}_a(E) g^{-1} = \mathrm{Ref}_a(E)$. -/
theorem conj_reflexiveHull_eq {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {E : Set (Module.End R V)} (g : V ≃ₗ[R] V) (hg : g.conj '' E = E) :
    g.conj '' reflexiveHull E = reflexiveHull E := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [← hg]
    exact (linearEquiv_conj_mem_reflexiveHull_iff g E f).mpr hf
  · intro hf'
    refine ⟨g.symm.conj f', ?_, g.conj_conj_symm f'⟩
    rw [← linearEquiv_conj_mem_reflexiveHull_iff g E (g.symm.conj f'), hg, g.conj_conj_symm]
    exact hf'

end ConjugationInvariance

/-! ### 2. Adjoint continuous linear operator and exponential conjugation -/

section ExponentialAdjoint

/-- The continuous adjoint operator $\mathrm{ad}_X(Y) = XY - YX$ on a complex normed algebra. -/
noncomputable def adCLM {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (X : 𝔸) : 𝔸 →L[ℂ] 𝔸 :=
  ContinuousLinearMap.mul ℂ 𝔸 X - (ContinuousLinearMap.mul ℂ 𝔸).flip X

/-- Definitional unfolding of `adCLM`. -/
theorem adCLM_def {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (X : 𝔸) :
    adCLM X = ContinuousLinearMap.mul ℂ 𝔸 X - (ContinuousLinearMap.mul ℂ 𝔸).flip X :=
  (rfl)

/-- Pointwise evaluation of `adCLM`. -/
@[simp, grind =]
theorem adCLM_apply {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (X Y : 𝔸) :
    adCLM X Y = X * Y - Y * X := by
  simp [adCLM]

private theorem exp_add_of_commute_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {x y : 𝔸} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)

private theorem hasDerivAt_exp_neg_smul_const {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) (u : ℂ) :
    HasDerivAt (fun t : ℂ ↦ NormedSpace.exp ((-t) • X))
      (NormedSpace.exp ((-u) • X) * (-X)) u := by
  have hfun : (fun t : ℂ ↦ NormedSpace.exp ((-t) • X)) =
      (fun t : ℂ ↦ NormedSpace.exp (t • (-X))) := by
    funext t
    rw [neg_smul, smul_neg]
  rw [hfun, neg_smul, ← smul_neg]
  exact hasDerivAt_exp_smul_const (-X) u

private theorem hasDerivAt_exp_conj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (X Y : 𝔸) (u : ℂ) :
    HasDerivAt (fun t : ℂ ↦ NormedSpace.exp (t • X) * Y * NormedSpace.exp ((-t) • X))
      (adCLM X (NormedSpace.exp (u • X) * Y * NormedSpace.exp ((-u) • X))) u := by
  have h1 : HasDerivAt (fun t : ℂ ↦ NormedSpace.exp (t • X) * Y)
      (X * NormedSpace.exp (u • X) * Y) u :=
    (hasDerivAt_exp_smul_const' X u).mul_const Y
  have h2 : HasDerivAt (fun t : ℂ ↦ NormedSpace.exp ((-t) • X))
      (NormedSpace.exp ((-u) • X) * (-X)) u :=
    hasDerivAt_exp_neg_smul_const X u
  convert h1.mul h2 using 1
  simp only [adCLM_apply, mul_neg, mul_assoc, sub_eq_add_neg]

/-- Exponential conjugation formula $e^{tX} Y e^{-tX} = e^{t\,\mathrm{ad}_X}(Y)$ in any complete
complex normed algebra. -/
theorem exp_conj_eq_exp_ad {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (X Y : 𝔸) (t : ℂ) :
    NormedSpace.exp (t • X) * Y * NormedSpace.exp ((-t) • X) =
      NormedSpace.exp (t • adCLM X) Y := by
  let h : ℂ → 𝔸 := fun u ↦ NormedSpace.exp (u • X) * Y * NormedSpace.exp ((-u) • X)
  let F : ℂ → 𝔸 →L[ℂ] 𝔸 := fun u ↦ NormedSpace.exp ((-u) • adCLM X)
  let g : ℂ → 𝔸 := fun u ↦ F u (h u)
  have hg_deriv : ∀ u : ℂ, HasDerivAt g 0 u := by
    intro u
    have hF : HasDerivAt F (F u * (-adCLM X)) u := hasDerivAt_exp_neg_smul_const (adCLM X) u
    have hh : HasDerivAt h (adCLM X (h u)) u := hasDerivAt_exp_conj X Y u
    convert hF.clm_apply hh using 1
    symm
    change (F u) (-(adCLM X (h u))) + (F u) (adCLM X (h u)) = 0
    rw [map_neg, neg_add_cancel]
  have hg_diff : Differentiable ℂ g := fun u ↦ (hg_deriv u).differentiableAt
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero hg_diff (fun u ↦ (hg_deriv u).deriv) t 0
  have hg0 : g 0 = Y := by
    simp [g, F, h, NormedSpace.exp_zero]
  have hgt : NormedSpace.exp ((-t) • adCLM X) (h t) = Y := hg_const.trans hg0
  have hmul : NormedSpace.exp (t • adCLM X) * NormedSpace.exp ((-t) • adCLM X) = 1 := by
    rw [neg_smul, ← exp_add_of_commute_complex (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  calc
    h t = (1 : 𝔸 →L[ℂ] 𝔸) (h t) := rfl
    _ = (NormedSpace.exp (t • adCLM X) * NormedSpace.exp ((-t) • adCLM X)) (h t) := by
      rw [hmul]
    _ = NormedSpace.exp (t • adCLM X) (NormedSpace.exp ((-t) • adCLM X) (h t)) := rfl
    _ = NormedSpace.exp (t • adCLM X) Y := by rw [hgt]

/-- Exponential conjugation formula $e^{tX} Y e^{-tX} = e^{t\,\mathrm{ad}_X}(Y)$ for continuous
endomorphisms of a finite-dimensional complex normed space. -/
theorem endCLM_exp_conj_eq_exp_ad {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (X Y : V →L[ℂ] V) (t : ℂ) :
    NormedSpace.exp (t • X) * Y * NormedSpace.exp ((-t) • X) =
      NormedSpace.exp (t • adCLM X) Y := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact exp_conj_eq_exp_ad X Y t

/-- Derivative of $t \mapsto e^{tX} T e^{-tX}$ at $t = 0$ is $[X, T] = XT - TX$. -/
theorem hasDerivAt_exp_conj_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (X T : 𝔸) :
    HasDerivAt (fun t : ℂ ↦ NormedSpace.exp (t • X) * T * NormedSpace.exp ((-t) • X))
      (X * T - T * X) 0 := by
  have h := hasDerivAt_exp_conj X T 0
  simpa only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, adCLM_apply] using h

/-- Value of the derivative $\left.\frac{d}{dt}\right|_{t=0} e^{tX} T e^{-tX} = XT - TX$ in any
complete complex normed algebra. -/
theorem deriv_exp_conj_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (X T : 𝔸) :
    deriv (fun t : ℂ ↦ NormedSpace.exp (t • X) * T * NormedSpace.exp ((-t) • X)) 0 =
      X * T - T * X :=
  (hasDerivAt_exp_conj_zero X T).deriv

/-- Value of the derivative $\left.\frac{d}{dt}\right|_{t=0} e^{tX} T e^{-tX} = XT - TX$ for
continuous endomorphisms of a finite-dimensional complex normed space. -/
theorem deriv_endCLM_exp_conj_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (X T : V →L[ℂ] V) :
    deriv (fun t : ℂ ↦ NormedSpace.exp (t • X) * T * NormedSpace.exp ((-t) • X)) 0 =
      X * T - T * X := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact deriv_exp_conj_zero X T

end ExponentialAdjoint

/-! ### 3. Key normalizer lemma for algebraic reflexive hulls -/

section NormalizerLemma

private theorem pow_mem_of_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (A : E →L[ℂ] E) (hA : ∀ x ∈ S, A x ∈ S) :
    ∀ (k : ℕ) (x : E), x ∈ S → (A ^ k) x ∈ S
  | 0, _, hx => hx
  | k + 1, x, hx => by
    rw [pow_succ']
    exact hA _ (pow_mem_of_mapsTo S A hA k x hx)

private theorem exp_apply_mem_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (S : Submodule ℂ E) (hS : IsClosed (S : Set E)) (A : E →L[ℂ] E)
    (hA : ∀ x ∈ S, A x ∈ S) {x : E} (hx : x ∈ S) :
    NormedSpace.exp A x ∈ S := by
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • A ^ k) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hsum_x :
      HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • A ^ k) x) (NormedSpace.exp A x) :=
    hsum.map (ContinuousLinearMap.apply ℂ E x) (ContinuousLinearMap.apply ℂ E x).continuous
  refine hS.mem_of_tendsto hsum_x.tendsto_sum_nat ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  refine S.sum_mem fun k _ ↦ ?_
  change (k.factorial : ℂ)⁻¹ • (A ^ k) x ∈ S
  exact S.smul_mem _ (pow_mem_of_mapsTo S A hA k x hx)

private noncomputable def expLinearEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (X : V →L[ℂ] V) : V ≃ₗ[ℂ] V where
  toFun := ⇑(NormedSpace.exp X)
  map_add' := map_add (NormedSpace.exp X)
  map_smul' := map_smul (NormedSpace.exp X)
  invFun := ⇑(NormedSpace.exp (-X))
  left_inv v := by
    have hmul : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
      rw [← exp_add_of_commute_complex (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero]
    change (NormedSpace.exp (-X) * NormedSpace.exp X) v = v
    rw [hmul]
    rfl
  right_inv v := by
    have hmul : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
      rw [← exp_add_of_commute_complex (Commute.neg_right rfl), add_neg_cancel,
        NormedSpace.exp_zero]
    change (NormedSpace.exp X * NormedSpace.exp (-X)) v = v
    rw [hmul]
    rfl

/-- Normed finite-dimensional form of the normalizer inclusion: if $V$ is a finite-dimensional
complex normed space and $E \subseteq \mathrm{End}_{\mathbb{C}}(V)$ is a linear subspace, then
$N(E) \subseteq N(\mathrm{Ref}_a(E))$. -/
theorem endNormalizer_le_endNormalizer_reflexiveHull_normed {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (E : Submodule ℂ (Module.End ℂ V)) :
    endNormalizer E ≤ endNormalizer (reflexiveHullSubmodule E) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let φ : Module.End ℂ V ≃ₐ[ℂ] (V →L[ℂ] V) := Module.End.toContinuousLinearMap V
  let E' : Submodule ℂ (V →L[ℂ] V) := E.map φ.toLinearMap
  let Ref' : Submodule ℂ (V →L[ℂ] V) := (reflexiveHullSubmodule E).map φ.toLinearMap
  intro f hf
  rw [mem_endNormalizer_iff] at hf ⊢
  intro m hm
  have had : ∀ g' ∈ E', adCLM (φ f) g' ∈ E' := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨⁅f, g⁆, hf g hg, ?_⟩
    change φ (f * g - g * f) = φ f * φ g - φ g * φ f
    rw [map_sub, map_mul, map_mul]
  have hE'_closed : IsClosed (E' : Set (V →L[ℂ] V)) := Submodule.isClosed_of_finiteDimensional E'
  have hRef'_closed : IsClosed (Ref' : Set (V →L[ℂ] V)) :=
    Submodule.isClosed_of_finiteDimensional Ref'
  have hconj_mem : ∀ t : ℂ,
      NormedSpace.exp (t • φ f) * φ m * NormedSpace.exp ((-t) • φ f) ∈ Ref' := by
    intro t
    let gt : V ≃ₗ[ℂ] V := expLinearEquiv (t • φ f)
    have hgt_conj : ∀ h : Module.End ℂ V,
        φ (gt.conj h) = NormedSpace.exp (t • φ f) * φ h * NormedSpace.exp ((-t) • φ f) := by
      intro h
      ext v
      have h1 : (φ (gt.conj h)) v = gt (h (gt.symm v)) := by
        change (gt.conj h) v = gt (h (gt.symm v))
        exact LinearEquiv.conj_apply_apply gt h v
      rw [h1]
      change NormedSpace.exp (t • φ f) (h (NormedSpace.exp (-(t • φ f)) v)) =
        NormedSpace.exp (t • φ f) (φ h (NormedSpace.exp ((-t) • φ f) v))
      rw [neg_smul]
      rfl
    have hgt_E : ∀ h ∈ E, gt.conj h ∈ E := by
      intro h hh
      have hsmul_ad : ∀ g' ∈ E', (t • adCLM (φ f)) g' ∈ E' := fun g' hg' ↦
        E'.smul_mem t (had g' hg')
      have hexp : NormedSpace.exp (t • adCLM (φ f)) (φ h) ∈ E' :=
        exp_apply_mem_of_isClosed E' hE'_closed (t • adCLM (φ f)) hsmul_ad ⟨h, hh, rfl⟩
      rw [← exp_conj_eq_exp_ad (φ f) (φ h) t, ← hgt_conj h] at hexp
      obtain ⟨h₀, hh₀, hEq⟩ := hexp
      exact φ.injective hEq ▸ hh₀
    have hm_hull : m ∈ reflexiveHull (E : Set (Module.End ℂ V)) := by
      rwa [← reflexiveHullSubmodule_def, SetLike.mem_coe]
    have hgt_m : gt.conj m ∈ reflexiveHullSubmodule E := by
      rw [← SetLike.mem_coe, reflexiveHullSubmodule_def]
      exact conj_reflexiveHull_subset gt hgt_E m hm_hull
    rw [← hgt_conj m]
    exact ⟨gt.conj m, hgt_m, rfl⟩
  let γ : ℂ → V →L[ℂ] V :=
    fun t ↦ NormedSpace.exp (t • φ f) * φ m * NormedSpace.exp ((-t) • φ f)
  have hderiv : HasDerivAt γ (φ f * φ m - φ m * φ f) 0 :=
    hasDerivAt_exp_conj_zero (φ f) (φ m)
  have htend :
      Filter.Tendsto (fun t : ℂ ↦ t⁻¹ • (γ t - γ 0)) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
        (nhds (φ f * φ m - φ m * φ f)) := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hslope_mem : ∀ t : ℂ, t⁻¹ • (γ t - γ 0) ∈ Ref' := by
    intro t
    exact Ref'.smul_mem t⁻¹ (Ref'.sub_mem (hconj_mem t) (hconj_mem 0))
  have hlie_mem : φ f * φ m - φ m * φ f ∈ Ref' :=
    hRef'_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hslope_mem)
  obtain ⟨r, hr, hEq⟩ := hlie_mem
  have hlie_eq : φ ⁅f, m⁆ = φ r := by
    change φ (f * m - m * f) = φ r
    rw [map_sub, map_mul, map_mul]
    exact hEq.symm
  exact φ.injective hlie_eq ▸ hr

/-- Key normalizer lemma: for any linear subspace $E \subseteq \mathrm{End}_{\mathbb{C}}(V)$ of a
finite-dimensional complex vector space $V$, its normalizer satisfies
$N(E) \subseteq N(\mathrm{Ref}_a(E))$. -/
theorem endNormalizer_le_endNormalizer_reflexiveHull {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E : Submodule ℂ (Module.End ℂ V)) :
    endNormalizer E ≤ endNormalizer (reflexiveHullSubmodule E) := by
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let E₁ : Submodule ℂ (Module.End ℂ (Fin (Module.finrank ℂ V) → ℂ)) :=
    E.map e.conj.toLinearMap
  have hE₁ : (E₁ : Set _) = e.conj '' (E : Set _) := by
    ext x
    simp [E₁]
  have hconj_lie : ∀ a b : Module.End ℂ V, e.conj ⁅a, b⁆ = ⁅e.conj a, e.conj b⁆ := by
    intro a b
    refine LinearMap.ext fun w ↦ ?_
    change e ((a * b - b * a) (e.symm w)) =
      (e.conj a * e.conj b - e.conj b * e.conj a) w
    simp [LinearEquiv.conj_apply_apply]
  intro f hf
  rw [mem_endNormalizer_iff] at hf ⊢
  intro m hm
  have hf₁ : e.conj f ∈ endNormalizer E₁ := by
    rw [mem_endNormalizer_iff]
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨⁅f, g⁆, hf g hg, hconj_lie f g⟩
  have hm_hull : m ∈ reflexiveHull (E : Set (Module.End ℂ V)) := by
    rwa [← reflexiveHullSubmodule_def, SetLike.mem_coe]
  have hm₁ : e.conj m ∈ reflexiveHullSubmodule E₁ := by
    rw [← SetLike.mem_coe, reflexiveHullSubmodule_def, hE₁]
    exact (linearEquiv_conj_mem_reflexiveHull_iff e (E : Set _) m).mpr hm_hull
  have hres : ⁅e.conj f, e.conj m⁆ ∈ reflexiveHullSubmodule E₁ :=
    mem_endNormalizer_iff.mp
      (endNormalizer_le_endNormalizer_reflexiveHull_normed E₁ hf₁) (e.conj m) hm₁
  rw [← hconj_lie f m, ← SetLike.mem_coe, reflexiveHullSubmodule_def, hE₁,
    linearEquiv_conj_mem_reflexiveHull_iff] at hres
  rwa [← SetLike.mem_coe, reflexiveHullSubmodule_def]

end NormalizerLemma

end Papers.arxiv_2609_09198
