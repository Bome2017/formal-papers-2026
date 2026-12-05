module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
public import Papers.arxiv_2602_19924.DensityRM
public import Papers.arxiv_2602_19924.DensityPRFHelpers
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local Graph Reduction, Power Series, and Sublemma 4.3

This module formalizes the local reduction and Hessian determinant lemmas of Section 4.2 (Part 2)
of C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha, *Recovery problem of parametrizations from
Legendre data* (`arXiv:2602.19924`):

* **Coordinate reduction (`coordSwap`, `projInit`, `localProjInverse`)**: swapping a non-vanishing
  minor index to the last coordinate and applying the analytic inverse function theorem to the
  projection onto the first `n` coordinates;
* **Quadratic perturbation and `sublemma_powerseries`**: constructing `quadPerturb f x₀ c` and the
  sheared local graph parametrization `tildeF f x₀ c`, proving analyticity at `0` and vanishing of
  the last coordinate's value and gradient at `0`;
* **Sublemma 4.3**: deriving the Hessian formula
  `Ψ_{f̃, 0}(c) = (-1)^n det(Hess(baseHeight)(0) + diag(c))` and proving that its zero locus is
  closed and of Lebesgue measure zero (`sublemma4_3_closed_and_measure_zero`).
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter MeasureTheory
open scoped Matrix Manifold ContDiff Real

namespace Papers.arxiv_2602_19924

section LocalHelpers

private theorem analyticOnNhd_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) {U : Set E}
    (hF : ∀ i ∈ s, AnalyticOnNhd ℝ (F i) U) :
    AnalyticOnNhd ℝ (fun x => ∑ i ∈ s, F i x) U :=
  Finset.analyticOnNhd_fun_sum s hF

private theorem analyticOnNhd_coord {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hg : AnalyticOnNhd ℝ g U) (k : Fin m) :
    AnalyticOnNhd ℝ (fun x => g x k) U :=
  fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt (g x) |>.comp (hg x hx)

private theorem analyticAt_coord {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : AnalyticAt ℝ g x) (k : Fin m) :
    AnalyticAt ℝ (fun y => g y k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt (g x) |>.comp hg

private theorem analyticAt_pi_euclidean {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ j, AnalyticAt ℝ (g j) x) :
    AnalyticAt ℝ (fun y => (EuclideanSpace.equiv (Fin m) ℝ).symm fun j => g j y) x :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.analyticAt _ |>.comp
    (AnalyticAt.pi hg)

private theorem continuousLinearEquiv_of_injective {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective L) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = L := by
  have hsurj : Function.Surjective L.toLinearMap :=
    L.toLinearMap.injective_iff_surjective.mp hinj
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  ext v
  rfl

private theorem injective_fderiv_iff_det_ne_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    Function.Injective (fderiv ℝ F x) ↔ (jacobianMatrix F x).det ≠ 0 := by
  rw [injective_fderiv_iff_gram_det_ne_zero, Matrix.det_mul, Matrix.det_transpose, mul_ne_zero_iff,
    and_self]

end LocalHelpers

section GraphReductionAndPowerSeries

variable {n : ℕ}

/-- Linear isometry equivalence swapping coordinate `k` and the last coordinate `Fin.last n` in
`ℝ^{n+1}`. -/
def coordSwap (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k (Fin.last n))

/-- Definition lemma for `coordSwap`. -/
theorem coordSwap_def (k : Fin (n + 1)) :
    coordSwap k =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k (Fin.last n)) := by
  rfl

/-- Coordinate evaluation of `coordSwap`. -/
@[simp]
theorem coordSwap_apply (k : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) :
    coordSwap k v j = v (Equiv.swap k (Fin.last n) j) := by
  rw [coordSwap_def, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

/-- `coordSwap k` is an involution. -/
@[simp]
theorem coordSwap_coordSwap (k : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    coordSwap k (coordSwap k v) = v := by
  ext j
  simp

/-- Continuous linear projection onto the first `n` coordinates `ℝ^{n+1} → ℝ^n`. -/
def projInit : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n => EuclideanSpace.proj (𝕜 := ℝ) i.castSucc)

/-- Definition lemma for `projInit`. -/
theorem projInit_def :
    (projInit : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n => EuclideanSpace.proj (𝕜 := ℝ) i.castSucc) := by
  rfl

/-- Coordinate evaluation of `projInit`. -/
@[simp]
theorem projInit_apply (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    projInit v i = v i.castSucc := by
  rw [projInit_def]
  simp

/-- Composing `projInit ∘ coordSwap k ∘ f` gives an immersion on the first `n` coordinates at
any point where `M_{f, k}(x₀) ≠ 0`. -/
theorem injective_fderiv_projInit_coordSwap
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {k : Fin (n + 1)} {x₀ : EuclideanSpace ℝ (Fin n)} (hk : jacobianMinor f k x₀ ≠ 0) :
    Function.Injective (fderiv ℝ (fun x => projInit (coordSwap k (f x))) x₀) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro v₁ v₂ _
    exact Subsingleton.elim v₁ v₂
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      projInit.comp (coordSwap k).toContinuousLinearEquiv.toContinuousLinearMap
    have hfd :
        fderiv ℝ (fun x => projInit (coordSwap k (f x))) x₀ =
          L.comp (fderiv ℝ f x₀) := by
      by_cases hf : DifferentiableAt ℝ f x₀
      · exact (L.hasFDerivAt.comp x₀ hf.hasFDerivAt).fderiv
      · exfalso
        have hfd0 : fderiv ℝ f x₀ = 0 := fderiv_zero_of_not_differentiableAt hf
        have hJ0 : jacobianMatrix f x₀ = 0 := by
          ext j i
          simp [jacobianMatrix_apply, hfd0]
        have hminor0 : jacobianMinor f k x₀ = 0 := by
          simp [jacobianMinor_apply, hJ0]
        exact hk hminor0
    have hne : ∀ r : Fin n, Equiv.swap k (Fin.last n) r.castSucc ≠ k := by
      intro r hr
      have hlast := congr_arg (Equiv.swap k (Fin.last n)) hr
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at hlast
      exact (Fin.castSucc_lt_last r).ne hlast
    have hσ_ex :
        ∀ r : Fin n, ∃ m : Fin n, k.succAbove m = Equiv.swap k (Fin.last n) r.castSucc :=
      fun r => Fin.exists_succAbove_eq (hne r)
    choose σ hσ using hσ_ex
    have hσ_inj : Function.Injective σ := by
      intro r₁ r₂ heq
      have h := congr_arg k.succAbove heq
      rw [hσ r₁, hσ r₂] at h
      exact Fin.castSucc_injective _ ((Equiv.swap k (Fin.last n)).injective h)
    have hσ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
    let σPerm : Equiv.Perm (Fin n) := Equiv.ofBijective σ hσ_bij
    let J := jacobianMatrix (fun x => projInit (coordSwap k (f x))) x₀
    have hJ_eq : J = ((jacobianMatrix f x₀).submatrix k.succAbove id).submatrix σPerm id := by
      ext r i
      have hL : L (fderiv ℝ f x₀ (EuclideanSpace.single i 1)) r =
          fderiv ℝ f x₀ (EuclideanSpace.single i 1) (Equiv.swap k (Fin.last n) r.castSucc) := by
        simp [L]
      simp only [J, jacobianMatrix_apply, hfd, ContinuousLinearMap.comp_apply, hL,
        Matrix.submatrix_apply, id_eq]
      rw [← hσ r]
      rfl
    have hdet : J.det ≠ 0 := by
      rw [hJ_eq, Matrix.det_permute σPerm _, ← jacobianMinor_apply f k x₀]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hk
    exact injective_fderiv_iff_det_ne_zero.mpr hdet

/-- Invariance of `IsPseudoRegularFrontal` under composition with a linear isometry equivalence. -/
theorem isPseudoRegularFrontal_comp_linearIsometryEquiv
    {U : Set (EuclideanSpace ℝ (Fin n))} (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : IsPseudoRegularFrontal U g) :
    IsPseudoRegularFrontal U (fun x => L (g x)) := by
  rw [isPseudoRegularFrontal_iff] at hg ⊢
  rcases hg with ⟨ν, hprf⟩
  rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hprf
  rcases hprf with ⟨hg_an, hreg_dense, ⟨hν_an, hν_norm, hν_orth⟩, hν_dense⟩
  let Lclm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    L.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_an : AnalyticOnNhd ℝ (fun v => L v) Set.univ :=
    Lclm.analyticOnNhd Set.univ
  have hreg_eq : regularSet U (fun x => L (g x)) = regularSet U g := by
    ext x
    simp only [mem_regularSet_iff]
    refine and_congr_right fun hx => ?_
    by_cases hdiff : DifferentiableAt ℝ g x
    · have hfd : fderiv ℝ (fun y => L (g y)) x = Lclm.comp (fderiv ℝ g x) :=
        (Lclm.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      rw [hfd]
      constructor
      · intro hinj v₁ v₂ heq
        exact hinj (by simp [heq])
      · intro hinj v₁ v₂ heq
        exact hinj (L.injective (by simpa [Lclm] using heq))
    · have hnot : ¬ DifferentiableAt ℝ (fun y => L (g y)) x := by
        intro hLg
        have heq : g = fun y => L.symm (L (g y)) := by ext y; simp
        rw [heq] at hdiff
        exact hdiff (L.symm.toContinuousLinearEquiv.differentiableAt.comp x hLg)
      rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnot]
  refine ⟨fun x => L (ν x), ?_⟩
  rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff]
  refine ⟨fun x hx => (hL_an _ trivial).comp (hg_an x hx), hreg_eq ▸ hreg_dense, ?_, ?_⟩
  · rw [hreg_eq]
    refine ⟨fun x hx => (hL_an _ trivial).comp (hν_an x hx),
      fun x hx => by simpa [L.norm_map] using hν_norm x hx, fun x hx v => ?_⟩
    have hdiff : DifferentiableAt ℝ g x :=
      (hg_an x (regularSet_subset hx)).differentiableAt
    have hfd : fderiv ℝ (fun y => L (g y)) x = Lclm.comp (fderiv ℝ g x) :=
      (Lclm.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply]
    change inner ℝ (L (fderiv ℝ g x v)) (L (ν x)) = 0
    rw [L.inner_map_map, hν_orth x hx v]
  · rw [hreg_eq]
    have hregν_eq : regularSet (regularSet U g) (fun x => L (ν x)) =
        regularSet (regularSet U g) ν := by
      ext x
      simp only [mem_regularSet_iff]
      refine and_congr_right fun hx => ?_
      have hx_reg : x ∈ regularSet U g := mem_regularSet_iff.mpr hx
      have hdiff : DifferentiableAt ℝ ν x := (hν_an x hx_reg).differentiableAt
      have hfd : fderiv ℝ (fun y => L (ν y)) x = Lclm.comp (fderiv ℝ ν x) :=
        (Lclm.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      rw [hfd]
      constructor
      · intro hinj v₁ v₂ heq
        exact hinj (by simp [heq])
      · intro hinj v₁ v₂ heq
        exact hinj (L.injective (by simpa [Lclm] using heq))
    rw [hregν_eq]
    exact hν_dense

/-- Local analytic inverse of `x ↦ projInit (f x)` near `x₀` via
`HasStrictFDerivAt.localInverse`. -/
def localProjInverse (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := by
  classical
  exact let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => projInit (f x)
    if h : AnalyticAt ℝ F x₀ ∧ Function.Injective (fderiv ℝ F x₀) then
      let e := (continuousLinearEquiv_of_injective (fderiv ℝ F x₀) h.2).choose
      have he :
          (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ F x₀ :=
        (continuousLinearEquiv_of_injective (fderiv ℝ F x₀) h.2).choose_spec
      let hfd :
          HasStrictFDerivAt F
            (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x₀ :=
        he ▸ h.1.hasStrictFDerivAt
      hfd.localInverse F e x₀
    else fun _ => 0

/-- Specification of `localProjInverse` when `f` is analytic at `x₀` and `projInit ∘ f` has
injective differential at `x₀`. -/
theorem localProjInverse_spec {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : AnalyticAt ℝ f x₀)
    (hinj : Function.Injective (fderiv ℝ (fun x => projInit (f x)) x₀)) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => projInit (f x)
    let G := localProjInverse f x₀
    G (F x₀) = x₀ ∧
      AnalyticAt ℝ G (F x₀) ∧
      (∀ᶠ y in 𝓝 (F x₀), F (G y) = y) ∧
      (∀ᶠ x in 𝓝 x₀, G (F x) = x) := by
  intro F G
  classical
  have hF_an : AnalyticAt ℝ F x₀ := (projInit.analyticAt (f x₀)).comp hf
  have hcond : AnalyticAt ℝ F x₀ ∧ Function.Injective (fderiv ℝ F x₀) := ⟨hF_an, hinj⟩
  let e := (continuousLinearEquiv_of_injective (fderiv ℝ F x₀) hcond.2).choose
  have he :
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ F x₀ :=
    (continuousLinearEquiv_of_injective (fderiv ℝ F x₀) hcond.2).choose_spec
  let hfd :
      HasStrictFDerivAt F (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x₀ :=
    he ▸ hcond.1.hasStrictFDerivAt
  have hG_eq : G = hfd.localInverse F e x₀ := by
    dsimp [G, localProjInverse]
    split_ifs with h'
    · rfl
    · exact absurd hcond h'
  rw [hG_eq]
  refine ⟨hfd.localInverse_apply_image, ?_, hfd.eventually_right_inverse,
    hfd.eventually_left_inverse⟩
  let R : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    hfd.toOpenPartialHomeomorph F
  have hx₀R : x₀ ∈ R.source := hfd.mem_toOpenPartialHomeomorph_source
  have heq_R : hfd.localInverse F e x₀ = R.symm := hfd.localInverse_def
  rw [heq_R]
  exact R.analyticAt_symm' hx₀R hF_an he.symm

/-- Quadratic perturbation in the last coordinate centered at `x₀` with coefficients
`c : Fin n → ℝ`: `f_c(x) = f(x) + (1/2) (∑ i, c_i (f_i(x) - f_i(x₀))^2) e_{n+1}`
(`_23022026_recovery.tex:1464-1469`). -/
def quadPerturb (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  f x +
    ((1 / 2 : ℝ) * ∑ i : Fin n, c i * (f x i.castSucc - f x₀ i.castSucc) ^ 2) •
      EuclideanSpace.single (Fin.last n) (1 : ℝ)

/-- Definition lemma for `quadPerturb`. -/
theorem quadPerturb_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadPerturb f x₀ c x =
      f x +
        ((1 / 2 : ℝ) * ∑ i : Fin n, c i * (f x i.castSucc - f x₀ i.castSucc) ^ 2) •
          EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  rfl

/-- First `n` coordinates of `quadPerturb` coincide with those of `f`. -/
@[simp]
theorem quadPerturb_apply_castSucc (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    quadPerturb f x₀ c x i.castSucc = f x i.castSucc := by
  rw [quadPerturb_def]
  simp [(Fin.castSucc_lt_last i).ne]

/-- Last coordinate of `quadPerturb`. -/
@[simp]
theorem quadPerturb_apply_last (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadPerturb f x₀ c x (Fin.last n) =
      f x (Fin.last n) +
        (1 / 2 : ℝ) * ∑ i : Fin n, c i * (f x i.castSucc - f x₀ i.castSucc) ^ 2 := by
  rw [quadPerturb_def]
  simp

/-- `quadPerturb f x₀ c` preserves real-analyticity on `U`. -/
theorem analyticOnNhd_quadPerturb {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) :
    AnalyticOnNhd ℝ (quadPerturb f x₀ c) U := by
  have hsum :
      AnalyticOnNhd ℝ
        (fun x => (1 / 2 : ℝ) * ∑ i : Fin n, c i * (f x i.castSucc - f x₀ i.castSucc) ^ 2)
        U := by
    refine analyticOnNhd_const.mul (analyticOnNhd_finset_sum Finset.univ _ fun i _ => ?_)
    exact analyticOnNhd_const.mul
      (((analyticOnNhd_coord hf i.castSucc).sub analyticOnNhd_const).pow 2)
  have heq : quadPerturb f x₀ c = fun x =>
      f x +
        ((1 / 2 : ℝ) * ∑ i : Fin n, c i * (f x i.castSucc - f x₀ i.castSucc) ^ 2) •
          EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
    funext (quadPerturb_def f x₀ c)
  rw [heq]
  exact hf.add (hsum.smul analyticOnNhd_const)

/-- Unperturbed last coordinate in shifted local `y`-coordinates around `y₀ = projInit (f x₀)`. -/
def baseHeight (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f (localProjInverse f x₀ (y + projInit (f x₀))) (Fin.last n)

/-- Definition lemma for `baseHeight`. -/
theorem baseHeight_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    baseHeight f x₀ y = f (localProjInverse f x₀ (y + projInit (f x₀))) (Fin.last n) := by
  rfl

/-- Analyticity of `baseHeight f x₀` at `0`. -/
theorem analyticAt_baseHeight_zero {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : AnalyticAt ℝ f x₀)
    (hinj : Function.Injective (fderiv ℝ (fun x => projInit (f x)) x₀)) :
    AnalyticAt ℝ (baseHeight f x₀) 0 := by
  obtain ⟨hG0, hG_an, _, _⟩ := localProjInverse_spec hf hinj
  have htrans : AnalyticAt ℝ (fun y => y + projInit (f x₀)) 0 :=
    analyticAt_id.add analyticAt_const
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) + projInit (f x₀) =
      (fun x => projInit (f x)) x₀ := zero_add _
  have hcomp_G : AnalyticAt ℝ (fun y => localProjInverse f x₀ (y + projInit (f x₀))) 0 :=
    hG_an.fun_comp_of_eq htrans h0
  exact analyticAt_coord (hf.fun_comp_of_eq hcomp_G (by rw [h0, hG0])) (Fin.last n)

/-- Sheared last coordinate of `f̃_c` in shifted local coordinates `y` around `0`. -/
def tildeHeight (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  baseHeight f x₀ y - baseHeight f x₀ 0 - fderiv ℝ (baseHeight f x₀) 0 y +
    (1 / 2 : ℝ) * ∑ i : Fin n, c i * (y i) ^ 2

/-- Definition lemma for `tildeHeight`. -/
theorem tildeHeight_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    tildeHeight f x₀ c y =
      baseHeight f x₀ y - baseHeight f x₀ 0 - fderiv ℝ (baseHeight f x₀) 0 y +
        (1 / 2 : ℝ) * ∑ i : Fin n, c i * (y i) ^ 2 := by
  rfl

/-- Sheared/shifted graph map `f̃_c : ℝ^n → ℝ^{n+1}` (`_23022026_recovery.tex:1560-1615`). -/
def tildeF (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    (Fin.lastCases (tildeHeight f x₀ c y) fun i => y i)

/-- Definition lemma for `tildeF`. -/
theorem tildeF_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    tildeF f x₀ c y =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (Fin.lastCases (tildeHeight f x₀ c y) fun i => y i) := by
  rfl

/-- First `n` coordinates of `tildeF` equal `y`. -/
@[simp]
theorem tildeF_apply_castSucc (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tildeF f x₀ c y i.castSucc = y i := by
  rw [tildeF_def]
  simp [Fin.lastCases_castSucc]

/-- Last coordinate of `tildeF` equals `tildeHeight`. -/
@[simp]
theorem tildeF_apply_last (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    tildeF f x₀ c y (Fin.last n) = tildeHeight f x₀ c y := by
  rw [tildeF_def]
  simp [Fin.lastCases_last]

/-- **Sublemma `sublemma_powerseries`** (`_23022026_recovery.tex:1618-1632`): `tildeF f x₀ c` is
real-analytic at `0`, maps `0 ↦ 0`, equals `(y_1, ..., y_n, tildeHeight y)`, and the last
coordinate `X_{n+1} ∘ f̃_c` has vanishing value and gradient at `0`. -/
theorem sublemma_powerseries {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : AnalyticAt ℝ f x₀)
    (hinj : Function.Injective (fderiv ℝ (fun x => projInit (f x)) x₀)) (c : Fin n → ℝ) :
    AnalyticAt ℝ (tildeF f x₀ c) 0 ∧
      tildeF f x₀ c 0 = 0 ∧
      tildeF f x₀ c 0 (Fin.last n) = 0 ∧
      (∀ i : Fin n,
        fderiv ℝ (fun y => tildeF f x₀ c y (Fin.last n)) 0 (EuclideanSpace.single i 1) = 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ∀ i : Fin n, tildeF f x₀ c y i.castSucc = y i) := by
  have hb_an : AnalyticAt ℝ (baseHeight f x₀) 0 := analyticAt_baseHeight_zero hf hinj
  have hq_an : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
      (1 / 2 : ℝ) * ∑ i : Fin n, c i * (y i) ^ 2) 0 := by
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_)
    have hproj : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => y i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt 0
    exact analyticAt_const.mul (hproj.pow 2)
  have hlin_an : AnalyticAt ℝ (fun y => fderiv ℝ (baseHeight f x₀) 0 y) 0 :=
    (fderiv ℝ (baseHeight f x₀) 0).analyticAt 0
  have hth_an : AnalyticAt ℝ (tildeHeight f x₀ c) 0 := by
    have heq : tildeHeight f x₀ c = fun y =>
        baseHeight f x₀ y - baseHeight f x₀ 0 - fderiv ℝ (baseHeight f x₀) 0 y +
          (1 / 2 : ℝ) * ∑ i : Fin n, c i * (y i) ^ 2 :=
      funext (tildeHeight_def f x₀ c)
    rw [heq]
    exact ((hb_an.sub analyticAt_const).sub hlin_an).add hq_an
  have htf_an : AnalyticAt ℝ (tildeF f x₀ c) 0 := by
    have heq : tildeF f x₀ c = fun y =>
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          (Fin.lastCases (tildeHeight f x₀ c y) fun i => y i) :=
      funext (tildeF_def f x₀ c)
    rw [heq]
    refine analyticAt_pi_euclidean fun j => ?_
    refine Fin.lastCases ?_ ?_ j
    · simpa [Fin.lastCases_last] using hth_an
    · intro i
      simpa [Fin.lastCases_castSucc, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt 0
  have h0_last : tildeF f x₀ c 0 (Fin.last n) = 0 := by
    rw [tildeF_apply_last, tildeHeight_def]
    simp
  have h0 : tildeF f x₀ c 0 = 0 := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simpa using h0_last
    · intro i
      simp
  have hquad_fderiv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
        (1 / 2 : ℝ) * ∑ i : Fin n, c i * (y i) ^ 2)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
        ∑ i : Fin n, c i * (y i) ^ 2) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => c i * (y i) ^ 2)
            (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
        intro i _
        have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
            (EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
        have hsq := (hproj.pow 2).const_mul (c i)
        have hz :
            c i • ((2 : ℕ) • ((0 : EuclideanSpace ℝ (Fin n)) i) ^ (2 - 1)) •
                EuclideanSpace.proj (𝕜 := ℝ) i =
              (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
          ext v
          simp
        exact hz ▸ hsq
      have hsum0 :
          ∑ _i : Fin n, (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
            (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
        simp
      exact hsum0 ▸ HasFDerivAt.fun_sum hterm
    have hmul0 :
        (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      simp
    exact hmul0 ▸ hsum.const_mul (1 / 2 : ℝ)
  have hth_fderiv :
      HasFDerivAt (tildeHeight f x₀ c) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have heq : tildeHeight f x₀ c = fun y =>
        baseHeight f x₀ y - baseHeight f x₀ 0 - fderiv ℝ (baseHeight f x₀) 0 y +
          (1 / 2 : ℝ) * ∑ i : Fin n, c i * (y i) ^ 2 :=
      funext (tildeHeight_def f x₀ c)
    rw [heq]
    have hb_fd : HasFDerivAt (baseHeight f x₀) (fderiv ℝ (baseHeight f x₀) 0) 0 :=
      hb_an.differentiableAt.hasFDerivAt
    have hc_fd : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => baseHeight f x₀ 0)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 :=
      hasFDerivAt_const _ 0
    have hl_fd : HasFDerivAt (fun y => fderiv ℝ (baseHeight f x₀) 0 y)
        (fderiv ℝ (baseHeight f x₀) 0) 0 :=
      (fderiv ℝ (baseHeight f x₀) 0).hasFDerivAt
    have hdiff := ((hb_fd.sub hc_fd).sub hl_fd).add hquad_fderiv
    have hzero : fderiv ℝ (baseHeight f x₀) 0 - 0 - fderiv ℝ (baseHeight f x₀) 0 + 0 = 0 := by
      simp
    exact hzero ▸ hdiff
  have hgrad0 : ∀ i : Fin n,
      fderiv ℝ (fun y => tildeF f x₀ c y (Fin.last n)) 0 (EuclideanSpace.single i 1) = 0 := by
    intro i
    have heq : (fun y => tildeF f x₀ c y (Fin.last n)) = tildeHeight f x₀ c := by
      ext y
      exact tildeF_apply_last f x₀ c y
    rw [heq, hth_fderiv.fderiv]
    rfl
  exact ⟨htf_an, h0, h0_last, hgrad0, fun y i => tildeF_apply_castSucc f x₀ c y i⟩

end GraphReductionAndPowerSeries

section HessianAndSublemma43

variable {n : ℕ}

/-- The Hessian matrix `Hess(h)(y)` with `(i, j)` entry `∂²h/∂y_j∂y_i(y)`. -/
def hessianMatrix (h : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun z => fderiv ℝ h z (EuclideanSpace.single i 1)) y
    (EuclideanSpace.single j 1)

/-- Entry evaluation of `hessianMatrix`. -/
@[simp]
theorem hessianMatrix_apply (h : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    hessianMatrix h y i j =
      fderiv ℝ (fun z => fderiv ℝ h z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single j 1) := by
  rfl

/-- Projected normal field `N_{f̃_c}(y) = -∇(tildeHeight f x₀ c)(y)` in `ℝ^n`
(`_23022026_recovery.tex:1772-1781`). -/
def tildeNormalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i =>
    -fderiv ℝ (tildeHeight f x₀ c) y (EuclideanSpace.single i 1)

/-- Coordinate evaluation of `tildeNormalProj`. -/
@[simp]
theorem tildeNormalProj_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tildeNormalProj f x₀ c y i = -fderiv ℝ (tildeHeight f x₀ c) y (EuclideanSpace.single i 1) := by
  rfl

/-- Polynomial Jacobian determinant `Ψ_{f̃, 0}(c) = det(J(N_{f̃_c})(0))`
(`_23022026_recovery.tex:1854-1861`). -/
def psiPRF (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) : ℝ :=
  (jacobianMatrix (tildeNormalProj f x₀ c) 0).det

/-- Definition lemma for `psiPRF`. -/
theorem psiPRF_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) :
    psiPRF f x₀ c = (jacobianMatrix (tildeNormalProj f x₀ c) 0).det := by
  rfl

/-- Derivative of the quadratic form `(1 / 2) ∑ c_k y_k^2` at `y`. -/
theorem hasFDerivAt_quadForm (c : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) => (1 / 2 : ℝ) * ∑ k : Fin n, c k * (z k) ^ 2)
      (∑ k : Fin n, (c k * y k) • EuclideanSpace.proj (𝕜 := ℝ) k) y := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => c k * (z k) ^ 2)
        ((2 * c k * y k) • EuclideanSpace.proj (𝕜 := ℝ) k) y := by
    intro k _
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hsq := (hproj.pow 2).const_mul (c k)
    have heq : c k • ((2 : ℕ) • (y k ^ (2 - 1))) • EuclideanSpace.proj (𝕜 := ℝ) k =
        (2 * c k * y k) • EuclideanSpace.proj (𝕜 := ℝ) k := by
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    exact heq ▸ hsq
  have hsum := (HasFDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • ∑ k ∈ Finset.univ,
      (2 * c k * y k) • EuclideanSpace.proj (𝕜 := ℝ) k =
      ∑ k : Fin n, (c k * y k) • EuclideanSpace.proj (𝕜 := ℝ) k := by
    ext v
    simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  exact heq ▸ hsum

/-- Local coordinate formula for `tildeNormalProj f x₀ c` near `0` and its analyticity at `0`. -/
theorem tildeNormalProj_eventuallyEq_and_analyticAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : AnalyticAt ℝ f x₀)
    (hinj : Function.Injective (fderiv ℝ (fun x => projInit (f x)) x₀)) (c : Fin n → ℝ) :
    (∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ∀ i : Fin n,
      tildeNormalProj f x₀ c y i =
        -(fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1) -
            fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1) + c i * y i)) ∧
      AnalyticAt ℝ (tildeNormalProj f x₀ c) 0 := by
  have hb_an : AnalyticAt ℝ (baseHeight f x₀) 0 := analyticAt_baseHeight_zero hf hinj
  have hderiv_eq : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ∀ i : Fin n,
      tildeNormalProj f x₀ c y i =
        -(fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1) -
            fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1) + c i * y i) := by
    filter_upwards [hb_an.eventually_analyticAt] with y hy i
    let F_th : EuclideanSpace ℝ (Fin n) → ℝ :=
      ((baseHeight f x₀ - fun _ => baseHeight f x₀ 0) -
        fun z => fderiv ℝ (baseHeight f x₀) 0 z) +
        fun z => (1 / 2 : ℝ) * ∑ k : Fin n, c k * (z k) ^ 2
    have heq : tildeHeight f x₀ c = F_th := funext (tildeHeight_def f x₀ c)
    have hfd_b : HasFDerivAt (baseHeight f x₀) (fderiv ℝ (baseHeight f x₀) y) y :=
      hy.differentiableAt.hasFDerivAt
    have hfd_c : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => baseHeight f x₀ 0)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
      hasFDerivAt_const _ y
    have hfd_l : HasFDerivAt (fun z => fderiv ℝ (baseHeight f x₀) 0 z)
        (fderiv ℝ (baseHeight f x₀) 0) y :=
      (fderiv ℝ (baseHeight f x₀) 0).hasFDerivAt
    have hfd_q := hasFDerivAt_quadForm c y
    have hfd_all : HasFDerivAt F_th
        (fderiv ℝ (baseHeight f x₀) y - 0 - fderiv ℝ (baseHeight f x₀) 0 +
          ∑ k : Fin n, (c k * y k) • EuclideanSpace.proj (𝕜 := ℝ) k) y :=
      ((hfd_b.sub hfd_c).sub hfd_l).add hfd_q
    rw [tildeNormalProj_apply, heq, hfd_all.fderiv]
    simp only [add_apply, sub_apply, sub_zero, sum_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨hderiv_eq, ?_⟩
  obtain ⟨V₀, hV₀_nhds, hV₀_an⟩ := hb_an.exists_mem_nhds_analyticOnNhd
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := mem_nhds_iff.mp hV₀_nhds
  have hfd_an : AnalyticAt ℝ (fderiv ℝ (baseHeight f x₀)) 0 :=
    ((hV₀_an.mono hU₀_sub).fderiv_of_isOpen hU₀_open) 0 hx₀_U₀
  refine analyticAt_pi_euclidean fun k => ?_
  have hk_ev :
      (fun y => -fderiv ℝ (tildeHeight f x₀ c) y (EuclideanSpace.single k 1)) =ᶠ[𝓝 0]
        fun y =>
          -(fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single k 1) -
              fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single k 1) + c k * y k) :=
    hderiv_eq.mono fun y hy => by simpa [tildeNormalProj_apply] using hy k
  have hk_an : AnalyticAt ℝ
      (fun y => fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single k 1)) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).analyticAt
        (fderiv ℝ (baseHeight f x₀) 0)).comp hfd_an
  have hk_lin : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => c k * y k) 0 :=
    analyticAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt 0)
  exact (((hk_an.sub analyticAt_const).add hk_lin).neg).congr hk_ev.symm

/-- Hessian formula (4.5) (`_23022026_recovery.tex:1837-1856`):
`Ψ_{f̃, 0}(c) = (-1)^n det(Hess(baseHeight)(0) + diag(c))`. -/
theorem psiPRF_eq_det_hessian_add_diagonal
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : AnalyticAt ℝ f x₀)
    (hinj : Function.Injective (fderiv ℝ (fun x => projInit (f x)) x₀)) (c : Fin n → ℝ) :
    psiPRF f x₀ c =
      (-1 : ℝ) ^ n * (hessianMatrix (baseHeight f x₀) 0 + Matrix.diagonal c).det := by
  have hb_an : AnalyticAt ℝ (baseHeight f x₀) 0 := analyticAt_baseHeight_zero hf hinj
  obtain ⟨hderiv_eq, htn_an⟩ := tildeNormalProj_eventuallyEq_and_analyticAt hf hinj c
  obtain ⟨V₀, hV₀_nhds, hV₀_an⟩ := hb_an.exists_mem_nhds_analyticOnNhd
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := mem_nhds_iff.mp hV₀_nhds
  have hfd_an : AnalyticAt ℝ (fderiv ℝ (baseHeight f x₀)) 0 :=
    ((hV₀_an.mono hU₀_sub).fderiv_of_isOpen hU₀_open) 0 hx₀_U₀
  have hJ_eq : jacobianMatrix (tildeNormalProj f x₀ c) 0 =
      -(hessianMatrix (baseHeight f x₀) 0 + Matrix.diagonal c) := by
    ext i j
    have hcomp_ev :
        (fun y => tildeNormalProj f x₀ c y i) =ᶠ[𝓝 0]
          fun y =>
            -(fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1) -
                fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1) + c i * y i) :=
      hderiv_eq.mono fun y hy => hy i
    have hcomp_an : AnalyticAt ℝ
        (fun y => fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1)) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).analyticAt
          (fderiv ℝ (baseHeight f x₀) 0)).comp hfd_an
    have hfd1 : HasFDerivAt
        (fun y => fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y => fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1)) 0) 0 :=
      hcomp_an.differentiableAt.hasFDerivAt
    have hfd2 : HasFDerivAt
        (fun _ : EuclideanSpace ℝ (Fin n) =>
          fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 :=
      hasFDerivAt_const _ 0
    have hfd3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => c i * y i)
        (c i • EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (c i)
    have hfd_rhs : HasFDerivAt
        (fun y => -(fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1) -
            fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1) + c i * y i))
        (-((fderiv ℝ (fun y => fderiv ℝ (baseHeight f x₀) y (EuclideanSpace.single i 1)) 0 - 0) +
          c i • EuclideanSpace.proj (𝕜 := ℝ) i)) 0 :=
      ((hfd1.sub hfd2).add hfd3).neg
    have hproj_fd : HasFDerivAt (fun y => tildeNormalProj f x₀ c y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (tildeNormalProj f x₀ c) 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0
        htn_an.differentiableAt.hasFDerivAt
    have huniq := (hproj_fd.congr_of_eventuallyEq hcomp_ev.symm).unique hfd_rhs
    have happ := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      L (EuclideanSpace.single j 1)) huniq
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
      neg_apply, add_apply, sub_zero, smul_apply, smul_eq_mul, PiLp.single_apply,
      mul_ite, mul_one, mul_zero] at happ
    simp only [jacobianMatrix_apply, Matrix.neg_apply, Matrix.add_apply, hessianMatrix_apply,
      Matrix.diagonal_apply]
    rw [happ]
  rw [psiPRF_def, hJ_eq, Matrix.det_neg, Fintype.card_fin]

private def psiPRFPoly (H : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  (-1 : MvPolynomial (Fin n) ℝ) ^ n *
    (Matrix.of fun i j => MvPolynomial.C (H i j) + if i = j then MvPolynomial.X i else 0).det

private theorem eval_psiPRFPoly (H : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    MvPolynomial.eval c (psiPRFPoly H) = (-1 : ℝ) ^ n * (H + Matrix.diagonal c).det := by
  rw [psiPRFPoly, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with hij <;> simp [hij]

private theorem psiPRFPoly_ne_zero (H : Matrix (Fin n) (Fin n) ℝ) : psiPRFPoly H ≠ 0 := by
  have hmonic : H.charpoly.Monic := Matrix.charpoly_monic H
  have hpoly_ne : H.charpoly ≠ 0 := hmonic.ne_zero
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset H.charpoly.roots.toFinset
  have heval_ne : H.charpoly.eval t ≠ 0 := by
    intro h0
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr h0))
  have heval_det : MvPolynomial.eval (fun _ => -t) (psiPRFPoly H) ≠ 0 := by
    rw [eval_psiPRFPoly]
    have hmat : H + Matrix.diagonal (fun _ : Fin n => -t) =
        -(Matrix.scalar (Fin n) t - H) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hmat, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly H t]
    have hpow : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * H.charpoly.eval t) = H.charpoly.eval t := by
      rw [← mul_assoc, ← mul_pow]
      simp
    rw [hpow]
    exact heval_ne
  intro hzero
  rw [hzero, map_zero] at heval_det
  exact heval_det rfl

private theorem continuous_mvPolynomial_eval_prf {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous fun c : ι → ℝ => MvPolynomial.eval c P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hP.mul (continuous_apply i)

/-- **Sublemma 4.3** (`_23022026_recovery.tex:1863-1874`): For `f` real-analytic at `x₀` with
`projInit ∘ f` regular at `x₀`, the zero locus `{ c ∈ ℝ^n | Ψ_{f̃, 0}(c) = 0 }` is closed and
has Lebesgue measure zero. -/
theorem sublemma4_3_closed_and_measure_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : AnalyticAt ℝ f x₀)
    (hinj : Function.Injective (fderiv ℝ (fun x => projInit (f x)) x₀)) :
    IsClosed {c : Fin n → ℝ | psiPRF f x₀ c = 0} ∧
      MeasureTheory.volume {c : Fin n → ℝ | psiPRF f x₀ c = 0} = 0 := by
  let H := hessianMatrix (baseHeight f x₀) 0
  have heq_fn : psiPRF f x₀ = fun c => MvPolynomial.eval c (psiPRFPoly H) := by
    ext c
    rw [psiPRF_eq_det_hessian_add_diagonal hf hinj c, eval_psiPRFPoly]
  have hcont : Continuous (psiPRF f x₀) := by
    rw [heq_fn]
    exact continuous_mvPolynomial_eval_prf (psiPRFPoly H)
  refine ⟨isClosed_singleton.preimage hcont, ?_⟩
  have hset : {c : Fin n → ℝ | psiPRF f x₀ c = 0} =
      {c : Fin n → ℝ | MvPolynomial.eval c (psiPRFPoly H) = 0} := by
    ext c
    simp [heq_fn]
  rw [hset]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero _ (psiPRFPoly_ne_zero H)

end HessianAndSublemma43

end Papers.arxiv_2602_19924

end
end
