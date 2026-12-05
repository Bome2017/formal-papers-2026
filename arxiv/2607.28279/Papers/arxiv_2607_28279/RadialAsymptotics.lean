module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import Papers.arxiv_2607_28279.Basic
public import Papers.arxiv_2607_28279.PohozaevFunctional
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Papers.arxiv_2607_28279.Regularity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Radial Profiles, Origin/Infinity Asymptotics, and Pohozaev Positivity

Connects the whole-space elliptic regularity theory (`Papers.«arxiv-2607.28279».Regularity`) with
the one-dimensional weighted Pohozaev functionals (`Papers.«arxiv-2607.28279».PohozaevFunctional`)
for positive radial weak solutions of the normalised common-potential cubic Schrödinger system in
dimensions $N \in \{2, 3\}$.

## Main declarations

* `radialProfile`: canonical radial profile $r \mapsto g(r e_0)$ of the precise
  representative of $y \in H^1(\mathbb{R}^N)$, with evenness and radial representation API.
* `lemma3_2`: $C^\infty$ smoothness, global positivity, radial ODE, origin Taylor
  expansions (to order $O(r^4)$ and $O(r^3)$), and exponential decay at infinity for radial
  solutions of the common-potential system.
* `lemma4_2`: $C^1$ regularity and exact derivative identity for `pohCorrK`
  along radial solutions.
* `lemma4_3`: small-radius expansion and decay to $0$ at infinity for the component and
  corrected Pohozaev functionals.
* `prop4_4`: strict positivity of both `pohCorrK` and `pohSumJ` on
  $(0, \infty)$.

## Source correspondence

From `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`):

* `\label{lemma3-2}`, `\label{3-6}`, `\label{3-7}`, `\label{3-8}` — `radialProfile`,
  `lemma3_2`.
* `\label{lemma4-2}`, `\label{4-7}` — `lemma4_2`.
* `\label{lemma4-3}`, `\label{4-9}`, `\label{4-10}` — `lemma4_3`.
* `\label{prop4-4}`, `\label{4-11}` — `prop4_4`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Canonical radial profile API -/

section RadialProfile

/-- Canonical radial profile $r \mapsto \widetilde{y}(r e_0)$ associated with the precise
representative of $y \in H^1(\mathbb{R}^N)$ ($N > 0$). -/
def radialProfile {N : ℕ} (hN : 0 < N) (y : H¹(⊤Ω[N])) (r : ℝ) : ℝ :=
  TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)
    (r • EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩)

/-- Definitional equality for `radialProfile`. -/
theorem radialProfile_def {N : ℕ} (hN : 0 < N) (y : H¹(⊤Ω[N])) :
    radialProfile hN y = fun r ↦
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)
        (r • EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩) := by rfl

/-- Pointwise evaluation of `radialProfile`. -/
@[simp, grind =] theorem radialProfile_apply {N : ℕ} (hN : 0 < N) (y : H¹(⊤Ω[N])) (r : ℝ) :
    radialProfile hN y r =
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)
        (r • EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩) := by rfl

/-- Evaluation of `radialProfile` at $r = 0$. -/
theorem radialProfile_zero {N : ℕ} (hN : 0 < N) (y : H¹(⊤Ω[N])) :
    radialProfile hN y 0 =
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y) 0 := by
  rw [radialProfile_apply, zero_smul]

/-- For a radial function $y \in H^1(\mathbb{R}^N)$ with continuous precise representative $g$,
every linear isometry $Q : \mathbb{R}^N \simeq_{\ell i} \mathbb{R}^N$ leaves $g$ pointwise
invariant everywhere on $\mathbb{R}^N$. -/
theorem IsRadialW1p.preciseRepresentative_comp_isometry {N : ℕ} {y : H¹(⊤Ω[N])}
    (hy_rad : IsRadialW1p y)
    (hug : (W1p.value y : ℝ^[N] → ℝ) =ᵐ[volume]
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y))
    (hg_cont : Continuous (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)))
    (Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N]) (x : ℝ^[N]) :
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y) (Q x) =
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y) x := by
  let g := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)
  have hQ_ae := (isRadialW1p_iff_value_ae y).mp hy_rad Q
  have h1 : (fun z ↦ g (Q z)) =ᵐ[volume] fun z ↦ W1p.value y (Q z) :=
    (Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hug).symm
  have hae : (fun z ↦ g (Q z)) =ᵐ[volume] g := (h1.trans hQ_ae).trans hug
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hae (hg_cont.comp Q.continuous) hg_cont) x

/-- Evenness of `radialProfile` for a radial $H^1(\mathbb{R}^N)$ function with
continuous precise representative. -/
theorem IsRadialW1p.radialProfile_even {N : ℕ} (hN : 0 < N) {y : H¹(⊤Ω[N])}
    (hy_rad : IsRadialW1p y)
    (hug : (W1p.value y : ℝ^[N] → ℝ) =ᵐ[volume]
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y))
    (hg_cont : Continuous (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)))
    (r : ℝ) :
    radialProfile hN y (-r) = radialProfile hN y r := by
  let e₀ := EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩
  rw [radialProfile_apply, radialProfile_apply, neg_smul]
  have hneg : -(r • e₀) = (LinearIsometryEquiv.neg ℝ) (r • e₀) := rfl
  rw [hneg]
  exact hy_rad.preciseRepresentative_comp_isometry hug hg_cont (LinearIsometryEquiv.neg ℝ) _

/-- Pointwise radial representation $g(x) = y_{\mathrm{rad}}(\|x\|)$ on $\mathbb{R}^N$ for a radial
$H^1(\mathbb{R}^N)$ function with continuous precise representative $g$. -/
theorem IsRadialW1p.preciseRepresentative_eq_radialProfile {N : ℕ} (hN : 0 < N) {y : H¹(⊤Ω[N])}
    (hy_rad : IsRadialW1p y)
    (hug : (W1p.value y : ℝ^[N] → ℝ) =ᵐ[volume]
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y))
    (hg_cont : Continuous (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)))
    (x : ℝ^[N]) :
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y) x =
      radialProfile hN y ‖x‖ := by
  let e₀ : ℝ^[N] := EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ‖‖x‖ • e₀‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
  let Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] := Submodule.reflection (ℝ ∙ (‖x‖ • e₀ - x))ᗮ
  have hQx : Q (‖x‖ • e₀) = x := Submodule.reflection_sub hnorm
  rw [radialProfile_apply, ← hy_rad.preciseRepresentative_comp_isometry hug hg_cont Q (‖x‖ • e₀)]
  exact congrArg (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y)) hQx.symm

/-- Two elements of $H^1(\mathbb{R}^N)$ represented by equal radial profiles on $[0, \infty)$ are
equal in $H^1(\mathbb{R}^N)$. -/
theorem eq_of_radialProfile_eqOn {N : ℕ} (hN : 0 < N) {y₁ y₂ : H¹(⊤Ω[N])}
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hug₁ : (W1p.value y₁ : ℝ^[N] → ℝ) =ᵐ[volume]
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₁))
    (hug₂ : (W1p.value y₂ : ℝ^[N] → ℝ) =ᵐ[volume]
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₂))
    (hg₁_cont : Continuous (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₁)))
    (hg₂_cont : Continuous (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₂)))
    (heq : ∀ r : ℝ, 0 ≤ r → radialProfile hN y₁ r = radialProfile hN y₂ r) :
    y₁ = y₂ := by
  refine W1p.ext_value (Lp.ext ?_)
  refine ae_restrict_of_ae ?_
  filter_upwards [hug₁, hug₂] with x hx₁ hx₂
  rw [hx₁, hx₂, hy₁_rad.preciseRepresentative_eq_radialProfile hN hug₁ hg₁_cont x,
    hy₂_rad.preciseRepresentative_eq_radialProfile hN hug₂ hg₂_cont x]
  exact heq ‖x‖ (norm_nonneg x)

end RadialProfile

/-! ### Evenness, radial Laplacian formulas, and Taylor expansions -/

section RadialCalculus

private lemma deriv_even_is_odd {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_even : ∀ t : ℝ, f (-t) = f t) (t : ℝ) : deriv f (-t) = -deriv f t := by
  have h1 : HasDerivAt (fun s ↦ f (-s)) (-deriv f (-t)) t := by
    have hcomp := (hf_diff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, smul_eq_mul, mul_neg, mul_one, neg_mul, one_mul] using hcomp
  have hfun : (fun s ↦ f (-s)) = f := funext hf_even
  rw [hfun] at h1
  have h2 := h1.unique (hf_diff t).hasDerivAt
  linarith

private lemma deriv_odd_is_even {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_odd : ∀ t : ℝ, f (-t) = -f t) (t : ℝ) : deriv f (-t) = deriv f t := by
  have h1 : HasDerivAt (fun s ↦ f (-s)) (-deriv f (-t)) t := by
    have hcomp := (hf_diff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, smul_eq_mul, mul_neg, mul_one, neg_mul, one_mul] using hcomp
  have h2 : HasDerivAt (fun s ↦ -f s) (-deriv f t) t := (hf_diff t).hasDerivAt.neg
  have hfun : (fun s ↦ f (-s)) = fun s ↦ -f s := funext hf_odd
  rw [hfun] at h1
  exact neg_inj.mp (h1.unique h2)

private lemma odd_eval_zero {f : ℝ → ℝ} (hf_odd : ∀ t : ℝ, f (-t) = -f t) : f 0 = 0 := by
  have h := hf_odd 0
  rw [neg_zero] at h
  linarith

private lemma iteratedDeriv_even_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_even : ∀ t : ℝ, f (-t) = f t) :
    deriv f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hdf_odd : ∀ t : ℝ, deriv f (-t) = -deriv f t := deriv_even_is_odd hf1 hf_even
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_infty_iff_deriv.mp hf).2).differentiable (by simp)
  have hddf_even : ∀ t : ℝ, deriv (deriv f) (-t) = deriv (deriv f) t :=
    deriv_odd_is_even hf2 hdf_odd
  have hf3 : Differentiable ℝ (deriv (deriv f)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2).differentiable (by simp)
  have hdddf_odd : ∀ t : ℝ, deriv (deriv (deriv f)) (-t) = -deriv (deriv (deriv f)) t :=
    deriv_even_is_odd hf3 hddf_even
  refine ⟨odd_eval_zero hdf_odd, ?_⟩
  rw [iteratedDeriv_eq_iterate]
  exact odd_eval_zero hdddf_odd

private lemma fderiv_fderiv_apply_eq_second_deriv {N : ℕ} {g : ℝ^[N] → ℝ} (hg : ContDiff ℝ ∞ g)
    (x v : ℝ^[N]) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v = deriv (deriv (fun t : ℝ ↦ g (x + t • v))) 0 := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • v)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦
    (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hφ_deriv : deriv φ = fun t : ℝ ↦ fderiv ℝ g (x + t • v) v := funext fun t ↦
    ((hg.differentiable (by simp) (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hfd_diff : DifferentiableAt ℝ (fun y : ℝ^[N] ↦ fderiv ℝ g y v) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).clm_apply
      (differentiableAt_const v)
  have hchain := (hfd_diff.hasFDerivAt.comp_hasDerivAt 0 (hline 0)).deriv
  rw [zero_smul, add_zero] at hchain
  rw [hφ_deriv]
  exact hchain.symm

private lemma laplacian_radial_origin {N : ℕ} (hN : 0 < N) {g : ℝ^[N] → ℝ}
    (hg : ContDiff ℝ ∞ g) (hiso : ∀ Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N], ∀ x : ℝ^[N], g (Q x) = g x) :
    Δ g 0 = (N : ℝ) * deriv (deriv (fun r : ℝ ↦ g (r • EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩)))
      0 := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let e₀ : ℝ^[N] := b ⟨0, hN⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, b]
  have hg_diff : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hg_diff]
  have hterm : ∀ j : Fin N,
      fderiv ℝ (fun y ↦ fderiv ℝ g y (b j)) 0 (b j) = deriv (deriv (fun r : ℝ ↦ g (r • e₀))) 0 := by
    intro j
    rw [fderiv_fderiv_apply_eq_second_deriv hg 0 (b j)]
    have hnorm : ‖e₀‖ = ‖b j‖ := by rw [he₀, b.norm_eq_one]
    let Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] := Submodule.reflection (ℝ ∙ (e₀ - b j))ᗮ
    have hQ : Q e₀ = b j := Submodule.reflection_sub hnorm
    have hfun : (fun t : ℝ ↦ g (0 + t • b j)) = fun r : ℝ ↦ g (r • e₀) := funext fun t ↦ by
      rw [zero_add, ← hQ, ← map_smul, hiso Q (t • e₀)]
    rw [hfun]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private lemma norm_basis_ortho_add_sq {N : ℕ} (i₀ j : Fin N) (hj : j ≠ i₀) (r t : ℝ) :
    ‖r • EuclideanSpace.basisFun (Fin N) ℝ i₀ + t • EuclideanSpace.basisFun (Fin N) ℝ j‖ =
      √(r ^ 2 + t ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hb0 : ‖b i₀‖ = 1 := b.norm_eq_one i₀
  have hbj : ‖b j‖ = 1 := b.norm_eq_one j
  have hinner : ⟪b i₀, b j⟫_ℝ = 0 := b.orthonormal.2 hj.symm
  have hsq : ‖r • b i₀ + t • b j‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hb0, hbj,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hinner,
      mul_zero, mul_zero, mul_zero, add_zero]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma second_deriv_radial_perp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun t : ℝ ↦ f √(r ^ 2 + t ^ 2))) 0 = deriv f r / r := by
  let ψ : ℝ → ℝ := fun t ↦ √(r ^ 2 + t ^ 2)
  have hψ_pos : ∀ t : ℝ, 0 < r ^ 2 + t ^ 2 := fun t ↦ by positivity
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ (hψ_pos t).ne'
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (t / ψ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ r ^ 2 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add (r ^ 2)).congr_deriv (by simp)
    exact (h1.sqrt (hψ_pos t).ne').congr_deriv (by dsimp only [ψ]; ring)
  have hcomp_deriv : deriv (fun t : ℝ ↦ f (ψ t)) = fun t : ℝ ↦ deriv f (ψ t) * (t / ψ t) :=
    funext fun t ↦ ((hf.differentiable (by simp) (ψ t)).hasDerivAt.comp t (hψ_deriv t)).deriv
  have hu_diff : DifferentiableAt ℝ (fun t : ℝ ↦ deriv f (ψ t)) 0 :=
    ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) (ψ 0)).comp 0
      (hψ_cd.differentiable (by simp) 0)
  have hψ0 : ψ 0 = r := by simp [ψ, Real.sqrt_sq hr.le]
  have hw_deriv : HasDerivAt (fun t : ℝ ↦ t / ψ t) (1 / r) 0 := by
    have h := HasDerivAt.div (hasDerivAt_id (0 : ℝ)) (hψ_deriv 0) (by rw [hψ0]; exact hr.ne')
    exact h.congr_deriv (by rw [hψ0]; dsimp only [id_eq]; field_simp [hr.ne']; ring)
  have hprod := (hu_diff.hasDerivAt.mul hw_deriv).congr_deriv (by
    rw [show (0 : ℝ) / ψ 0 = 0 from zero_div _, mul_zero, zero_add, hψ0])
  rw [hcomp_deriv]
  change deriv ((fun t ↦ deriv f (ψ t)) * fun t ↦ t / ψ t) 0 = deriv f r / r
  rw [hprod.deriv]
  ring

private lemma laplacian_radial_pos {N : ℕ} (hN : 0 < N) {g : ℝ^[N] → ℝ}
    (hg : ContDiff ℝ ∞ g) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hrep : ∀ x : ℝ^[N], g x = f ‖x‖) {r : ℝ} (hr : 0 < r) :
    Δ g (r • EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩) =
      deriv (deriv f) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f r := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ : ℝ^[N] := b i₀
  have he₀ : ‖e₀‖ = 1 := b.norm_eq_one i₀
  have hg_diff : DifferentiableAt ℝ (fderiv ℝ g) (r • e₀) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (r • e₀)
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hg_diff,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hterm0 : fderiv ℝ (fun y ↦ fderiv ℝ g y (b i₀)) (r • e₀) (b i₀) = deriv (deriv f) r := by
    rw [fderiv_fderiv_apply_eq_second_deriv hg (r • e₀) e₀]
    have hev1 : deriv (fun t : ℝ ↦ g (r • e₀ + t • e₀)) =ᶠ[𝓝 0] fun t : ℝ ↦ deriv f (r + t) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hr)] with t ht
      have hnb : (fun s : ℝ ↦ g (r • e₀ + s • e₀)) =ᶠ[𝓝 t] fun s : ℝ ↦ f (r + s) := by
        filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp ht)] with s hs
        have hrs : 0 < r + s := by linarith [Set.mem_Ioi.mp hs]
        rw [← add_smul, hrep, norm_smul, Real.norm_of_nonneg hrs.le, he₀, mul_one]
      rw [hnb.deriv_eq]
      exact (((hf.differentiable (by simp) (r + t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_add r)).congr_deriv (mul_one _)).deriv
    rw [hev1.deriv_eq]
    have hdf_at : DifferentiableAt ℝ (deriv f) (r + id (0 : ℝ)) := by
      rw [id_eq, add_zero]
      exact (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) r
    have hcomp := (hdf_at.hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add r))
    rw [id_eq, add_zero, mul_one] at hcomp
    exact hcomp.deriv
  have htermj : ∀ j ∈ Finset.univ.erase i₀,
      fderiv ℝ (fun y ↦ fderiv ℝ g y (b j)) (r • e₀) (b j) = deriv f r / r := by
    intro j hj
    rw [fderiv_fderiv_apply_eq_second_deriv hg (r • e₀) (b j)]
    have hfun : (fun t : ℝ ↦ g (r • e₀ + t • b j)) = fun t : ℝ ↦ f √(r ^ 2 + t ^ 2) :=
      funext fun t ↦ by
        rw [hrep, norm_basis_ortho_add_sq i₀ j (Finset.ne_of_mem_erase hj) r t]
    rw [hfun]
    exact second_deriv_radial_perp hf hr
  rw [hterm0, Finset.sum_congr rfl htermj, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma taylor_order_three_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hodd : deriv f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0) :
    (fun r ↦ f r - (f 0 + deriv (deriv f) 0 / 2 * r ^ 2)) =O[𝓝[>] (0 : ℝ)]
      (fun r ↦ r ^ 4) := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (a := 0) (b := 1) (n := 3)
    ((hf.of_le (by simp)).contDiffOn)
  refine IsBigO.of_bound C ?_
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hmem] with r hr
  have hIcc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have ht := hC r hIcc
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hid : ∀ k : ℕ, iteratedDerivWithin k f (Icc (0 : ℝ) 1) 0 = iteratedDeriv k f 0 := fun k ↦
    iteratedDerivWithin_eq_iteratedDeriv huniq ((hf.of_le (by simp)).contDiffAt)
      (left_mem_Icc.mpr zero_le_one)
  have hpoly : taylorWithinEval f 3 (Icc (0 : ℝ) 1) 0 r =
      f 0 + deriv (deriv f) 0 / 2 * r ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hid 0, hid 1, hid 2, hid 3, iteratedDeriv_zero, iteratedDeriv_one,
      hodd.1, hodd.2]
    have h2 : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
      rw [iteratedDeriv_eq_iterate]; rfl
    rw [h2]
    norm_num [Nat.factorial]
    ring
  rw [hpoly] at ht
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos (pow_pos hr.1 4)] using ht

private lemma taylor_deriv_order_two_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hodd : deriv f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0) :
    (fun r ↦ deriv f r - deriv (deriv f) 0 * r) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 3) := by
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (a := 0) (b := 1) (n := 2)
    ((hdf.of_le (by simp)).contDiffOn)
  refine IsBigO.of_bound C ?_
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hmem] with r hr
  have hIcc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have ht := hC r hIcc
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hid : ∀ k : ℕ, iteratedDerivWithin k (deriv f) (Icc (0 : ℝ) 1) 0 =
      iteratedDeriv (k + 1) f 0 := fun k ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq ((hdf.of_le (by simp)).contDiffAt)
      (left_mem_Icc.mpr zero_le_one), ← iteratedDeriv_succ']
  have hpoly : taylorWithinEval (deriv f) 2 (Icc (0 : ℝ) 1) 0 r = deriv (deriv f) 0 * r := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hid 0, hid 1, hid 2, iteratedDeriv_one, hodd.1, hodd.2]
    have h2 : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
      rw [iteratedDeriv_eq_iterate]; rfl
    rw [h2]
    norm_num [Nat.factorial]
    ring
  rw [hpoly] at ht
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos (pow_pos hr.1 3)] using ht

private lemma radial_exp_decay {m : ℕ} {δ : ℝ} {f₁ V : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₁_pos : ∀ r : ℝ, 0 < f₁ r)
    (hode : ∀ r : ℝ, 0 < r → deriv (deriv f₁) r + ((m : ℝ) / r) * deriv f₁ r -
      V r * f₁ r + δ * f₁ r ^ 3 = 0)
    (hf₁_lim : Tendsto f₁ atTop (𝓝 0)) (hV_lim : Tendsto V atTop (𝓝 1))
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hbd : ∀ r : ℝ, 0 ≤ r → f₁ r ≤ C₀ * Real.exp (-(1 / 2) * r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      |f₁ r| + |deriv f₁ r| ≤ C * Real.exp (-(1 / 2) * r) := by
  have hq_lim : Tendsto (fun r ↦ V r - δ * f₁ r ^ 2) atTop (𝓝 1) := by
    simpa only [pow_two, mul_zero, sub_zero] using hV_lim.sub ((hf₁_lim.pow 2).const_mul δ)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (hq_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let R : ℝ := max R₁ 1
  have hR_ge1 : 1 ≤ R := le_max_right R₁ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hq_pos : ∀ r : ℝ, R ≤ r → 0 < V r - δ * f₁ r ^ 2 := fun r hr ↦
    lt_trans (by norm_num) (hR₁ r ((le_max_left R₁ 1).trans hr))
  have hdf_cont : Continuous (deriv f₁) := (contDiff_infty_iff_deriv.mp hf₁).2.continuous
  have hrm_mono : StrictMonoOn (fun r : ℝ ↦ r ^ m * deriv f₁ r) (Ici R) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici R)
      (((continuous_id.pow m).mul hdf_cont).continuousOn) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := lt_trans hR_pos hr
    have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ m) ((m : ℝ) * r ^ (m - 1)) r := by
      simpa using hasDerivAt_pow m r
    have hdf_d : HasDerivAt (deriv f₁) (deriv (deriv f₁) r) r :=
      ((contDiff_infty_iff_deriv.mp hf₁).2.differentiable (by simp) r).hasDerivAt
    have hprod := hpow_d.mul hdf_d
    rw [show (fun r : ℝ ↦ r ^ m * deriv f₁ r) = (fun s : ℝ ↦ s ^ m) * deriv f₁ from rfl,
      hprod.deriv]
    have hode_r := hode r hr_pos
    have hmul : (m : ℝ) * r ^ (m - 1) * deriv f₁ r + r ^ m * deriv (deriv f₁) r =
        r ^ m * (V r - δ * f₁ r ^ 2) * f₁ r := by
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hode_r
        simp; linarith
      | succ k =>
        have hpow : r ^ (k + 1) = r ^ k * r := by ring
        have hdiv : ((k + 1 : ℕ) : ℝ) / r * deriv f₁ r * r = ((k + 1 : ℕ) : ℝ) * deriv f₁ r := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hr_pos.ne']
        have heq1 : deriv (deriv f₁) r = -(((k + 1 : ℕ) : ℝ) / r) * deriv f₁ r +
            (V r - δ * f₁ r ^ 2) * f₁ r := by linarith
        rw [Nat.add_sub_cancel, heq1, mul_add, hpow]
        linear_combination -r ^ k * hdiv
    rw [hmul]
    exact mul_pos (mul_pos (pow_pos hr_pos m) (hq_pos r hr.le)) (hf₁_pos r)
  have hdf_neg : ∀ r : ℝ, R ≤ r → deriv f₁ r < 0 := fun r₀ hr₀ ↦ by
    by_contra hge; push Not at hge
    have hanti : StrictMonoOn f₁ (Ici (r₀ + 1)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (r₀ + 1)) hf₁.continuous.continuousOn
        fun r hr ↦ ?_
      rw [interior_Ici] at hr
      have hr_gt : r₀ < r := by linarith [Set.mem_Ioi.mp hr]
      have hgt := hrm_mono hr₀ (hr₀.trans hr_gt.le) hr_gt
      have h0 : 0 ≤ r₀ ^ m * deriv f₁ r₀ := mul_nonneg (pow_nonneg (hR_pos.trans_le hr₀).le m) hge
      exact pos_of_mul_pos_right (lt_of_le_of_lt h0 hgt)
        (pow_nonneg (hR_pos.trans_le (hr₀.trans hr_gt.le)).le m)
    have hle : ∀ᶠ r in atTop, f₁ (r₀ + 1) ≤ f₁ r := by
      filter_upwards [eventually_ge_atTop (r₀ + 1)] with r hr
      exact hanti.monotoneOn le_rfl hr hr
    linarith [ge_of_tendsto hf₁_lim hle, hf₁_pos (r₀ + 1)]
  have hdf_mono : StrictMonoOn (deriv f₁) (Ici R) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici R) hdf_cont.continuousOn fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := lt_trans hR_pos hr
    have hode_r := hode r hr_pos
    have hderiv_r : deriv (deriv f₁) r = -((m : ℝ) / r) * deriv f₁ r +
        (V r - δ * f₁ r ^ 2) * f₁ r := by linarith
    rw [hderiv_r]
    have h1 : 0 ≤ -((m : ℝ) / r) * deriv f₁ r := by
      have hm_nn : 0 ≤ (m : ℝ) / r := div_nonneg (Nat.cast_nonneg m) hr_pos.le
      nlinarith [hdf_neg r hr.le]
    have h2 : 0 < (V r - δ * f₁ r ^ 2) * f₁ r := mul_pos (hq_pos r hr.le) (hf₁_pos r)
    linarith
  obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := R + 1)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hdf_cont.abs.continuousOn
  let M' : ℝ := max |deriv f₁ tM| 1
  let C' : ℝ := max (C₀ * Real.exp (1 / 2)) (M' * Real.exp ((1 / 2) * (R + 1)))
  refine ⟨C₀ + C', by positivity, fun r hr ↦ ?_⟩
  have hval : |f₁ r| ≤ C₀ * Real.exp (-(1 / 2) * r) := by
    rw [abs_of_pos (hf₁_pos r)]
    exact hbd r (by linarith)
  have hder : |deriv f₁ r| ≤ C' * Real.exp (-(1 / 2) * r) := by
    by_cases hbig : R + 1 ≤ r
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f₁ (deriv f₁) (show r - 1 < r by linarith)
        hf₁.continuous.continuousOn fun s _ ↦ (hf₁.differentiable (by simp) s).hasDerivAt
      rw [show r - (r - 1) = 1 by ring, div_one] at hsl
      have hξ_mem : ξ ∈ Ici R := by rw [mem_Ici]; linarith [hξ.1, hbig]
      have hr_mem : r ∈ Ici R := by rw [mem_Ici]; linarith [hbig]
      have hmono_ξ : deriv f₁ ξ ≤ deriv f₁ r := hdf_mono.monotoneOn hξ_mem hr_mem hξ.2.le
      rw [abs_of_neg (hdf_neg r (by linarith))]
      have h1 : -deriv f₁ r ≤ f₁ (r - 1) := by linarith [hf₁_pos r]
      have h2 : f₁ (r - 1) ≤ (C₀ * Real.exp (1 / 2)) * Real.exp (-(1 / 2) * r) := by
        calc f₁ (r - 1) ≤ C₀ * Real.exp (-(1 / 2) * (r - 1)) := hbd (r - 1) (by linarith)
          _ = (C₀ * Real.exp (1 / 2)) * Real.exp (-(1 / 2) * r) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · push Not at hbig
      have hbd' : |deriv f₁ r| ≤ M' := (htM ⟨hr, hbig.le⟩).trans (le_max_left _ _)
      have hexp1 : (1 : ℝ) ≤ Real.exp ((1 / 2) * (R + 1)) * Real.exp (-(1 / 2) * r) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc |deriv f₁ r| ≤ M' * 1 := by linarith
        _ ≤ M' * (Real.exp ((1 / 2) * (R + 1)) * Real.exp (-(1 / 2) * r)) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = (M' * Real.exp ((1 / 2) * (R + 1))) * Real.exp (-(1 / 2) * r) := by ring
        _ ≤ C' * Real.exp (-(1 / 2) * r) := by gcongr; exact le_max_right _ _
  linarith

end RadialCalculus

/-! ### Main common-potential asymptotic and Pohozaev results -/

section MainTheorems

private lemma lemma3_2_aux {N : ℕ} (hN : N = 2 ∨ N = 3) (hN0 : 0 < N) {μ₁ μ₂ β : ℝ} (hβ : 0 < β)
    (hmin : β < min μ₁ μ₂) {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    let f₁ := radialProfile hN0 y₁
    let f₂ := radialProfile hN0 y₂
    let Y₁ := f₁ 0
    let Y₂ := f₂ 0
    let V₀ := 1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * Y₁ ^ 2 + normTheta₂ μ₁ μ₂ β * Y₂ ^ 2)
    ContDiff ℝ ∞ f₁ ∧ ContDiff ℝ ∞ f₂ ∧
      (∀ r : ℝ, f₁ (-r) = f₁ r ∧ f₂ (-r) = f₂ r) ∧
      (∀ x : ℝ^[N],
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₁) x = f₁ ‖x‖ ∧
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₂) x = f₂ ‖x‖) ∧
      (∀ r : ℝ, 0 < f₁ r ∧ 0 < f₂ r) ∧
      deriv f₁ 0 = 0 ∧ deriv f₂ 0 = 0 ∧
      deriv (deriv f₁) 0 = (V₀ * Y₁ - normDelta μ₁ μ₂ β * Y₁ ^ 3) / (N : ℝ) ∧
      deriv (deriv f₂) 0 = (V₀ * Y₂ - normDelta μ₁ μ₂ β * Y₂ ^ 3) / (N : ℝ) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv f₁) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f₁ r -
          (1 - normEps μ₁ μ₂ β *
            pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r) * f₁ r +
          normDelta μ₁ μ₂ β * f₁ r ^ 3 = 0) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv f₂) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f₂ r -
          (1 - normEps μ₁ μ₂ β *
            pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r) * f₂ r +
          normDelta μ₁ μ₂ β * f₂ r ^ 3 = 0) ∧
      ((fun r ↦ f₁ r - (Y₁ + (V₀ * Y₁ - normDelta μ₁ μ₂ β * Y₁ ^ 3) / (2 * (N : ℝ)) * r ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 4)) ∧
      ((fun r ↦ f₂ r - (Y₂ + (V₀ * Y₂ - normDelta μ₁ μ₂ β * Y₂ ^ 3) / (2 * (N : ℝ)) * r ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 4)) ∧
      ((fun r ↦ deriv f₁ r - (V₀ * Y₁ - normDelta μ₁ μ₂ β * Y₁ ^ 3) / (N : ℝ) * r)
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 3)) ∧
      ((fun r ↦ deriv f₂ r - (V₀ * Y₂ - normDelta μ₁ μ₂ β * Y₂ ^ 3) / (N : ℝ) * r)
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 3)) ∧
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ r : ℝ, 1 ≤ r →
        |f₁ r| + |deriv f₁ r| ≤ C * Real.exp (-κ * r) ∧
        |f₂ r| + |deriv f₂ r| ≤ C * Real.exp (-κ * r) := by
  dsimp only
  obtain ⟨hg₁_inf, hg₂_inf, hug₁, hug₂, hg_pos, hpde₁, hpde₂, hg₁_lim, hg₂_lim,
      C₀, hC₀_pos, hexp⟩ :=
    exists_classical_pos_smooth_of_isWeakCommonPotSol hN hβ hmin hsol
      hy₁_pos.ne_zero hy₂_pos.ne_zero hy₁_pos.ae_nonneg hy₂_pos.ae_nonneg
  let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₁)
  let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₂)
  let f₁ := radialProfile hN0 y₁
  let f₂ := radialProfile hN0 y₂
  let e₀ : ℝ^[N] := EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN0⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hray_cd : ContDiff ℝ ∞ (fun r : ℝ ↦ r • e₀) := contDiff_id.smul contDiff_const
  have hf₁_def : f₁ = fun r ↦ g₁ (r • e₀) := radialProfile_def hN0 y₁
  have hf₂_def : f₂ = fun r ↦ g₂ (r • e₀) := radialProfile_def hN0 y₂
  have hf₁_inf : ContDiff ℝ ∞ f₁ := by rw [hf₁_def]; exact hg₁_inf.comp hray_cd
  have hf₂_inf : ContDiff ℝ ∞ f₂ := by rw [hf₂_def]; exact hg₂_inf.comp hray_cd
  have hf₁_even : ∀ r : ℝ, f₁ (-r) = f₁ r := fun r ↦
    hy₁_rad.radialProfile_even hN0 hug₁ hg₁_inf.continuous r
  have hf₂_even : ∀ r : ℝ, f₂ (-r) = f₂ r := fun r ↦
    hy₂_rad.radialProfile_even hN0 hug₂ hg₂_inf.continuous r
  have hrep₁ : ∀ x : ℝ^[N], g₁ x = f₁ ‖x‖ := fun x ↦
    hy₁_rad.preciseRepresentative_eq_radialProfile hN0 hug₁ hg₁_inf.continuous x
  have hrep₂ : ∀ x : ℝ^[N], g₂ x = f₂ ‖x‖ := fun x ↦
    hy₂_rad.preciseRepresentative_eq_radialProfile hN0 hug₂ hg₂_inf.continuous x
  have hf_pos : ∀ r : ℝ, 0 < f₁ r ∧ 0 < f₂ r := fun r ↦ by
    rw [hf₁_def, hf₂_def]; exact hg_pos (r • e₀)
  have hodd₁ := iteratedDeriv_even_zero hf₁_inf hf₁_even
  have hodd₂ := iteratedDeriv_even_zero hf₂_inf hf₂_even
  have hΔ0_₁ : Δ g₁ 0 = (N : ℝ) * deriv (deriv f₁) 0 := by
    rw [laplacian_radial_origin hN0 hg₁_inf
      (hy₁_rad.preciseRepresentative_comp_isometry hug₁ hg₁_inf.continuous), ← hf₁_def]
  have hΔ0_₂ : Δ g₂ 0 = (N : ℝ) * deriv (deriv f₂) 0 := by
    rw [laplacian_radial_origin hN0 hg₂_inf
      (hy₂_rad.preciseRepresentative_comp_isometry hug₂ hg₂_inf.continuous), ← hf₂_def]
  have hpde0_₁ : -Δ g₁ 0 +
      (1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * g₁ 0 ^ 2 + normTheta₂ μ₁ μ₂ β * g₂ 0 ^ 2)) *
        g₁ 0 = normDelta μ₁ μ₂ β * g₁ 0 ^ 3 := hpde₁ 0
  have hpde0_₂ : -Δ g₂ 0 +
      (1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * g₁ 0 ^ 2 + normTheta₂ μ₁ μ₂ β * g₂ 0 ^ 2)) *
        g₂ 0 = normDelta μ₁ μ₂ β * g₂ 0 ^ 3 := hpde₂ 0
  have hg0_₁ : g₁ 0 = f₁ 0 := (radialProfile_zero hN0 y₁).symm
  have hg0_₂ : g₂ 0 = f₂ 0 := (radialProfile_zero hN0 y₂).symm
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hdd0_₁ : deriv (deriv f₁) 0 =
      ((1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * f₁ 0 ^ 2 + normTheta₂ μ₁ μ₂ β * f₂ 0 ^ 2)) *
        f₁ 0 - normDelta μ₁ μ₂ β * f₁ 0 ^ 3) / (N : ℝ) := by
    rw [hΔ0_₁, hg0_₁, hg0_₂] at hpde0_₁
    exact eq_div_of_mul_eq hN_ne (by linarith)
  have hdd0_₂ : deriv (deriv f₂) 0 =
      ((1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * f₁ 0 ^ 2 + normTheta₂ μ₁ μ₂ β * f₂ 0 ^ 2)) *
        f₂ 0 - normDelta μ₁ μ₂ β * f₂ 0 ^ 3) / (N : ℝ) := by
    rw [hΔ0_₂, hg0_₁, hg0_₂] at hpde0_₂
    exact eq_div_of_mul_eq hN_ne (by linarith)
  have hode₁ : ∀ r : ℝ, 0 < r →
      deriv (deriv f₁) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f₁ r -
        (1 - normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r) *
          f₁ r + normDelta μ₁ μ₂ β * f₁ r ^ 3 = 0 := fun r hr ↦ by
    have hΔ := laplacian_radial_pos hN0 hg₁_inf f₁ hf₁_inf hrep₁ hr
    have hp : -Δ g₁ (r • e₀) + (1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * g₁ (r • e₀) ^ 2 +
        normTheta₂ μ₁ μ₂ β * g₂ (r • e₀) ^ 2)) * g₁ (r • e₀) =
        normDelta μ₁ μ₂ β * g₁ (r • e₀) ^ 3 := hpde₁ (r • e₀)
    have hr1 : g₁ (r • e₀) = f₁ r := (radialProfile_apply hN0 y₁ r).symm
    have hr2 : g₂ (r • e₀) = f₂ r := (radialProfile_apply hN0 y₂ r).symm
    rw [hΔ, hr1, hr2] at hp
    rw [pohPotP_apply]
    linarith
  have hode₂ : ∀ r : ℝ, 0 < r →
      deriv (deriv f₂) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f₂ r -
        (1 - normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r) *
          f₂ r + normDelta μ₁ μ₂ β * f₂ r ^ 3 = 0 := fun r hr ↦ by
    have hΔ := laplacian_radial_pos hN0 hg₂_inf f₂ hf₂_inf hrep₂ hr
    have hp : -Δ g₂ (r • e₀) + (1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * g₁ (r • e₀) ^ 2 +
        normTheta₂ μ₁ μ₂ β * g₂ (r • e₀) ^ 2)) * g₂ (r • e₀) =
        normDelta μ₁ μ₂ β * g₂ (r • e₀) ^ 3 := hpde₂ (r • e₀)
    have hr1 : g₁ (r • e₀) = f₁ r := (radialProfile_apply hN0 y₁ r).symm
    have hr2 : g₂ (r • e₀) = f₂ r := (radialProfile_apply hN0 y₂ r).symm
    rw [hΔ, hr1, hr2] at hp
    rw [pohPotP_apply]
    linarith
  have htay₁ := taylor_order_three_isBigO hf₁_inf hodd₁
  have htay₂ := taylor_order_three_isBigO hf₂_inf hodd₂
  have hdtay₁ := taylor_deriv_order_two_isBigO hf₁_inf hodd₁
  have hdtay₂ := taylor_deriv_order_two_isBigO hf₂_inf hodd₂
  rw [hdd0_₁] at htay₁ hdtay₁
  rw [hdd0_₂] at htay₂ hdtay₂
  have hcocomp : Tendsto (fun r : ℝ ↦ r • e₀) atTop (cocompact ℝ^[N]) := by
    rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
    dsimp only [id_eq]
    by_cases hr : 0 ≤ r
    · rw [norm_smul, Real.norm_of_nonneg hr, he₀, mul_one]
    · linarith [norm_nonneg (r • e₀)]
  have hf₁_lim : Tendsto f₁ atTop (𝓝 0) := by
    rw [hf₁_def]; exact hg₁_lim.comp hcocomp
  have hf₂_lim : Tendsto f₂ atTop (𝓝 0) := by
    rw [hf₂_def]; exact hg₂_lim.comp hcocomp
  let V : ℝ → ℝ := fun s ↦
    1 - normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ s
  have hV_lim : Tendsto V atTop (𝓝 1) := by
    have hP : Tendsto (pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂) atTop (𝓝 0) := by
      rw [pohPotP_def]
      simpa only [pow_two, mul_zero, add_zero] using
        ((hf₁_lim.pow 2).const_mul _).add ((hf₂_lim.pow 2).const_mul _)
    simpa only [V, mul_zero, sub_zero] using tendsto_const_nhds.sub (hP.const_mul _)
  have hbd₁ : ∀ r : ℝ, 0 ≤ r → f₁ r ≤ C₀ * Real.exp (-(1 / 2) * r) := fun r hr ↦ by
    have h := (hexp (r • e₀)).1
    rw [norm_smul, Real.norm_of_nonneg hr, he₀, mul_one] at h
    rwa [hf₁_def]
  have hbd₂ : ∀ r : ℝ, 0 ≤ r → f₂ r ≤ C₀ * Real.exp (-(1 / 2) * r) := fun r hr ↦ by
    have h := (hexp (r • e₀)).2
    rw [norm_smul, Real.norm_of_nonneg hr, he₀, mul_one] at h
    rwa [hf₂_def]
  obtain ⟨C₁, hC₁, hexp₁⟩ := radial_exp_decay (V := V) hf₁_inf (fun r ↦ (hf_pos r).1) hode₁
    hf₁_lim hV_lim hC₀_pos hbd₁
  obtain ⟨C₂, hC₂, hexp₂⟩ := radial_exp_decay (V := V) hf₂_inf (fun r ↦ (hf_pos r).2) hode₂
    hf₂_lim hV_lim hC₀_pos hbd₂
  refine ⟨hf₁_inf, hf₂_inf, fun r ↦ ⟨hf₁_even r, hf₂_even r⟩, fun x ↦ ⟨hrep₁ x, hrep₂ x⟩,
    hf_pos, hodd₁.1, hodd₂.1, hdd0_₁, hdd0_₂, hode₁, hode₂, ?_, ?_, hdtay₁, hdtay₂,
    max C₁ C₂, 1 / 2, lt_max_of_lt_left hC₁, by norm_num, fun r hr ↦ ⟨?_, ?_⟩⟩
  · simpa only [div_div, mul_comm (N : ℝ) 2] using htay₁
  · simpa only [div_div, mul_comm (N : ℝ) 2] using htay₂
  · exact (hexp₁ r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hexp₂ r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Smooth radial profiles, origin expansions, and exponential decay**: for
$N \in \{2, 3\}$ and $0 < \beta < \min\{\mu_1, \mu_2\}$, every positive radial weak solution
$(y_1, y_2)$ of the common-potential system `IsWeakCommonPotSol` has smooth ($C^\infty$), even,
globally positive radial profiles solving $y_i'' + \frac{m}{r} y_i' - \mathcal{V} y_i + \delta
y_i^3 = 0$ on $(0, \infty)$, satisfying the origin Taylor expansions to orders $O(r^4)$ and $O(r^3)$
and exponential decay $|y_i(r)| + |y_i'(r)| \le C e^{-\kappa r}$ for $r \ge 1$. -/
theorem lemma3_2 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    let hN0 : 0 < N := by omega
    let f₁ := radialProfile hN0 y₁
    let f₂ := radialProfile hN0 y₂
    let m := N - 1
    let δ := normDelta μ₁ μ₂ β
    let ε := normEps μ₁ μ₂ β
    let θ₁ := normTheta₁ μ₁ μ₂ β
    let θ₂ := normTheta₂ μ₁ μ₂ β
    let Y₁ := f₁ 0
    let Y₂ := f₂ 0
    let V₀ := 1 - ε * (θ₁ * Y₁ ^ 2 + θ₂ * Y₂ ^ 2)
    ContDiff ℝ ∞ f₁ ∧ ContDiff ℝ ∞ f₂ ∧
      (∀ r : ℝ, f₁ (-r) = f₁ r ∧ f₂ (-r) = f₂ r) ∧
      (∀ x : ℝ^[N],
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₁) x = f₁ ‖x‖ ∧
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value y₂) x = f₂ ‖x‖) ∧
      (∀ r : ℝ, 0 < f₁ r ∧ 0 < f₂ r) ∧
      deriv f₁ 0 = 0 ∧ deriv f₂ 0 = 0 ∧
      deriv (deriv f₁) 0 = (V₀ * Y₁ - δ * Y₁ ^ 3) / (N : ℝ) ∧
      deriv (deriv f₂) 0 = (V₀ * Y₂ - δ * Y₂ ^ 3) / (N : ℝ) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv f₁) r + ((m : ℝ) / r) * deriv f₁ r -
          (1 - ε * pohPotP θ₁ θ₂ f₁ f₂ r) * f₁ r + δ * f₁ r ^ 3 = 0) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv f₂) r + ((m : ℝ) / r) * deriv f₂ r -
          (1 - ε * pohPotP θ₁ θ₂ f₁ f₂ r) * f₂ r + δ * f₂ r ^ 3 = 0) ∧
      ((fun r ↦ f₁ r - (Y₁ + (V₀ * Y₁ - δ * Y₁ ^ 3) / (2 * (N : ℝ)) * r ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 4)) ∧
      ((fun r ↦ f₂ r - (Y₂ + (V₀ * Y₂ - δ * Y₂ ^ 3) / (2 * (N : ℝ)) * r ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 4)) ∧
      ((fun r ↦ deriv f₁ r - (V₀ * Y₁ - δ * Y₁ ^ 3) / (N : ℝ) * r)
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 3)) ∧
      ((fun r ↦ deriv f₂ r - (V₀ * Y₂ - δ * Y₂ ^ 3) / (N : ℝ) * r)
        =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 3)) ∧
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ r : ℝ, 1 ≤ r →
        |f₁ r| + |deriv f₁ r| ≤ C * Real.exp (-κ * r) ∧
        |f₂ r| + |deriv f₂ r| ≤ C * Real.exp (-κ * r) :=
  lemma3_2_aux hN (by omega) hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos

/-- Origin $O(r^2)$ deviation estimate $y_i(r) - Y_i = O(r^2)$ as $r \to 0^+$ from
`lemma3_2`. -/
theorem lemma3_2_sub_isBigO {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β)
    (hmin : β < min μ₁ μ₂) {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    let f₁ := radialProfile (by omega) y₁
    let f₂ := radialProfile (by omega) y₂
    (fun r ↦ f₁ r - f₁ 0) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) ∧
      (fun r ↦ f₂ r - f₂ 0) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htay₁, htay₂, _, _, _⟩ :=
    lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  have hr_one : (fun r : ℝ ↦ r) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    isBigO_const_of_tendsto continuousAt_id.continuousWithinAt.tendsto one_ne_zero
  have hr2 : (fun r : ℝ ↦ r ^ 4) =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r ^ 2) := by
    have h := (hr_one.pow 2).mul (isBigO_refl (fun r : ℝ ↦ r ^ 2) (𝓝[>] (0 : ℝ)))
    exact h.congr (fun r ↦ by ring) (fun r ↦ by ring)
  set f₁ := radialProfile (by omega) y₁
  set f₂ := radialProfile (by omega) y₂
  set V₀ := 1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * f₁ 0 ^ 2 + normTheta₂ μ₁ μ₂ β * f₂ 0 ^ 2)
  set c₁ := (V₀ * f₁ 0 - normDelta μ₁ μ₂ β * f₁ 0 ^ 3) / (2 * (N : ℝ))
  set c₂ := (V₀ * f₂ 0 - normDelta μ₁ μ₂ β * f₂ 0 ^ 3) / (2 * (N : ℝ))
  have h1 : (fun r ↦ f₁ r - f₁ 0) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) :=
    ((htay₁.trans hr2).add ((isBigO_refl (fun r : ℝ ↦ r ^ 2)
      (𝓝[>] (0 : ℝ))).const_mul_left c₁)).congr_left fun r ↦ by dsimp only [c₁, V₀]; ring
  have h2 : (fun r ↦ f₂ r - f₂ 0) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) :=
    ((htay₂.trans hr2).add ((isBigO_refl (fun r : ℝ ↦ r ^ 2)
      (𝓝[>] (0 : ℝ))).const_mul_left c₂)).congr_left fun r ↦ by dsimp only [c₂, V₀]; ring
  exact ⟨h1, h2⟩

/-- Origin $O(r)$ derivative estimate $y_i'(r) = O(r)$ as $r \to 0^+$ from
`lemma3_2`. -/
theorem lemma3_2_deriv_isBigO {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β)
    (hmin : β < min μ₁ μ₂) {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    let f₁ := radialProfile (by omega) y₁
    let f₂ := radialProfile (by omega) y₂
    deriv f₁ =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r) ∧
      deriv f₂ =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hdtay₁, hdtay₂, _⟩ :=
    lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  have hr_one : (fun r : ℝ ↦ r) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    isBigO_const_of_tendsto continuousAt_id.continuousWithinAt.tendsto one_ne_zero
  have hr3 : (fun r : ℝ ↦ r ^ 3) =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r) := by
    have h := (hr_one.pow 2).mul (isBigO_refl (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)))
    exact h.congr (fun r ↦ by ring) (fun r ↦ by ring)
  set f₁ := radialProfile (by omega) y₁
  set f₂ := radialProfile (by omega) y₂
  set V₀ := 1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * f₁ 0 ^ 2 + normTheta₂ μ₁ μ₂ β * f₂ 0 ^ 2)
  set c₁ := (V₀ * f₁ 0 - normDelta μ₁ μ₂ β * f₁ 0 ^ 3) / (N : ℝ)
  set c₂ := (V₀ * f₂ 0 - normDelta μ₁ μ₂ β * f₂ 0 ^ 3) / (N : ℝ)
  have h1 : deriv f₁ =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r) :=
    ((hdtay₁.trans hr3).add ((isBigO_refl (fun r : ℝ ↦ r)
      (𝓝[>] (0 : ℝ))).const_mul_left c₁)).congr_left fun r ↦ by dsimp only [c₁, V₀]; ring
  have h2 : deriv f₂ =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r) :=
    ((hdtay₂.trans hr3).add ((isBigO_refl (fun r : ℝ ↦ r)
      (𝓝[>] (0 : ℝ))).const_mul_left c₂)).congr_left fun r ↦ by dsimp only [c₂, V₀]; ring
  exact ⟨h1, h2⟩

/-- **Corrected Pohozaev derivative identity**: along any positive radial weak solution
$(y_1, y_2)$ of the common-potential system ($N \in \{2, 3\}$, $0 < \beta < \min\{\mu_1, \mu_2\}$),
$\mathscr{K} \in C^1((0, \infty))$ satisfies
$\mathscr{K}'(r) = \frac{m a(r) P(r)}{3 r} \left(\frac{(3 - m)(2 m - 3)}{9 r^2} - 1\right)$ for
every $r > 0$. -/
theorem lemma4_2 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    let f₁ := radialProfile (by omega) y₁
    let f₂ := radialProfile (by omega) y₂
    ContDiffOn ℝ 1 (pohCorrK (N - 1) (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
        (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂) (Set.Ioi 0) ∧
      ∀ r : ℝ, 0 < r →
        HasDerivAt (pohCorrK (N - 1) (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
          (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂)
          ((((N - 1 : ℕ) : ℝ) * pohWeightA (N - 1) r *
            pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r / (3 * r)) *
            ((3 - ((N - 1 : ℕ) : ℝ)) * (2 * ((N - 1 : ℕ) : ℝ) - 3) / (9 * r ^ 2) - 1)) r := by
  obtain ⟨hf₁, hf₂, _, _, _, _, _, _, _, hode₁, hode₂, _⟩ :=
    lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  exact pohCorrK_contDiffOn_and_hasDerivAt N (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
    (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) _ _
    ((hf₁.of_le (by norm_num)).contDiffOn) ((hf₂.of_le (by norm_num)).contDiffOn)
    hode₁ hode₂

/-- **Asymptotics of the Pohozaev functionals**: along any positive radial weak solution
$(y_1, y_2)$ of the common-potential system ($N \in \{2, 3\}$, $0 < \beta < \min\{\mu_1, \mu_2\}$),
$P_0 = \theta_1 Y_1^2 + \theta_2 Y_2^2 > 0$, $\mathscr{K}(r) = \frac{a(r)}{9 r^2} P_0 + O(a(r))$
as $r \to 0^+$, $\lim_{r \to 0^+} \mathscr{K}(r) = 0$ when $N = 3$, and $J_1(r), J_2(r),
a(r) P(r)^2, \mathscr{K}(r)$ all tend to $0$ as $r \to \infty$. -/
theorem lemma4_3 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    let f₁ := radialProfile (by omega) y₁
    let f₂ := radialProfile (by omega) y₂
    let m := N - 1
    let δ := normDelta μ₁ μ₂ β
    let ε := normEps μ₁ μ₂ β
    let θ₁ := normTheta₁ μ₁ μ₂ β
    let θ₂ := normTheta₂ μ₁ μ₂ β
    let V := fun s ↦ 1 - ε * pohPotP θ₁ θ₂ f₁ f₂ s
    let P₀ := θ₁ * f₁ 0 ^ 2 + θ₂ * f₂ 0 ^ 2
    0 < P₀ ∧
      ((fun r ↦ pohCorrK m δ ε θ₁ θ₂ f₁ f₂ r -
          ((m : ℝ) * (3 - (m : ℝ)) / 18) * (pohWeightA m r / r ^ 2) * P₀)
        =O[𝓝[>] (0 : ℝ)] pohWeightA m) ∧
      ((fun r ↦ pohCorrK m δ ε θ₁ θ₂ f₁ f₂ r -
          (pohWeightA m r / (9 * r ^ 2)) * P₀)
        =O[𝓝[>] (0 : ℝ)] pohWeightA m) ∧
      (N = 3 → Tendsto (pohCorrK m δ ε θ₁ θ₂ f₁ f₂) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (pohCompJ m δ V f₁) atTop (𝓝 0) ∧
      Tendsto (pohCompJ m δ V f₂) atTop (𝓝 0) ∧
      Tendsto (fun r ↦ pohWeightA m r * (pohPotP θ₁ θ₂ f₁ f₂ r) ^ 2) atTop (𝓝 0) ∧
      Tendsto (pohCorrK m δ ε θ₁ θ₂ f₁ f₂) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hf_pos, _, _, _, _, _, _, _, _, _, _, C, κ, hC, hκ, hexp⟩ :=
    lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  have hsub := lemma3_2_sub_isBigO hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  have hder := lemma3_2_deriv_isBigO hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  obtain ⟨_, _, _, _, _, hθ₁, hθ₂, _, _, _, _, _⟩ := lemma3_1_params hβ hmin
  have hf0 := hf_pos 0
  have hP0 : 0 < normTheta₁ μ₁ μ₂ β * radialProfile (by omega) y₁ 0 ^ 2 +
      normTheta₂ μ₁ μ₂ β * radialProfile (by omega) y₂ 0 ^ 2 := by
    have h1 := hf0.1; have h2 := hf0.2; positivity
  have hasym0 := pohCorrK_asymptotics_zero N hN (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
    (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) _ _ _ _ hsub.1 hsub.2 hder.1 hder.2
  have hbd1 : ∀ r : ℝ, 1 ≤ r → |radialProfile (by omega) y₁ r| +
      |deriv (radialProfile (by omega) y₁) r| ≤ C * Real.exp (-κ * r) :=
    fun r hr ↦ (hexp r hr).1
  have hbd2 : ∀ r : ℝ, 1 ≤ r → |radialProfile (by omega) y₂ r| +
      |deriv (radialProfile (by omega) y₂) r| ≤ C * Real.exp (-κ * r) :=
    fun r hr ↦ (hexp r hr).2
  have hV_bdd : ∃ M : ℝ, ∀ᶠ r in atTop,
      |1 - normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
        (radialProfile (by omega) y₁) (radialProfile (by omega) y₂) r| ≤ M := by
    refine ⟨1 + |normEps μ₁ μ₂ β| * (|normTheta₁ μ₁ μ₂ β| + |normTheta₂ μ₁ μ₂ β|) * C ^ 2, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hexp_le : Real.exp (-κ * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hκ.le])
    have h1le : |radialProfile (by omega) y₁ r| ≤ C := by
      have hbd := hbd1 r hr
      have hnon : 0 ≤ |deriv (radialProfile (by omega) y₁) r| := abs_nonneg _
      nlinarith [mul_le_of_le_one_right hC.le hexp_le]
    have h2le : |radialProfile (by omega) y₂ r| ≤ C := by
      have hbd := hbd2 r hr
      have hnon : 0 ≤ |deriv (radialProfile (by omega) y₂) r| := abs_nonneg _
      nlinarith [mul_le_of_le_one_right hC.le hexp_le]
    have hP_le : |pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
        (radialProfile (by omega) y₁) (radialProfile (by omega) y₂) r| ≤
        (|normTheta₁ μ₁ μ₂ β| + |normTheta₂ μ₁ μ₂ β|) * C ^ 2 := by
      rw [pohPotP_apply]
      calc |normTheta₁ μ₁ μ₂ β * radialProfile (by omega) y₁ r ^ 2 +
              normTheta₂ μ₁ μ₂ β * radialProfile (by omega) y₂ r ^ 2|
          ≤ |normTheta₁ μ₁ μ₂ β * radialProfile (by omega) y₁ r ^ 2| +
              |normTheta₂ μ₁ μ₂ β * radialProfile (by omega) y₂ r ^ 2| := abs_add_le _ _
        _ = |normTheta₁ μ₁ μ₂ β| * |radialProfile (by omega) y₁ r| ^ 2 +
              |normTheta₂ μ₁ μ₂ β| * |radialProfile (by omega) y₂ r| ^ 2 := by
            rw [abs_mul, abs_mul, abs_sq, abs_sq, sq_abs, sq_abs]
        _ ≤ |normTheta₁ μ₁ μ₂ β| * C ^ 2 + |normTheta₂ μ₁ μ₂ β| * C ^ 2 := by gcongr
        _ = (|normTheta₁ μ₁ μ₂ β| + |normTheta₂ μ₁ μ₂ β|) * C ^ 2 := by ring
    have hsubV : |1 - normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
          (radialProfile (by omega) y₁) (radialProfile (by omega) y₂) r| ≤
        1 + |normEps μ₁ μ₂ β| * |pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
          (radialProfile (by omega) y₁) (radialProfile (by omega) y₂) r| := by
      simpa only [abs_one, abs_mul] using
        abs_sub (1 : ℝ) (normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
          (radialProfile (by omega) y₁) (radialProfile (by omega) y₂) r)
    nlinarith [abs_nonneg (normEps μ₁ μ₂ β)]
  refine ⟨hP0, hasym0.1, hasym0.2.1, hasym0.2.2,
    pohCompJ_tendsto_zero (N - 1) (normDelta μ₁ μ₂ β) _ _ hC hκ hV_bdd hbd1,
    pohCompJ_tendsto_zero (N - 1) (normDelta μ₁ μ₂ β) _ _ hC hκ hV_bdd hbd2,
    pohWeightA_mul_P_sq_tendsto_zero (N - 1) (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
      _ _ hC hκ hbd1 hbd2,
    pohCorrK_tendsto_zero (N - 1) (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) _ _ hC hκ hbd1 hbd2⟩

/-- **Strict positivity of the system Pohozaev functionals**: for $N \in \{2, 3\}$,
$0 < \beta < \min\{\mu_1, \mu_2\}$, and any positive radial weak solution $(y_1, y_2)$ of the
common-potential system, both $\mathscr{K}(r) > 0$ and
$\mathscr{J}(r) = \mathscr{K}(r) + \frac{\varepsilon a(r)}{4} P(r)^2 > 0$ hold for every
$r > 0$. -/
theorem prop4_4 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    let f₁ := radialProfile (by omega) y₁
    let f₂ := radialProfile (by omega) y₂
    ∀ r : ℝ, 0 < r →
      0 < pohCorrK (N - 1) (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
          (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r ∧
        pohSumJ (N - 1) (normDelta μ₁ μ₂ β) (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
            (fun s ↦ 1 - normEps μ₁ μ₂ β *
              pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ s) f₁ f₂ r =
          pohCorrK (N - 1) (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
              (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r +
            (normEps μ₁ μ₂ β * pohWeightA (N - 1) r / 4) *
              (pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r) ^ 2 ∧
        0 < pohSumJ (N - 1) (normDelta μ₁ μ₂ β) (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
          (fun s ↦ 1 - normEps μ₁ μ₂ β *
            pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ s) f₁ f₂ r := by
  obtain ⟨_, _, _, _, hf_pos, _⟩ := lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  have h42 := lemma4_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  obtain ⟨_, _, _, hK_zero, _, _, _, hK_atTop⟩ :=
    lemma4_3 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  obtain ⟨_, _, _, _, hε, hθ₁, hθ₂, _, _, _, _, _⟩ := lemma3_1_params hβ hmin
  have hpos := pohCorrK_pos_and_pohSumJ_pos N hN (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
    (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) hε hθ₁ hθ₂ _ _
    (fun r _ ↦ hf_pos r) h42.2 hK_atTop hK_zero
  exact fun r hr ↦ ⟨(hpos r hr).1, by rw [pohCorrK_apply]; ring, (hpos r hr).2⟩

end MainTheorems

end Papers.arxiv_2607_28279
