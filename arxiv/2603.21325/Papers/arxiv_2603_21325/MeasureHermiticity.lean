module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.DynamicalSymmetry
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified Inner Product and Operator Hermiticity

Full-measure property of `regDomain N`, modified inner product `\langle \psi_1 | \psi_2 \rangle
= \int r^{-1} \psi_1^*(x) \psi_2(x) d^N x` and polar disintegration (`\eqref{measure}`), compactly
supported smooth test space `𝓓(regDomainOpens N, ℂ)`, standard-`L^2` Hermiticity (`p_r`, `\pi_i`,
`L_{ij}`), and modified-measure Hermiticity (`L_{ij}`, `K_\alpha`, `\Theta_E`, `\Gamma_i`,
`A_{\sigma i}`, `\bar K_\pm`) from `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`).

## Main declarations

- `volume_regDomain_compl`, `ae_mem_regDomain`, `ae_toSphere_mem_regDomain`
- `stdInner`, `modInner`, `modInner_eq_integral_Ioi_toSphere`,
  `modInner_eq_integral_Ioi_toSphere_of_two_le`
- `testFunToRegFun`, `regFunToTestFun`, `testFun_integrable_stdInner`,
  `testFun_integrable_modInner`, `testFun_exists_ne_zero`, `PreservesTestFun`, `testFunApplyOp`
- `integral_fderiv_basisVec_eq_zero`, `stdInner_pderivOp_skew`, `stdInner_dunklMomOp_hermitian`,
  `stdInner_radMomOp_hermitian`, `stdInner_dunklAngMomOp_hermitian`
- `modInner_dunklAngMomOp_hermitian`, `modInner_confGen_hermitian`,
  `modInner_equidistHam_hermitian`, `modInner_dynGamma_hermitian`, `modInner_dynVec_hermitian`,
  `modInner_rotConfPlus_adjoint_rotConfMinus`

## Source correspondence
`dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), §§3.1 (`463, 480`), 3.2 (`570`),
4.1 (`709--715`), 5.2 (`1255`).

## Formalization notes
None.
-/

namespace Papers.arxiv_2603_21325
public section
open scoped Distributions ContDiff RealInnerProductSpace Topology
open MeasureTheory

/-! ### Full-Measure Regular Domain -/

/-- For `1 ≤ N`, the singular locus `(regDomain N)ᶜ` has Lebesgue measure zero. -/
theorem volume_regDomain_compl (N : ℕ) (hN : 1 ≤ N) : volume (regDomain N)ᶜ = 0 := by
  rcases nonempty_regDomain hN with ⟨x₀, hx₀⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨x₀, 0, (mem_regDomain_iff.mp hx₀).1⟩⟩
  have hdiag : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      volume {x : EuclideanSpace ℝ (Fin N) | x p.1 = x p.2} = 0 := fun p hp ↦ by
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.ker
      ((EuclideanSpace.proj p.1 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).toLinearMap -
        (EuclideanSpace.proj p.2 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).toLinearMap)
    have hL : L ≠ ⊤ := fun ht ↦ by
      have hm : basisVec p.1 ∈ L := ht ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, LinearMap.sub_apply] at hm; simp [basisVec_apply, hp.symm] at hm
    rw [show {x : EuclideanSpace ℝ (Fin N) | x p.1 = x p.2} = (L : Set _) from by
      ext x; simp [L, sub_eq_zero]]
    exact Measure.addHaar_submodule volume L hL
  let pairs := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (measure_singleton 0) <|
    (measure_biUnion_null_iff pairs.finite_toSet.countable).mpr fun p hp ↦
      hdiag p (Finset.mem_filter.mp hp).2)
  rw [Set.mem_compl_iff, mem_regDomain_iff, not_and_or] at hx
  rcases hx with hx0 | hcol
  · exact Or.inl (not_not.mp hx0)
  · push Not at hcol; rcases hcol with ⟨i, j, hij, heq⟩
    exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) heq)

/-- Almost every point of `EuclideanSpace ℝ (Fin N)` lies in `regDomain N` when `1 ≤ N`. -/
theorem ae_mem_regDomain {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin N), x ∈ regDomain N := ae_iff.mpr (volume_regDomain_compl N hN)

/-- Almost every point on the unit sphere lies in `regDomain N` when `1 ≤ N`. -/
theorem ae_toSphere_mem_regDomain {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ∂volume.toSphere,
      (u : EuclideanSpace ℝ (Fin N)) ∈ regDomain N := by
  filter_upwards [Measure.ae_toSphere_ae_Ioi_of_ae volume (ae_mem_regDomain hN)] with u hu
  have hex : ∃ t : ℝ, 0 < t ∧ t • (u : EuclideanSpace ℝ (Fin N)) ∈ regDomain N := by
    by_contra hnone; push Not at hnone
    have hsub : Set.Ioi (0 : ℝ) ⊆
        {t : ℝ | ¬ (0 < t → t • (u : EuclideanSpace ℝ (Fin N)) ∈ regDomain N)} :=
      fun t ht hq ↦ hnone t ht (hq ht)
    have h0 : volume (Set.Ioi (0 : ℝ)) = 0 := measure_mono_null hsub (ae_iff.mp hu)
    rw [Real.volume_Ioi] at h0; simp at h0
  rcases hex with ⟨t, ht, hmem⟩
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using mem_regDomain_smul hmem (inv_ne_zero ht.ne')

/-! ### Standard and Modified Inner Products -/

private abbrev Wt (N : ℕ) := EuclideanSpace ℝ (Fin N) → ℝ

private noncomputable def wInner {N : ℕ} (w : Wt N) (f₁ f₂ : RegFun N) : ℂ :=
  ∫ x, (w x : ℂ) * star (f₁.extend x) * f₂.extend x

/-- Standard `L^2` inner product `\int \psi_1^*(x) \psi_2(x) d^N x`. -/
noncomputable def stdInner (N : ℕ) (f₁ f₂ : RegFun N) : ℂ :=
  ∫ x, star (f₁.extend x) * f₂.extend x

/-- Definitional unfolding lemma for `stdInner`. -/
theorem stdInner_def (N : ℕ) (f₁ f₂ : RegFun N) :
    stdInner N f₁ f₂ = ∫ x, star (f₁.extend x) * f₂.extend x := by rw [stdInner]

/-- Modified inner product `\langle \psi_1 | \psi_2 \rangle = \int r^{-1} \psi_1^* \psi_2 d^N x`
(`\eqref{measure}`, `dynCoul-archiv-final.tex:480`). -/
noncomputable def modInner (N : ℕ) (f₁ f₂ : RegFun N) : ℂ :=
  ∫ x, ((‖x‖⁻¹ : ℝ) : ℂ) * star (f₁.extend x) * f₂.extend x

/-- Definitional unfolding lemma for `modInner`. -/
theorem modInner_def (N : ℕ) (f₁ f₂ : RegFun N) :
    modInner N f₁ f₂ = ∫ x, ((‖x‖⁻¹ : ℝ) : ℂ) * star (f₁.extend x) * f₂.extend x := by
  rw [modInner]

private theorem std_eq_w {N : ℕ} (f₁ f₂ : RegFun N) :
    stdInner N f₁ f₂ = wInner (fun _ ↦ 1) f₁ f₂ := by rw [stdInner, wInner]; simp

private theorem mod_eq_w {N : ℕ} (f₁ f₂ : RegFun N) :
    modInner N f₁ f₂ = wInner (fun x ↦ ‖x‖⁻¹) f₁ f₂ := by rw [modInner, wInner]

private theorem w_conj {N : ℕ} (w : Wt N) (f₁ f₂ : RegFun N) :
    star (wInner w f₁ f₂) = wInner w f₂ f₁ := by
  rw [wInner, wInner, Complex.star_def, ← integral_conj]; congr 1; ext x
  simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

private theorem w_smulL {N : ℕ} (w : Wt N) (c : ℂ) (f₁ f₂ : RegFun N) :
    wInner w (c • f₁) f₂ = star c * wInner w f₁ f₂ := by
  rw [wInner, wInner, ← integral_const_mul]; congr 1; ext x; simp [star_mul]; ring

private theorem w_smulR {N : ℕ} (w : Wt N) (c : ℂ) (f₁ f₂ : RegFun N) :
    wInner w f₁ (c • f₂) = c * wInner w f₁ f₂ := by
  rw [wInner, wInner, ← integral_const_mul]; congr 1; ext x; simp; ring

private theorem w_addL0 {N : ℕ} (w : Wt N) (f₁ f₂ g : RegFun N)
    (h₁ : Integrable (fun x ↦ (w x : ℂ) * star (f₁.extend x) * g.extend x))
    (h₂ : Integrable (fun x ↦ (w x : ℂ) * star (f₂.extend x) * g.extend x)) :
    wInner w (f₁ + f₂) g = wInner w f₁ g + wInner w f₂ g := by
  rw [wInner, wInner, wInner, ← integral_add h₁ h₂]; congr 1; ext x; simp [add_mul, mul_add]

private theorem w_addR0 {N : ℕ} (w : Wt N) (f g₁ g₂ : RegFun N)
    (h₁ : Integrable (fun x ↦ (w x : ℂ) * star (f.extend x) * g₁.extend x))
    (h₂ : Integrable (fun x ↦ (w x : ℂ) * star (f.extend x) * g₂.extend x)) :
    wInner w f (g₁ + g₂) = wInner w f g₁ + wInner w f g₂ := by
  rw [wInner, wInner, wInner, ← integral_add h₁ h₂]; congr 1; ext x; simp [mul_add]

/-- Conjugate symmetry of `stdInner`. -/
theorem stdInner_conj_symm {N : ℕ} (f₁ f₂ : RegFun N) : star (stdInner N f₁ f₂) =
    stdInner N f₂ f₁ := by simp_rw [std_eq_w]; exact w_conj _ f₁ f₂

/-- Conjugate symmetry of `modInner`. -/
theorem modInner_conj_symm {N : ℕ} (f₁ f₂ : RegFun N) : star (modInner N f₁ f₂) =
    modInner N f₂ f₁ := by simp_rw [mod_eq_w]; exact w_conj _ f₁ f₂

/-- Left conjugate-linearity of `stdInner` under scalar multiplication. -/
theorem stdInner_smul_left {N : ℕ} (c : ℂ) (f₁ f₂ : RegFun N) : stdInner N (c • f₁) f₂ =
    star c * stdInner N f₁ f₂ := by simp_rw [std_eq_w]; exact w_smulL _ c f₁ f₂

/-- Right linearity of `stdInner` under scalar multiplication. -/
theorem stdInner_smul_right {N : ℕ} (c : ℂ) (f₁ f₂ : RegFun N) : stdInner N f₁ (c • f₂) =
    c * stdInner N f₁ f₂ := by simp_rw [std_eq_w]; exact w_smulR _ c f₁ f₂

/-- Left additivity of `stdInner`. -/
theorem stdInner_add_left {N : ℕ} (f₁ f₂ g : RegFun N)
    (h₁ : Integrable (fun x ↦ star (f₁.extend x) * g.extend x))
    (h₂ : Integrable (fun x ↦ star (f₂.extend x) * g.extend x)) :
    stdInner N (f₁ + f₂) g = stdInner N f₁ g + stdInner N f₂ g := by
  simp_rw [std_eq_w]; exact w_addL0 _ f₁ f₂ g (by simpa) (by simpa)

/-- Right additivity of `stdInner`. -/
theorem stdInner_add_right {N : ℕ} (f g₁ g₂ : RegFun N)
    (h₁ : Integrable (fun x ↦ star (f.extend x) * g₁.extend x))
    (h₂ : Integrable (fun x ↦ star (f.extend x) * g₂.extend x)) :
    stdInner N f (g₁ + g₂) = stdInner N f g₁ + stdInner N f g₂ := by
  simp_rw [std_eq_w]; exact w_addR0 _ f g₁ g₂ (by simpa) (by simpa)

/-- Left conjugate-linearity of `modInner` under scalar multiplication. -/
theorem modInner_smul_left {N : ℕ} (c : ℂ) (f₁ f₂ : RegFun N) : modInner N (c • f₁) f₂ =
    star c * modInner N f₁ f₂ := by simp_rw [mod_eq_w]; exact w_smulL _ c f₁ f₂

/-- Right linearity of `modInner` under scalar multiplication. -/
theorem modInner_smul_right {N : ℕ} (c : ℂ) (f₁ f₂ : RegFun N) : modInner N f₁ (c • f₂) =
    c * modInner N f₁ f₂ := by simp_rw [mod_eq_w]; exact w_smulR _ c f₁ f₂

/-- Left additivity of `modInner`. -/
theorem modInner_add_left {N : ℕ} (f₁ f₂ g : RegFun N)
    (h₁ : Integrable (fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) * star (f₁.extend x) * g.extend x))
    (h₂ : Integrable (fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) * star (f₂.extend x) * g.extend x)) :
    modInner N (f₁ + f₂) g = modInner N f₁ g + modInner N f₂ g := by
  simp_rw [mod_eq_w]; exact w_addL0 _ f₁ f₂ g h₁ h₂

/-- Right additivity of `modInner`. -/
theorem modInner_add_right {N : ℕ} (f g₁ g₂ : RegFun N)
    (h₁ : Integrable (fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) * star (f.extend x) * g₁.extend x))
    (h₂ : Integrable (fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) * star (f.extend x) * g₂.extend x)) :
    modInner N f (g₁ + g₂) = modInner N f g₁ + modInner N f g₂ := by
  simp_rw [mod_eq_w]; exact w_addR0 _ f g₁ g₂ h₁ h₂

/-- Bridge between `modInner` and `stdInner` via `r⁻¹` on the left (`1 ≤ N`). -/
theorem modInner_eq_stdInner_radInvOp_left {N : ℕ} (hN : 1 ≤ N) (f₁ f₂ : RegFun N) :
    modInner N f₁ f₂ = stdInner N (radInvOp N f₁) f₂ := by
  rw [modInner_def, stdInner_def]; refine integral_congr_ae ?_
  filter_upwards [ae_mem_regDomain hN] with x hx
  rw [radInvOp_apply_of_mem f₁ hx, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  ring

/-- Bridge between `modInner` and `stdInner` via `r⁻¹` on the right (`1 ≤ N`). -/
theorem modInner_eq_stdInner_radInvOp_right {N : ℕ} (hN : 1 ≤ N) (f₁ f₂ : RegFun N) :
    modInner N f₁ f₂ = stdInner N f₁ (radInvOp N f₂) := by
  rw [modInner_def, stdInner_def]; refine integral_congr_ae ?_
  filter_upwards [ae_mem_regDomain hN] with x hx; rw [radInvOp_apply_of_mem f₂ hx]; ring

/-- Polar disintegration `\eqref{measure}` (`dynCoul-archiv-final.tex:480`, for `1 ≤ N`). -/
theorem modInner_eq_integral_Ioi_toSphere {N : ℕ} (hN : 1 ≤ N) (f₁ f₂ : RegFun N)
    (hf : Integrable (fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) * star (f₁.extend x) * f₂.extend x)) :
    modInner N f₁ f₂ = ∫ r in Set.Ioi (0 : ℝ), ((r ^ ((N : ℝ) - 2) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star (f₁.extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
            f₂.extend (r • (u : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere := by
  rcases nonempty_regDomain hN with ⟨x₀, hx₀⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨x₀, 0, (mem_regDomain_iff.mp hx₀).1⟩⟩
  rw [modInner_def, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hrpos : 0 < r := hr; rw [finrank_euclideanSpace_fin]
  have hsph : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ((‖r • (u : EuclideanSpace ℝ (Fin N))‖⁻¹ : ℝ) : ℂ) *
        star (f₁.extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
        f₂.extend (r • (u : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) = ((r⁻¹ : ℝ) : ℂ) *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        star (f₁.extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
          f₂.extend (r • (u : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hu : ‖(u : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
    dsimp only; rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu, mul_one, mul_assoc]
  rw [hsph, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]; congr 2
  rw [← Real.rpow_natCast r (N - 1), ← Real.rpow_neg_one r, ← Real.rpow_add hrpos,
    Nat.cast_sub hN, Nat.cast_one]; ring_nf

/-- Polar disintegration `\eqref{measure}` for `2 ≤ N` using natural exponent `r ^ (N - 2)`. -/
theorem modInner_eq_integral_Ioi_toSphere_of_two_le {N : ℕ} (hN : 2 ≤ N) (f₁ f₂ : RegFun N)
    (hf : Integrable (fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) * star (f₁.extend x) * f₂.extend x)) :
    modInner N f₁ f₂ = ∫ r in Set.Ioi (0 : ℝ), ((r ^ (N - 2) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          star (f₁.extend (r • (u : EuclideanSpace ℝ (Fin N)))) *
            f₂.extend (r • (u : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere := by
  rw [modInner_eq_integral_Ioi_toSphere (by omega) f₁ f₂ hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  congr 2; rw [← Real.rpow_natCast r (N - 2), Nat.cast_sub hN]; norm_num

/-! ### Smooth Compactly Supported Test Space `𝓓(regDomainOpens N, ℂ)` -/

/-- Restrict a test function `f : 𝓓(regDomainOpens N, ℂ)` to `RegFun N`. -/
noncomputable def testFunToRegFun {N : ℕ} (f : 𝓓(regDomainOpens N, ℂ)) : RegFun N :=
  SmoothMap.ofContDiff f f.contDiff

/-- The zero-extension of `testFunToRegFun f` coincides with `f` everywhere. -/
@[simp] theorem testFunToRegFun_extend {N : ℕ} (f : 𝓓(regDomainOpens N, ℂ)) :
    (testFunToRegFun f).extend = f := by
  ext x
  by_cases hx : x ∈ regDomain N
  · rw [SmoothMap.extend_apply_of_mem _ hx, testFunToRegFun, SmoothMap.ofContDiff_apply]
  · rw [SmoothMap.extend_apply_of_notMem _ hx, f.zero_on_compl hx, Pi.zero_apply]

/-- Zero preservation for `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_zero {N : ℕ} :
    testFunToRegFun (0 : 𝓓(regDomainOpens N, ℂ)) = 0 :=
  RegFun.ext_mem fun x _ ↦ by simp

/-- Additivity of `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_add {N : ℕ} (f g : 𝓓(regDomainOpens N, ℂ)) :
    testFunToRegFun (f + g) = testFunToRegFun f + testFunToRegFun g :=
  RegFun.ext_mem fun x _ ↦ by simp

/-- Negation compatibility for `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_neg {N : ℕ} (f : 𝓓(regDomainOpens N, ℂ)) :
    testFunToRegFun (-f) = -testFunToRegFun f :=
  RegFun.ext_mem fun x _ ↦ by simp

/-- Subtraction compatibility for `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_sub {N : ℕ} (f g : 𝓓(regDomainOpens N, ℂ)) :
    testFunToRegFun (f - g) = testFunToRegFun f - testFunToRegFun g :=
  RegFun.ext_mem fun x _ ↦ by simp

/-- Complex scalar multiplication compatibility for `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_smul {N : ℕ} (c : ℂ) (f : 𝓓(regDomainOpens N, ℂ)) :
    testFunToRegFun (c • f) = c • testFunToRegFun f :=
  RegFun.ext_mem fun x _ ↦ by simp

/-- Real scalar multiplication compatibility for `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_real_smul {N : ℕ} (r : ℝ) (f : 𝓓(regDomainOpens N, ℂ)) :
    testFunToRegFun (r • f) = r • testFunToRegFun f :=
  RegFun.ext_mem fun x _ ↦ by simp

/-- A `RegFun N` whose topological support lies inside `regDomain N` is globally `C^∞`. -/
theorem regFun_contDiff_of_tsupport_subset {N : ℕ} (F : RegFun N)
    (hts : tsupport F.extend ⊆ regDomain N) : ContDiff ℝ ∞ F.extend := by
  rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : x ∈ regDomain N
  · exact F.contDiffAt_extend hx
  · have hev : F.extend =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport F.extend).isOpen_compl.mem_nhds
        fun hm ↦ hx (hts hm)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev

/-- Package a `RegFun N` with compact support inside `regDomain N` as a `TestFunction`. -/
noncomputable def regFunToTestFun {N : ℕ} (F : RegFun N) (hc : HasCompactSupport F.extend)
    (hts : tsupport F.extend ⊆ regDomain N) : 𝓓(regDomainOpens N, ℂ) :=
  ⟨F.extend, regFun_contDiff_of_tsupport_subset F hts, hc, hts⟩

/-- Underlying function of `regFunToTestFun F hc hts`. -/
@[simp] theorem regFunToTestFun_coe {N : ℕ} (F : RegFun N) (hc : HasCompactSupport F.extend)
    (hts : tsupport F.extend ⊆ regDomain N) :
    (regFunToTestFun F hc hts : EuclideanSpace ℝ (Fin N) → ℂ) = F.extend := by
  rw [regFunToTestFun]; rfl

/-- Round-trip of `regFunToTestFun` followed by `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_regFunToTestFun {N : ℕ} (F : RegFun N)
    (hc : HasCompactSupport F.extend) (hts : tsupport F.extend ⊆ regDomain N) :
    testFunToRegFun (regFunToTestFun F hc hts) = F :=
  RegFun.ext_mem fun x _ ↦ by simp

/-- Product of a function continuous on `regDomain N` with a test function is continuous. -/
theorem testFun_continuous_mul_of_continuousOn {N : ℕ} (f : 𝓓(regDomainOpens N, ℂ))
    {g : EuclideanSpace ℝ (Fin N) → ℂ} (hg : ContinuousOn g (regDomain N)) :
    Continuous (fun x ↦ g x * f x) := by
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ regDomain N
  · exact ((hg x hx).continuousAt ((isOpen_regDomain N).mem_nhds hx)).mul f.continuous.continuousAt
  · have hev : (f : EuclideanSpace ℝ (Fin N) → ℂ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
        fun hm ↦ hx (f.tsupport_subset hm)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hev] with y hy; simp [hy]

/-- Product of a function continuous on `regDomain N` with a test function is integrable. -/
theorem testFun_integrable_mul_of_compact {N : ℕ} (f : 𝓓(regDomainOpens N, ℂ))
    {g : EuclideanSpace ℝ (Fin N) → ℂ} (hg : ContinuousOn g (regDomain N)) :
    Integrable (fun x ↦ g x * f x) :=
  (testFun_continuous_mul_of_continuousOn f hg).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_left

private theorem tf_intW {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N))
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) : Integrable (fun x ↦ (w x : ℂ) * star (f₁ x) * f₂ x) := by
  have h := testFun_integrable_mul_of_compact f₂
    ((Complex.continuous_ofReal.comp_continuousOn hw).mul
      (continuous_star.comp f₁.continuous).continuousOn)
  dsimp only [Pi.mul_apply, Function.comp_apply] at h; simpa only [mul_assoc] using h

/-- Product integrand of `stdInner` on test functions is integrable. -/
theorem testFun_integrable_stdInner {N : ℕ} (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    Integrable (fun x ↦ star (f₁ x) * f₂ x) := by
  simpa using tf_intW (w := fun _ ↦ 1) continuousOn_const f₁ f₂

private theorem modWeight_cont {N : ℕ} :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖⁻¹) (regDomain N) :=
  continuous_norm.continuousOn.inv₀ fun _ hx ↦ (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'

/-- Product integrand of `modInner` on test functions is integrable. -/
theorem testFun_integrable_modInner {N : ℕ} (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    Integrable (fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) * star (f₁ x) * f₂ x) :=
  tf_intW modWeight_cont f₁ f₂

private theorem regFun_supp {N : ℕ} (F : RegFun N) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_sub : K ⊆ regDomain N) (hvan : ∀ x ∉ K, F.extend x = 0) :
    HasCompactSupport F.extend ∧ tsupport F.extend ⊆ regDomain N :=
  ⟨HasCompactSupport.of_support_subset_isCompact hK (Function.support_subset_iff'.mpr hvan),
    (closure_minimal (Function.support_subset_iff'.mpr hvan) hK.isClosed).trans hK_sub⟩

/-- Non-vacuity: for `1 ≤ N`, `𝓓(regDomainOpens N, ℂ)` contains a nonzero test function. -/
theorem testFun_exists_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    ∃ f : 𝓓(regDomainOpens N, ℂ), f ≠ 0 := by
  rcases nonempty_regDomain hN with ⟨x₀, hx₀⟩
  rcases exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) ((isOpen_regDomain N).mem_nhds hx₀) with
    ⟨b, hts, hcs, hcd, _, hb1⟩
  have htsC : tsupport (fun x ↦ (b x : ℂ)) ⊆ regDomain N :=
    (closure_mono (Function.support_comp_subset Complex.ofReal_zero b)).trans hts
  let f : 𝓓(regDomainOpens N, ℂ) := ⟨fun x ↦ (b x : ℂ),
    Complex.ofRealCLM.contDiff.comp hcd, hcs.comp_left Complex.ofReal_zero, htsC⟩
  refine ⟨f, fun hzero ↦ ?_⟩
  have h1 : f x₀ = 0 := by rw [hzero]; rfl
  change ((b x₀ : ℝ) : ℂ) = 0 at h1
  simp [hb1] at h1

/-- Predicate that `A : Op N` maps `𝓓(regDomainOpens N, ℂ)` into itself. -/
def PreservesTestFun {N : ℕ} (A : Op N) : Prop :=
  ∀ f : 𝓓(regDomainOpens N, ℂ), HasCompactSupport (A (testFunToRegFun f)).extend ∧
    tsupport (A (testFunToRegFun f)).extend ⊆ regDomain N

/-- Characterization of `PreservesTestFun`. -/
theorem preservesTestFun_iff {N : ℕ} {A : Op N} : PreservesTestFun A ↔
    ∀ f : 𝓓(regDomainOpens N, ℂ), HasCompactSupport (A (testFunToRegFun f)).extend ∧
      tsupport (A (testFunToRegFun f)).extend ⊆ regDomain N := by rw [PreservesTestFun]

/-- Apply an operator preserving `𝓓(regDomainOpens N, ℂ)` to produce a test function. -/
noncomputable def testFunApplyOp {N : ℕ} {A : Op N} (hA : PreservesTestFun A)
    (f : 𝓓(regDomainOpens N, ℂ)) : 𝓓(regDomainOpens N, ℂ) :=
  regFunToTestFun (A (testFunToRegFun f)) (hA f).1 (hA f).2

/-- Coercion of `testFunApplyOp` to `RegFun N` via `testFunToRegFun`. -/
@[simp] theorem testFunToRegFun_applyOp {N : ℕ} {A : Op N} (hA : PreservesTestFun A)
    (f : 𝓓(regDomainOpens N, ℂ)) :
    testFunToRegFun (testFunApplyOp hA f) = A (testFunToRegFun f) := by
  simp [testFunApplyOp]

private theorem ptf_of {N : ℕ} {A : Op N}
    (h : ∀ f : 𝓓(regDomainOpens N, ℂ),
      ∃ g : 𝓓(regDomainOpens N, ℂ), testFunToRegFun g = A (testFunToRegFun f)) :
    PreservesTestFun A := fun f ↦ by
  rcases h f with ⟨g, hg⟩
  rw [← hg, testFunToRegFun_extend]
  exact ⟨g.hasCompactSupport, g.tsupport_subset⟩

/-- The zero operator preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_zero {N : ℕ} : PreservesTestFun (0 : Op N) :=
  ptf_of fun _ ↦ ⟨0, by simp⟩

/-- The identity operator preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_one {N : ℕ} : PreservesTestFun (1 : Op N) :=
  fun f ↦ by simpa using ⟨f.hasCompactSupport, f.tsupport_subset⟩

/-- Addition of `PreservesTestFun` operators preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem PreservesTestFun.add {N : ℕ} {A B : Op N} (hA : PreservesTestFun A)
    (hB : PreservesTestFun B) : PreservesTestFun (A + B) :=
  ptf_of fun f ↦ ⟨testFunApplyOp hA f + testFunApplyOp hB f, by simp⟩

/-- Negation of a `PreservesTestFun` operator preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem PreservesTestFun.neg {N : ℕ} {A : Op N} (hA : PreservesTestFun A) :
    PreservesTestFun (-A) := ptf_of fun f ↦ ⟨-testFunApplyOp hA f, by simp⟩

/-- Difference of `PreservesTestFun` operators preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem PreservesTestFun.sub {N : ℕ} {A B : Op N} (hA : PreservesTestFun A)
    (hB : PreservesTestFun B) : PreservesTestFun (A - B) :=
  ptf_of fun f ↦ ⟨testFunApplyOp hA f - testFunApplyOp hB f, by simp⟩

/-- Scalar multiple of a `PreservesTestFun` operator preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem PreservesTestFun.smul {N : ℕ} (c : ℂ) {A : Op N} (hA : PreservesTestFun A) :
    PreservesTestFun (c • A) := ptf_of fun f ↦ ⟨c • testFunApplyOp hA f, by simp⟩

/-- Composition of `PreservesTestFun` operators preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem PreservesTestFun.mul {N : ℕ} {A B : Op N} (hA : PreservesTestFun A)
    (hB : PreservesTestFun B) : PreservesTestFun (A * B) := fun f ↦ by
  simpa only [mul_apply_eq_comp, testFunToRegFun_applyOp] using hA (testFunApplyOp hB f)

/-- Finite sums of `PreservesTestFun` operators preserve `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Op N)
    (hF : ∀ i ∈ s, PreservesTestFun (F i)) : PreservesTestFun (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using preservesTestFun_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem ptf_eqOn {N : ℕ} (A : Op N)
    (hA : ∀ f : RegFun N, ∀ x ∈ regDomain N, ∃ c : ℂ, (A f).extend x = c * f.extend x) :
    PreservesTestFun A := fun f ↦
  regFun_supp (A (testFunToRegFun f)) f.hasCompactSupport.isCompact f.tsupport_subset
    fun x hx ↦ by
      by_cases hreg : x ∈ regDomain N
      · rcases hA (testFunToRegFun f) x hreg with ⟨c, hc⟩
        rw [hc, testFunToRegFun_extend, image_eq_zero_of_notMem_tsupport hx, mul_zero]
      · exact (A (testFunToRegFun f)).extend_apply_of_notMem hreg

/-- Multiplication by `g : RegFun N` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_mulRegOp {N : ℕ} (g : RegFun N) : PreservesTestFun (mulRegOp g) :=
  ptf_eqOn _ fun _ x _ ↦ ⟨g.extend x, mulRegOp_apply g _ x⟩

/-- Coordinate multiplication `coordOp i` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_coordOp {N : ℕ} (i : Fin N) : PreservesTestFun (coordOp (N := N) i) :=
  ptf_eqOn _ fun _ x _ ↦ ⟨_, coordOp_apply i _ x⟩

/-- Multiplication by `r` (`radOp N`) preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_radOp {N : ℕ} : PreservesTestFun (radOp N) :=
  ptf_eqOn _ fun _ _ hx ↦ ⟨_, radOp_apply_of_mem _ hx⟩

/-- Multiplication by `r⁻¹` (`radInvOp N`) preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_radInvOp {N : ℕ} : PreservesTestFun (radInvOp N) :=
  ptf_eqOn _ fun _ _ hx ↦ ⟨_, radInvOp_apply_of_mem _ hx⟩

/-- Multiplication by `r ^ α` (`radPowOp N α`) preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_radPowOp {N : ℕ} (α : ℝ) : PreservesTestFun (radPowOp N α) :=
  ptf_eqOn _ fun _ _ hx ↦ ⟨_, radPowOp_apply_of_mem α _ hx⟩

/-- Multiplication by `(x_i - x_j)⁻¹` (`invDiffOp i j`) preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_invDiffOp {N : ℕ} (i j : Fin N) : PreservesTestFun
    (invDiffOp (N := N) i j) := by
  by_cases hij : i = j
  · subst hij; simp [preservesTestFun_zero]
  · exact ptf_eqOn _ fun _ _ hx ↦ ⟨_, invDiffOp_apply_of_mem hij _ hx⟩

/-- Permutation operator `permOp σ` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_permOp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    PreservesTestFun (permOp (N := N) σ) := fun f ↦
  regFun_supp (permOp σ (testFunToRegFun f))
    (f.hasCompactSupport.isCompact.image (permVec σ).continuous)
    (fun _ ⟨_, hx, hy⟩ ↦ hy ▸ mem_regDomain_permVec (f.tsupport_subset hx) σ) fun x hx ↦ by
      rw [permOp_apply, testFunToRegFun_extend]
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx ⟨permVec σ⁻¹ x, hmem, by rw [← permVec_mul, mul_inv_cancel, permVec_one]; rfl⟩

/-- Particle transposition `swapOp i j` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_swapOp {N : ℕ} (i j : Fin N) : PreservesTestFun
    (swapOp (N := N) i j) := by rw [swapOp_def]; exact preservesTestFun_permOp _

/-- Partial derivative `pderivOp i` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_pderivOp {N : ℕ} (i : Fin N) :
    PreservesTestFun (pderivOp (N := N) i) := fun f ↦
  regFun_supp (pderivOp i (testFunToRegFun f)) f.hasCompactSupport.isCompact
    f.tsupport_subset fun x hx ↦ by
      by_cases hreg : x ∈ regDomain N
      · rw [pderivOp_apply_of_mem i (testFunToRegFun f) hreg, testFunToRegFun_extend]
        have hev : (f : EuclideanSpace ℝ (Fin N) → ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        simp [hev.fderiv_eq]
      · exact (pderivOp i (testFunToRegFun f)).extend_apply_of_notMem hreg

/-- Dilation operator `dilationOp N β` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dilationOp {N : ℕ} (β : ℝ) :
    PreservesTestFun (dilationOp N β) := fun f ↦
  regFun_supp (dilationOp N β (testFunToRegFun f))
    (f.hasCompactSupport.isCompact.image (continuous_const_smul (Real.exp (-β))))
    (fun _ ⟨_, hx, hy⟩ ↦ hy ▸ mem_regDomain_smul (f.tsupport_subset hx) (Real.exp_ne_zero _))
    fun x hx ↦ by
      rw [dilationOp_apply, testFunToRegFun_extend]
      have hnot : Real.exp β • x ∉ tsupport f := fun hmem ↦
        hx ⟨Real.exp β • x, hmem, by
          dsimp only; rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
private abbrev pSum := @preservesTestFun_finset_sum
private abbrev p1 := @preservesTestFun_one
private abbrev pC := @preservesTestFun_coordOp
private abbrev pR := @preservesTestFun_radOp
private abbrev pRi := @preservesTestFun_radInvOp
private abbrev pSw := @preservesTestFun_swapOp
private abbrev pId := @preservesTestFun_invDiffOp
private abbrev pPd := @preservesTestFun_pderivOp
private abbrev pDil := @preservesTestFun_dilationOp
/-- Dunkl derivative `dunklOp g i` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dunklOp {N : ℕ} (g : ℝ) (i : Fin N) : PreservesTestFun
    (dunklOp (N := N) g i) := by
  rw [dunklOp_def]; exact (pPd i).sub ((pSum _ _ fun j _ ↦ (pId i j).mul (pSw i j)).smul _)
/-- Dunkl momentum `dunklMomOp g i` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dunklMomOp {N : ℕ} (g : ℝ) (i : Fin N) :
    PreservesTestFun (dunklMomOp (N := N) g i) := by
  rw [dunklMomOp_def]; exact (preservesTestFun_dunklOp g i).smul _
private abbrev pDm := @preservesTestFun_dunklMomOp
/-- Squared Dunkl momentum `momSqOp N g` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_momSqOp {N : ℕ} (g : ℝ) : PreservesTestFun (momSqOp N g) := by
  rw [momSqOp_def]; exact pSum _ _ fun i _ ↦ (pDm g i).mul (pDm g i)
private abbrev pMs := @preservesTestFun_momSqOp
/-- Euler operator `eulerOp N` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_eulerOp {N : ℕ} : PreservesTestFun (eulerOp N) := by
  rw [eulerOp_def]; exact pSum _ _ fun i _ ↦ (pC i).mul (pPd i)
private abbrev pEu := @preservesTestFun_eulerOp
/-- Radial momentum `radMomOp N` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_radMomOp {N : ℕ} : PreservesTestFun (radMomOp N) := by
  rw [radMomOp_def]; exact ((pRi.mul pEu).add (pRi.smul _)).smul _
/-- Dunkl angular momentum `dunklAngMomOp g i j` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dunklAngMomOp {N : ℕ} (g : ℝ) (i j : Fin N) : PreservesTestFun
    (dunklAngMomOp (N := N) g i j) := by
  rw [dunklAngMomOp_def]; exact ((pC i).mul (pDm g j)).sub ((pC j).mul (pDm g i))
private abbrev pAm := @preservesTestFun_dunklAngMomOp
/-- Exchange matrix `exchangeMatOp g i j` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_exchangeMatOp {N : ℕ} (g : ℝ) (i j : Fin N) : PreservesTestFun
    (exchangeMatOp (N := N) g i j) := by
  rw [exchangeMatOp_def]; split_ifs
  · exact p1.add ((pSum _ _ fun k _ ↦ pSw i k).smul _)
  · exact (pSw i j).smul _
/-- Exchange sum `exchangeSumOp N g` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_exchangeSumOp {N : ℕ} (g : ℝ) : PreservesTestFun
    (exchangeSumOp N g) := by
  rw [exchangeSumOp_def]; exact (pSum _ _ fun i _ ↦ pSum _ _ fun j _ ↦ pSw i j).smul _
private abbrev pEx := @preservesTestFun_exchangeSumOp
/-- Angular Hamiltonian `angHamOp N g` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_angHamOp {N : ℕ} (g : ℝ) : PreservesTestFun (angHamOp N g) := by
  rw [angHamOp_def, angMomSqOp_def]; exact (pSum _ _ fun i _ ↦ pSum _ _ fun j _ ↦
    (pAm g i j).mul (pAm g i j)).add ((pEx g).mul ((pEx g).sub (p1.smul _)))
/-- First conformal generator `confGen1 N g` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_confGen1 {N : ℕ} (g : ℝ) : PreservesTestFun (confGen1 N g) := by
  rw [confGen1_def]; exact (pR.mul ((pMs g).add p1)).smul _
/-- Second conformal generator `confGen2 N g` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_confGen2 {N : ℕ} (g : ℝ) : PreservesTestFun (confGen2 N g) := by
  rw [confGen2_def]; exact (pR.mul ((pMs g).sub p1)).smul _
/-- Third conformal generator `confGen3 N` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_confGen3 {N : ℕ} : PreservesTestFun (confGen3 N) := by
  rw [confGen3_def]; exact (pEu.add (p1.smul _)).smul _
private abbrev pK1 := @preservesTestFun_confGen1
private abbrev pK2 := @preservesTestFun_confGen2
private abbrev pK3 := @preservesTestFun_confGen3
/-- Conformal generators `confGen N g α` preserve `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_confGen {N : ℕ} (g : ℝ) (α : Fin 3) :
    PreservesTestFun (confGen N g α) := by
  rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl
  · simpa using pK1 g
  · simpa using pK2 g
  · simpa using pK3
/-- Equidistant Hamiltonian `equidistHam N g E` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_equidistHam {N : ℕ} (g E : ℝ) : PreservesTestFun
    (equidistHam N g E) := by
  rw [equidistHam_def]; exact ((pR.mul (pMs g)).smul _).sub (pR.smul _)
/-- Third dynamical vector `dynGamma g i` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dynGamma {N : ℕ} (g : ℝ) (i : Fin N) : PreservesTestFun
    (dynGamma (N := N) g i) := by rw [dynGamma_def]; exact pR.mul (pDm g i)
/-- First dynamical vector `dynVec1 g i` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dynVec1 {N : ℕ} (g : ℝ) (i : Fin N) : PreservesTestFun
    (dynVec1 (N := N) g i) := by
  rw [dynVec1_def]; exact (((pC i).mul pRi).mul (pK2 g)).sub (pK3.mul (pDm g i))
/-- Second dynamical vector `dynVec2 g i` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dynVec2 {N : ℕ} (g : ℝ) (i : Fin N) : PreservesTestFun
    (dynVec2 (N := N) g i) := by
  rw [dynVec2_def]; exact (((pC i).mul pRi).mul (pK1 g)).sub (pK3.mul (pDm g i))
/-- Dynamical vectors `dynVec g α i` preserve `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_dynVec {N : ℕ} (g : ℝ) (α : Fin 3) (i : Fin N) :
    PreservesTestFun (dynVec (N := N) g α i) := by
  rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl
  · simpa using preservesTestFun_dynVec1 g i
  · simpa using preservesTestFun_dynVec2 g i
  · simpa using (preservesTestFun_dynGamma g i).neg
/-- Rotated conformal generator `rotConfGen1 N g E` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotConfGen1 {N : ℕ} (g E : ℝ) : PreservesTestFun
    (rotConfGen1 N g E) := by rw [rotConfGen1_def]; exact ((pDil _).mul (pK1 g)).mul (pDil _)
/-- Rotated conformal generator `rotConfGen2 N g E` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotConfGen2 {N : ℕ} (g E : ℝ) : PreservesTestFun
    (rotConfGen2 N g E) := by rw [rotConfGen2_def]; exact ((pDil _).mul (pK2 g)).mul (pDil _)
/-- Rotated conformal generator `rotConfGen3 N` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotConfGen3 {N : ℕ} : PreservesTestFun (rotConfGen3 N) := by
  rw [rotConfGen3_def]; exact pK3
/-- Rotated raising operator `rotConfPlus N g E` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotConfPlus {N : ℕ} (g E : ℝ) : PreservesTestFun
    (rotConfPlus N g E) := by
  rw [rotConfPlus_def]; exact (preservesTestFun_rotConfGen2 g E).add
    (preservesTestFun_rotConfGen3.smul _)
/-- Rotated lowering operator `rotConfMinus N g E` preserves `𝓓(regDomainOpens N, ℂ)`. -/
theorem preservesTestFun_rotConfMinus {N : ℕ} (g E : ℝ) : PreservesTestFun
    (rotConfMinus N g E) := by
  rw [rotConfMinus_def]; exact (preservesTestFun_rotConfGen2 g E).sub
    (preservesTestFun_rotConfGen3.smul _)

/-! ### Weighted-Hermiticity Helpers and Standard-`L^2` Hermiticity -/

private theorem intW_l {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A : Op N}
    (hA : PreservesTestFun A) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    Integrable (fun x ↦ (w x : ℂ) * star ((A (testFunToRegFun f₁)).extend x) *
      (testFunToRegFun f₂).extend x) := by
  have h := tf_intW hw (testFunApplyOp hA f₁) f₂
  rw [← testFunToRegFun_extend (testFunApplyOp hA f₁), testFunToRegFun_applyOp] at h
  simpa only [testFunToRegFun_extend] using h

private theorem intW_r {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A : Op N}
    (hA : PreservesTestFun A) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    Integrable (fun x ↦ (w x : ℂ) * star ((testFunToRegFun f₁).extend x) *
      (A (testFunToRegFun f₂)).extend x) := by
  have h := tf_intW hw f₁ (testFunApplyOp hA f₂)
  rw [← testFunToRegFun_extend (testFunApplyOp hA f₂), testFunToRegFun_applyOp] at h
  simpa only [testFunToRegFun_extend] using h
private theorem w_addL {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A B : Op N}
    (hA : PreservesTestFun A) (hB : PreservesTestFun B) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    wInner w ((A + B) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      wInner w (A (testFunToRegFun f₁)) (testFunToRegFun f₂) +
        wInner w (B (testFunToRegFun f₁)) (testFunToRegFun f₂) :=
  w_addL0 w (A (testFunToRegFun f₁)) (B (testFunToRegFun f₁)) (testFunToRegFun f₂)
    (intW_l hw hA f₁ f₂) (intW_l hw hB f₁ f₂)
private theorem w_addR {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A B : Op N}
    (hA : PreservesTestFun A) (hB : PreservesTestFun B) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    wInner w (testFunToRegFun f₁) ((A + B) (testFunToRegFun f₂)) =
      wInner w (testFunToRegFun f₁) (A (testFunToRegFun f₂)) +
        wInner w (testFunToRegFun f₁) (B (testFunToRegFun f₂)) :=
  w_addR0 w (testFunToRegFun f₁) (A (testFunToRegFun f₂)) (B (testFunToRegFun f₂))
    (intW_r hw hA f₁ f₂) (intW_r hw hB f₁ f₂)
private theorem w_subL {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A B : Op N}
    (hA : PreservesTestFun A) (hB : PreservesTestFun B) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    wInner w ((A - B) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      wInner w (A (testFunToRegFun f₁)) (testFunToRegFun f₂) -
        wInner w (B (testFunToRegFun f₁)) (testFunToRegFun f₂) := by
  rw [wInner, wInner, wInner, ← integral_sub (intW_l hw hA f₁ f₂) (intW_l hw hB f₁ f₂)]
  congr 1; ext x; simp [sub_mul, mul_sub]
private theorem w_subR {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A B : Op N}
    (hA : PreservesTestFun A) (hB : PreservesTestFun B) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    wInner w (testFunToRegFun f₁) ((A - B) (testFunToRegFun f₂)) =
      wInner w (testFunToRegFun f₁) (A (testFunToRegFun f₂)) -
        wInner w (testFunToRegFun f₁) (B (testFunToRegFun f₂)) := by
  rw [wInner, wInner, wInner, ← integral_sub (intW_r hw hA f₁ f₂) (intW_r hw hB f₁ f₂)]
  congr 1; ext x; simp [mul_sub]
private theorem w_sumL {N : ℕ} {ι : Type*} {w : Wt N} (hw : ContinuousOn w (regDomain N))
    (s : Finset ι) (F : ι → Op N) (hF : ∀ i ∈ s, PreservesTestFun (F i))
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    wInner w ((∑ i ∈ s, F i) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      ∑ i ∈ s, wInner w (F i (testFunToRegFun f₁)) (testFunToRegFun f₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wInner]
  | @insert k s hk ih =>
    have hp : ∀ j ∈ s, PreservesTestFun (F j) := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      w_addL hw (hF k (Finset.mem_insert_self k s)) (pSum s F hp), ih hp]
private theorem w_sumR {N : ℕ} {ι : Type*} {w : Wt N} (hw : ContinuousOn w (regDomain N))
    (s : Finset ι) (F : ι → Op N) (hF : ∀ i ∈ s, PreservesTestFun (F i))
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    wInner w (testFunToRegFun f₁) ((∑ i ∈ s, F i) (testFunToRegFun f₂)) =
      ∑ i ∈ s, wInner w (testFunToRegFun f₁) (F i (testFunToRegFun f₂)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wInner]
  | @insert k s hk ih =>
    have hp : ∀ j ∈ s, PreservesTestFun (F j) := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      w_addR hw (hF k (Finset.mem_insert_self k s)) (pSum s F hp), ih hp]
private def IsWHerm {N : ℕ} (w : Wt N) (A : Op N) : Prop := PreservesTestFun A ∧
  ∀ f₁ f₂ : 𝓓(regDomainOpens N, ℂ), wInner w (A (testFunToRegFun f₁)) (testFunToRegFun f₂) =
    wInner w (testFunToRegFun f₁) (A (testFunToRegFun f₂))
private abbrev IsStdHerm {N : ℕ} (A : Op N) : Prop := IsWHerm (fun _ ↦ 1) A
private abbrev IsModHerm (N : ℕ) (A : Op N) : Prop := IsWHerm (fun x ↦ ‖x‖⁻¹) A
private theorem isStdHerm_mk {N : ℕ} {A : Op N} (hpr : PreservesTestFun A)
    (h : ∀ f₁ f₂ : 𝓓(regDomainOpens N, ℂ),
      stdInner N (A (testFunToRegFun f₁)) (testFunToRegFun f₂) =
        stdInner N (testFunToRegFun f₁) (A (testFunToRegFun f₂))) : IsStdHerm A :=
  ⟨hpr, fun f₁ f₂ ↦ by simpa [std_eq_w] using h f₁ f₂⟩
private theorem isWHerm_one {N : ℕ} (w : Wt N) : IsWHerm w (1 : Op N) := ⟨p1, fun _ _ ↦ rfl⟩
private theorem IsWHerm.add {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A B : Op N}
    (hA : IsWHerm w A) (hB : IsWHerm w B) : IsWHerm w (A + B) := ⟨hA.1.add hB.1, fun f₁ f₂ ↦ by
  rw [w_addL hw hA.1 hB.1, w_addR hw hA.1 hB.1, hA.2, hB.2]⟩
private theorem IsWHerm.sub {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N)) {A B : Op N}
    (hA : IsWHerm w A) (hB : IsWHerm w B) : IsWHerm w (A - B) := ⟨hA.1.sub hB.1, fun f₁ f₂ ↦ by
  rw [w_subL hw hA.1 hB.1, w_subR hw hA.1 hB.1, hA.2, hB.2]⟩
private theorem IsWHerm.smul_real {N : ℕ} {w : Wt N} (r : ℝ) {A : Op N} (hA : IsWHerm w A) :
    IsWHerm w ((r : ℂ) • A) := ⟨hA.1.smul _, fun f₁ f₂ ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, w_smulL, w_smulR,
    Complex.star_def, Complex.conj_ofReal, hA.2]⟩
private theorem IsWHerm.mul_comm {N : ℕ} {w : Wt N} {A B : Op N} (hA : IsWHerm w A)
    (hB : IsWHerm w B) (hc : A * B = B * A) : IsWHerm w (A * B) := ⟨hA.1.mul hB.1, fun f₁ f₂ ↦ by
  have h1 := hA.2 (testFunApplyOp hB.1 f₁) f₂; simp only [testFunToRegFun_applyOp] at h1
  have h2 := hB.2 f₁ (testFunApplyOp hA.1 f₂); simp only [testFunToRegFun_applyOp] at h2
  rw [mul_apply_eq_comp, h1, h2, ← mul_apply_eq_comp, ← hc, mul_apply_eq_comp]⟩
private theorem isWHerm_finset_sum {N : ℕ} {ι : Type*} {w : Wt N}
    (hw : ContinuousOn w (regDomain N)) (s : Finset ι) (F : ι → Op N)
    (hF : ∀ i ∈ s, IsWHerm w (F i)) : IsWHerm w (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using preservesTestFun_zero, fun _ _ ↦ by simp [wInner]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add hw
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
private theorem IsWHerm.neg_I_commOp {N : ℕ} {w : Wt N} (hw : ContinuousOn w (regDomain N))
    {A B : Op N} (hA : IsWHerm w A) (hB : IsWHerm w B) : IsWHerm w ((-Complex.I) • commOp A B) := by
  refine ⟨by rw [commOp_def]; exact ((hA.1.mul hB.1).sub (hB.1.mul hA.1)).smul _, fun f₁ f₂ ↦ ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, w_smulL, w_smulR, commOp_def,
    w_subL hw (hA.1.mul hB.1) (hB.1.mul hA.1), w_subR hw (hA.1.mul hB.1) (hB.1.mul hA.1)]
  have h1 := hA.2 (testFunApplyOp hB.1 f₁) f₂; simp only [testFunToRegFun_applyOp] at h1
  have h2 := hB.2 f₁ (testFunApplyOp hA.1 f₂); simp only [testFunToRegFun_applyOp] at h2
  have h3 := hB.2 (testFunApplyOp hA.1 f₁) f₂; simp only [testFunToRegFun_applyOp] at h3
  have h4 := hA.2 f₁ (testFunApplyOp hB.1 f₂); simp only [testFunToRegFun_applyOp] at h4
  simp only [mul_apply_eq_comp, h1, h2, h3, h4, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg]; ring

/-- Coordinate-wise divergence integral vanishes for compactly supported `C^1` functions. -/
theorem integral_fderiv_basisVec_eq_zero {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : ContDiff ℝ 1 H) (hc : HasCompactSupport H) (i : Fin N) :
    ∫ x : EuclideanSpace ℝ (Fin N), fderiv ℝ H x (basisVec i) = 0 := by
  rcases N with _ | n
  · exact i.elim0
  let G : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun x ↦ fderiv ℝ H x (basisVec i)
  have hG_cont : Continuous G :=
    (ContinuousLinearMap.apply ℝ ℂ (basisVec i)).continuous.comp (hH.continuous_fderiv (by simp))
  have hG_supp : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx ↦ not_not.mp fun hnot ↦ hx
      (by have hev : H =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          dsimp [G]; simp [hev.fderiv_eq])
  let Φ : (ℝ × (Fin n → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
  have hmp : MeasurePreserving Φ volume volume := (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have hcomp_int : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ G (Φ z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hmp.integrable_comp_of_integrable (hG_cont.integrable_of_hasCompactSupport hG_supp)
  rw [← hmp.integral_comp Φ.measurableEmbedding G, Measure.volume_eq_prod,
    integral_prod_symm _ hcomp_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  rcases hc.isCompact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  have hvan : ∀ t : ℝ, R < |t| → H (Φ (t, y)) = 0 ∧ G (Φ (t, y)) = 0 := fun t ht ↦ by
    have hti : Φ (t, y) i = t := by
      simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hle := PiLp.norm_apply_le (Φ (t, y)) i; rw [hti] at hle
    have hnot : Φ (t, y) ∉ tsupport H :=
      fun hm ↦ (ht.trans_le hle).not_ge (mem_closedBall_zero_iff.mp (hR hm))
    have hev : H =ᶠ[𝓝 (Φ (t, y))] 0 := by
      filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, by dsimp [G]; simp [hev.fderiv_eq]⟩
  have hline : (fun s : ℝ ↦ Φ (s, y)) = fun s ↦ Φ (0, y) + s • basisVec i := funext fun s ↦ by
    ext k; simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      MeasurableEquiv.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
      PiLp.toLp_apply]
    exact i.succAboveCases (by simp) (fun j ↦ by simp [Fin.succAbove_ne]) k
  have hsupp_bdd : ∀ F : ℝ → ℂ, (∀ t : ℝ, R < |t| → F t = 0) → HasCompactSupport F :=
    fun F hF ↦ HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun t ht ↦ not_not.mp fun hnot ↦ ht (hF t <| by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h2))
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t ↦ (hH.differentiable (by simp) (Φ (t, y))).hasFDerivAt.comp_hasDerivAt t (by
      have hg : HasDerivAt (fun s : ℝ ↦ Φ (s, y)) (basisVec i) t := by
        rw [hline]; simpa using ((hasDerivAt_id t).smul_const (basisVec i)).const_add (Φ (0, y))
      exact hg))
    ((hG_cont.comp (hline ▸ continuous_const.add (continuous_id.smul
      continuous_const))).integrable_of_hasCompactSupport (hsupp_bdd _ fun t ht ↦ (hvan t ht).2))
    ((hH.continuous.comp (hline ▸ continuous_const.add (continuous_id.smul
      continuous_const))).integrable_of_hasCompactSupport (hsupp_bdd _ fun t ht ↦ (hvan t ht).1))

/-- Skew-Hermiticity of `∂_i` with respect to `stdInner` on `𝓓(regDomainOpens N, ℂ)`. -/
theorem stdInner_pderivOp_skew {N : ℕ} (i : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (pderivOp i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      -stdInner N (testFunToRegFun f₁) (pderivOp i (testFunToRegFun f₂)) := by
  have hN : 1 ≤ N := Fin.pos i
  let H : EuclideanSpace ℝ (Fin N) → ℂ := (⇑Complex.conjCLE ∘ f₁) * f₂
  have h0 : ∫ x, fderiv ℝ H x (basisVec i) = 0 := integral_fderiv_basisVec_eq_zero
    (((Complex.conjCLE.contDiff.comp f₁.contDiff).mul f₂.contDiff).of_le (by simp))
    f₂.hasCompactSupport.mul_left i
  have hsum : ∫ x, fderiv ℝ H x (basisVec i) =
      stdInner N (pderivOp i (testFunToRegFun f₁)) (testFunToRegFun f₂) +
        stdInner N (testFunToRegFun f₁) (pderivOp i (testFunToRegFun f₂)) := by
    simp_rw [std_eq_w, wInner]
    rw [← integral_add (intW_l continuousOn_const (pPd i) f₁ f₂)
      (intW_r continuousOn_const (pPd i) f₁ f₂)]
    refine integral_congr_ae ?_; filter_upwards [ae_mem_regDomain hN] with x hx
    rw [((Complex.conjCLE.hasFDerivAt.comp x
      (f₁.contDiff.differentiable (by simp) x).hasFDerivAt).mul
        (f₂.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp only [pderivOp_apply_of_mem i _ hx, testFunToRegFun_extend, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.star_def, smul_eq_mul, Function.comp_apply, Complex.ofReal_one, one_mul]; ring
  rw [hsum] at h0; exact eq_neg_of_add_eq_zero_left h0

/-- Adjointness of `permOp σ` and `permOp σ⁻¹` under `stdInner`. -/
theorem stdInner_permOp_adjoint {N : ℕ} (σ : Equiv.Perm (Fin N))
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (permOp σ (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (permOp σ⁻¹ (testFunToRegFun f₂)) := by
  rw [stdInner_def, stdInner_def]
  have hmp : MeasurePreserving (⇑(permVec (N := N) σ)) volume volume :=
    (permVec σ).measurePreserving
  have hemb := (permVec (N := N) σ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have heq : (∫ x, star ((permOp σ (testFunToRegFun f₁)).extend x) *
        (testFunToRegFun f₂).extend x) =
      ∫ x, star ((testFunToRegFun f₁).extend (permVec σ⁻¹ (permVec σ x))) *
        (testFunToRegFun f₂).extend (permVec σ x) := by
    rw [hmp.integral_comp hemb
      (fun x ↦ star ((testFunToRegFun f₁).extend (permVec σ⁻¹ x)) *
        (testFunToRegFun f₂).extend x)]
    simp [permOp_apply]
  rw [heq]; congr 1; ext x; simp [permOp_apply, ← permVec_mul]

/-- Hermiticity of `swapOp i j` under `stdInner`. -/
theorem stdInner_swapOp_hermitian {N : ℕ} (i j : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (swapOp i j (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (swapOp i j (testFunToRegFun f₂)) := by
  simpa [swapOp_def, Equiv.swap_inv] using stdInner_permOp_adjoint (Equiv.swap i j) f₁ f₂

/-- Hermiticity of `exchangeMatOp g i j` under `stdInner`. -/
theorem stdInner_exchangeMatOp_hermitian {N : ℕ} (g : ℝ) (i j : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (exchangeMatOp g i j (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (exchangeMatOp g i j (testFunToRegFun f₂)) := by
  have hsw (a b : Fin N) := isStdHerm_mk (pSw a b) (stdInner_swapOp_hermitian a b)
  have hH : IsStdHerm (exchangeMatOp (N := N) g i j) := by
    rw [exchangeMatOp_def]; split_ifs
    · exact (isWHerm_one _).add continuousOn_const
        ((isWHerm_finset_sum continuousOn_const _ _ fun k _ ↦ hsw i k).smul_real g)
    · simpa using (hsw i j).smul_real (-g)
  simpa [std_eq_w] using hH.2 f₁ f₂

/-- Hermiticity of `exchangeSumOp N g` under `stdInner`. -/
theorem stdInner_exchangeSumOp_hermitian {N : ℕ} (g : ℝ) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (exchangeSumOp N g (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (exchangeSumOp N g (testFunToRegFun f₂)) := by
  have hsw (a b : Fin N) := isStdHerm_mk (pSw a b) (stdInner_swapOp_hermitian a b)
  have hS : IsStdHerm (exchangeSumOp N g) := by
    rw [exchangeSumOp_def]; simpa using (isWHerm_finset_sum continuousOn_const _ _ fun i _ ↦
      isWHerm_finset_sum continuousOn_const _ _ fun j _ ↦ hsw i j).smul_real (-g)
  simpa [std_eq_w] using hS.2 f₁ f₂

private theorem std_mul_herm {N : ℕ} (A : Op N) (c : Wt N)
    (hc : ∀ f : RegFun N, ∀ x ∈ regDomain N, (A f).extend x = (c x : ℂ) * f.extend x)
    (f₁ f₂ : RegFun N) : stdInner N (A f₁) f₂ = stdInner N f₁ (A f₂) := by
  rw [stdInner_def, stdInner_def]; congr 1; ext x; by_cases hx : x ∈ regDomain N
  · rw [hc f₁ x hx, hc f₂ x hx, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  · rw [(A f₁).extend_apply_of_notMem hx, f₁.extend_apply_of_notMem hx,
      star_zero, zero_mul, zero_mul]
/-- Hermiticity of `coordOp i` under `stdInner`. -/
theorem stdInner_coordOp_hermitian {N : ℕ} (i : Fin N) (f₁ f₂ : RegFun N) : stdInner N
    (coordOp i f₁) f₂ = stdInner N f₁ (coordOp i f₂) :=
  std_mul_herm (coordOp i) (fun x ↦ x i) (fun f x _ ↦ coordOp_apply i f x) f₁ f₂
/-- Hermiticity of `radPowOp N α` under `stdInner`. -/
theorem stdInner_radPowOp_hermitian {N : ℕ} (α : ℝ) (f₁ f₂ : RegFun N) : stdInner N
    (radPowOp N α f₁) f₂ = stdInner N f₁ (radPowOp N α f₂) :=
  std_mul_herm (radPowOp N α) (fun x ↦ ‖x‖ ^ α) (fun f _ hx ↦ radPowOp_apply_of_mem α f hx) f₁ f₂
/-- Hermiticity of `radOp N` under `stdInner`. -/
theorem stdInner_radOp_hermitian {N : ℕ} (f₁ f₂ : RegFun N) : stdInner N (radOp N f₁) f₂ =
    stdInner N f₁ (radOp N f₂) := by
  rw [radOp_eq_radPowOp_one]; exact stdInner_radPowOp_hermitian 1 f₁ f₂
/-- Hermiticity of `radInvOp N` under `stdInner`. -/
theorem stdInner_radInvOp_hermitian {N : ℕ} (f₁ f₂ : RegFun N) : stdInner N (radInvOp N f₁) f₂ =
    stdInner N f₁ (radInvOp N f₂) := by
  rw [radInvOp_eq_radPowOp_neg_one]; exact stdInner_radPowOp_hermitian (-1) f₁ f₂
/-- Hermiticity of `invDiffOp i j` under `stdInner`. -/
theorem stdInner_invDiffOp_hermitian {N : ℕ} (i j : Fin N) (f₁ f₂ : RegFun N) :
    stdInner N (invDiffOp i j f₁) f₂ = stdInner N f₁ (invDiffOp i j f₂) := by
  by_cases hij : i = j
  · subst hij; simp [stdInner_def]
  · exact std_mul_herm (invDiffOp i j) (fun x ↦ (x i - x j)⁻¹)
      (fun f _ hx ↦ by simpa [Complex.ofReal_inv] using invDiffOp_apply_of_mem hij f hx) f₁ f₂
/-- Skew-Hermiticity of `(x_i - x_j)⁻¹ s_{ij}` under `stdInner`. -/
theorem stdInner_invDiff_swap_skew {N : ℕ} (i j : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N ((invDiffOp i j * swapOp i j) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      -stdInner N (testFunToRegFun f₁) ((invDiffOp i j * swapOp i j) (testFunToRegFun f₂)) := by
  rw [mul_apply_eq_comp, stdInner_invDiffOp_hermitian,
    ← testFunToRegFun_applyOp (pId i j) f₂,
    stdInner_swapOp_hermitian i j f₁ (testFunApplyOp (pId i j) f₂), testFunToRegFun_applyOp,
    ← mul_apply_eq_comp, swapOp_invDiffOp, Equiv.swap_apply_left, Equiv.swap_apply_right,
    invDiffOp_swap_indices j i, neg_mul, LinearMap.neg_apply, stdInner_def, stdInner_def]
  simp [integral_neg]
/-- Skew-Hermiticity of `∇_i` under `stdInner`. -/
theorem stdInner_dunklOp_skew {N : ℕ} (g : ℝ) (i : Fin N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (dunklOp g i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      -stdInner N (testFunToRegFun f₁) (dunklOp g i (testFunToRegFun f₂)) := by
  let T : Fin N → Op N := fun j ↦ invDiffOp i j * swapOp i j
  have hT (j : Fin N) := (pId i j).mul (pSw i j)
  have htail :
      stdInner N ((∑ j ∈ Finset.univ.erase i, T j) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
        -stdInner N (testFunToRegFun f₁)
          ((∑ j ∈ Finset.univ.erase i, T j) (testFunToRegFun f₂)) := by
    simp_rw [std_eq_w, w_sumL continuousOn_const _ T (fun j _ ↦ hT j),
      w_sumR continuousOn_const _ T (fun j _ ↦ hT j), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp [T]; simp_rw [← std_eq_w]; exact stdInner_invDiff_swap_skew i j f₁ f₂
  simp_rw [std_eq_w, dunklOp_def]
  rw [w_subL continuousOn_const (pPd i) ((pSum _ T fun j _ ↦ hT j).smul _),
    w_subR continuousOn_const (pPd i) ((pSum _ T fun j _ ↦ hT j).smul _), LinearMap.smul_apply,
    LinearMap.smul_apply, w_smulL, w_smulR, ← std_eq_w, ← std_eq_w, ← std_eq_w, ← std_eq_w,
    stdInner_pderivOp_skew, htail]
  simp only [Complex.star_def, Complex.conj_ofReal]; ring
/-- Hermiticity of `π_i` under `stdInner`. -/
theorem stdInner_dunklMomOp_hermitian {N : ℕ} (g : ℝ) (i : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (dunklMomOp g i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (dunklMomOp g i (testFunToRegFun f₂)) := by
  rw [dunklMomOp_def, LinearMap.smul_apply, LinearMap.smul_apply, stdInner_smul_left,
    stdInner_smul_right, stdInner_dunklOp_skew]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]; ring
/-- Hermiticity of `π^2` under `stdInner`. -/
theorem stdInner_momSqOp_hermitian {N : ℕ} (g : ℝ) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (momSqOp N g (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (momSqOp N g (testFunToRegFun f₂)) := by
  have hp (i : Fin N) := isStdHerm_mk (pDm g i) (stdInner_dunklMomOp_hermitian g i)
  have hM : IsStdHerm (momSqOp N g) := by
    rw [momSqOp_def]; exact isWHerm_finset_sum continuousOn_const _ _ fun i _ ↦
      (hp i).mul_comm (hp i) rfl
  simpa [std_eq_w] using hM.2 f₁ f₂

/-- Hermiticity of the radial momentum `p_r` under `stdInner` (`\eqref{pr}`,
`dynCoul-archiv-final.tex:463`). -/
theorem stdInner_radMomOp_hermitian {N : ℕ} (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (radMomOp N (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (radMomOp N (testFunToRegFun f₂)) := by
  have heul : radInvOp N * eulerOp N = ∑ j : Fin N, coordOp j * radInvOp N * pderivOp j := by
    rw [eulerOp_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, commOp_eq_zero_iff.mp (commOp_radInvOp_coordOp j)]
  have hsum_id : ∑ j : Fin N, pderivOp j * (coordOp j * radInvOp N) =
      radInvOp N * eulerOp N + ((N : ℂ) - 1) • radInvOp N := by
    have hterm (j : Fin N) : pderivOp j * (coordOp j * radInvOp N) =
        coordOp j * radInvOp N * pderivOp j +
          (radInvOp N - coordOp j * coordOp j * radPowOp N (-3)) := by
      have hc : commOp (pderivOp j) (coordOp j * radInvOp N) =
          radInvOp N - coordOp j * coordOp j * radPowOp N (-3) := by
        rw [commOp_mul_right, pderivOp_coordOp]; simp only [↓reduceIte, one_mul]
        rw [radInvOp_eq_radPowOp_neg_one, commOp_pderivOp_radPowOp, Complex.ofReal_neg,
          Complex.ofReal_one, show (-1 : ℝ) - 2 = -3 by norm_num, neg_one_smul, mul_neg,
          ← mul_assoc (coordOp j), ← sub_eq_add_neg, ← radInvOp_eq_radPowOp_neg_one]
      rw [← hc, commOp_def]; abel
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.sum_mul,
      ← radOp_sq_eq_sum_coordOp_sq, radOp_eq_radPowOp_one, mul_assoc (radPowOp N 1),
      radPowOp_mul, radPowOp_mul, show (1 : ℝ) + (1 + -3) = -1 by norm_num,
      ← radInvOp_eq_radPowOp_neg_one, ← heul, sub_smul, one_smul]
  let A (j : Fin N) := coordOp j * radInvOp N * pderivOp j
  let B (j : Fin N) := pderivOp j * (coordOp j * radInvOp N)
  have h1 :
      wInner (fun _ ↦ 1) ((radInvOp N * eulerOp N) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
        -wInner (fun _ ↦ 1) (testFunToRegFun f₁) ((radInvOp N * eulerOp N) (testFunToRegFun f₂)) -
          ((N : ℂ) - 1) * wInner (fun _ ↦ 1) (testFunToRegFun f₁) (radInvOp N (testFunToRegFun f₂))
            := by
    have h1' : wInner (fun _ ↦ 1) ((∑ j : Fin N, A j) (testFunToRegFun f₁)) (testFunToRegFun f₂) =
        -wInner (fun _ ↦ 1) (testFunToRegFun f₁) ((∑ j : Fin N, B j) (testFunToRegFun f₂)) := by
      rw [w_sumL continuousOn_const _ A (fun j _ ↦ ((pC j).mul pRi).mul (pPd j)),
        w_sumR continuousOn_const _ B (fun j _ ↦ (pPd j).mul ((pC j).mul pRi)),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [← std_eq_w]; dsimp [A, B]
      rw [mul_assoc (coordOp j), mul_apply_eq_comp, stdInner_coordOp_hermitian, mul_apply_eq_comp,
        stdInner_radInvOp_hermitian, ← testFunToRegFun_applyOp (pC j) f₂,
        ← testFunToRegFun_applyOp pRi, stdInner_pderivOp_skew j f₁ _,
        testFunToRegFun_applyOp, testFunToRegFun_applyOp, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, mul_assoc (pderivOp j),
        commOp_eq_zero_iff.mp (commOp_radInvOp_coordOp j), ← mul_assoc]
    change wInner (fun _ ↦ 1) ((radInvOp N * eulerOp N) (testFunToRegFun f₁))
      (testFunToRegFun f₂) = _
    rw [heul, h1', ← heul, hsum_id, w_addR continuousOn_const (pRi.mul pEu) (pRi.smul _),
      LinearMap.smul_apply, w_smulR]; ring
  have h2 :
      wInner (fun _ ↦ 1) ((((N : ℂ) - 1) / 2) • radInvOp N (testFunToRegFun f₁))
          (testFunToRegFun f₂) =
        (((N : ℂ) - 1) / 2) *
          wInner (fun _ ↦ 1) (testFunToRegFun f₁) (radInvOp N (testFunToRegFun f₂)) := by
    rw [w_smulL, ← std_eq_w, ← std_eq_w, stdInner_radInvOp_hermitian]; simp
  simp_rw [std_eq_w, radMomOp_def, LinearMap.smul_apply]
  rw [w_smulL, w_smulR, w_addL continuousOn_const (pRi.mul pEu) (pRi.smul _),
    w_addR continuousOn_const (pRi.mul pEu) (pRi.smul _), h1, LinearMap.smul_apply,
    LinearMap.smul_apply, h2, w_smulR]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]; ring

/-- Hermiticity of `L_{ij}` under `stdInner`. -/
theorem stdInner_dunklAngMomOp_hermitian {N : ℕ} (g : ℝ) (i j : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    stdInner N (dunklAngMomOp g i j (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      stdInner N (testFunToRegFun f₁) (dunklAngMomOp g i j (testFunToRegFun f₂)) := by
  have hc (a b : Fin N) : dunklMomOp g a * coordOp b =
      coordOp b * dunklMomOp g a - Complex.I • exchangeMatOp g a b := by
    have h0 := commOp_dunklMomOp_coordOp g a b; rw [commOp_def] at h0
    rw [sub_eq_add_neg, ← neg_smul, ← h0]; abel
  have hswap : dunklAngMomOp g i j = dunklMomOp g j * coordOp i - dunklMomOp g i * coordOp j := by
    rw [dunklAngMomOp_def, hc j i, hc i j, exchangeMatOp_symm g j i]; abel
  have hpair (a b : Fin N) :
      wInner (fun _ ↦ 1) ((coordOp a * dunklMomOp g b) (testFunToRegFun f₁))
          (testFunToRegFun f₂) =
        wInner (fun _ ↦ 1) (testFunToRegFun f₁)
          ((dunklMomOp g b * coordOp a) (testFunToRegFun f₂)) := by
    simp_rw [← std_eq_w]; rw [mul_apply_eq_comp, stdInner_coordOp_hermitian,
      ← testFunToRegFun_applyOp (pC a) f₂,
      stdInner_dunklMomOp_hermitian g b f₁ (testFunApplyOp (pC a) f₂), testFunToRegFun_applyOp,
      ← mul_apply_eq_comp]
  simp_rw [std_eq_w, dunklAngMomOp_def]
  rw [w_subL continuousOn_const ((pC i).mul (pDm g j)) ((pC j).mul (pDm g i)),
    hpair i j, hpair j i,
    ← w_subR continuousOn_const ((pDm g j).mul (pC i)) ((pDm g i).mul (pC j)),
    ← hswap, dunklAngMomOp_def]

/-! ### Modified-Measure Hermiticity -/

private theorem isModHerm_of_radOp_mul {N : ℕ} (hN : 1 ≤ N) {A B : Op N}
    (hpr : PreservesTestFun A) (hAB : A = radOp N * B) (hB : IsStdHerm B) :
    IsModHerm N A := ⟨hpr, fun f₁ f₂ ↦ by
  have hri : radInvOp N * A = B := by rw [hAB, ← mul_assoc, radInvOp_mul_radOp, one_mul]
  simp_rw [← mod_eq_w]; rw [modInner_eq_stdInner_radInvOp_left hN,
    modInner_eq_stdInner_radInvOp_right hN, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hri]
  simpa [std_eq_w] using hB.2 f₁ f₂⟩
private theorem isStdHerm_momSqOp {N : ℕ} (g : ℝ) : IsStdHerm (momSqOp N g) :=
  isStdHerm_mk (pMs g) (stdInner_momSqOp_hermitian g)
private theorem isModHerm_confGen1 {N : ℕ} (hN : 1 ≤ N) (g : ℝ) : IsModHerm N (confGen1 N g) :=
  isModHerm_of_radOp_mul hN (pK1 g) (by rw [confGen1_def, mul_smul_comm]; norm_num)
    (((isStdHerm_momSqOp g).add continuousOn_const (isWHerm_one _)).smul_real (1 / 2))
private theorem isModHerm_confGen2 {N : ℕ} (hN : 1 ≤ N) (g : ℝ) : IsModHerm N (confGen2 N g) :=
  isModHerm_of_radOp_mul hN (pK2 g) (by rw [confGen2_def, mul_smul_comm]; norm_num)
    (((isStdHerm_momSqOp g).sub continuousOn_const (isWHerm_one _)).smul_real (1 / 2))
private theorem isModHerm_confGen3 {N : ℕ} (hN : 1 ≤ N) : IsModHerm N (confGen3 N) :=
  isModHerm_of_radOp_mul hN pK3 (confGen3_eq_radOp_mul_radMomOp N)
    (isStdHerm_mk preservesTestFun_radMomOp stdInner_radMomOp_hermitian)
private theorem isModHerm_dynGamma {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (i : Fin N) :
    IsModHerm N (dynGamma (N := N) g i) :=
  isModHerm_of_radOp_mul hN (preservesTestFun_dynGamma g i) (dynGamma_def g i)
    (isStdHerm_mk (pDm g i) (stdInner_dunklMomOp_hermitian g i))
private theorem isModHerm_rotConfGen2 {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0) :
    IsModHerm N (rotConfGen2 N g E) :=
  isModHerm_of_radOp_mul hN (preservesTestFun_rotConfGen2 g E)
    (by rw [rotConfGen2_eq N g hE, mul_smul_comm]; norm_num)
    ((((isStdHerm_momSqOp g).smul_real (1 / 2)).add continuousOn_const
      ((isWHerm_one _).smul_real E)).smul_real (Real.sqrt (-2 * E))⁻¹)

/-- Hermiticity of `L_{ij}` under the modified inner product (`dynCoul-archiv-final.tex:709`). -/
theorem modInner_dunklAngMomOp_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (i j : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (dunklAngMomOp g i j (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (dunklAngMomOp g i j (testFunToRegFun f₂)) := by
  have hc := (commOp_eq_zero_iff.mp (commOp_dunklAngMomOp_radInvOp g i j)).symm
  rw [modInner_eq_stdInner_radInvOp_left hN, modInner_eq_stdInner_radInvOp_right hN,
    ← mul_apply_eq_comp, hc, mul_apply_eq_comp, ← testFunToRegFun_applyOp pRi f₁,
    stdInner_dunklAngMomOp_hermitian g i j (testFunApplyOp pRi f₁) f₂, testFunToRegFun_applyOp,
    stdInner_radInvOp_hermitian]
/-- Hermiticity of `K_1` under `modInner` (`dynCoul-archiv-final.tex:713`). -/
theorem modInner_confGen1_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (confGen1 N g (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (confGen1 N g (testFunToRegFun f₂)) := by
  simpa [mod_eq_w] using (isModHerm_confGen1 hN g).2 f₁ f₂
/-- Hermiticity of `K_2` under `modInner` (`dynCoul-archiv-final.tex:713`). -/
theorem modInner_confGen2_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (confGen2 N g (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (confGen2 N g (testFunToRegFun f₂)) := by
  simpa [mod_eq_w] using (isModHerm_confGen2 hN g).2 f₁ f₂
/-- Hermiticity of `K_3` under `modInner` (`dynCoul-archiv-final.tex:713`). -/
theorem modInner_confGen3_hermitian {N : ℕ} (hN : 1 ≤ N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (confGen3 N (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (confGen3 N (testFunToRegFun f₂)) := by
  simpa [mod_eq_w] using (isModHerm_confGen3 hN).2 f₁ f₂
/-- Hermiticity of `K_\alpha` (`\alpha : Fin 3`) under `modInner`
(`dynCoul-archiv-final.tex:713`). -/
theorem modInner_confGen_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (α : Fin 3)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (confGen N g α (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (confGen N g α (testFunToRegFun f₂)) := by
  rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl
  · simpa using modInner_confGen1_hermitian hN g f₁ f₂
  · simpa using modInner_confGen2_hermitian hN g f₁ f₂
  · simpa using modInner_confGen3_hermitian hN f₁ f₂
/-- Hermiticity of `\Theta_E` under `modInner` (`dynCoul-archiv-final.tex:570`). -/
theorem modInner_equidistHam_hermitian {N : ℕ} (hN : 1 ≤ N) (g E : ℝ)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (equidistHam N g E (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (equidistHam N g E (testFunToRegFun f₂)) := by
  simpa [mod_eq_w] using (isModHerm_of_radOp_mul hN (preservesTestFun_equidistHam g E)
    (by rw [equidistHam_def, mul_sub, mul_smul_comm, mul_smul_comm, mul_one]; norm_num)
    (((isStdHerm_momSqOp g).smul_real (1 / 2)).sub continuousOn_const
      ((isWHerm_one _).smul_real E))).2 f₁ f₂
/-- Hermiticity of `\Gamma_i` under `modInner` (`dynCoul-archiv-final.tex:713`). -/
theorem modInner_dynGamma_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (i : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (dynGamma g i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (dynGamma g i (testFunToRegFun f₂)) := by
  simpa [mod_eq_w] using (isModHerm_dynGamma hN g i).2 f₁ f₂
/-- Hermiticity of `A_{1i}` under `modInner` (`dynCoul-archiv-final.tex:714`). -/
theorem modInner_dynVec1_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (i : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (dynVec1 g i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (dynVec1 g i (testFunToRegFun f₂)) := by
  have heq : dynVec1 g i = (-Complex.I) • commOp (confGen2 N g) (dynGamma g i) := by
    rw [commOp_confGen2_dynGamma, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [heq]; simpa [mod_eq_w] using
    ((isModHerm_confGen2 hN g).neg_I_commOp modWeight_cont (isModHerm_dynGamma hN g i)).2 f₁ f₂
/-- Hermiticity of `A_{2i}` under `modInner` (`dynCoul-archiv-final.tex:714`). -/
theorem modInner_dynVec2_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (i : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (dynVec2 g i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (dynVec2 g i (testFunToRegFun f₂)) := by
  have heq : dynVec2 g i = (-Complex.I) • commOp (confGen1 N g) (dynGamma g i) := by
    rw [commOp_confGen1_dynGamma, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [heq]; simpa [mod_eq_w] using
    ((isModHerm_confGen1 hN g).neg_I_commOp modWeight_cont (isModHerm_dynGamma hN g i)).2 f₁ f₂
/-- Hermiticity of `A_\alpha` (`\alpha : Fin 3`, `A_3 = -\Gamma`) under `modInner`. -/
theorem modInner_dynVec_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) (α : Fin 3) (i : Fin N)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (dynVec g α i (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (dynVec g α i (testFunToRegFun f₂)) := by
  rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl
  · simpa using modInner_dynVec1_hermitian hN g i f₁ f₂
  · simpa using modInner_dynVec2_hermitian hN g i f₁ f₂
  · simpa [modInner_def, integral_neg] using modInner_dynGamma_hermitian hN g i f₁ f₂
/-- Hermiticity of `\bar K_1` under `modInner` for `E < 0` (`dynCoul-archiv-final.tex:1255`). -/
theorem modInner_rotConfGen1_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotConfGen1 N g E (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotConfGen1 N g E (testFunToRegFun f₂)) := by
  simpa [mod_eq_w] using (isModHerm_of_radOp_mul hN (preservesTestFun_rotConfGen1 g E)
    (by rw [rotConfGen1_eq N g hE, mul_smul_comm]; norm_num)
    ((((isStdHerm_momSqOp g).smul_real (1 / 2)).sub continuousOn_const
      ((isWHerm_one _).smul_real E)).smul_real (Real.sqrt (-2 * E))⁻¹)).2 f₁ f₂
/-- Hermiticity of `\bar K_2` under `modInner` for `E < 0`. -/
theorem modInner_rotConfGen2_hermitian {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotConfGen2 N g E (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotConfGen2 N g E (testFunToRegFun f₂)) := by
  simpa [mod_eq_w] using (isModHerm_rotConfGen2 hN g hE).2 f₁ f₂
/-- Hermiticity of `\bar K_3 = K_3` under `modInner`. -/
theorem modInner_rotConfGen3_hermitian {N : ℕ} (hN : 1 ≤ N) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotConfGen3 N (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotConfGen3 N (testFunToRegFun f₂)) := by
  rw [rotConfGen3_def]; exact modInner_confGen3_hermitian hN f₁ f₂
/-- Adjointness `\bar K_+^\dag = \bar K_-` under `modInner` for `E < 0`
(`dynCoul-archiv-final.tex:1255`). -/
theorem modInner_rotConfPlus_adjoint_rotConfMinus {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ}
    (hE : E < 0) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotConfPlus N g E (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotConfMinus N g E (testFunToRegFun f₂)) := by
  have h2 := isModHerm_rotConfGen2 hN g hE; have h3 := isModHerm_confGen3 hN
  simp_rw [mod_eq_w, rotConfPlus_def, rotConfMinus_def, rotConfGen3_def]
  rw [w_addL modWeight_cont h2.1 (h3.1.smul _), w_subR modWeight_cont h2.1 (h3.1.smul _),
    LinearMap.smul_apply, LinearMap.smul_apply, w_smulL, w_smulR, h2.2 f₁ f₂, h3.2 f₁ f₂]
  simp only [Complex.star_def, Complex.conj_I]; ring
/-- Adjointness `\bar K_-^\dag = \bar K_+` under `modInner` for `E < 0`
(`dynCoul-archiv-final.tex:1255`). -/
theorem modInner_rotConfMinus_adjoint_rotConfPlus {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ}
    (hE : E < 0) (f₁ f₂ : 𝓓(regDomainOpens N, ℂ)) :
    modInner N (rotConfMinus N g E (testFunToRegFun f₁)) (testFunToRegFun f₂) =
      modInner N (testFunToRegFun f₁) (rotConfPlus N g E (testFunToRegFun f₂)) := by
  have h := congrArg star (modInner_rotConfPlus_adjoint_rotConfMinus hN g hE f₂ f₁)
  rw [modInner_conj_symm, modInner_conj_symm] at h; exact h.symm

end
end Papers.arxiv_2603_21325
