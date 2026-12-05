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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Canonical Gauss Map, Global Determinant, and Spherical Normal Coordinates

This helper module for `Papers.arxiv-2602.19924.DensityPRF` formalizes two foundational parts
of Section 4.2 (Part 2) of C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha, *Recovery problem of
parametrizations from Legendre data* (`arXiv:2602.19924`):

* **Canonical Gauss map and global determinant `D_f`**: `canonicalGaussMap` is a real-analytic
  Gauss map of `f` on `Reg(f)`, the determinant `gaussRegDet f` is real-analytic on `U` and
  satisfies `(D_f)^2 = Φ_f^{n+1} det((Jν_f)ᵀ Jν_f)` on `Reg(f)`, yielding global identity-theorem
  criteria for `IsPseudoRegularFrontal U f`;
* **Sublemma 4.2**: gnomonic projection `gnomonicProj` and its inverse `invGnomonic` on the open
  upper hemisphere `upperHemisphere n`, spherical exponential map `sphereExpNorth` and normal
  coordinates `sphereLogNorth`, and the real-analytic diffeomorphism
  `normalGnomonic(u) = (tan‖u‖ / ‖u‖) • u` from `Metric.ball 0 (π / 2)` onto all of `ℝ^n`
  (note that the domain is the open ball `B_{π/2}(0)` rather than all of `T_{e_{n+1}} S^n`,
  since `tan` blows up at radius `π / 2`).
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Matrix Manifold ContDiff Real

namespace Papers.arxiv_2602_19924

section Helpers

private theorem inner_eq_sum {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u v = ∑ i : Fin m, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm (v i) (u i)

private theorem analyticOnNhd_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) {U : Set E}
    (hF : ∀ i ∈ s, AnalyticOnNhd ℝ (F i) U) :
    AnalyticOnNhd ℝ (fun x => ∑ i ∈ s, F i x) U :=
  Finset.analyticOnNhd_fun_sum s hF

private theorem analyticOnNhd_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) {U : Set E}
    (hF : ∀ i ∈ s, AnalyticOnNhd ℝ (F i) U) :
    AnalyticOnNhd ℝ (fun x => ∏ i ∈ s, F i x) U :=
  Finset.analyticOnNhd_fun_prod s hF

private theorem analyticOnNhd_coord {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hg : AnalyticOnNhd ℝ g U) (k : Fin m) :
    AnalyticOnNhd ℝ (fun x => g x k) U :=
  fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt (g x) |>.comp (hg x hx)

private theorem analyticOnNhd_pi_euclidean {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ j, AnalyticOnNhd ℝ (g j) U) :
    AnalyticOnNhd ℝ
      (fun x => (EuclideanSpace.equiv (Fin m) ℝ).symm fun j => g j x) U := by
  intro x hx
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.analyticAt _ |>.comp
    (AnalyticOnNhd.pi hg x hx)

private theorem analyticAt_real_sqrt {y₀ : ℝ} (hy₀ : 0 < y₀) : AnalyticAt ℝ Real.sqrt y₀ := by
  let g : ℝ → ℝ := fun t => √y₀ * (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)
  have hpow : AnalyticAt ℝ (fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hlin : AnalyticAt ℝ (fun t : ℝ => (t - y₀) / y₀) y₀ :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hy₀.ne'
  have hlin0 : (y₀ - y₀) / y₀ = 0 := by simp
  have hcomp : AnalyticAt ℝ (fun t : ℝ => (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)) y₀ :=
    AnalyticAt.comp (𝕜 := ℝ) (g := fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) (hlin0 ▸ hpow) hlin
  have hg : AnalyticAt ℝ g y₀ := analyticAt_const.mul hcomp
  refine hg.congr ?_
  filter_upwards [Metric.ball_mem_nhds y₀ hy₀] with t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have htpos : 0 < t := by linarith
  have h1u : 0 ≤ 1 + (t - y₀) / y₀ := by
    have : 1 + (t - y₀) / y₀ = t / y₀ := by field_simp; ring
    rw [this]
    positivity
  have hgnn : 0 ≤ g t := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1u _)
  have hsq : g t ^ 2 = t := by
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt hy₀.le, ← Real.rpow_natCast, ← Real.rpow_mul h1u]
    norm_num
    field_simp
    ring
  conv_rhs => rw [← hsq, Real.sqrt_sq hgnn]

private theorem inner_nu_fderiv_nu_eq_zero {n m : ℕ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : s ∈ 𝓝 x) (hν : DifferentiableAt ℝ ν x) (hunit : ∀ y ∈ s, ‖ν y‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (ν x) (fderiv ℝ ν x v) = 0 := by
  have hconst : (fun y => inner ℝ (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    eventually_of_mem hs fun y hy => by
      dsimp only
      rw [real_inner_self_eq_norm_sq, hunit y hy, one_pow]
  have h1 : HasFDerivAt (fun y => inner ℝ (ν y) (ν y)) (0 : _ →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst
  have h2 := HasFDerivAt.inner ℝ hν.hasFDerivAt hν.hasFDerivAt
  have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) (h2.unique h1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at heq
  have hcomm : inner ℝ (fderiv ℝ ν x v) (ν x) = inner ℝ (ν x) (fderiv ℝ ν x v) :=
    real_inner_comm _ _
  rw [hcomm] at heq
  linarith

private theorem isOpen_regularSet_of_analytic {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U) :
    IsOpen (regularSet U g) :=
  isOpen_regularSet hU hg.fderiv.continuousOn

private theorem dense_inter_of_two_open_dense {n : ℕ}
    {U A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA_open : IsOpen A) (hAU : A ⊆ U) (hU_clA : U ⊆ closure A) (hU_clB : U ⊆ closure B) :
    U ⊆ closure (A ∩ B) := by
  intro x hx
  rw [mem_closure_iff]
  intro W hW_open hxW
  obtain ⟨y, hyW, hyA⟩ := mem_closure_iff.mp (hU_clA hx) W hW_open hxW
  obtain ⟨z, ⟨hzW, hzA⟩, hzB⟩ :=
    mem_closure_iff.mp (hU_clB (hAU hyA)) (W ∩ A) (hW_open.inter hA_open) ⟨hyW, hyA⟩
  exact ⟨z, hzW, hzA, hzB⟩

private theorem norm_sq_eq_sum_sq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq v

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

end Helpers

section CanonicalGaussMapAndGlobalDet

variable {n : ℕ}

/-- The canonical unit normal field `ν_f(x) = N_f(x) / ‖N_f(x)‖` constructed from the cofactor
normal vector (`_23022026_recovery.tex:1250-1280`). -/
def canonicalGaussMap (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (‖cofactorNormal f x‖)⁻¹ • cofactorNormal f x

/-- Definition lemma for `canonicalGaussMap`. -/
theorem canonicalGaussMap_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    canonicalGaussMap f x = (‖cofactorNormal f x‖)⁻¹ • cofactorNormal f x := by rfl

/-- Evaluation of `canonicalGaussMap`. -/
@[simp]
theorem canonicalGaussMap_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin (n + 1)) :
    canonicalGaussMap f x k = (‖cofactorNormal f x‖)⁻¹ * cofactorNormal f x k := by rfl

/-- On `Reg(f)`, both `Φ_f(x)` and `‖N_f(x)‖` are strictly positive. -/
theorem phiMap_pos_of_mem_regularSet {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ regularSet U f) :
    0 < phiMap f x ∧ 0 < ‖cofactorNormal f x‖ := by
  have hxU : x ∈ U := regularSet_subset hx
  have hne : phiMap f x ≠ 0 := (mem_regularSet_iff_phiMap_ne_zero hxU).mp hx
  have hnn : 0 ≤ phiMap f x := by
    rw [← norm_sq_cofactorNormal_eq_phiMap]
    exact sq_nonneg _
  have hpos : 0 < phiMap f x := lt_of_le_of_ne hnn hne.symm
  have hsq_pos : 0 < ‖cofactorNormal f x‖ ^ 2 := by
    rw [norm_sq_cofactorNormal_eq_phiMap]
    exact hpos
  have hnorm_ne : ‖cofactorNormal f x‖ ≠ 0 := sq_pos_iff.mp hsq_pos
  exact ⟨hpos, lt_of_le_of_ne (norm_nonneg _) hnorm_ne.symm⟩

/-- On `Reg(f)`, `canonicalGaussMap f` takes values in `unitSphere n`. -/
theorem norm_canonicalGaussMap {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ regularSet U f) :
    ‖canonicalGaussMap f x‖ = 1 := by
  have hpos := (phiMap_pos_of_mem_regularSet hx).2
  rw [canonicalGaussMap_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- The canonical Gauss map `canonicalGaussMap f` is real-analytic on `Reg(f)` whenever `f` is
real-analytic on open `U`. -/
theorem analyticOnNhd_canonicalGaussMap {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (canonicalGaussMap f) (regularSet U f) := by
  have hN_an : AnalyticOnNhd ℝ (cofactorNormal f) (regularSet U f) :=
    (analyticOnNhd_cofactorNormal hU hf).mono regularSet_subset
  have hphi_an : AnalyticOnNhd ℝ (phiMap f) (regularSet U f) :=
    (analyticOnNhd_phiMap hU hf).mono regularSet_subset
  have hsqrt_an : AnalyticOnNhd ℝ (fun x => (Real.sqrt (phiMap f x))⁻¹) (regularSet U f) := by
    intro x hx
    have hpos := (phiMap_pos_of_mem_regularSet hx).1
    have hs : AnalyticAt ℝ (fun y => Real.sqrt (phiMap f y)) x :=
      (analyticAt_real_sqrt hpos).comp (hphi_an x hx)
    exact hs.inv (Real.sqrt_pos.mpr hpos).ne'
  have heq : EqOn (fun x => (Real.sqrt (phiMap f x))⁻¹ • cofactorNormal f x)
      (canonicalGaussMap f) (regularSet U f) := fun x _ => by
    dsimp only
    rw [canonicalGaussMap_def, ← norm_sq_cofactorNormal_eq_phiMap, Real.sqrt_sq (norm_nonneg _)]
  exact (hsqrt_an.smul hN_an).congr (isOpen_regularSet_of_analytic hU hf) heq

/-- For `f` real-analytic on open `U`, `canonicalGaussMap f` is a Gauss map of `f|_{Reg(f)}`. -/
theorem isGaussMap_canonicalGaussMap {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) :
    IsGaussMap (regularSet U f) f (canonicalGaussMap f) := by
  rw [isGaussMap_iff]
  refine ⟨analyticOnNhd_canonicalGaussMap hU hf, fun x hx => norm_canonicalGaussMap hx, ?_⟩
  intro x hx v
  rw [canonicalGaussMap_def, real_inner_smul_right, inner_cofactorNormal_fderiv_eq_zero, mul_zero]

/-- The Gauss-regularity determinant `D_f` (`gaussRegDet f`) is real-analytic on open `U`
whenever `f` is real-analytic on `U`. -/
theorem analyticOnNhd_gaussRegDet {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (gaussRegDet f) U := by
  have hN_an : AnalyticOnNhd ℝ (cofactorNormal f) U := analyticOnNhd_cofactorNormal hU hf
  have hcol_an : ∀ (c r : Fin (n + 1)),
      AnalyticOnNhd ℝ (fun x =>
        Fin.cases (motive := fun _ => ℝ) (cofactorNormal f x r)
          (fun i => fderiv ℝ (cofactorNormal f) x (EuclideanSpace.single i 1) r) c) U := by
    intro c r
    refine Fin.cases (motive := fun col =>
        AnalyticOnNhd ℝ (fun x =>
          Fin.cases (motive := fun _ => ℝ) (cofactorNormal f x r)
            (fun i => fderiv ℝ (cofactorNormal f) x (EuclideanSpace.single i 1) r) col) U)
      ?_ ?_ c
    · simpa only [Fin.cases_zero] using analyticOnNhd_coord hN_an r
    · intro i
      simpa only [Fin.cases_succ] using
        analyticOnNhd_coord (analyticOnNhd_fderiv_apply hU hN_an (EuclideanSpace.single i 1)) r
  have heq : gaussRegDet f = fun x =>
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ c : Fin (n + 1),
            Fin.cases (motive := fun _ => ℝ) (cofactorNormal f x (σ c))
              (fun i => fderiv ℝ (cofactorNormal f) x (EuclideanSpace.single i 1) (σ c)) c := by
    ext x
    rw [gaussRegDet_def, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine analyticOnNhd_finset_sum Finset.univ _ fun σ _ => ?_
  refine analyticOnNhd_const.mul ?_
  exact analyticOnNhd_finset_prod Finset.univ _ fun c _ => hcol_an c (σ c)

/-- Key determinant identity on `Reg(f)`:
`D_f(x)^2 = Φ_f(x)^{n+1} * det((Jν_f(x))ᵀ Jν_f(x))`. -/
theorem gaussRegDet_sq_eq {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ regularSet U f) :
    (gaussRegDet f x) ^ 2 =
      (phiMap f x) ^ (n + 1) *
        ((jacobianMatrix (canonicalGaussMap f) x)ᵀ *
          jacobianMatrix (canonicalGaussMap f) x).det := by
  let N := cofactorNormal f
  let ν := canonicalGaussMap f
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Real.sqrt (phiMap f y)
  have hreg_open : IsOpen (regularSet U f) := isOpen_regularSet_of_analytic hU hf
  have hpos : 0 < phiMap f x := (phiMap_pos_of_mem_regularSet hx).1
  have hr_sq : r x ^ 2 = phiMap f x := Real.sq_sqrt hpos.le
  have hr_an : AnalyticAt ℝ r x :=
    (analyticAt_real_sqrt hpos).comp (analyticOnNhd_phiMap hU hf x (regularSet_subset hx))
  have hν_an : AnalyticAt ℝ ν x := analyticOnNhd_canonicalGaussMap hU hf x hx
  have hr_diff : DifferentiableAt ℝ r x := hr_an.differentiableAt
  have hν_diff : DifferentiableAt ℝ ν x := hν_an.differentiableAt
  have hN_eq : N =ᶠ[𝓝 x] fun y => r y • ν y := by
    refine eventually_of_mem (hreg_open.mem_nhds hx) fun y hy => ?_
    have hy_pos : 0 < ‖N y‖ := (phiMap_pos_of_mem_regularSet hy).2
    have hry : r y = ‖N y‖ := by
      dsimp [r]
      rw [← norm_sq_cofactorNormal_eq_phiMap, Real.sqrt_sq hy_pos.le]
    dsimp only [ν]
    rw [canonicalGaussMap_def, hry, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hN_fderiv :
      fderiv ℝ N x = r x • fderiv ℝ ν x + (fderiv ℝ r x).smulRight (ν x) :=
    ((hr_diff.hasFDerivAt.smul hν_diff.hasFDerivAt).congr_of_eventuallyEq hN_eq).fderiv
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun row col =>
      col.cases (N x row) (fun i => fderiv ℝ N x (EuclideanSpace.single i 1) row)
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun row col => col.cases (ν x row) (fun i => jacobianMatrix ν x row i)
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun row col =>
      col.cases (if row = 0 then r x else 0)
        (fun i =>
          if row = 0 then fderiv ℝ r x (EuclideanSpace.single i 1)
          else if row = i.succ then r x else 0)
  have hM_eq : M = Q * T := by
    ext row col
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ col
    · have hN0 : N x row = r x * ν x row := by
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v row) hN_eq.eq_of_nhds
        simpa [PiLp.smul_apply, smul_eq_mul] using h
      simp only [M, Q, T, Matrix.of_apply, Fin.cases_zero, ↓reduceIte, hN0]
      rw [Finset.sum_eq_zero (fun i _ => by simp [Fin.succ_ne_zero]), add_zero, mul_comm]
    · intro j
      have hrest :
          ∑ i : Fin n, Q row i.succ * T i.succ j.succ = Q row j.succ * r x := by
        rw [Finset.sum_eq_single j]
        · simp [T, Fin.succ_ne_zero]
        · intro i _ hij
          simp [T, Fin.succ_ne_zero, hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hT0 : T 0 j.succ = fderiv ℝ r x (EuclideanSpace.single j 1) := by simp [T]
      have hQ0 : Q row 0 = ν x row := by simp [Q]
      have hQj : Q row j.succ = fderiv ℝ ν x (EuclideanSpace.single j 1) row := by
        simp [Q, jacobianMatrix_apply]
      have hM_col :
          M row j.succ = r x * fderiv ℝ ν x (EuclideanSpace.single j 1) row +
            fderiv ℝ r x (EuclideanSpace.single j 1) * ν x row := by
        simp only [M, Matrix.of_apply, Fin.cases_succ, hN_fderiv, add_apply,
          smul_apply, ContinuousLinearMap.smulRight_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change M row j.succ = Q row 0 * T 0 j.succ + ∑ i : Fin n, Q row i.succ * T i.succ j.succ
      rw [hQ0, hT0, hrest, hQj, hM_col]
      ring
  have hT_ut : T.IsUpperTriangular := by
    intro row col hlt
    refine Fin.cases (motive := fun c => id c < id row → T row c = 0) ?_ ?_ col hlt
    · intro rpos
      have hne : row ≠ 0 := ne_of_gt rpos
      simp [T, hne]
    · intro i hlt'
      have hne0 : row ≠ 0 := ne_of_gt ((Fin.zero_le i.succ).trans_lt hlt')
      have hne : row ≠ i.succ := ne_of_gt hlt'
      simp [T, hne0, hne]
  have hT_det : T.det = r x ^ (n + 1) := by
    rw [Matrix.det_of_isUpperTriangular hT_ut, Fin.prod_univ_succ]
    have hdiag0 : T 0 0 = r x := by simp [T]
    have hdiagi : ∀ i : Fin n, T i.succ i.succ = r x := fun i => by
      simp [T, Fin.succ_ne_zero]
    simp [hdiag0, hdiagi, pow_succ']
  have hD_eq : gaussRegDet f x = Q.det * r x ^ (n + 1) := by
    rw [gaussRegDet_def]
    change M.det = Q.det * r x ^ (n + 1)
    rw [hM_eq, Matrix.det_mul, hT_det]
  have hν_perp : ∀ i : Fin n,
      inner ℝ (ν x) (fderiv ℝ ν x (EuclideanSpace.single i 1)) = 0 :=
    fun i => inner_nu_fderiv_nu_eq_zero (hreg_open.mem_nhds hx) hν_diff
      (fun y hy => norm_canonicalGaussMap hy) (EuclideanSpace.single i 1)
  have hQQ_00 : (Qᵀ * Q) 0 0 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Fin.cases_zero]
    simp_rw [← sq]
    rw [← norm_sq_eq_sum_sq, norm_canonicalGaussMap hx, one_pow]
  have hQQ_succ_0 : ∀ i : Fin n, (Qᵀ * Q) i.succ 0 = 0 := by
    intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Fin.cases_succ,
      Fin.cases_zero, jacobianMatrix_apply]
    have hsum : ∑ k : Fin (n + 1), fderiv ℝ ν x (EuclideanSpace.single i 1) k * ν x k =
        inner ℝ (ν x) (fderiv ℝ ν x (EuclideanSpace.single i 1)) := by
      rw [inner_eq_sum]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum, hν_perp i]
  have hQQ_sub :
      (Qᵀ * Q).submatrix Fin.succ Fin.succ =
        (jacobianMatrix ν x)ᵀ * jacobianMatrix ν x := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Q,
      Matrix.of_apply, Fin.cases_succ]
  have hQ_sq : Q.det ^ 2 = ((jacobianMatrix ν x)ᵀ * jacobianMatrix ν x).det := by
    calc
      Q.det ^ 2 = Qᵀ.det * Q.det := by rw [sq, Matrix.det_transpose]
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = ((jacobianMatrix ν x)ᵀ * jacobianMatrix ν x).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hrest : ∑ i : Fin n, (-1 : ℝ) ^ (i.succ : ℕ) * (Qᵀ * Q) i.succ 0 *
            ((Qᵀ * Q).submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hQQ_succ_0 i]
        rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hQQ_00, one_mul,
          Fin.succAbove_zero, hQQ_sub]
  rw [hD_eq, mul_pow, hQ_sq, ← pow_mul, mul_comm (n + 1) 2, pow_mul, hr_sq, mul_comm]

/-- On `Reg(f)`, a point `x` is regular for `canonicalGaussMap f` if and only if
`gaussRegDet f x ≠ 0`. -/
theorem mem_regularSet_canonicalGaussMap_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ regularSet U f) :
    x ∈ regularSet (regularSet U f) (canonicalGaussMap f) ↔ gaussRegDet f x ≠ 0 := by
  rw [mem_regularSet_iff, and_iff_right hx, injective_fderiv_iff_gram_det_ne_zero]
  have hphi : (phiMap f x) ^ (n + 1) ≠ 0 :=
    pow_ne_zero (n + 1) (phiMap_pos_of_mem_regularSet hx).1.ne'
  have hsq := gaussRegDet_sq_eq hU hf hx
  constructor
  · intro hgram hD
    rw [hD, zero_pow two_ne_zero] at hsq
    exact (mul_eq_zero.mp hsq.symm).elim hphi hgram
  · intro hD hgram
    rw [hgram, mul_zero] at hsq
    exact hD (sq_eq_zero_iff.mp hsq)

/-- Global Identity-Theorem criterion on a connected open set `U`: if `f` is real-analytic on `U`
and there exists `x₀ ∈ Reg(f)` with `D_f(x₀) ≠ 0`, then `f` is a pseudo regular frontal on `U`. -/
theorem isPseudoRegularFrontalWith_of_gaussRegDet_ne_zero
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_reg : x₀ ∈ regularSet U f) (hx₀_det : gaussRegDet f x₀ ≠ 0) :
    IsPseudoRegularFrontalWith U f (canonicalGaussMap f) := by
  have hx₀U : x₀ ∈ U := regularSet_subset hx₀_reg
  have hphi_ne : phiMap f x₀ ≠ 0 := (mem_regularSet_iff_phiMap_ne_zero hx₀U).mp hx₀_reg
  have hreg_open : IsOpen (regularSet U f) := isOpen_regularSet_of_analytic hU_open hf
  have hreg_dense : U ⊆ closure (regularSet U f) := by
    have hd := dense_ne_zero_of_analyticOnNhd_of_exists_ne_zero hU_open hU_conn
      (analyticOnNhd_phiMap hU_open hf) ⟨x₀, hx₀U, hphi_ne⟩
    refine hd.trans (closure_mono fun y ⟨hyU, hyne⟩ => ?_)
    exact (mem_regularSet_iff_phiMap_ne_zero hyU).mpr hyne
  have hdet_dense : U ⊆ closure {y ∈ U | gaussRegDet f y ≠ 0} :=
    dense_ne_zero_of_analyticOnNhd_of_exists_ne_zero hU_open hU_conn
      (analyticOnNhd_gaussRegDet hU_open hf) ⟨x₀, hx₀U, hx₀_det⟩
  have hinter_dense : U ⊆ closure (regularSet U f ∩ {y ∈ U | gaussRegDet f y ≠ 0}) :=
    dense_inter_of_two_open_dense hreg_open regularSet_subset hreg_dense hdet_dense
  have hsub_regν :
      regularSet U f ∩ {y ∈ U | gaussRegDet f y ≠ 0} ⊆
        regularSet (regularSet U f) (canonicalGaussMap f) := by
    intro y ⟨hy_reg, _, hy_det⟩
    exact (mem_regularSet_canonicalGaussMap_iff hU_open hf hy_reg).mpr hy_det
  rw [isPseudoRegularFrontalWith_iff]
  refine ⟨hf, hreg_dense, isGaussMap_canonicalGaussMap hU_open hf, ?_⟩
  exact regularSet_subset.trans (hinter_dense.trans (closure_mono hsub_regν))

/-- Global componentwise criterion on an arbitrary open set `U`: if every connected component of `U`
contains a point `x₀ ∈ Reg(f)` with `D_f(x₀) ≠ 0`, then `f` is a pseudo regular frontal on `U`. -/
theorem isPseudoRegularFrontal_of_forall_component_gaussRegDet_ne_zero
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U)
    (hcomp : ∀ x ∈ U, ∃ x₀ ∈ connectedComponentIn U x,
      x₀ ∈ regularSet U f ∧ gaussRegDet f x₀ ≠ 0) :
    IsPseudoRegularFrontal U f := by
  rw [isPseudoRegularFrontal_iff]
  refine ⟨canonicalGaussMap f, ?_⟩
  rw [isPseudoRegularFrontalWith_iff]
  refine ⟨hf, ?_, isGaussMap_canonicalGaussMap hU hf, ?_⟩
  · intro x hx
    obtain ⟨x₀, hx₀W, hx₀_reg, hx₀_det⟩ := hcomp x hx
    let W := connectedComponentIn U x
    have hW_open : IsOpen W := hU.connectedComponentIn
    have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
    have hW_sub : W ⊆ U := connectedComponentIn_subset _ _
    have hx₀_regW : x₀ ∈ regularSet W f :=
      mem_regularSet_iff.mpr ⟨hx₀W, (mem_regularSet_iff.mp hx₀_reg).2⟩
    have hprfW := isPseudoRegularFrontalWith_of_gaussRegDet_ne_zero hW_open hW_conn
      (hf.mono hW_sub) hx₀_regW hx₀_det
    rw [isPseudoRegularFrontalWith_iff] at hprfW
    have hreg_mono : regularSet W f ⊆ regularSet U f := fun y hy =>
      mem_regularSet_iff.mpr ⟨hW_sub (mem_regularSet_iff.mp hy).1, (mem_regularSet_iff.mp hy).2⟩
    exact closure_mono hreg_mono (hprfW.2.1 (mem_connectedComponentIn hx))
  · intro x hx_reg
    have hx : x ∈ U := regularSet_subset hx_reg
    obtain ⟨x₀, hx₀W, hx₀_reg, hx₀_det⟩ := hcomp x hx
    let W := connectedComponentIn U x
    have hW_open : IsOpen W := hU.connectedComponentIn
    have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
    have hW_sub : W ⊆ U := connectedComponentIn_subset _ _
    have hx₀_regW : x₀ ∈ regularSet W f :=
      mem_regularSet_iff.mpr ⟨hx₀W, (mem_regularSet_iff.mp hx₀_reg).2⟩
    have hprfW := isPseudoRegularFrontalWith_of_gaussRegDet_ne_zero hW_open hW_conn
      (hf.mono hW_sub) hx₀_regW hx₀_det
    rw [isPseudoRegularFrontalWith_iff] at hprfW
    have hx_regW : x ∈ regularSet W f :=
      mem_regularSet_iff.mpr ⟨mem_connectedComponentIn hx, (mem_regularSet_iff.mp hx_reg).2⟩
    have hregν_mono :
        regularSet (regularSet W f) (canonicalGaussMap f) ⊆
          regularSet (regularSet U f) (canonicalGaussMap f) := fun y hy =>
      mem_regularSet_iff.mpr
        ⟨mem_regularSet_iff.mpr
          ⟨hW_sub (mem_regularSet_iff.mp (mem_regularSet_iff.mp hy).1).1,
           (mem_regularSet_iff.mp (mem_regularSet_iff.mp hy).1).2⟩,
         (mem_regularSet_iff.mp hy).2⟩
    exact closure_mono hregν_mono (hprfW.2.2.2 hx_regW)

end CanonicalGaussMapAndGlobalDet

section NormalCoordinatesAndSublemma42

variable {n : ℕ}

private def oddFactSeries (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (Nat.factorial (2 * k + 1) : ℝ)

private def evenFactSeries (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (Nat.factorial (2 * k) : ℝ)

private theorem radius_oddFactSeries :
    (FormalMultilinearSeries.ofScalars ℝ oddFactSeries).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ oddFactSeries ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    simp [oddFactSeries, Nat.factorial_ne_zero]
  · have hbound : ∀ k : ℕ, ‖oddFactSeries k.succ‖ / ‖oddFactSeries k‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hfac : (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
          ((2 * k + 3 : ℝ) * (2 * k + 2 : ℝ)) * (Nat.factorial (2 * k + 1) : ℝ) := by
        have hm : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
        rw [hm, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hratio : ‖oddFactSeries k.succ‖ / ‖oddFactSeries k‖ =
          1 / ((2 * k + 3 : ℝ) * (2 * k + 2 : ℝ)) := by
        simp only [oddFactSeries, norm_div, norm_pow, norm_neg, norm_one, one_pow,
          Real.norm_natCast, Nat.succ_eq_add_one]
        rw [hfac]
        field_simp
      rw [hratio]
      have hk1 : (k : ℝ) + 1 ≤ (2 * k + 3 : ℝ) * (2 * k + 2 : ℝ) := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hk1
    exact squeeze_zero (fun k => div_nonneg (norm_nonneg _) (norm_nonneg _))
      hbound tendsto_one_div_add_atTop_nhds_zero_nat

private theorem radius_evenFactSeries :
    (FormalMultilinearSeries.ofScalars ℝ evenFactSeries).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ evenFactSeries ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    simp [evenFactSeries, Nat.factorial_ne_zero]
  · have hbound : ∀ k : ℕ, ‖evenFactSeries k.succ‖ / ‖evenFactSeries k‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hfac : (Nat.factorial (2 * (k + 1)) : ℝ) =
          ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * (Nat.factorial (2 * k) : ℝ) := by
        have hm : 2 * (k + 1) = (2 * k) + 1 + 1 := by ring
        rw [hm, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hratio : ‖evenFactSeries k.succ‖ / ‖evenFactSeries k‖ =
          1 / ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) := by
        simp only [evenFactSeries, norm_div, norm_pow, norm_neg, norm_one, one_pow,
          Real.norm_natCast, Nat.succ_eq_add_one]
        rw [hfac]
        field_simp
      rw [hratio]
      have hk1 : (k : ℝ) + 1 ≤ (2 * k + 2 : ℝ) * (2 * k + 1 : ℝ) := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hk1
    exact squeeze_zero (fun k => div_nonneg (norm_nonneg _) (norm_nonneg _))
      hbound tendsto_one_div_add_atTop_nhds_zero_nat

private def sincSq (t : ℝ) : ℝ :=
  (FormalMultilinearSeries.ofScalars ℝ oddFactSeries).sum t

private def cosSq (t : ℝ) : ℝ :=
  (FormalMultilinearSeries.ofScalars ℝ evenFactSeries).sum t

private theorem analyticOnNhd_sincSq : AnalyticOnNhd ℝ sincSq Set.univ := by
  let p := FormalMultilinearSeries.ofScalars ℝ oddFactSeries
  have hrad : (0 : ENNReal) < p.radius := by
    rw [radius_oddFactSeries]
    exact ENNReal.zero_lt_top
  have hp := (p.hasFPowerSeriesOnBall hrad).analyticOnNhd
  have heq : Metric.eball (0 : ℝ) p.radius = Set.univ := by
    rw [radius_oddFactSeries]
    ext t
    simp
  rwa [heq] at hp

private theorem analyticOnNhd_cosSq : AnalyticOnNhd ℝ cosSq Set.univ := by
  let p := FormalMultilinearSeries.ofScalars ℝ evenFactSeries
  have hrad : (0 : ENNReal) < p.radius := by
    rw [radius_evenFactSeries]
    exact ENNReal.zero_lt_top
  have hp := (p.hasFPowerSeriesOnBall hrad).analyticOnNhd
  have heq : Metric.eball (0 : ℝ) p.radius = Set.univ := by
    rw [radius_evenFactSeries]
    ext t
    simp
  rwa [heq] at hp

private theorem sincSq_sq (r : ℝ) : sincSq (r ^ 2) = Real.sinc r := by
  have htsum : sincSq (r ^ 2) = ∑' k : ℕ, oddFactSeries k * (r ^ 2) ^ k := by
    dsimp [sincSq]
    exact FormalMultilinearSeries.ofScalars_sum_eq oddFactSeries (r ^ 2)
  rw [htsum]
  by_cases hr : r = 0
  · subst hr
    rw [Real.sinc_zero]
    have h0 : ∑' k : ℕ, oddFactSeries k * ((0 : ℝ) ^ 2) ^ k = oddFactSeries 0 := by
      rw [tsum_eq_single 0 fun k hk => by simp [hk]]
      simp
    rw [h0]
    simp [oddFactSeries]
  · rw [Real.sinc_of_ne_zero hr]
    have hsin := Real.hasSum_sin r
    have hdiv : HasSum (fun k : ℕ =>
        ((-1 : ℝ) ^ k * r ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) / r)
        (Real.sin r / r) := hsin.div_const r
    have hterm :
        (fun k : ℕ =>
          ((-1 : ℝ) ^ k * r ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) / r) =
          fun k : ℕ => oddFactSeries k * (r ^ 2) ^ k := by
      ext k
      simp only [oddFactSeries]
      rw [pow_succ, pow_mul]
      field_simp [hr]
    rw [hterm] at hdiv
    exact hdiv.tsum_eq

private theorem cosSq_sq (r : ℝ) : cosSq (r ^ 2) = Real.cos r := by
  have htsum : cosSq (r ^ 2) = ∑' k : ℕ, evenFactSeries k * (r ^ 2) ^ k := by
    dsimp [cosSq]
    exact FormalMultilinearSeries.ofScalars_sum_eq evenFactSeries (r ^ 2)
  rw [htsum]
  have hcos := Real.hasSum_cos r
  have hterm : (fun k : ℕ => (-1 : ℝ) ^ k * r ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) =
      fun k : ℕ => evenFactSeries k * (r ^ 2) ^ k := by
    ext k
    simp only [evenFactSeries, pow_mul]
    ring
  rw [hterm] at hcos
  exact hcos.tsum_eq

/-- The open upper hemisphere `S^n_+ = { p ∈ S^n | 0 < p_{n+1} }`. -/
def upperHemisphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  { p ∈ unitSphere n | 0 < p (Fin.last n) }

/-- Membership in `upperHemisphere n`. -/
@[simp]
theorem mem_upperHemisphere_iff (p : EuclideanSpace ℝ (Fin (n + 1))) :
    p ∈ upperHemisphere n ↔ ‖p‖ = 1 ∧ 0 < p (Fin.last n) := by
  simp [upperHemisphere]

/-- Gnomonic projection `S^n_+ → ℝ^n`, `p ↦ (p_1 / p_{n+1}, ..., p_n / p_{n+1})`. -/
def gnomonicProj (p : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => p i.castSucc / p (Fin.last n)

/-- Definition lemma for `gnomonicProj`. -/
theorem gnomonicProj_def (p : EuclideanSpace ℝ (Fin (n + 1))) :
    gnomonicProj p =
      (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => p i.castSucc / p (Fin.last n) := by
  rfl

/-- Evaluation of `gnomonicProj`. -/
@[simp]
theorem gnomonicProj_apply (p : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    gnomonicProj p i = p i.castSucc / p (Fin.last n) := by
  rw [gnomonicProj_def]
  rfl

/-- Inverse gnomonic projection `ℝ^n → S^n_+`, `w ↦ (w, 1) / √(‖w‖^2 + 1)`. -/
def invGnomonic (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (Real.sqrt (‖w‖ ^ 2 + 1))⁻¹ •
    ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j => Fin.lastCases 1 w j)

/-- Definition lemma for `invGnomonic`. -/
theorem invGnomonic_def (w : EuclideanSpace ℝ (Fin n)) :
    invGnomonic w =
      (Real.sqrt (‖w‖ ^ 2 + 1))⁻¹ •
        ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j => Fin.lastCases 1 w j) := by
  rfl

/-- Evaluation of `invGnomonic` on the first `n` coordinates. -/
@[simp]
theorem invGnomonic_apply_castSucc (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    invGnomonic w i.castSucc = w i / Real.sqrt (‖w‖ ^ 2 + 1) := by
  rw [invGnomonic_def]
  simp [Fin.lastCases_castSucc, div_eq_inv_mul]

/-- Evaluation of `invGnomonic` on the last coordinate. -/
@[simp]
theorem invGnomonic_apply_last (w : EuclideanSpace ℝ (Fin n)) :
    invGnomonic w (Fin.last n) = (Real.sqrt (‖w‖ ^ 2 + 1))⁻¹ := by
  rw [invGnomonic_def]
  simp [Fin.lastCases_last]

/-- `invGnomonic` maps all of `ℝ^n` into `upperHemisphere n`. -/
theorem invGnomonic_mem_upperHemisphere (w : EuclideanSpace ℝ (Fin n)) :
    invGnomonic w ∈ upperHemisphere n := by
  rw [mem_upperHemisphere_iff]
  have hpos : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hsq : ‖invGnomonic w‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_castSucc]
    simp only [invGnomonic_apply_castSucc, invGnomonic_apply_last, div_pow, inv_pow,
      Real.sq_sqrt hpos.le]
    rw [← Finset.sum_div, ← norm_sq_eq_sum_sq]
    field_simp
  have hnorm1 : ‖invGnomonic w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, hsq]
  refine ⟨hnorm1, ?_⟩
  rw [invGnomonic_apply_last]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)

/-- `gnomonicProj` and `invGnomonic` are mutual inverses between `upperHemisphere n` and `ℝ^n`. -/
theorem gnomonicProj_invGnomonic (w : EuclideanSpace ℝ (Fin n)) :
    gnomonicProj (invGnomonic w) = w := by
  ext i
  have hsqrt : Real.sqrt (‖w‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp [div_eq_inv_mul, hsqrt]

/-- `invGnomonic` is left-inverse to `gnomonicProj` on `upperHemisphere n`. -/
theorem invGnomonic_gnomonicProj {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ upperHemisphere n) :
    invGnomonic (gnomonicProj p) = p := by
  rw [mem_upperHemisphere_iff] at hp
  rcases hp with ⟨hp_norm, hp_last⟩
  have hlast_ne : p (Fin.last n) ≠ 0 := hp_last.ne'
  have hsq_sum : ‖gnomonicProj p‖ ^ 2 + 1 = (p (Fin.last n))⁻¹ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    have hnorm_sum : ∑ i : Fin n, (p i.castSucc) ^ 2 + (p (Fin.last n)) ^ 2 = 1 := by
      rw [← Fin.sum_univ_castSucc (f := fun j : Fin (n + 1) => (p j) ^ 2),
        ← norm_sq_eq_sum_sq, hp_norm, one_pow]
    have heq : ∑ i : Fin n, (p i.castSucc / p (Fin.last n)) ^ 2 + 1 =
        (∑ i : Fin n, (p i.castSucc) ^ 2 + (p (Fin.last n)) ^ 2) / (p (Fin.last n)) ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
      field_simp
    simp only [gnomonicProj_apply]
    rw [heq, hnorm_sum, one_div, inv_pow]
  have hsqrt : Real.sqrt (‖gnomonicProj p‖ ^ 2 + 1) = (p (Fin.last n))⁻¹ := by
    rw [hsq_sum, Real.sqrt_sq (inv_nonneg.mpr hp_last.le)]
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [hsqrt, inv_inv]
  · intro i
    simp [hsqrt, div_eq_inv_mul, hlast_ne]

/-- Real-analyticity of `invGnomonic` on all of `ℝ^n`. -/
theorem analyticOnNhd_invGnomonic : AnalyticOnNhd ℝ (invGnomonic (n := n)) Set.univ := by
  have hnormsq : AnalyticOnNhd ℝ (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2 + 1) Set.univ := by
    have hcoord : ∀ i : Fin n,
        AnalyticOnNhd ℝ (fun w : EuclideanSpace ℝ (Fin n) => w i) Set.univ := by
      intro i w _
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt w
    have heq : (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2 + 1) =
        fun w => ∑ i : Fin n, (w i) ^ 2 + 1 := by
      ext w
      rw [norm_sq_eq_sum_sq]
    rw [heq]
    refine (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => ?_).add analyticOnNhd_const
    exact (hcoord i).pow 2
  have hsqrt_inv : AnalyticOnNhd ℝ (fun w : EuclideanSpace ℝ (Fin n) =>
      (Real.sqrt (‖w‖ ^ 2 + 1))⁻¹) Set.univ := by
    intro w _
    have hpos : 0 < ‖w‖ ^ 2 + 1 := by positivity
    exact ((analyticAt_real_sqrt hpos).comp
      (f := fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + 1) (hnormsq w trivial)).inv
      (Real.sqrt_pos.mpr hpos).ne'
  have hvec : AnalyticOnNhd ℝ (fun w : EuclideanSpace ℝ (Fin n) =>
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j => Fin.lastCases 1 w j) Set.univ := by
    refine analyticOnNhd_pi_euclidean fun j => ?_
    refine Fin.lastCases ?_ ?_ j
    · simpa [Fin.lastCases_last] using analyticOnNhd_const
    · intro i w _
      simpa [Fin.lastCases_castSucc, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt w
  have heq : (invGnomonic (n := n)) = fun w : EuclideanSpace ℝ (Fin n) =>
      (Real.sqrt (‖w‖ ^ 2 + 1))⁻¹ •
        ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j => Fin.lastCases 1 w j) :=
    funext invGnomonic_def
  rw [heq]
  exact hsqrt_inv.smul hvec

/-- Real-analyticity of `gnomonicProj` on `{ p | p_{n+1} ≠ 0 }` (in particular on
`upperHemisphere n`). -/
theorem analyticOnNhd_gnomonicProj :
    AnalyticOnNhd ℝ (gnomonicProj (n := n)) { p | p (Fin.last n) ≠ 0 } := by
  have heq : (gnomonicProj (n := n)) = fun p =>
      (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => p i.castSucc / p (Fin.last n) :=
    funext gnomonicProj_def
  rw [heq]
  refine analyticOnNhd_pi_euclidean fun i p hp => ?_
  have h1 : AnalyticAt ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) => q i.castSucc) p := by
    simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).analyticAt p
  have h2 : AnalyticAt ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) => q (Fin.last n)) p := by
    simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).analyticAt p
  exact h1.div h2 hp

/-- Riemannian exponential map of the unit sphere `S^n` at the north pole `e_{n+1}`:
`exp_{e_{n+1}}(u) = (sinc ‖u‖ • u, cos ‖u‖)`. -/
def sphereExpNorth (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    (Fin.lastCases (Real.cos ‖u‖) fun i => Real.sinc ‖u‖ * u i)

/-- Definition lemma for `sphereExpNorth`. -/
theorem sphereExpNorth_def (u : EuclideanSpace ℝ (Fin n)) :
    sphereExpNorth u =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        (Fin.lastCases (Real.cos ‖u‖) fun i => Real.sinc ‖u‖ * u i) := by
  rfl

/-- Evaluation of `sphereExpNorth` on the first `n` coordinates. -/
@[simp]
theorem sphereExpNorth_apply_castSucc (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sphereExpNorth u i.castSucc = Real.sinc ‖u‖ * u i := by
  rw [sphereExpNorth_def]
  simp [Fin.lastCases_castSucc]

/-- Evaluation of `sphereExpNorth` on the last coordinate. -/
@[simp]
theorem sphereExpNorth_apply_last (u : EuclideanSpace ℝ (Fin n)) :
    sphereExpNorth u (Fin.last n) = Real.cos ‖u‖ := by
  rw [sphereExpNorth_def]
  simp [Fin.lastCases_last]

/-- `sphereExpNorth` takes values in `unitSphere n` everywhere, and in `upperHemisphere n` on
`Metric.ball 0 (π / 2)`. -/
theorem sphereExpNorth_mem_upperHemisphere {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.ball 0 (π / 2)) :
    sphereExpNorth u ∈ upperHemisphere n := by
  rw [mem_upperHemisphere_iff]
  have hnorm_sq : ‖sphereExpNorth u‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_castSucc]
    simp only [sphereExpNorth_apply_castSucc, sphereExpNorth_apply_last, mul_pow,
      ← Finset.mul_sum, ← norm_sq_eq_sum_sq]
    by_cases hu0 : ‖u‖ = 0
    · simp [hu0]
    · rw [Real.sinc_of_ne_zero hu0, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hu0),
        Real.sin_sq_add_cos_sq]
  have hnorm1 : ‖sphereExpNorth u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq]
  refine ⟨hnorm1, ?_⟩
  rw [sphereExpNorth_apply_last]
  rw [Metric.mem_ball, dist_zero_right] at hu
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg u, Real.pi_pos], hu⟩

/-- The gnomonic/normal-coordinate transition map `φ(u) = (tan ‖u‖ / ‖u‖) • u` (with `φ(0) = 0`),
expressed smoothly as `(sinc ‖u‖ / cos ‖u‖) • u`. -/
def normalGnomonic (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (Real.sinc ‖u‖ / Real.cos ‖u‖) • u

/-- Definition lemma for `normalGnomonic`. -/
theorem normalGnomonic_def (u : EuclideanSpace ℝ (Fin n)) :
    normalGnomonic u = (Real.sinc ‖u‖ / Real.cos ‖u‖) • u := by
  rfl

/-- For `u ≠ 0` (and `cos ‖u‖ ≠ 0`), `normalGnomonic u = (tan ‖u‖ / ‖u‖) • u`. -/
theorem normalGnomonic_of_ne_zero {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    normalGnomonic u = (Real.tan ‖u‖ / ‖u‖) • u := by
  rw [normalGnomonic_def, Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr hu),
    Real.tan_eq_sin_div_cos, div_div, div_div, mul_comm (Real.cos ‖u‖) ‖u‖]

/-- Evaluation of `normalGnomonic` at `0`. -/
@[simp]
theorem normalGnomonic_zero : normalGnomonic (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [normalGnomonic_def]

/-- Inverse of `normalGnomonic` on all of `ℝ^n`: `φ⁻¹(w) = (arctan ‖w‖ / ‖w‖) • w` (and `0` at
`0`). -/
def normalGnomonicInv (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if w = 0 then 0 else (Real.arctan ‖w‖ / ‖w‖) • w

/-- Definition lemma for `normalGnomonicInv`. -/
theorem normalGnomonicInv_def (w : EuclideanSpace ℝ (Fin n)) :
    normalGnomonicInv w = if w = 0 then 0 else (Real.arctan ‖w‖ / ‖w‖) • w := by
  rfl

/-- Evaluation of `normalGnomonicInv` at `0`. -/
@[simp]
theorem normalGnomonicInv_zero : normalGnomonicInv (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [normalGnomonicInv_def]

/-- Normal coordinates around the north pole `e_{n+1}` on `upperHemisphere n`. -/
def sphereLogNorth (p : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  normalGnomonicInv (gnomonicProj p)

/-- Definition lemma for `sphereLogNorth`. -/
theorem sphereLogNorth_def (p : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereLogNorth p = normalGnomonicInv (gnomonicProj p) := by
  rfl

/-- `normalGnomonicInv` maps all of `ℝ^n` into `Metric.ball 0 (π / 2)`. -/
theorem normalGnomonicInv_mem_ball (w : EuclideanSpace ℝ (Fin n)) :
    normalGnomonicInv w ∈ Metric.ball 0 (π / 2) := by
  rw [Metric.mem_ball, dist_zero_right, normalGnomonicInv_def]
  split_ifs with hw
  · simpa using half_pos Real.pi_pos
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hatan_pos : 0 < Real.arctan ‖w‖ := Real.arctan_pos.mpr hnorm_pos
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hatan_pos.le hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne']
    exact Real.arctan_lt_pi_div_two ‖w‖

/-- Left inverse identity: `normalGnomonicInv (normalGnomonic u) = u` on `Metric.ball 0 (π / 2)`. -/
theorem normalGnomonicInv_normalGnomonic {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.ball 0 (π / 2)) :
    normalGnomonicInv (normalGnomonic u) = u := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · rw [Metric.mem_ball, dist_zero_right] at hu
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hcos_pos : 0 < Real.cos ‖u‖ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu⟩
    have hsin_pos : 0 < Real.sin ‖u‖ :=
      Real.sin_pos_of_pos_of_lt_pi hnorm_pos (by linarith [Real.pi_pos])
    have htan_pos : 0 < Real.tan ‖u‖ := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos hsin_pos hcos_pos
    have hphi_eq := normalGnomonic_of_ne_zero hu0
    have hphi_norm : ‖normalGnomonic u‖ = Real.tan ‖u‖ := by
      rw [hphi_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg htan_pos.le hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']
    have hphi_ne : normalGnomonic u ≠ 0 := by
      rw [← norm_ne_zero_iff, hphi_norm]
      exact htan_pos.ne'
    rw [normalGnomonicInv_def, ite_eq_right_iff.mpr (fun h => absurd h hphi_ne), hphi_norm,
      Real.arctan_tan (by linarith [Real.pi_pos]) hu, hphi_eq, smul_smul]
    have hmul : (‖u‖ / Real.tan ‖u‖) * (Real.tan ‖u‖ / ‖u‖) = 1 := by
      field_simp [hnorm_pos.ne', htan_pos.ne']
    rw [hmul, one_smul]

/-- Right inverse identity: `normalGnomonic (normalGnomonicInv w) = w` for all `w ∈ ℝ^n`. -/
theorem normalGnomonic_normalGnomonicInv (w : EuclideanSpace ℝ (Fin n)) :
    normalGnomonic (normalGnomonicInv w) = w := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hatan_pos : 0 < Real.arctan ‖w‖ := Real.arctan_pos.mpr hnorm_pos
    have hψ_norm : ‖normalGnomonicInv w‖ = Real.arctan ‖w‖ := by
      rw [normalGnomonicInv_def, ite_eq_right_iff.mpr (fun h => absurd h hw0), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hatan_pos.le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hψ_ne : normalGnomonicInv w ≠ 0 := by
      rw [← norm_ne_zero_iff, hψ_norm]
      exact hatan_pos.ne'
    rw [normalGnomonic_of_ne_zero hψ_ne, hψ_norm, Real.tan_arctan, normalGnomonicInv_def,
      ite_eq_right_iff.mpr (fun h => absurd h hw0), smul_smul]
    have hmul : (‖w‖ / Real.arctan ‖w‖) * (Real.arctan ‖w‖ / ‖w‖) = 1 := by
      field_simp [hnorm_pos.ne', hatan_pos.ne']
    rw [hmul, one_smul]

/-- Relation between gnomonic projection and sphere exponential map:
`gnomonicProj (sphereExpNorth u) = normalGnomonic u` on `Metric.ball 0 (π / 2)`. -/
theorem gnomonicProj_sphereExpNorth (u : EuclideanSpace ℝ (Fin n)) :
    gnomonicProj (sphereExpNorth u) = normalGnomonic u := by
  ext i
  simp [gnomonicProj_apply, sphereExpNorth_apply_castSucc, sphereExpNorth_apply_last,
    normalGnomonic_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- Real-analyticity of `normalGnomonic` on `Metric.ball 0 (π / 2)`. -/
theorem analyticOnNhd_normalGnomonic :
    AnalyticOnNhd ℝ (normalGnomonic (n := n)) (Metric.ball 0 (π / 2)) := by
  have hnormsq : AnalyticOnNhd ℝ (fun u : EuclideanSpace ℝ (Fin n) => ‖u‖ ^ 2) Set.univ := by
    have hcoord : ∀ i : Fin n,
        AnalyticOnNhd ℝ (fun u : EuclideanSpace ℝ (Fin n) => u i) Set.univ := by
      intro i u _
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt u
    have heq : (fun u : EuclideanSpace ℝ (Fin n) => ‖u‖ ^ 2) =
        fun u => ∑ i : Fin n, (u i) ^ 2 := by
      ext u
      exact norm_sq_eq_sum_sq u
    rw [heq]
    exact Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => (hcoord i).pow 2
  have hsinc_an : AnalyticOnNhd ℝ (fun u : EuclideanSpace ℝ (Fin n) => sincSq (‖u‖ ^ 2))
      (Metric.ball 0 (π / 2)) :=
    fun u _ => (analyticOnNhd_sincSq _ trivial).comp (hnormsq u trivial)
  have hcos_an : AnalyticOnNhd ℝ (fun u : EuclideanSpace ℝ (Fin n) => cosSq (‖u‖ ^ 2))
      (Metric.ball 0 (π / 2)) :=
    fun u _ => (analyticOnNhd_cosSq _ trivial).comp (hnormsq u trivial)
  have hcos_ne : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (π / 2),
      cosSq (‖u‖ ^ 2) ≠ 0 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [cosSq_sq]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg u, Real.pi_pos], hu⟩).ne'
  have hratio_an : AnalyticOnNhd ℝ (fun u : EuclideanSpace ℝ (Fin n) =>
      sincSq (‖u‖ ^ 2) / cosSq (‖u‖ ^ 2)) (Metric.ball 0 (π / 2)) :=
    hsinc_an.div hcos_an hcos_ne
  have heq : (normalGnomonic (n := n)) =
      fun u => (sincSq (‖u‖ ^ 2) / cosSq (‖u‖ ^ 2)) • u := by
    ext u i
    rw [normalGnomonic_def, sincSq_sq, cosSq_sq]
  rw [heq]
  exact hratio_an.smul (fun u _ => analyticAt_id)

private theorem injective_fderiv_normalGnomonic {u₀ : EuclideanSpace ℝ (Fin n)}
    (hu₀ : u₀ ∈ Metric.ball 0 (π / 2)) :
    Function.Injective (fderiv ℝ normalGnomonic u₀) := by
  by_cases h0 : u₀ = 0
  · subst h0
    have hfd : HasFDerivAt (normalGnomonic (n := n))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hratio_cont : ContinuousAt
          (fun u : EuclideanSpace ℝ (Fin n) => Real.sinc ‖u‖ / Real.cos ‖u‖) 0 :=
        (Real.continuous_sinc.comp continuous_norm).continuousAt.div
          (Real.continuous_cos.comp continuous_norm).continuousAt (by simp)
      have h0val : Real.sinc ‖(0 : EuclideanSpace ℝ (Fin n))‖ /
          Real.cos ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
      have hratio_tend :
          Tendsto (fun u : EuclideanSpace ℝ (Fin n) => Real.sinc ‖u‖ / Real.cos ‖u‖)
            (𝓝 0) (𝓝 1) := by
        simpa [h0val] using hratio_cont.tendsto
      refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
      have hnhds : ∀ᶠ u : EuclideanSpace ℝ (Fin n) in 𝓝 0,
          |Real.sinc ‖u‖ / Real.cos ‖u‖ - 1| ≤ c := by
        have hlt := (hratio_tend.eventually (Metric.ball_mem_nhds 1 hc)).mono fun u hu => by
          simpa [Real.dist_eq] using hu
        exact hlt.mono fun u hu => hu.le
      filter_upwards [hnhds] with u hu
      have hsub : normalGnomonic (0 + u) - normalGnomonic 0 -
          (ContinuousLinearMap.id ℝ _) u =
          (Real.sinc ‖u‖ / Real.cos ‖u‖ - 1) • u := by
        simp [normalGnomonic_def, sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg u)
    rw [hfd.fderiv]
    exact fun _ _ h => h
  · rw [Metric.mem_ball, dist_zero_right] at hu₀
    have hr₀ : 0 < ‖u₀‖ := norm_pos_iff.mpr h0
    have hs₀ : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos hr₀
    have hcos_pos : 0 < Real.cos ‖u₀‖ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu₀⟩
    have hsin_pos : 0 < Real.sin ‖u₀‖ :=
      Real.sin_pos_of_pos_of_lt_pi hr₀ (by linarith [Real.pi_pos])
    have htan_pos : 0 < Real.tan ‖u₀‖ := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos hsin_pos hcos_pos
    let g : ℝ → ℝ := fun s => Real.tan (Real.sqrt s) / Real.sqrt s
    have htan_d : HasDerivAt Real.tan (1 / Real.cos ‖u₀‖ ^ 2) (Real.sqrt (‖u₀‖ ^ 2)) := by
      rw [Real.sqrt_sq hr₀.le]
      exact Real.hasDerivAt_tan hcos_pos.ne'
    have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖u₀‖ ^ 2))) (‖u₀‖ ^ 2) :=
      (Real.hasStrictDerivAt_sqrt hs₀.ne').hasDerivAt
    have htan_sqrt_d : HasDerivAt (fun s => Real.tan (Real.sqrt s))
        ((1 / Real.cos ‖u₀‖ ^ 2) * (1 / (2 * ‖u₀‖))) (‖u₀‖ ^ 2) := by
      have hcomp := htan_d.comp (‖u₀‖ ^ 2) hsqrt_d
      change HasDerivAt (fun s => Real.tan (Real.sqrt s)) _ (‖u₀‖ ^ 2) at hcomp
      rw [Real.sqrt_sq hr₀.le] at hcomp
      exact hcomp
    have hsqrt_d' : HasDerivAt Real.sqrt (1 / (2 * ‖u₀‖)) (‖u₀‖ ^ 2) := by
      rw [Real.sqrt_sq hr₀.le] at hsqrt_d
      exact hsqrt_d
    have hg_d : HasDerivAt g
        (((1 / Real.cos ‖u₀‖ ^ 2 * (1 / (2 * ‖u₀‖))) * ‖u₀‖ -
          Real.tan ‖u₀‖ * (1 / (2 * ‖u₀‖))) / ‖u₀‖ ^ 2)
        (‖u₀‖ ^ 2) := by
      have hdiv := htan_sqrt_d.div hsqrt_d' (by rw [Real.sqrt_sq hr₀.le]; exact hr₀.ne')
      change HasDerivAt g _ (‖u₀‖ ^ 2) at hdiv
      rw [Real.sqrt_sq hr₀.le] at hdiv
      exact hdiv
    let d : ℝ := (‖u₀‖ / Real.cos ‖u₀‖ ^ 2 - Real.tan ‖u₀‖) / (2 * ‖u₀‖ ^ 3)
    have hd_eq :
        ((1 / Real.cos ‖u₀‖ ^ 2 * (1 / (2 * ‖u₀‖))) * ‖u₀‖ -
          Real.tan ‖u₀‖ * (1 / (2 * ‖u₀‖))) / ‖u₀‖ ^ 2 = d := by
      dsimp [d]
      field_simp [hr₀.ne']
    have hg_d' : HasDerivAt g d (‖u₀‖ ^ 2) := hd_eq ▸ hg_d
    have hnsq_d : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) => ‖u‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ u₀) u₀ := by
      have h1 := HasFDerivAt.inner ℝ (hasFDerivAt_id u₀) (hasFDerivAt_id u₀)
      have heq : (fun t : EuclideanSpace ℝ (Fin n) => inner ℝ (id t) (id t)) =
          fun u => ‖u‖ ^ 2 :=
        funext fun t => real_inner_self_eq_norm_sq t
      rw [heq] at h1
      have hfd1 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) => ‖u‖ ^ 2) u₀ =
          (2 : ℝ) • innerSL ℝ u₀ := by
        rw [h1.fderiv]
        ext v
        simp [fderivInnerCLM_apply, two_mul, real_inner_comm]
      rw [← hfd1]
      exact h1.differentiableAt.hasFDerivAt
    have hgcomp_d : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) => g (‖u‖ ^ 2))
        ((2 * d) • innerSL ℝ u₀) u₀ := by
      have hcomp := hg_d'.comp_hasFDerivAt u₀ hnsq_d
      change HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) => g (‖u‖ ^ 2))
        (d • ((2 : ℝ) • innerSL ℝ u₀)) u₀ at hcomp
      rw [smul_smul, mul_comm d 2] at hcomp
      exact hcomp
    have heq_phi : normalGnomonic =ᶠ[𝓝 u₀] fun u => g (‖u‖ ^ 2) • u := by
      filter_upwards [isOpen_ne.mem_nhds h0] with u hu
      rw [normalGnomonic_of_ne_zero hu]
      simp [g, Real.sqrt_sq (norm_nonneg u)]
    have hphi_d :=
      (hgcomp_d.smul (hasFDerivAt_id u₀)).congr_of_eventuallyEq heq_phi
    have hfd_apply : ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ normalGnomonic u₀ v =
          (Real.tan ‖u₀‖ / ‖u₀‖) • v + ((2 * d) * inner ℝ u₀ v) • u₀ := by
      intro v
      rw [hphi_d.fderiv]
      simp [g, Real.sqrt_sq hr₀.le]
    have hd_pos : 0 < d := by
      dsimp [d]
      have hsin_lt : Real.sin ‖u₀‖ < ‖u₀‖ := Real.sin_lt hr₀
      have hcos_le : Real.cos ‖u₀‖ ≤ 1 := Real.cos_le_one _
      have hprod : Real.sin ‖u₀‖ * Real.cos ‖u₀‖ < ‖u₀‖ := by nlinarith
      have hnum : 0 < ‖u₀‖ / Real.cos ‖u₀‖ ^ 2 - Real.tan ‖u₀‖ := by
        rw [Real.tan_eq_sin_div_cos]
        have heq : ‖u₀‖ / Real.cos ‖u₀‖ ^ 2 - Real.sin ‖u₀‖ / Real.cos ‖u₀‖ =
            (‖u₀‖ - Real.sin ‖u₀‖ * Real.cos ‖u₀‖) / Real.cos ‖u₀‖ ^ 2 := by
          field_simp [hcos_pos.ne']
        rw [heq]
        exact div_pos (sub_pos.mpr hprod) (sq_pos_of_pos hcos_pos)
      exact div_pos hnum (by positivity)
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hinner : inner ℝ (fderiv ℝ normalGnomonic u₀ v) v =
        (Real.tan ‖u₀‖ / ‖u₀‖) * ‖v‖ ^ 2 + (2 * d) * (inner ℝ u₀ v) ^ 2 := by
      rw [hfd_apply v, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm v u₀]
      ring
    have hpos_in : 0 < inner ℝ (fderiv ℝ normalGnomonic u₀ v) v := by
      rw [hinner]
      have h1 : 0 < (Real.tan ‖u₀‖ / ‖u₀‖) * ‖v‖ ^ 2 :=
        mul_pos (div_pos htan_pos hr₀) (sq_pos_of_pos (norm_pos_iff.mpr hv0))
      have h2 : 0 ≤ (2 * d) * (inner ℝ u₀ v) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    rw [hv, inner_zero_left] at hpos_in
    exact (lt_irrefl (0 : ℝ)) hpos_in

/-- Real-analyticity of `normalGnomonicInv` on all of `ℝ^n`. -/
theorem analyticOnNhd_normalGnomonicInv :
    AnalyticOnNhd ℝ (normalGnomonicInv (n := n)) Set.univ := by
  intro w₀ _
  let u₀ := normalGnomonicInv w₀
  have hu₀ : u₀ ∈ Metric.ball 0 (π / 2) := normalGnomonicInv_mem_ball w₀
  have hphi_an : AnalyticAt ℝ normalGnomonic u₀ := analyticOnNhd_normalGnomonic u₀ hu₀
  have hinj : Function.Injective (fderiv ℝ normalGnomonic u₀) :=
    injective_fderiv_normalGnomonic hu₀
  obtain ⟨e, he⟩ := continuousLinearEquiv_of_injective (fderiv ℝ normalGnomonic u₀) hinj
  have hstrict : HasStrictFDerivAt normalGnomonic (e : _ →L[ℝ] _) u₀ :=
    he ▸ hphi_an.hasStrictFDerivAt
  let R := hstrict.toOpenPartialHomeomorph normalGnomonic
  have hu₀R : u₀ ∈ R.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hsymm_an : AnalyticAt ℝ R.symm (normalGnomonic u₀) :=
    R.analyticAt_symm' hu₀R hphi_an he.symm
  have hw₀_eq : normalGnomonic u₀ = w₀ := normalGnomonic_normalGnomonicInv w₀
  rw [hw₀_eq] at hsymm_an
  have hcont_psi : ContinuousAt (normalGnomonicInv (n := n)) w₀ := by
    by_cases hw : w₀ = 0
    · subst hw
      rw [ContinuousAt, normalGnomonicInv_zero, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds 0 hε] with w hw_ball
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      rw [dist_zero_right]
      by_cases hw' : w = 0
      · simp [hw', hε]
      · have hnorm_w : ‖normalGnomonicInv w‖ = Real.arctan ‖w‖ := by
          rw [normalGnomonicInv_def, ite_eq_right_iff.mpr (fun h => absurd h hw'), norm_smul,
            Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw')]
        rw [hnorm_w]
        exact (Real.arctan_lt_self (norm_pos_iff.mpr hw')).trans hw_ball
    · have hcont_ne : ContinuousAt
          (fun w : EuclideanSpace ℝ (Fin n) => (Real.arctan ‖w‖ / ‖w‖) • w) w₀ :=
        ((Real.continuous_arctan.comp continuous_norm).continuousAt.div
          continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw)).smul continuousAt_id
      refine hcont_ne.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with w hwn
      simp [normalGnomonicInv_def, hwn]
  have heq : R.symm =ᶠ[𝓝 w₀] normalGnomonicInv := by
    have hpre : ∀ᶠ w in 𝓝 w₀, normalGnomonicInv w ∈ R.source :=
      hcont_psi.preimage_mem_nhds (R.open_source.mem_nhds hu₀R)
    filter_upwards [hpre] with w hw
    have hphi_w : normalGnomonic (normalGnomonicInv w) = w := normalGnomonic_normalGnomonicInv w
    conv_lhs => rw [← hphi_w]
    exact R.left_inv hw
  exact hsymm_an.congr heq

/-- **Sublemma 4.2** (`_23022026_recovery.tex:1793-1804`): `normalGnomonic`
(`φ(u) = (tan‖u‖ / ‖u‖) • u`) is a real-analytic diffeomorphism from `Metric.ball 0 (π / 2)`
onto all of `ℝ^n` with analytic inverse `normalGnomonicInv` (`φ⁻¹(w) = (arctan‖w‖ / ‖w‖) • w`),
identifying spherical normal coordinates `sphereLogNorth` on `upperHemisphere n` with gnomonic
coordinates `gnomonicProj` and satisfying `φ (sphereLogNorth (invGnomonic w)) = w` for all
`w ∈ ℝ^n`. -/
theorem sublemma4_2_normal_coord_gnomonic :
    AnalyticOnNhd ℝ (normalGnomonic (n := n)) (Metric.ball 0 (π / 2)) ∧
      AnalyticOnNhd ℝ (normalGnomonicInv (n := n)) Set.univ ∧
      (∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (π / 2),
        normalGnomonicInv (normalGnomonic u) = u) ∧
      (∀ w : EuclideanSpace ℝ (Fin n), normalGnomonicInv w ∈ Metric.ball 0 (π / 2)) ∧
      (∀ w : EuclideanSpace ℝ (Fin n), normalGnomonic (normalGnomonicInv w) = w) ∧
      (∀ p ∈ upperHemisphere n, sphereExpNorth (sphereLogNorth p) = p) ∧
      (∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (π / 2),
        sphereLogNorth (sphereExpNorth u) = u) ∧
      (∀ w : EuclideanSpace ℝ (Fin n), normalGnomonic (sphereLogNorth (invGnomonic w)) = w) := by
  refine ⟨analyticOnNhd_normalGnomonic, analyticOnNhd_normalGnomonicInv,
    fun _ hu => normalGnomonicInv_normalGnomonic hu,
    normalGnomonicInv_mem_ball, normalGnomonic_normalGnomonicInv, ?_, ?_, ?_⟩
  · intro p hp
    have h1 : gnomonicProj (sphereExpNorth (sphereLogNorth p)) = gnomonicProj p := by
      rw [gnomonicProj_sphereExpNorth, sphereLogNorth_def, normalGnomonic_normalGnomonicInv]
    have hmem : sphereExpNorth (sphereLogNorth p) ∈ upperHemisphere n :=
      sphereExpNorth_mem_upperHemisphere (normalGnomonicInv_mem_ball _)
    rw [← invGnomonic_gnomonicProj hmem, h1, invGnomonic_gnomonicProj hp]
  · intro u hu
    rw [sphereLogNorth_def, gnomonicProj_sphereExpNorth, normalGnomonicInv_normalGnomonic hu]
  · intro w
    rw [sphereLogNorth_def, gnomonicProj_invGnomonic, normalGnomonic_normalGnomonicInv]

end NormalCoordinatesAndSublemma42

end Papers.arxiv_2602_19924

end
end
