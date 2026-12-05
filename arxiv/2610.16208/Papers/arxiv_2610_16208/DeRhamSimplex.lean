module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, "Geometric bulk conductances
   in even dimensions", arXiv:2610.16208 (v1), https://arxiv.org/abs/2610.16208. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Papers.arxiv_2610_16208.Defs
import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Simplex
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Affine simplex integration, Stokes' theorem, and top-degree Poincaré lemma

This module develops the differential-form and affine-simplex infrastructure for Section 3 of
Alexis Drouot, *Geometric bulk conductances in even dimensions* (`arXiv:2610.16208v1`),
independent of mollifiers.

## Main declarations

* `Papers.«arxiv-2610.16208».linearMap_det_eq_matrix_det`
* `Papers.«arxiv-2610.16208».stdVolumeForm_compContinuousLinearMap`
* `Papers.«arxiv-2610.16208».stdVolumeForm_compContinuousLinearMap_eq_zero_of_proj`
* `Papers.«arxiv-2610.16208».integral_eq_zero_of_extDeriv_eq_smul`
* `Papers.«arxiv-2610.16208».extDeriv_pullback_stdVolumeForm`
* `Papers.«arxiv-2610.16208».simplexAffine_simplexMapAmbient`
* `Papers.«arxiv-2610.16208».det_contLinear_simplexMapAmbient_perm`
* `Papers.«arxiv-2610.16208».alternating_comp_basis`
* `Papers.«arxiv-2610.16208».simplexIntegral_extDeriv`
* `Papers.«arxiv-2610.16208».isAlternating_simplexIntegral`
* `Papers.«arxiv-2610.16208».simplexIntegral_pullback_stdVolumeForm`
* `Papers.«arxiv-2610.16208».simplexIntegralReal_stdVolumeForm_eq_det`
* `Papers.«arxiv-2610.16208».simplexIntegralReal_stdVolumeForm_vecG_eq_cochainPhi`
* `Papers.«arxiv-2610.16208».isControlled_simplexIntegral_of_hasCompactSupport`
* `Papers.«arxiv-2610.16208».exists_compactlySupported_primitive_succ`
* `Papers.«arxiv-2610.16208».exists_compactlySupported_primitive`

## Source correspondence

* `cochain_note.tex:583-597`: `simplexIntegral_extDeriv`, `isAlternating_simplexIntegral`,
  `simplexIntegralReal_stdVolumeForm_eq_det`, `isControlled_simplexIntegral_of_hasCompactSupport`
* `cochain_note.tex:635-652`: `exists_compactlySupported_primitive`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Manifold

namespace Papers.arxiv_2610_16208

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Standard volume form, determinants, and exact top-degree integrals -/

/-- Determinant of a continuous linear endomorphism on `ℝ^d` equals the matrix determinant in
the standard basis. -/
theorem linearMap_det_eq_matrix_det {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.det A.toLinearMap =
      Matrix.det (fun i j : Fin d ↦ (A (EuclideanSpace.single j 1) i : ℝ)) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b A.toLinearMap]
  congr 1

/-- Pullback of `stdVolumeForm d` along a linear endomorphism multiplies by `det A`. -/
theorem stdVolumeForm_compContinuousLinearMap {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (stdVolumeForm d).compContinuousLinearMap A =
      LinearMap.det A.toLinearMap • stdVolumeForm d := by
  have : Fact (Module.finrank ℝ (Euc d) = d) := ⟨finrank_euclideanSpace_fin⟩
  ext v; let b := EuclideanSpace.basisFun (Fin d) ℝ
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, stdVolumeForm_def,
    Orientation.volumeFormL_apply]
  rw [Orientation.volumeForm_robust _ b rfl]
  exact Module.Basis.det_comp b.toBasis A.toLinearMap v

/-- Pulling back `stdVolumeForm d` along a linear map whose `j`-th coordinate vanishes is
zero. -/
theorem stdVolumeForm_compContinuousLinearMap_eq_zero_of_proj {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] EuclideanSpace ℝ (Fin d)) (j : Fin d) (hL : ∀ v, L v j = 0) :
    (stdVolumeForm d).compContinuousLinearMap L = 0 := by
  have : Fact (Module.finrank ℝ (Euc d) = d) := ⟨finrank_euclideanSpace_fin⟩
  ext v; let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, stdVolumeForm_def,
    Orientation.volumeFormL_apply, Orientation.volumeForm_robust _ b rfl, Module.Basis.det_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero j fun k ↦ by
    simpa [b, Module.Basis.toMatrix_apply] using hL (v k)

/-- The integral of a compactly supported exact top-degree form coefficient on `ℝ^{m+1}` is
zero. -/
theorem integral_eq_zero_of_extDeriv_eq_smul {m : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {β : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin m]→L[ℝ] ℝ}
    (hβ_smooth : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β)
    (hβ_deriv : extDeriv β = fun x ↦ ρ x • stdVolumeForm (m + 1)) :
    ∫ x, ρ x = 0 := by
  let E := Euc (m + 1)
  let ψ : TauCeti.SmoothForm 𝓘(ℝ, E) E ℝ m :=
    ⟨β, (TauCeti.isSmoothForm_modelSpace_iff.mpr hβ_smooth).mem_smoothBundleForms⟩
  have hψ_cs : ψ ∈ TauCeti.compactlySupportedForms 𝓘(ℝ, E) E m :=
    (TauCeti.mem_compactlySupportedForms 𝓘(ℝ, E)).mpr hβ_supp
  let φ := TauCeti.mextDerivₗ 𝓘(ℝ, E) m ψ
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hk : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by simp [E]
  let o := TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, E)) b.toBasis.orientation hk
  have hint_zero : TauCeti.integralTopForm o φ.1 = 0 :=
    TauCeti.integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o
      (by rw [TauCeti.exactCompactlySupportedForms_succ]; exact Submodule.mem_map_of_mem hψ_cs)
  have hφ_cs : φ ∈ TauCeti.compactlySupportedForms 𝓘(ℝ, E) E (m + 1) :=
    TauCeti.mextDerivₗ_mem_compactlySupportedForms 𝓘(ℝ, E) hψ_cs
  have hmodel := TauCeti.integralTopForm_model_eq_integral b.toBasis.orientation hk
    (φ.isSmoothForm.of_le (by simp)) ((TauCeti.mem_compactlySupportedForms 𝓘(ℝ, E)).mp hφ_cs)
    b.toBasis rfl
  rw [hint_zero, OrthonormalBasis.addHaar_eq_volume b, show (fun x : E ↦ φ.1 x b.toBasis) = ρ from
    funext fun x ↦ by
      have h1 : TauCeti.mextDeriv ψ.1 x = ρ x • stdVolumeForm (m + 1) := by
        rw [TauCeti.mextDeriv_eq_extDeriv, hβ_deriv]
      have h2 : TauCeti.mextDeriv ψ.1 x b.toBasis = (ρ x • stdVolumeForm (m + 1)) b.toBasis :=
        congrArg (fun (f : E [⋀^Fin (m + 1)]→L[ℝ] ℝ) ↦ f b.toBasis) h1
      simpa [φ, TauCeti.mextDerivₗ_apply, b] using h2] at hmodel
  exact hmodel.symm

/-- The pullback of `stdVolumeForm d` along a `C²` map is closed. -/
theorem extDeriv_pullback_stdVolumeForm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {H : E → EuclideanSpace ℝ (Fin d)} (hH : ContDiff ℝ 2 H)
    (p : E) :
    extDeriv (fun q ↦ (stdVolumeForm d).compContinuousLinearMap (fderiv ℝ H q)) p = 0 := by
  have h := extDeriv_pullback (differentiableAt_const (stdVolumeForm d))
    (hH.contDiffAt (x := p)) (by simp)
  change extDeriv (fun q ↦ (stdVolumeForm d).compContinuousLinearMap (fderiv ℝ H q)) p = _ at h
  rw [h, show extDeriv (fun _ : Euc d ↦ stdVolumeForm d) (H p) = 0 by
    simp only [extDeriv, fderiv_const_apply]; exact map_zero _]
  ext v; simp

/-! ### Affine simplex integration, Stokes' theorem, and controlled bounds -/

/-- Barycentric form of `simplexAffine`. -/
theorem simplexAffine_eq_sum_barycentric {d k : ℕ}
    (y : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin k)) :
    simplexAffine y t =
      ∑ i : Fin (k + 1),
        Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ j, t j) (fun j ↦ t j) i • y i := by
  rw [simplexAffine_apply, Fin.sum_univ_succ, Fin.cons_zero, sub_smul, one_smul, Finset.sum_smul]
  simp only [Fin.cons_succ, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Composing `simplexAffine y` with `TauCeti.simplexMapAmbient f` restricts the vertices to
`y ∘ f`. -/
theorem simplexAffine_simplexMapAmbient {d p q : ℕ}
    (y : Fin (q + 1) → EuclideanSpace ℝ (Fin d)) (f : Fin (p + 1) → Fin (q + 1))
    (t : EuclideanSpace ℝ (Fin p)) :
    simplexAffine y (TauCeti.simplexMapAmbient f t) = simplexAffine (y ∘ f) t := by
  let w : Fin (p + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ j, t j) (fun j ↦ t j)
  have hw_sum : ∑ i : Fin (p + 1), w i = 1 := by
    rw [Fin.sum_univ_succ]; simp [w]
  have hfib : (∑ i with f i = 0, w i) + ∑ j : Fin q, (∑ i with f i = j.succ, w i) = 1 := by
    have htot : ∑ r : Fin (q + 1), ∑ i with f i = r, w i = ∑ i : Fin (p + 1), w i :=
      Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (f i)) w
    rw [Fin.sum_univ_succ] at htot; exact htot.trans hw_sum
  have h0 : 1 - ∑ j : Fin q, (TauCeti.simplexMapAmbient f t) j = ∑ i with f i = 0, w i := by
    have hs : ∑ j : Fin q, (TauCeti.simplexMapAmbient f t) j =
        ∑ j : Fin q, ∑ i with f i = j.succ, w i :=
      Finset.sum_congr rfl fun j _ ↦ TauCeti.simplexMapAmbient_apply f t j
    linarith
  rw [simplexAffine_eq_sum_barycentric y, Fin.sum_univ_succ, Fin.cons_zero, h0]
  simp only [Fin.cons_succ, TauCeti.simplexMapAmbient_apply]
  have hsplit : (∑ i with f i = 0, w i) • y 0 +
      ∑ j : Fin q, (∑ i with f i = j.succ, w i) • y j.succ =
      ∑ r : Fin (q + 1), ∑ i with f i = r, w i • y r := by
    rw [Fin.sum_univ_succ, Finset.sum_smul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul
  rw [hsplit]
  have hcongr : ∑ r : Fin (q + 1), ∑ i with f i = r, w i • y r =
      ∑ r : Fin (q + 1), ∑ i with f i = r, w i • y (f i) :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (f i))
    (fun i ↦ w i • y (f i))]
  exact (simplexAffine_eq_sum_barycentric (y ∘ f) t).symm

private lemma contLinear_simplexAffine_comp_simplexMapAmbient {d p q : ℕ}
    (y : Fin (q + 1) → Euc d) (f : Fin (p + 1) → Fin (q + 1)) :
    (simplexAffine y).contLinear.comp (TauCeti.simplexMapAmbient f).contLinear =
      (simplexAffine (y ∘ f)).contLinear := by
  rw [← ContinuousAffineMap.comp_contLinear]
  congr 1; exact ContinuousAffineMap.ext fun t ↦ simplexAffine_simplexMapAmbient y f t

private lemma simplexMapAmbient_eq_simplexAffine {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (t : Euc m) :
    TauCeti.simplexMapAmbient f t =
      simplexAffine (fun i ↦ Fin.cases 0 (fun j ↦ EuclideanSpace.single j 1) (f i)) t := by
  let eStd : Fin (n + 1) → Euc n := Fin.cases 0 (fun j ↦ EuclideanSpace.single j 1)
  have hid : ∀ u : Euc n, simplexAffine eStd u = u := fun u ↦ by
    ext j
    simp [simplexAffine_apply, eStd, Pi.single_apply]
  rw [← hid (TauCeti.simplexMapAmbient f t), simplexAffine_simplexMapAmbient]
  rfl

private lemma simplexMapAmbient_comp {l m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (l + 1) → Fin (m + 1)) (t : Euc l) :
    TauCeti.simplexMapAmbient f (TauCeti.simplexMapAmbient g t) =
      TauCeti.simplexMapAmbient (f ∘ g) t := by
  rw [simplexMapAmbient_eq_simplexAffine f, simplexAffine_simplexMapAmbient]
  exact (simplexMapAmbient_eq_simplexAffine (f ∘ g) t).symm

/-- The linear part of `TauCeti.simplexMapAmbient π` for a vertex permutation `π` has
determinant `Equiv.Perm.sign π`. -/
theorem det_contLinear_simplexMapAmbient_perm {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) :
    LinearMap.det (TauCeti.simplexMapAmbient π).contLinear.toLinearMap =
      ((Equiv.Perm.sign π : ℤ) : ℝ) := by
  have hswap (a b : Fin (k + 1)) (hab : a ≠ b) :
      LinearMap.det
        (TauCeti.simplexMapAmbient (Equiv.swap a b)).contLinear.toLinearMap = -1 := by
    have hzero (j : Fin k) :
        LinearMap.det
          (TauCeti.simplexMapAmbient (Equiv.swap 0 j.succ)).contLinear.toLinearMap = -1 := by
      let T := TauCeti.simplexMapAmbient (Equiv.swap (0 : Fin (k + 1)) j.succ)
      rw [linearMap_det_eq_matrix_det]
      let M : Matrix (Fin k) (Fin k) ℝ :=
        fun r c ↦ (T.contLinear (EuclideanSpace.single c 1) r : ℝ)
      have hM : ∀ r c : Fin k, M r c = if r = j then -1 else if r = c then 1 else 0 := by
        intro r c
        have hT (x : Euc k) (r' : Fin k) :
            T x r' = if r' = j then 1 - ∑ l, x l else x r' := by
          split_ifs with hr
          · subst hr
            simpa using TauCeti.simplexMapAmbient_apply_of_injective
              (Equiv.swap 0 r'.succ).injective x (i := 0) (j := r') (by simp)
          · refine (TauCeti.simplexMapAmbient_apply_of_injective
              (Equiv.swap 0 j.succ).injective x (i := r'.succ) (j := r') ?_).trans (by simp)
            exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r')
              (fun h ↦ hr (Fin.succ_inj.mp h))
        have h1 : T.contLinear (EuclideanSpace.single c 1) =
            T (EuclideanSpace.single c 1) - T 0 := by
          have hv := T.contLinear_apply_vsub (EuclideanSpace.single c (1 : ℝ)) 0
          simpa [vsub_eq_sub, sub_zero] using hv
        change (T.contLinear (EuclideanSpace.single c 1) r : ℝ) = _
        rw [h1, PiLp.sub_apply, hT, hT]
        have hsum : ∑ l : Fin k, (EuclideanSpace.single c (1 : ℝ)) l = 1 := by
          simp [PiLp.single_apply]
        by_cases hr : r = j <;> by_cases hrc : r = c
        · subst hrc; simp [hr]
        · simp [hr]
        · subst hrc; simp [hr]
        · simp [hr, hrc]
      change Matrix.det M = -1
      rw [Matrix.det_apply]
      have hterm (σ : Equiv.Perm (Fin k)) (hσ : σ ≠ 1) :
          Equiv.Perm.sign σ • ∏ c : Fin k, M (σ c) c = 0 := by
        suffices hprod : ∏ c : Fin k, M (σ c) c = 0 by simp [hprod]
        have hex : ∃ c : Fin k, σ c ≠ c := by
          by_contra! h; apply hσ; exact Equiv.ext h
        obtain ⟨c, hc⟩ := hex
        by_cases hcj : σ c = j
        · have hcj' : c ≠ j := fun h ↦ hc (hcj.trans h.symm)
          have hsj : σ j ≠ j := fun h ↦ hcj' (σ.injective (hcj.trans h.symm))
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp [hM, hsj]
        · refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
          simp [hM, hcj, hc]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k)) (fun σ _ hσ ↦ hterm σ hσ) (by simp)]
      simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
      have hdiag : (fun c : Fin k ↦ M c c) = fun c : Fin k ↦ if c = j then (-1 : ℝ) else 1 := by
        ext c; rw [hM]; by_cases hc : c = j <;> simp [hc]
      rw [hdiag, Finset.prod_ite_eq']
      simp
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j => exact hzero j
    | succ i =>
      cases b using Fin.cases with
      | zero => rw [Equiv.swap_comm]; exact hzero i
      | succ j =>
        have hij : i ≠ j := fun h ↦ hab (congrArg Fin.succ h)
        let T := TauCeti.simplexMapAmbient (Equiv.swap i.succ j.succ)
        rw [linearMap_det_eq_matrix_det]
        have hT_lin (c r : Fin k) :
            (T.contLinear (EuclideanSpace.single c 1) r : ℝ) =
              if Equiv.swap i j r = c then 1 else 0 := by
          have h1 : T.contLinear (EuclideanSpace.single c 1) =
              T (EuclideanSpace.single c 1) - T 0 := by
            have hv := T.contLinear_apply_vsub (EuclideanSpace.single c (1 : ℝ)) 0
            simpa [vsub_eq_sub, sub_zero] using hv
          have hTr (x : Euc k) : T x r = x (Equiv.swap i j r) := by
            refine (TauCeti.simplexMapAmbient_apply_of_injective
              (Equiv.swap i.succ j.succ).injective x (i := (Equiv.swap i j r).succ) (j := r)
              ?_).trans (by simp)
            rcases eq_or_ne r i with rfl | hri
            · simp
            · rcases eq_or_ne r j with rfl | hrj
              · simp
              · rw [Equiv.swap_apply_of_ne_of_ne hri hrj, Equiv.swap_apply_of_ne_of_ne
                  (fun h ↦ hri (Fin.succ_inj.mp h)) (fun h ↦ hrj (Fin.succ_inj.mp h))]
          change (T.contLinear (EuclideanSpace.single c 1) r : ℝ) = _
          rw [h1, PiLp.sub_apply, hTr, hTr]
          simp [PiLp.single_apply, eq_comm]
        have hmat : (fun r c : Fin k ↦ (T.contLinear (EuclideanSpace.single c 1) r : ℝ)) =
            (1 : Matrix (Fin k) (Fin k) ℝ).submatrix (Equiv.swap i j) id := by
          ext r c; rw [hT_lin]; simp [Matrix.submatrix_apply, Matrix.one_apply]
        rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one, Equiv.Perm.sign_swap hij]
        norm_num
  refine Equiv.Perm.swap_induction_on π ?_ fun σ a b hab hσ ↦ ?_
  · have hid : TauCeti.simplexMapAmbient (id : Fin (k + 1) → Fin (k + 1)) =
        ContinuousAffineMap.id ℝ (Euc k) := by
      ext t j
      rw [TauCeti.simplexMapAmbient_apply, Finset.sum_filter, Finset.sum_eq_single j.succ]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    have hid' : (TauCeti.simplexMapAmbient (1 : Equiv.Perm (Fin (k + 1)))).contLinear =
        ContinuousLinearMap.id ℝ (Euc k) := by
      change (TauCeti.simplexMapAmbient (id : Fin (k + 1) → Fin (k + 1))).contLinear = _
      rw [hid]; rfl
    rw [hid']; simp
  · have hcomp : (TauCeti.simplexMapAmbient (Equiv.swap a b * σ)).contLinear =
        (TauCeti.simplexMapAmbient (Equiv.swap a b)).contLinear.comp
          (TauCeti.simplexMapAmbient σ).contLinear := by
      rw [← ContinuousAffineMap.comp_contLinear]
      congr 1
      exact ContinuousAffineMap.ext fun t ↦ (simplexMapAmbient_comp (Equiv.swap a b) σ t).symm
    rw [hcomp, show ((TauCeti.simplexMapAmbient (Equiv.swap a b)).contLinear.comp
        (TauCeti.simplexMapAmbient σ).contLinear).toLinearMap =
      (TauCeti.simplexMapAmbient (Equiv.swap a b)).contLinear.toLinearMap.comp
        (TauCeti.simplexMapAmbient σ).contLinear.toLinearMap from rfl,
      LinearMap.det_comp, hswap a b hab, hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    simp

/-- Evaluating an alternating `k`-form on the image of the standard basis under `L` multiplies
by `det L`. -/
theorem alternating_comp_basis {k : ℕ}
    (g : EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    g (fun j ↦ L (EuclideanSpace.single j 1)) =
      LinearMap.det L.toLinearMap * g (fun j ↦ EuclideanSpace.single j 1) := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have hb : (⇑b : Fin k → Euc k) = fun j ↦ EuclideanSpace.single j 1 := funext fun j ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hg := b.topFormEquiv.symm_apply_apply g
  rw [b.topFormEquiv_symm_eq_smul, b.topFormEquiv_apply] at hg
  calc g (fun j ↦ L (EuclideanSpace.single j 1))
      = (g b • b.continuousDet) (L.toLinearMap ∘ b) := by
        rw [hg, hb]; rfl
    _ = g b * b.det (L.toLinearMap ∘ b) := by
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, b.continuousDet_apply]
    _ = LinearMap.det L.toLinearMap * g (fun j ↦ EuclideanSpace.single j 1) := by
        rw [Module.Basis.det_comp, b.det_self, mul_one, mul_comm, hb]

/-- Stokes' theorem for affine simplex integration: `I[dβ] = δ(I[β])`. -/
theorem simplexIntegral_extDeriv {d k : ℕ}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : ContDiff ℝ 1 β) :
    simplexIntegral (extDeriv β) = coboundary (simplexIntegral β) := by
  funext x
  simp only [simplexIntegral_apply, coboundary_apply]
  let y : Fin (k + 2) → Euc d := fun i ↦ zToEuc d (x i)
  let σ : Euc (k + 1) →ᴬ[ℝ] Euc d := simplexAffine y
  let form : Euc (k + 1) → Euc (k + 1) [⋀^Fin k]→L[ℝ] ℝ :=
    fun t ↦ (β (σ t)).compContinuousLinearMap σ.contLinear
  have hform_cd : ContDiff ℝ 1 form := by
    have hfe : form =
        fun t ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM σ.contLinear (β (σ t)) := rfl
    rw [hfe]
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM σ.contLinear).contDiff.comp
      (hβ.comp σ.contDiff)
  have hext (t : Euc (k + 1)) :
      extDeriv form t = (extDeriv β (σ t)).compContinuousLinearMap σ.contLinear := by
    let β' : Euc d → Euc d [⋀^Fin k]→L[ℝ] ℝ := fun z ↦ β (z + y 0)
    have hσ_eq : (σ : Euc (k + 1) → Euc d) = fun s ↦ σ.contLinear s + y 0 := by
      ext s i
      simp only [σ, simplexAffine_apply, PiLp.add_apply]
      change (y 0) i + (∑ j : Fin (k + 1), s j • (y j.succ - y 0)) i =
        (σ.contLinear s) i + (y 0) i
      have hlin : σ.contLinear s = ∑ j : Fin (k + 1), s j • (y j.succ - y 0) := by
        have hv := σ.contLinear_apply_vsub s 0
        rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at hv
        rw [hv, simplexAffine_apply, simplexAffine_apply]
        simp
      rw [hlin, add_comm]
    have hform_eq : form = fun s ↦ (β' (σ.contLinear s)).compContinuousLinearMap σ.contLinear :=
      funext fun s ↦ by simp [form, β', hσ_eq]
    have hβ'_diff : DifferentiableAt ℝ β' (σ.contLinear t) :=
      (hβ.differentiable one_ne_zero (σ.contLinear t + y 0)).comp (σ.contLinear t)
        (differentiableAt_id.add_const (y 0))
    have hd := ContinuousLinearMap.extDeriv_pullback σ.contLinear hβ'_diff
    have hβ'_ext : extDeriv β' (σ.contLinear t) = extDeriv β (σ t) := by
      simp only [extDeriv, β', fderiv_comp_add_right]
      rw [hσ_eq]
    rw [hform_eq, hd, hβ'_ext]
  have hstokes := ContDiffOn.integral_extDerivWithin_fullSimplex (hform_cd.contDiffOn)
  have hlhs : simplexIntegralReal (extDeriv β) y =
      ∫ t in TauCeti.fullSimplex (k + 1),
        extDerivWithin form (TauCeti.fullSimplex (k + 1)) t
          (fun j ↦ EuclideanSpace.single j 1) := by
    rw [simplexIntegralReal_def]
    refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex (k + 1)).measurableSet fun t ht ↦ ?_
    rw [(hform_cd.differentiable one_ne_zero t).extDerivWithin
      (TauCeti.uniqueDiffOn_fullSimplex (k + 1) t ht), hext t]
    dsimp only [σ]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext j
    exact (contLinear_simplexAffine_single y j).symm
  change ((simplexIntegralReal (extDeriv β) y : ℝ) : ℂ) = _
  rw [hlhs, hstokes, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  congr 1; congr 1
  rw [simplexIntegralReal_def]
  refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex k).measurableSet fun s _ ↦ ?_
  dsimp only [form]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    simplexAffine_simplexMapAmbient y i.succAbove s]
  congr 1; funext j
  have hc := congrArg (fun L : Euc k →L[ℝ] Euc d ↦ L (EuclideanSpace.single j 1))
    (contLinear_simplexAffine_comp_simplexMapAmbient y i.succAbove)
  simpa using hc

/-- For any `k`-form `α`, `simplexIntegral α` is an alternating `k`-cochain. -/
theorem isAlternating_simplexIntegral {d k : ℕ}
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) :
    IsAlternating (simplexIntegral α) := by
  rw [isAlternating_iff]; intro x π
  simp only [simplexIntegral_apply, simplexIntegralReal_def]
  let y : Fin (k + 1) → Euc d := fun i ↦ zToEuc d (x i)
  let T := TauCeti.simplexMapAmbient π
  have hfn : (fun t : Euc k ↦
      α (simplexAffine (fun i ↦ zToEuc d ((x ∘ π) i)) t)
        (fun j ↦ zToEuc d ((x ∘ π) j.succ) - zToEuc d ((x ∘ π) 0))) =
      fun t : Euc k ↦ ((Equiv.Perm.sign π : ℤ) : ℝ) *
        α (simplexAffine y (T t)) (fun j ↦ y j.succ - y 0) := by
    funext t
    change α (simplexAffine (y ∘ π) t) (fun j ↦ (y ∘ π) j.succ - (y ∘ π) 0) = _
    rw [← simplexAffine_simplexMapAmbient y π t]
    have hv : (fun j ↦ (y ∘ π) j.succ - (y ∘ π) 0) =
        fun j ↦ (simplexAffine y).contLinear (T.contLinear (EuclideanSpace.single j 1)) := by
      funext j
      have hc := congrArg (fun L : Euc k →L[ℝ] Euc d ↦ L (EuclideanSpace.single j 1))
        (contLinear_simplexAffine_comp_simplexMapAmbient y π)
      simpa [T] using hc.symm
    rw [hv]
    change ((α (simplexAffine y (T t))).compContinuousLinearMap (simplexAffine y).contLinear)
        (fun j ↦ T.contLinear (EuclideanSpace.single j 1)) = _
    rw [alternating_comp_basis, det_contLinear_simplexMapAmbient_perm π]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 2; funext j
    exact contLinear_simplexAffine_single y j
  rw [hfn, integral_const_mul, ContinuousAffineMap.setIntegral_comp_of_image_eq volume T
    (TauCeti.isCompact_fullSimplex k).measure_lt_top.ne
    (TauCeti.image_simplexMapAmbient_perm π)
    (fun t ↦ α (simplexAffine y t) (fun j ↦ y j.succ - y 0)),
    Complex.ofReal_mul, Complex.ofReal_intCast]

/-- Pullback of `stdVolumeForm d` by `F` integrates as `det(DF) • stdVolumeForm d`. -/
theorem simplexIntegral_pullback_stdVolumeForm {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    simplexIntegral (fun y ↦ (stdVolumeForm d).compContinuousLinearMap (fderiv ℝ F y)) =
      simplexIntegral (fun y ↦ LinearMap.det (fderiv ℝ F y).toLinearMap • stdVolumeForm d) := by
  simp_rw [stdVolumeForm_compContinuousLinearMap]

/-- Integrating the constant standard volume form over an affine `d`-simplex yields
`(d!)⁻¹ det`. -/
theorem simplexIntegralReal_stdVolumeForm_eq_det {d : ℕ}
    (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexIntegralReal (fun _ ↦ stdVolumeForm d) y =
      (Nat.factorial d : ℝ)⁻¹ * Matrix.det (fun i j : Fin d ↦ (y j.succ - y 0) i) := by
  have : Fact (Module.finrank ℝ (Euc d) = d) := ⟨finrank_euclideanSpace_fin⟩
  rw [simplexIntegralReal_def, setIntegral_const, smul_eq_mul, TauCeti.volume_real_fullSimplex d]
  congr 1
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [stdVolumeForm_def, Orientation.volumeFormL_apply, Orientation.volumeForm_robust _ b rfl,
    Module.Basis.det_apply]
  congr 1

/-- Integrating the standard volume form over the indicator simplex `G_U(x)` recovers
`cochainPhi U x`. -/
theorem simplexIntegralReal_stdVolumeForm_vecG_eq_cochainPhi {d : ℕ}
    (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) (x : Fin (d + 1) → (Fin d → ℤ)) :
    (simplexIntegralReal (fun _ ↦ stdVolumeForm d) (fun i ↦ vecG U (x i)) : ℂ) =
      cochainPhi U x := by
  rw [simplexIntegralReal_stdVolumeForm_eq_det, cochainPhi_apply]; push_cast; rfl

private lemma norm_simplexAffine_sub_zero_le {d k : ℕ} (y : Fin (k + 1) → Euc d) {t : Euc k}
    (ht : t ∈ TauCeti.fullSimplex k) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ j : Fin k, ‖y j.succ - y 0‖ ≤ r) :
    ‖simplexAffine y t - y 0‖ ≤ r := by
  rw [TauCeti.mem_fullSimplex_iff] at ht
  rw [simplexAffine_apply, add_sub_cancel_left]
  calc ‖∑ j : Fin k, t j • (y j.succ - y 0)‖
      ≤ ∑ j : Fin k, ‖t j • (y j.succ - y 0)‖ := norm_sum_le _ _
    _ = ∑ j : Fin k, t j * ‖y j.succ - y 0‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (ht.1 j)]
    _ ≤ ∑ j : Fin k, t j * r :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hr j) (ht.1 j)
    _ = (∑ j : Fin k, t j) * r := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right ht.2 hr0
    _ = r := one_mul r

/-- Simplex integrals of a smooth compactly supported form define a controlled cochain. -/
theorem isControlled_simplexIntegral_of_hasCompactSupport {d k : ℕ}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ}
    (hβ_smooth : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β) :
    IsControlled (simplexIntegral β) := by
  have hβ_cont : Continuous β := hβ_smooth.continuous
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z : Euc d, ‖β z‖ ≤ M₀ := by
    obtain ⟨B, hB⟩ := hβ_supp.isCompact.exists_bound_of_continuousOn hβ_cont.continuousOn
    refine ⟨max 0 B, le_max_left _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ tsupport β
    · exact (hB z hz).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_left _ _
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ tsupport β, ‖z‖ ≤ R := by
    obtain ⟨B, hB⟩ := hβ_supp.isCompact.exists_bound_of_continuousOn continuous_norm.continuousOn
    exact ⟨max 1 B, le_max_left _ _, fun z hz ↦ by simpa using (hB z hz).trans (le_max_right _ _)⟩
  rw [isControlled_iff]
  refine ⟨max 1 (M₀ * (R + 2) ^ (d + 1)), (k : ℝ) + (d : ℝ) + 1, le_max_left _ _, by linarith,
    fun x ↦ ?_⟩
  let y : Fin (k + 1) → Euc d := fun i ↦ zToEuc d (x i)
  rw [simplexIntegral_apply, Complex.norm_real, Real.norm_eq_abs]
  by_cases hzero : simplexIntegralReal β y = 0
  · rw [hzero, abs_zero]
    exact mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.rpow_nonneg (jBracketReal_pos _).le _))
      (Real.rpow_nonneg (jBracket_pos _).le _)
  · have hmem_tsupp : ∃ t ∈ TauCeti.fullSimplex k, simplexAffine y t ∈ tsupport β := by
      by_contra! hno; apply hzero
      rw [simplexIntegralReal_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport (hno t ht)]
      simp
    obtain ⟨t₀, ht₀, hts₀⟩ := hmem_tsupp
    have hdiam0 : 0 ≤ cochainDiam x := cochainDiam_nonneg x
    have hpt_bound : ‖y 0‖ ≤ cochainDiam x + R := by
      have hsub := norm_simplexAffine_sub_zero_le y ht₀ hdiam0 fun j ↦ by
        simpa [y] using norm_sub_le_cochainDiam x j.succ 0
      calc ‖y 0‖ = ‖simplexAffine y t₀ - (simplexAffine y t₀ - y 0)‖ := by abel_nf
        _ ≤ ‖simplexAffine y t₀‖ + ‖simplexAffine y t₀ - y 0‖ := norm_sub_le _ _
        _ ≤ R + cochainDiam x := add_le_add (hR _ hts₀) hsub
        _ = cochainDiam x + R := add_comm _ _
    have hjb0 : jBracket (y 0) ≤ (R + 2) * jBracketReal (cochainDiam x) := by
      have hjb_le : jBracket (y 0) ≤ 1 + ‖y 0‖ := by
        rw [jBracket_def]
        exact (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (y 0)])).trans_eq
          (Real.sqrt_sq (by positivity))
      have h1 : (1 : ℝ) ≤ jBracketReal (cochainDiam x) := one_le_jBracketReal _
      have h2 : cochainDiam x ≤ jBracketReal (cochainDiam x) := by
        simpa [abs_of_nonneg hdiam0] using abs_le_jBracketReal (cochainDiam x)
      nlinarith
    have hvol : volume.real (TauCeti.fullSimplex k) ≤ 1 := by
      rw [TauCeti.volume_real_fullSimplex k]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
    have hnorm_int : |simplexIntegralReal β y| ≤ M₀ * (cochainDiam x) ^ k := by
      rw [simplexIntegralReal_def, ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := M₀ * (cochainDiam x) ^ k)
        (TauCeti.isCompact_fullSimplex k).measure_lt_top fun t _ ↦ ?_).trans ?_
      · refine (ContinuousAlternatingMap.le_opNorm _ _).trans ?_
        refine mul_le_mul (hM₀.2 _) ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM₀.1
        calc ∏ j : Fin k, ‖y j.succ - y 0‖
            ≤ ∏ _j : Fin k, cochainDiam x :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun j _ ↦ by simpa [y] using norm_sub_le_cochainDiam x j.succ 0
          _ = (cochainDiam x) ^ k := by simp
      · exact mul_le_of_le_one_right (mul_nonneg hM₀.1 (pow_nonneg hdiam0 k)) hvol
    have hj_pos : 0 < jBracket (y 0) := jBracket_pos _
    have hrpow_inv : (1 : ℝ) ≤ ((R + 2) * jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1) *
        (jBracket (y 0)) ^ (-((d : ℝ) + 1)) := by
      have hpow : (jBracket (y 0)) ^ ((d : ℝ) + 1) ≤
          ((R + 2) * jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1) :=
        Real.rpow_le_rpow hj_pos.le hjb0 (by positivity)
      rw [Real.rpow_neg hj_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hj_pos _)]
      exact hpow
    have hd_pow : (cochainDiam x) ^ k ≤ (jBracketReal (cochainDiam x)) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hdiam0
        (by simpa only [abs_of_nonneg hdiam0] using abs_le_jBracketReal (cochainDiam x)) k
    calc |simplexIntegralReal β y|
        ≤ M₀ * (jBracketReal (cochainDiam x)) ^ (k : ℝ) :=
          hnorm_int.trans (mul_le_mul_of_nonneg_left hd_pow hM₀.1)
      _ ≤ (M₀ * (jBracketReal (cochainDiam x)) ^ (k : ℝ)) *
            (((R + 2) * jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1) *
              (jBracket (y 0)) ^ (-((d : ℝ) + 1))) :=
          le_mul_of_one_le_right (mul_nonneg hM₀.1 (Real.rpow_nonneg (jBracketReal_pos _).le _))
            hrpow_inv
      _ = (M₀ * (R + 2) ^ (d + 1)) *
            (jBracketReal (cochainDiam x)) ^ ((k : ℝ) + (d : ℝ) + 1) *
            (jBracket (y 0)) ^ (-((d : ℝ) + 1)) := by
          have hRpow : (R + 2) ^ ((d : ℝ) + 1) = (R + 2) ^ (d + 1) := by
            rw [← Real.rpow_natCast (R + 2) (d + 1)]; congr 1; push_cast; rfl
          have hjadd : (jBracketReal (cochainDiam x)) ^ ((k : ℝ) + (d : ℝ) + 1) =
              (jBracketReal (cochainDiam x)) ^ (k : ℝ) *
                (jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1) := by
            rw [show (k : ℝ) + (d : ℝ) + 1 = (k : ℝ) + ((d : ℝ) + 1) by ring,
              Real.rpow_add (jBracketReal_pos _)]
          rw [Real.mul_rpow (by positivity) (jBracketReal_pos _).le, hRpow, hjadd]
          ring
      _ ≤ max 1 (M₀ * (R + 2) ^ (d + 1)) *
            (jBracketReal (cochainDiam x)) ^ ((k : ℝ) + (d : ℝ) + 1) *
            (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (jBracketReal_pos _).le _))
            (Real.rpow_nonneg (jBracket_pos _).le _)

/-! ### Compactly supported Poincaré lemma in top degree -/

/-- Compactly supported Poincaré lemma in top degree `m + 1` on
`EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem exists_compactlySupported_primitive_succ {m : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_int : ∫ x, ρ x = 0) :
    ∃ β : EuclideanSpace ℝ (Fin (m + 1)) →
        EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin m]→L[ℝ] ℝ,
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
        extDeriv β = fun x ↦ ρ x • stdVolumeForm (m + 1) := by
  let E := Euc (m + 1)
  let φ_fun : E → E [⋀^Fin (m + 1)]→L[ℝ] ℝ := fun x ↦ ρ x • stdVolumeForm (m + 1)
  have hφ_cd : ContDiff ℝ ∞ φ_fun := hρ_smooth.smul contDiff_const
  have hφ_supp : HasCompactSupport φ_fun :=
    hρ_supp.comp_left (g := fun c : ℝ ↦ c • stdVolumeForm (m + 1)) (zero_smul ℝ _)
  let φ : TauCeti.SmoothForm 𝓘(ℝ, E) E ℝ (m + 1) :=
    ⟨φ_fun, (TauCeti.isSmoothForm_modelSpace_iff.mpr hφ_cd).mem_smoothBundleForms⟩
  have hφ_cs : φ ∈ TauCeti.compactlySupportedForms 𝓘(ℝ, E) E (m + 1) :=
    (TauCeti.mem_compactlySupportedForms 𝓘(ℝ, E)).mpr hφ_supp
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hk : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by simp [E]
  let o := TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, E)) b.toBasis.orientation hk
  have hmodel := TauCeti.integralTopForm_model_eq_integral b.toBasis.orientation hk
    (φ.isSmoothForm.of_le (by simp)) hφ_supp b.toBasis rfl
  have hint_zero : TauCeti.integralTopForm o φ.1 = 0 := by
    rw [hmodel, OrthonormalBasis.addHaar_eq_volume b, show (fun x : E ↦ φ.1 x b.toBasis) = ρ from
      funext fun x ↦ by
        change (ρ x • stdVolumeForm (m + 1)) b.toBasis = ρ x
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis]
        simp [b],
      hρ_int]
  have hexact : φ ∈ TauCeti.exactCompactlySupportedForms 𝓘(ℝ, E) E (m + 1) :=
    (TauCeti.mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero o hφ_cs).mpr hint_zero
  rw [TauCeti.exactCompactlySupportedForms_succ 𝓘(ℝ, E) m] at hexact
  obtain ⟨ψ, hψ_cs, hψ_eq⟩ := hexact
  refine ⟨ψ.1, TauCeti.isSmoothForm_modelSpace_iff.mp ψ.isSmoothForm,
    (TauCeti.mem_compactlySupportedForms 𝓘(ℝ, E)).mp hψ_cs, funext fun x ↦ ?_⟩
  have hm := TauCeti.mextDeriv_eq_extDeriv ψ.1 x
  have hφx : TauCeti.mextDeriv ψ.1 x = φ_fun x := by
    simpa [φ, TauCeti.mextDerivₗ_apply] using
      congrArg (fun f : TauCeti.SmoothForm 𝓘(ℝ, E) E ℝ (m + 1) ↦ f.1 x) hψ_eq
  exact hm.symm.trans hφx

/-- Compactly supported Poincaré lemma in top degree `d > 0` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_compactlySupported_primitive {d : ℕ} (hd0 : 0 < d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_int : ∫ x, ρ x = 0) :
    ∃ β : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) [⋀^Fin (d - 1)]→L[ℝ] ℝ,
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
        ∀ x (v : Fin (d - 1 + 1) → EuclideanSpace ℝ (Fin d)),
          extDeriv β x v =
            (ρ x • stdVolumeForm d) (v ∘ Fin.cast (Nat.sub_add_cancel hd0).symm) := by
  rcases d with _ | m
  · exact absurd hd0 (lt_irrefl 0)
  · obtain ⟨β, hβ_s, hβ_c, hβ_d⟩ :=
      exists_compactlySupported_primitive_succ hρ_smooth hρ_supp hρ_int
    exact ⟨β, hβ_s, hβ_c, fun x v ↦ by rw [hβ_d]; rfl⟩

end Papers.arxiv_2610_16208

end
