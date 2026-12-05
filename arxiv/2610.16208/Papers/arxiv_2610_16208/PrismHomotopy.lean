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
public import Papers.arxiv_2610_16208.Defs
public import Papers.arxiv_2610_16208.DeRhamSimplex
public import Papers.arxiv_2610_16208.Mollifier
import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy
import TauCeti.Analysis.Calculus.DifferentialForm.Simplex
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Prism homotopy cochain and smoothing estimates

This module constructs the prism homotopy `(d - 1)`-cochain `prismCochain` comparing
`G^* I[ω]` and `I[F^* ω]` for Section 3 of Alexis Drouot, *Geometric bulk conductances in even
dimensions* (`arXiv:2610.16208v1`): alternating symmetry, the coboundary identity
`G^* I[ω] = I[F^* ω] + δ q`, polynomial diameter bounds, and vanishing away from boundary
neighborhoods.

## Main declarations

* `Papers.«arxiv-2610.16208».prismCochain`
* `Papers.«arxiv-2610.16208».isAlternating_prismCochain`
* `Papers.«arxiv-2610.16208».simplexIntegral_comp_eq_add_coboundary_prism_succ`
* `Papers.«arxiv-2610.16208».simplexIntegral_comp_eq_add_coboundary_prism`
* `Papers.«arxiv-2610.16208».norm_prismCochain_le`
* `Papers.«arxiv-2610.16208».prismCochain_smoothed_eq_zero_of_infEdist_ge_one`

## Source correspondence

* `cochain_note.tex:598-633` (`\label{lem:prism}`): `prismCochain`,
  `isAlternating_prismCochain`, `simplexIntegral_comp_eq_add_coboundary_prism_succ`,
  `simplexIntegral_comp_eq_add_coboundary_prism`
* `cochain_note.tex:650-668` (`\label{prop:smoothing}` prism estimates):
  `norm_prismCochain_le`, `prismCochain_smoothed_eq_zero_of_infEdist_ge_one`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2610_16208

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def prismHomotopy {d p : ℕ} (F : Euc d → Euc d) (G : (Fin d → ℤ) → Euc d)
    (y : Fin (p + 1) → (Fin d → ℤ)) : Euc p × ℝ → Euc d :=
  fun q ↦ (1 - q.2) • F (simplexAffine (fun i ↦ zToEuc d (y i)) q.1) +
    q.2 • simplexAffine (fun i ↦ G (y i)) q.1

private def prismPullback {d p : ℕ} (F : Euc d → Euc d) (G : (Fin d → ℤ) → Euc d)
    (y : Fin (p + 1) → (Fin d → ℤ)) : Euc p × ℝ → (Euc p × ℝ) [⋀^Fin d]→L[ℝ] ℝ :=
  fun q ↦ (stdVolumeForm d).compContinuousLinearMap (fderiv ℝ (prismHomotopy F G y) q)

private lemma contDiff_prismHomotopy {d p : ℕ} {F : Euc d → Euc d} {n : WithTop ℕ∞}
    (hF : ContDiff ℝ n F) (G : (Fin d → ℤ) → Euc d) (y : Fin (p + 1) → (Fin d → ℤ)) :
    ContDiff ℝ n (prismHomotopy F G y) :=
  ((contDiff_const.sub contDiff_snd).smul
    (hF.comp ((simplexAffine (fun i ↦ zToEuc d (y i))).contDiff.comp contDiff_fst))).add
    (contDiff_snd.smul ((simplexAffine (fun i ↦ G (y i))).contDiff.comp contDiff_fst))

private lemma contDiff_prismPullback {d p : ℕ} {F : Euc d → Euc d}
    (hF : ContDiff ℝ 2 F) (G : (Fin d → ℤ) → Euc d) (y : Fin (p + 1) → (Fin d → ℤ)) :
    ContDiff ℝ 1 (prismPullback F G y) :=
  ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (E := Euc p × ℝ) (F := Euc d) (G := ℝ) (ι := Fin d) 1).comp
    ((contDiff_prismHomotopy hF G y).fderiv_right (m := 1) le_rfl)).clm_apply contDiff_const

private lemma cylinderHomotopy_prismPullback_comp {m p q : ℕ}
    {F : Euc (m + 1) → Euc (m + 1)} (hF : ContDiff ℝ 1 F)
    (G : (Fin (m + 1) → ℤ) → Euc (m + 1)) (y : Fin (q + 1) → (Fin (m + 1) → ℤ))
    (f : Fin (p + 1) → Fin (q + 1)) (u : Euc p) (v : Fin m → Euc p) :
    TauCeti.cylinderHomotopy (prismPullback F G (y ∘ f)) u v =
      TauCeti.cylinderHomotopy (prismPullback F G y) (TauCeti.simplexMapAmbient f u)
        (fun k ↦ (TauCeti.simplexMapAmbient f).contLinear (v k)) := by
  let T := TauCeti.simplexMapAmbient f
  have hP1 : IntervalIntegrable (fun s ↦ prismPullback F G (y ∘ f) (u, s)) volume 0 1 := by
    have hc : Continuous (fun s : ℝ ↦ prismPullback F G (y ∘ f) (u, s)) :=
      ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
        (E := Euc p × ℝ) (F := Euc (m + 1)) (G := ℝ) (ι := Fin (m + 1)) 0).comp
        ((contDiff_prismHomotopy hF G (y ∘ f)).fderiv_right (m := 0) (by simp))).clm_apply
        contDiff_const |>.continuous.comp (continuous_const.prodMk continuous_id)
    exact hc.intervalIntegrable 0 1
  have hP2 : IntervalIntegrable (fun s ↦ prismPullback F G y (T u, s)) volume 0 1 := by
    have hc : Continuous (fun s : ℝ ↦ prismPullback F G y (T u, s)) :=
      ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
        (E := Euc q × ℝ) (F := Euc (m + 1)) (G := ℝ) (ι := Fin (m + 1)) 0).comp
        ((contDiff_prismHomotopy hF G y).fderiv_right (m := 0) (by simp))).clm_apply
        contDiff_const |>.continuous.comp (continuous_const.prodMk continuous_id)
    exact hc.intervalIntegrable 0 1
  rw [TauCeti.cylinderHomotopy_apply_apply hP1, TauCeti.cylinderHomotopy_apply_apply hP2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hcomp : prismHomotopy F G (y ∘ f) =
      (prismHomotopy F G y) ∘ (fun z : Euc p × ℝ ↦ (T z.1, z.2)) := by
    funext ⟨u', s'⟩
    simp only [prismHomotopy, Function.comp_apply, T, simplexAffine_simplexMapAmbient]
    rfl
  have hfd : fderiv ℝ (prismHomotopy F G (y ∘ f)) (u, s) =
      (fderiv ℝ (prismHomotopy F G y) (T u, s)).comp
        (T.contLinear.prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
    have hdiff :=
      ((contDiff_prismHomotopy hF G y).differentiable one_ne_zero (T u, s)).hasFDerivAt
    have hlin : HasFDerivAt (fun z : Euc p × ℝ ↦ (T z.1, z.2))
        (T.contLinear.prodMap (ContinuousLinearMap.id ℝ ℝ)) (u, s) :=
      (T.hasFDerivAt.comp (u, s) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    rw [hcomp]; exact (hdiff.comp (u, s) hlin).fderiv
  dsimp only [prismPullback]
  rw [hfd, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k' => simp [T]

/-- The prism homotopy `(d - 1)`-cochain `q` comparing `G^* I[ω]` and `I[F^* ω]`. -/
def prismCochain {d : ℕ} (hd0 : 0 < d)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) : Cochain d (d - 1) :=
  match d, hd0 with
  | m + 1, _ => fun y ↦
    ((∫ t in TauCeti.fullSimplex m,
      TauCeti.cylinderHomotopy (prismPullback F G y) t
        (fun j ↦ EuclideanSpace.single j 1) : ℝ) : ℂ)

/-- For `C¹` `F`, `prismCochain hd0 F G` is an alternating `(d - 1)`-cochain. -/
theorem isAlternating_prismCochain {d : ℕ} (hd0 : 0 < d)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    IsAlternating (prismCochain hd0 F G) := by
  rcases d with _ | m
  · exact absurd hd0 (lt_irrefl 0)
  · rw [isAlternating_iff]; intro y π
    dsimp only [prismCochain]
    let y' : Fin (m + 1) → (Fin (m + 1) → ℤ) := y
    let π' : Equiv.Perm (Fin (m + 1)) := π
    let T := TauCeti.simplexMapAmbient π'
    have hfn : (fun t : Euc m ↦ TauCeti.cylinderHomotopy (prismPullback F G (y' ∘ π')) t
        (fun j ↦ EuclideanSpace.single j 1)) =
        fun t : Euc m ↦ ((Equiv.Perm.sign π' : ℤ) : ℝ) *
          TauCeti.cylinderHomotopy (prismPullback F G y') (T t)
            (fun j ↦ EuclideanSpace.single j 1) := by
      funext t
      rw [cylinderHomotopy_prismPullback_comp hF G y' π' t,
        alternating_comp_basis _ T.contLinear, det_contLinear_simplexMapAmbient_perm π']
    change ((∫ t in TauCeti.fullSimplex m,
        TauCeti.cylinderHomotopy (prismPullback F G (y' ∘ π')) t
          (fun j ↦ EuclideanSpace.single j 1) : ℝ) : ℂ) = _
    rw [hfn, integral_const_mul, ContinuousAffineMap.setIntegral_comp_of_image_eq volume T
      (TauCeti.isCompact_fullSimplex m).measure_lt_top.ne
      (TauCeti.image_simplexMapAmbient_perm π')
      (fun t ↦ TauCeti.cylinderHomotopy (prismPullback F G y') t
        (fun j ↦ EuclideanSpace.single j 1)),
      Complex.ofReal_mul, Complex.ofReal_intCast]

/-- Prism homotopy identity in successor dimension `m + 1`:
`G^* I[ω](x) = I[F^* ω](x) + (δ q)(x)`. -/
theorem simplexIntegral_comp_eq_add_coboundary_prism_succ {m : ℕ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hF : ContDiff ℝ 2 F)
    (G : (Fin (m + 1) → ℤ) → EuclideanSpace ℝ (Fin (m + 1)))
    (x : Fin (m + 2) → (Fin (m + 1) → ℤ)) :
    (simplexIntegralReal (fun _ ↦ stdVolumeForm (m + 1)) (fun i ↦ G (x i)) : ℂ) =
      simplexIntegral
          (fun y ↦ LinearMap.det (fderiv ℝ F y).toLinearMap • stdVolumeForm (m + 1)) x +
        coboundary (prismCochain (Nat.succ_pos m) F G) x := by
  let E := Euc (m + 1)
  let Ω := prismPullback F G x
  have hΩ_cd : ContDiff ℝ 1 Ω := contDiff_prismPullback hF G x
  have hhom (t : E) :
      extDeriv (TauCeti.cylinderHomotopy Ω) t =
        (Ω (t, 1)).compContinuousLinearMap (.inl ℝ E ℝ) -
          (Ω (t, 0)).compContinuousLinearMap (.inl ℝ E ℝ) := by
    have h := TauCeti.extDeriv_cylinderHomotopy_add_cylinderHomotopy_extDeriv hΩ_cd t
    have hclosed : extDeriv Ω = 0 := funext fun q ↦
      extDeriv_pullback_stdVolumeForm (contDiff_prismHomotopy hF G x) q
    rwa [hclosed, TauCeti.cylinderHomotopy_zero, Pi.zero_apply, add_zero] at h
  have hslice1 (t : E) :
      ((Ω (t, 1)).compContinuousLinearMap (.inl ℝ E ℝ))
          (fun j ↦ EuclideanSpace.single j 1) =
        stdVolumeForm (m + 1) (fun j ↦ G (x j.succ) - G (x 0)) := by
    have hcomp : prismHomotopy F G x ∘ (fun z : E ↦ (z, (1 : ℝ))) =
        ⇑(simplexAffine (fun i ↦ G (x i))) := funext fun z ↦ by simp [prismHomotopy]
    have hfd : (fderiv ℝ (prismHomotopy F G x) (t, 1)).comp (.inl ℝ E ℝ) =
        (simplexAffine (fun i ↦ G (x i))).contLinear := by
      have hd := (((contDiff_prismHomotopy hF G x).differentiable (by simp)
        (t, 1)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (1 : ℝ))).fderiv
      rw [hcomp, (simplexAffine (fun i ↦ G (x i))).hasFDerivAt.fderiv] at hd
      exact hd.symm
    dsimp only [Ω, prismPullback]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap, hfd,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change stdVolumeForm (m + 1)
      (fun j ↦ (simplexAffine (fun i ↦ G (x i))).contLinear (EuclideanSpace.single j 1)) = _
    simp
  have hslice0 (t : E) :
      ((Ω (t, 0)).compContinuousLinearMap (.inl ℝ E ℝ))
          (fun j ↦ EuclideanSpace.single j 1) =
        LinearMap.det (fderiv ℝ F (simplexAffine (fun i ↦ zToEuc (m + 1) (x i)) t)).toLinearMap *
          stdVolumeForm (m + 1)
            (fun j ↦ zToEuc (m + 1) (x j.succ) - zToEuc (m + 1) (x 0)) := by
    let σx := simplexAffine (fun i ↦ zToEuc (m + 1) (x i))
    have hcomp : prismHomotopy F G x ∘ (fun z : E ↦ (z, (0 : ℝ))) = F ∘ σx :=
      funext fun z ↦ by simp [prismHomotopy, σx]
    have hfd : (fderiv ℝ (prismHomotopy F G x) (t, 0)).comp (.inl ℝ E ℝ) =
        (fderiv ℝ F (σx t)).comp σx.contLinear := by
      have hd := (((contDiff_prismHomotopy hF G x).differentiable (by simp)
        (t, 0)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (0 : ℝ))).fderiv
      have hd' :=
        ((hF.differentiable (by simp) (σx t)).hasFDerivAt.comp t σx.hasFDerivAt).fderiv
      rw [hcomp] at hd; exact hd.symm.trans hd'
    dsimp only [Ω, prismPullback]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap, hfd,
      ← ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      stdVolumeForm_compContinuousLinearMap,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 2; funext j
    exact contLinear_simplexAffine_single (fun i ↦ zToEuc (m + 1) (x i)) j
  have hcyl_cd : ContDiff ℝ 1 (TauCeti.cylinderHomotopy Ω) :=
    TauCeti.contDiff_cylinderHomotopy hΩ_cd
  have hstokes := ContDiffOn.integral_extDerivWithin_fullSimplex hcyl_cd.contDiffOn
  have hlhs_stokes :
      ∫ t in TauCeti.fullSimplex (m + 1),
        extDerivWithin (TauCeti.cylinderHomotopy Ω) (TauCeti.fullSimplex (m + 1)) t
          (fun j ↦ EuclideanSpace.single j 1) =
        simplexIntegralReal (fun _ ↦ stdVolumeForm (m + 1)) (fun i ↦ G (x i)) -
          simplexIntegralReal
            (fun y ↦ LinearMap.det (fderiv ℝ F y).toLinearMap • stdVolumeForm (m + 1))
            (fun i ↦ zToEuc (m + 1) (x i)) := by
    have hcongr : ∫ t in TauCeti.fullSimplex (m + 1),
        extDerivWithin (TauCeti.cylinderHomotopy Ω) (TauCeti.fullSimplex (m + 1)) t
          (fun j ↦ EuclideanSpace.single j 1) =
        ∫ t in TauCeti.fullSimplex (m + 1),
          (stdVolumeForm (m + 1) (fun j ↦ G (x j.succ) - G (x 0)) -
            LinearMap.det
              (fderiv ℝ F (simplexAffine (fun i ↦ zToEuc (m + 1) (x i)) t)).toLinearMap *
              stdVolumeForm (m + 1)
                (fun j ↦ zToEuc (m + 1) (x j.succ) - zToEuc (m + 1) (x 0))) := by
      refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex (m + 1)).measurableSet
        fun t ht ↦ ?_
      rw [(hcyl_cd.differentiable one_ne_zero t).extDerivWithin
        (TauCeti.uniqueDiffOn_fullSimplex (m + 1) t ht), hhom t,
        ContinuousAlternatingMap.sub_apply, hslice1 t, hslice0 t]
    rw [hcongr, integral_sub]
    · rw [simplexIntegralReal_def, simplexIntegralReal_def]
      simp only [← smul_eq_mul, ← ContinuousAlternatingMap.smul_apply]
    · exact integrableOn_const (hs := (TauCeti.isCompact_fullSimplex (m + 1)).measure_lt_top.ne)
    · have hcont : Continuous (fun t : E ↦
          LinearMap.det
            (fderiv ℝ F (simplexAffine (fun i ↦ zToEuc (m + 1) (x i)) t)).toLinearMap *
            stdVolumeForm (m + 1)
              (fun j ↦ zToEuc (m + 1) (x j.succ) - zToEuc (m + 1) (x 0))) := by
        let σx := simplexAffine (fun i ↦ zToEuc (m + 1) (x i))
        have hd : Continuous (fun t : E ↦
            LinearMap.det (fderiv ℝ F (σx t)).toLinearMap) := by
          have hfd_cont : Continuous (fun t : E ↦ fderiv ℝ F (σx t)) :=
            (hF.continuous_fderiv (by simp)).comp σx.continuous
          let M : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t i j ↦
            ((fderiv ℝ F (σx t)) (EuclideanSpace.single j 1) i : ℝ)
          have hdet : (fun t : E ↦ LinearMap.det (fderiv ℝ F (σx t)).toLinearMap) =
              fun t ↦ (M t).det :=
            funext fun t ↦ linearMap_det_eq_matrix_det _
          rw [hdet]
          exact Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
            (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp
              ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).continuous.comp
                hfd_cont))
        exact hd.mul continuous_const
      exact hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex (m + 1))
  have hrhs_stokes :
      ((∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) • ∫ u in TauCeti.fullSimplex m,
        TauCeti.cylinderHomotopy Ω (TauCeti.simplexMapAmbient i.succAbove u)
          (fun k ↦ (TauCeti.simplexMapAmbient i.succAbove).contLinear
            (EuclideanSpace.single k 1)) : ℝ) : ℂ) =
        coboundary (prismCochain (Nat.succ_pos m) F G) x := by
    rw [coboundary_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    congr 1; congr 1
    refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex m).measurableSet fun u _ ↦ ?_
    exact (cylinderHomotopy_prismPullback_comp (hF.of_le (by simp)) G x i.succAbove u
      (fun k ↦ EuclideanSpace.single k 1)).symm
  have heq : (simplexIntegralReal (fun _ ↦ stdVolumeForm (m + 1)) (fun i ↦ G (x i)) : ℂ) -
      simplexIntegral
        (fun y ↦ LinearMap.det (fderiv ℝ F y).toLinearMap • stdVolumeForm (m + 1)) x =
      coboundary (prismCochain (Nat.succ_pos m) F G) x := by
    rw [simplexIntegral_apply]
    calc (simplexIntegralReal (fun _ ↦ stdVolumeForm (m + 1)) (fun i ↦ G (x i)) : ℂ) -
          (simplexIntegralReal
            (fun y ↦ LinearMap.det (fderiv ℝ F y).toLinearMap • stdVolumeForm (m + 1))
            (fun i ↦ zToEuc (m + 1) (x i)) : ℂ)
        = ((∫ t in TauCeti.fullSimplex (m + 1),
            extDerivWithin (TauCeti.cylinderHomotopy Ω) (TauCeti.fullSimplex (m + 1)) t
              (fun j ↦ EuclideanSpace.single j 1) : ℝ) : ℂ) := by
          rw [hlhs_stokes, Complex.ofReal_sub]
      _ = coboundary (prismCochain (Nat.succ_pos m) F G) x := by
          rw [hstokes]; exact hrhs_stokes
  exact eq_add_of_sub_eq' heq

/-- Prism homotopy identity for arbitrary positive dimension `0 < d`:
`G^* I[ω](x) = I[F^* ω](x) + (δ q)(x)`. -/
theorem simplexIntegral_comp_eq_add_coboundary_prism {d : ℕ} (hd0 : 0 < d)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 2 F)
    (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d))
    (x : Fin (d + 1) → (Fin d → ℤ)) :
    (simplexIntegralReal (fun _ ↦ stdVolumeForm d) (fun i ↦ G (x i)) : ℂ) =
      simplexIntegral (fun y ↦ LinearMap.det (fderiv ℝ F y).toLinearMap • stdVolumeForm d) x +
        coboundary (prismCochain hd0 F G) (x ∘ Fin.cast (by omega)) := by
  rcases d with _ | m
  · exact absurd hd0 (lt_irrefl 0)
  · simpa using simplexIntegral_comp_eq_add_coboundary_prism_succ hF G x

/-- Polynomial diameter bound on `prismCochain hd0 F G` when `F` is Lipschitz and bounded and
`G` is bounded. -/
theorem norm_prismCochain_le {d : ℕ} (hd0 : 0 < d)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {K : ℝ≥0} (hFlip : LipschitzWith K F) {B : ℝ} (hFB : ∀ z, ‖F z‖ ≤ B)
    {G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hGB : ∀ z, ‖G z‖ ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : Fin (d - 1 + 1) → (Fin d → ℤ),
      ‖prismCochain hd0 F G y‖ ≤ C * (jBracketReal (cochainDiam y)) ^ d := by
  rcases d with _ | m
  · exact absurd hd0 (lt_irrefl 0)
  · have hB0 : 0 ≤ B := (norm_nonneg (F 0)).trans (hFB 0)
    let M₁ : ℝ := ‖stdVolumeForm (m + 1)‖ * (2 * B) * ((K : ℝ) + 2 * B) ^ m
    refine ⟨max 1 M₁, le_max_left _ _, fun y ↦ ?_⟩
    let y' : Fin (m + 1) → (Fin (m + 1) → ℤ) := y
    change ‖prismCochain (Nat.succ_pos m) F G y'‖ ≤
      max 1 M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1)
    simp only [prismCochain, Complex.norm_real, Real.norm_eq_abs]
    have hvol : volume.real (TauCeti.fullSimplex m) ≤ 1 := by
      rw [TauCeti.volume_real_fullSimplex m]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m))
    have hpt : ∀ t ∈ TauCeti.fullSimplex m,
        ‖TauCeti.cylinderHomotopy (prismPullback F G y') t
          (fun j ↦ EuclideanSpace.single j 1)‖ ≤
          M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1) := fun t ht ↦ by
      have hint_P : IntervalIntegrable (fun s ↦ prismPullback F G y' (t, s)) volume 0 1 := by
        have hc : Continuous (fun s : ℝ ↦ prismPullback F G y' (t, s)) :=
          ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
            (E := Euc m × ℝ) (F := Euc (m + 1)) (G := ℝ) (ι := Fin (m + 1)) 0).comp
            ((contDiff_prismHomotopy hF G y').fderiv_right (m := 0) (by simp))).clm_apply
            contDiff_const |>.continuous.comp (continuous_const.prodMk continuous_id)
        exact hc.intervalIntegrable 0 1
      rw [TauCeti.cylinderHomotopy_apply_apply hint_P]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1)) fun s hs ↦ ?_).trans
        (by simp)
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      let σy := simplexAffine (fun i ↦ zToEuc (m + 1) (y' i))
      let σGy := simplexAffine (fun i ↦ G (y' i))
      have hfd_val : fderiv ℝ (prismHomotopy F G y') (t, s) =
          (1 - s) • ((fderiv ℝ F (σy t)).comp (σy.contLinear.comp (.fst ℝ (Euc m) ℝ))) +
            s • (σGy.contLinear.comp (.fst ℝ (Euc m) ℝ)) +
            ((ContinuousLinearMap.snd ℝ (Euc m) ℝ).smulRight (σGy t - F (σy t))) := by
        have h1s : HasFDerivAt (fun q : Euc m × ℝ ↦ (1 - q.2))
            (0 - ContinuousLinearMap.snd ℝ (Euc m) ℝ) (t, s) :=
          (hasFDerivAt_const (1 : ℝ) (t, s)).sub hasFDerivAt_snd
        rw [zero_sub] at h1s
        have hpart1 : HasFDerivAt (fun q : Euc m × ℝ ↦ (1 - q.2) • F (σy q.1))
            ((1 - s) • ((fderiv ℝ F (σy t)).comp (σy.contLinear.comp (.fst ℝ (Euc m) ℝ))) +
              (-ContinuousLinearMap.snd ℝ (Euc m) ℝ).smulRight (F (σy t))) (t, s) :=
          h1s.smul (((hF.differentiable one_ne_zero (σy t)).hasFDerivAt.comp (t, s)
            (σy.hasFDerivAt.comp (t, s) hasFDerivAt_fst)))
        have hpart2 : HasFDerivAt (fun q : Euc m × ℝ ↦ q.2 • σGy q.1)
            (s • (σGy.contLinear.comp (.fst ℝ (Euc m) ℝ)) +
              (ContinuousLinearMap.snd ℝ (Euc m) ℝ).smulRight (σGy t)) (t, s) :=
          hasFDerivAt_snd.smul (σGy.hasFDerivAt.comp (t, s) hasFDerivAt_fst)
        have htot := hpart1.add hpart2
        change HasFDerivAt
          (fun q : Euc m × ℝ ↦ (1 - q.2) • F (σy q.1) + q.2 • σGy q.1) _ (t, s) at htot
        rw [show prismHomotopy F G y' = fun q ↦ (1 - q.2) • F (σy q.1) + q.2 • σGy q.1 from rfl,
          htot.fderiv]
        exact ContinuousLinearMap.ext fun ⟨v, r⟩ ↦ by simp [smul_sub]; abel
      have hσG_bound : ‖σGy t‖ ≤ B := by
        rw [TauCeti.mem_fullSimplex_iff] at ht
        rw [simplexAffine_eq_sum_barycentric]
        let w : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ j, t j) (fun j ↦ t j)
        calc ‖∑ i : Fin (m + 1), w i • G (y' i)‖
            ≤ ∑ i : Fin (m + 1), ‖w i • G (y' i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin (m + 1), w i * B := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hwi : 0 ≤ w i := by
                cases i using Fin.cases with
                | zero => simp [w, ht.2]
                | succ j => simp [w, ht.1 j]
              rw [norm_smul, Real.norm_of_nonneg hwi]
              exact mul_le_mul_of_nonneg_left (hGB _) hwi
          _ = (∑ i : Fin (m + 1), w i) * B := (Finset.sum_mul _ _ _).symm
          _ = 1 * B := by rw [Fin.sum_univ_succ]; simp [w]
          _ = B := one_mul B
      let w : Fin (m + 1) → Euc (m + 1) := fun k ↦
        fderiv ℝ (prismHomotopy F G y') (t, s)
          (Fin.cons (α := fun _ ↦ Euc m × ℝ) ((0 : Euc m), (1 : ℝ))
            (fun j : Fin m ↦ (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))) k)
      have hw0 : ‖w 0‖ ≤ 2 * B := by
        simp only [w, Fin.cons_zero, hfd_val, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
          map_zero, smul_zero, add_zero, one_smul, zero_add]
        calc ‖σGy t - F (σy t)‖ ≤ ‖σGy t‖ + ‖F (σy t)‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add hσG_bound (hFB _)
          _ = 2 * B := (two_mul B).symm
      have hwsucc (j : Fin m) :
          ‖w j.succ‖ ≤ ((K : ℝ) + 2 * B) * jBracketReal (cochainDiam y') := by
        simp only [w, Fin.cons_succ, hfd_val, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
          zero_smul, add_zero, σy, σGy, contLinear_simplexAffine_single]
        have hDF : ‖fderiv ℝ F (simplexAffine (fun i ↦ zToEuc (m + 1) (y' i)) t)‖ ≤ (K : ℝ) :=
          norm_fderiv_le_of_lipschitz ℝ hFlip
        have h1 :
            ‖(1 - s) • (fderiv ℝ F (σy t))
                (zToEuc (m + 1) (y' j.succ) - zToEuc (m + 1) (y' 0))‖ ≤
              (K : ℝ) * cochainDiam y' := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs_mem.2)]
          calc (1 - s) * ‖(fderiv ℝ F (σy t))
                  (zToEuc (m + 1) (y' j.succ) - zToEuc (m + 1) (y' 0))‖
              ≤ 1 * (‖fderiv ℝ F (σy t)‖ *
                  ‖zToEuc (m + 1) (y' j.succ) - zToEuc (m + 1) (y' 0)‖) :=
                mul_le_mul (by linarith [hs_mem.1]) (ContinuousLinearMap.le_opNorm _ _)
                  (norm_nonneg _) zero_le_one
            _ ≤ (K : ℝ) * cochainDiam y' := by
                rw [one_mul]
                exact mul_le_mul hDF (by simpa using norm_sub_le_cochainDiam y' j.succ 0)
                  (norm_nonneg _) K.coe_nonneg
        have h2 : ‖s • (G (y' j.succ) - G (y' 0))‖ ≤ 2 * B := by
          rw [norm_smul, Real.norm_of_nonneg hs_mem.1]
          calc s * ‖G (y' j.succ) - G (y' 0)‖
              ≤ 1 * (‖G (y' j.succ)‖ + ‖G (y' 0)‖) :=
                mul_le_mul hs_mem.2 (norm_sub_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ 2 * B := by rw [one_mul]; linarith [hGB (y' j.succ), hGB (y' 0)]
        have hjb1 : (1 : ℝ) ≤ jBracketReal (cochainDiam y') := one_le_jBracketReal _
        have hdiam_jb : cochainDiam y' ≤ jBracketReal (cochainDiam y') := by
          simpa [abs_of_nonneg (cochainDiam_nonneg y')] using abs_le_jBracketReal (cochainDiam y')
        calc ‖(1 - s) • (fderiv ℝ F (σy t))
                  (zToEuc (m + 1) (y' j.succ) - zToEuc (m + 1) (y' 0)) +
                s • (G (y' j.succ) - G (y' 0))‖
            ≤ ‖(1 - s) • (fderiv ℝ F (σy t))
                  (zToEuc (m + 1) (y' j.succ) - zToEuc (m + 1) (y' 0))‖ +
                ‖s • (G (y' j.succ) - G (y' 0))‖ := norm_add_le _ _
          _ ≤ (K : ℝ) * cochainDiam y' + 2 * B := add_le_add h1 h2
          _ ≤ (K : ℝ) * jBracketReal (cochainDiam y') +
                (2 * B) * jBracketReal (cochainDiam y') :=
              add_le_add (mul_le_mul_of_nonneg_left hdiam_jb K.coe_nonneg)
                (le_mul_of_one_le_right (by positivity) hjb1)
          _ = ((K : ℝ) + 2 * B) * jBracketReal (cochainDiam y') := (add_mul _ _ _).symm
      dsimp only [prismPullback]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      calc ‖stdVolumeForm (m + 1) w‖
          ≤ ‖stdVolumeForm (m + 1)‖ * ∏ k : Fin (m + 1), ‖w k‖ :=
            ContinuousAlternatingMap.le_opNorm _ _
        _ = ‖stdVolumeForm (m + 1)‖ * (‖w 0‖ * ∏ j : Fin m, ‖w j.succ‖) := by
            rw [Fin.prod_univ_succ]
        _ ≤ ‖stdVolumeForm (m + 1)‖ *
              ((2 * B * jBracketReal (cochainDiam y')) *
                ∏ _j : Fin m, (((K : ℝ) + 2 * B) * jBracketReal (cochainDiam y'))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                (mul_nonneg (by positivity) (jBracketReal_pos _).le))
              (norm_nonneg _)
            · exact hw0.trans (le_mul_of_one_le_right (by positivity) (one_le_jBracketReal _))
            · exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hwsucc j
        _ = M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1) := by
            simp only [M₁, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
              pow_succ]
            ring
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const
      (C := M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1))
      (TauCeti.isCompact_fullSimplex m).measure_lt_top hpt).trans ?_
    have hM₁_nonneg : 0 ≤ M₁ := by positivity
    calc M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1) * volume.real (TauCeti.fullSimplex m)
        ≤ M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left hvol
            (mul_nonneg hM₁_nonneg (pow_nonneg (jBracketReal_pos _).le _))
      _ = M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1) := mul_one _
      _ ≤ max 1 M₁ * (jBracketReal (cochainDiam y')) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (jBracketReal_pos _).le _)

/-- If the simplex `σ_y(Δ^{d-1})` stays at distance `≥ 1` from `frontier (U j)`, then
`prismCochain hd0 (smoothedMap η U) (vecG U) y = 0`. -/
theorem prismCochain_smoothed_eq_zero_of_infEdist_ge_one {d : ℕ} (hd0 : 0 < d)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : ∀ i, MeasurableSet (U i))
    {y : Fin (d - 1 + 1) → (Fin d → ℤ)} {j : Fin d}
    (hsep : ∀ t ∈ TauCeti.fullSimplex (d - 1),
      1 ≤ Metric.infEDist (simplexAffine (fun i ↦ zToEuc d (y i)) t) (frontier (U j))) :
    prismCochain hd0 (smoothedMap η U) (vecG U) y = 0 := by
  rcases d with _ | m
  · exact absurd hd0 (lt_irrefl 0)
  · simp only [prismCochain]
    suffices hcyl : ∀ t ∈ TauCeti.fullSimplex m,
        TauCeti.cylinderHomotopy (prismPullback (smoothedMap η U) (vecG U) y) t = 0 by
      have hint : ∫ t in TauCeti.fullSimplex m,
          TauCeti.cylinderHomotopy (prismPullback (smoothedMap η U) (vecG U) y) t
            (fun j ↦ EuclideanSpace.single j 1) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hcyl t ht]
      simp [hint]
    intro t ht
    let σy := simplexAffine (fun i ↦ zToEuc (m + 1) (y i))
    let K := σy '' TauCeti.fullSimplex m
    have hK_conv : Convex ℝ K := (TauCeti.convex_fullSimplex m).affine_image σy.toAffineMap
    have hy0_K : zToEuc (m + 1) (y 0) ∈ K :=
      ⟨0, TauCeti.zero_mem_fullSimplex m, by simp [σy]⟩
    have hK_sep : ∀ z ∈ K, 1 ≤ Metric.infEDist z (frontier (U j)) := by
      rintro _ ⟨t', ht', rfl⟩; exact hsep t' ht'
    have hverts (i : Fin (m + 1)) :
        zToEuc (m + 1) (y i) ∈ U j ↔ zToEuc (m + 1) (y 0) ∈ U j := by
      refine mem_iff_of_forall_infEdist_ge_one hK_conv hy0_K ?_ hK_sep
      cases i using Fin.cases with
      | zero => exact hy0_K
      | succ r =>
        refine ⟨EuclideanSpace.single r 1, ?_, by simp [σy]⟩
        rw [TauCeti.mem_fullSimplex_iff]
        exact ⟨fun k ↦ by by_cases hk : k = r <;> simp [hk], by simp⟩
    let C₀ : ℝ := by classical exact if zToEuc (m + 1) (y 0) ∈ U j then 1 else 0
    have hG_const (t' : Euc m) :
        (simplexAffine (fun i ↦ vecG U (y i)) t') j = C₀ := by
      have hv (i : Fin (m + 1)) : vecG U (y i) j = C₀ := by
        rw [vecG_apply]
        dsimp only [C₀]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ((hverts i).mp h1) h2
        · exact absurd ((hverts i).mpr h2) h1
        · rfl
      rw [simplexAffine_eq_sum_barycentric]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hv]
      rw [← Finset.sum_mul, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_add_cancel, one_mul]
    have hpt_sep : 1 ≤ Metric.infEDist (σy t) (frontier (U j)) := hsep t ht
    have hmem_t : σy t ∈ U j ↔ zToEuc (m + 1) (y 0) ∈ U j :=
      mem_iff_of_forall_infEdist_ge_one hK_conv hy0_K ⟨t, ht, rfl⟩ hK_sep
    have hind := indicator_eq_const_on_ball_of_one_le_infEdist hpt_sep
    have hball_eq : ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ Metric.ball (σy t) δ, smoothedIndicator η (U j) z = C₀ := by
      by_cases h0 : zToEuc (m + 1) (y 0) ∈ U j
      · obtain ⟨δ, hδ, hc⟩ :=
          smoothedIndicator_eventuallyEq_of_one_le_infEdist hη (hind.1 (hmem_t.mpr h0))
        exact ⟨δ, hδ, fun z hz ↦ (hc z hz).trans (by simp [C₀, h0])⟩
      · obtain ⟨δ, hδ, hc⟩ :=
          smoothedIndicator_eventuallyEq_of_one_le_infEdist hη (hind.2 (mt hmem_t.mp h0))
        exact ⟨δ, hδ, fun z hz ↦ (hc z hz).trans (by simp [C₀, h0])⟩
    obtain ⟨δ, hδ, hcz⟩ := hball_eq
    have hP0 : ∀ s : ℝ, prismPullback (smoothedMap η U) (vecG U) y (t, s) = 0 := fun s ↦
      stdVolumeForm_compContinuousLinearMap_eq_zero_of_proj _ j fun v ↦ by
        have hopen : IsOpen ((σy ⁻¹' Metric.ball (σy t) δ) ×ˢ (Set.univ : Set ℝ)) :=
          (Metric.isOpen_ball.preimage σy.continuous).prod isOpen_univ
        have hev : (fun q : Euc m × ℝ ↦ prismHomotopy (smoothedMap η U) (vecG U) y q j) =ᶠ[𝓝 (t, s)]
            fun _ ↦ C₀ := by
          filter_upwards [hopen.mem_nhds ⟨by simp [hδ], mem_univ s⟩] with q hq
          have hsm : smoothedIndicator η (U j) (σy q.1) = C₀ := hcz (σy q.1) hq.1
          simp only [prismHomotopy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smoothedMap_apply]
          change (1 - q.2) * smoothedIndicator η (U j) (σy q.1) +
            q.2 * (simplexAffine (fun i ↦ vecG U (y i)) q.1) j = C₀
          rw [hsm, hG_const q.1]; ring
        have hf0 : fderiv ℝ (fun q : Euc m × ℝ ↦ prismHomotopy (smoothedMap η U) (vecG U) y q j)
            (t, s) = 0 := by
          rw [hev.fderiv_eq]; exact fderiv_const_apply _
        have hH_cd := contDiff_prismHomotopy (contDiff_smoothedMap hη hU) (vecG U) y
        have hfp := ((EuclideanSpace.proj j : Euc (m + 1) →L[ℝ] ℝ).hasFDerivAt.comp (t, s)
          (hH_cd.differentiable (by simp) (t, s)).hasFDerivAt).fderiv
        simpa using congrArg (fun L : Euc m × ℝ →L[ℝ] ℝ ↦ L v) (hfp.symm.trans hf0)
    rw [TauCeti.cylinderHomotopy_congr (ω₂ := 0) fun s _ ↦ hP0 s,
      TauCeti.cylinderHomotopy_zero, Pi.zero_apply]

end Papers.arxiv_2610_16208

end
