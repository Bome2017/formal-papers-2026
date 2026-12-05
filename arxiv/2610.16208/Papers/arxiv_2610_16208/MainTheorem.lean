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

public import Papers.arxiv_2610_16208.Defs
public import Papers.arxiv_2610_16208.LatticeTrace
public import Papers.arxiv_2610_16208.CochainKubo
public import Papers.arxiv_2610_16208.Mollifier
public import Papers.arxiv_2610_16208.DeRhamSimplex
public import Papers.arxiv_2610_16208.IntersectionNumber
public import Papers.arxiv_2610_16208.Cochains
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Main factorization theorem for geometric bulk conductances in even dimensions

This module proves the main theorem (`thm:main`, `eq:main`) of Alexis Drouot, *Geometric bulk
conductances in even dimensions* (`arXiv:2610.16208v1`), under standard Lean axioms: for every
even dimension `d`, every short-range projector `P` on `ℓ²(ℤ^d, ℂ^m)`, and every transverse family
`U = (U_1, ..., U_d)` of open subsets of `ℝ^d`,
`c_U(P) = X_U * c_H(P)`.

We also prove a joint non-vacuity theorem exhibiting an infinite-rank nontrivial short-range
projector `P` on `ℓ²(ℤ², ℂ²)` and a transverse family `U ≠ halfSpaceFamily 2` satisfying all
hypotheses jointly.

## Main declarations

* `Papers.«arxiv-2610.16208».geometricKubo_eq_intersectionNumberWith_mul_halfSpace`
* `Papers.«arxiv-2610.16208».geometricKubo_eq_intersectionNumber_mul_halfSpace` (`thm:main`)
* `Papers.«arxiv-2610.16208».geometricKubo_eq_int_mul_halfSpace`
* `Papers.«arxiv-2610.16208».nonvacuity_main_theorem`
* `Papers.«arxiv-2610.16208».nonvacuity_main_theorem_strict`

## Source correspondence

* `cochain_note.tex:279-284` (`\label{thm:main}`, `\label{eq:main}`), `cochain_note.tex:690-716`:
  `geometricKubo_eq_intersectionNumberWith_mul_halfSpace`,
  `geometricKubo_eq_intersectionNumber_mul_halfSpace`,
  `geometricKubo_eq_int_mul_halfSpace`
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2610_16208

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Main factorization theorem (`thm:main`) -/

/-- Factorization of the geometric Kubo formula for an arbitrary radial mollifier `η`:
`c_U(P) = X_U(η) · c_H(P)` for every even dimension `d`, short-range projector `P`, and transverse
family `U`. -/
theorem geometricKubo_eq_intersectionNumberWith_mul_halfSpace {d m : ℕ} (hd : Even d)
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    geometricKubo P U =
      (intersectionNumberWith η U : ℂ) * geometricKubo P (halfSpaceFamily d) := by
  rcases d with _ | k
  · have hU0 : U = halfSpaceFamily 0 := funext fun j ↦ Fin.elim0 j
    rw [hU0, intersectionNumberWith_halfSpaceFamily hη, Complex.ofReal_one, one_mul]
  · have hUm : ∀ j, MeasurableSet (U j) :=
      fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet
    have hH := isTransverse_halfSpaceFamily (k + 1)
    have hHm : ∀ j, MeasurableSet (halfSpaceFamily (k + 1) j) :=
      fun j ↦ (((isTransverse_iff _).mp hH).1 j).measurableSet
    let X : ℝ := intersectionNumberWith η U
    let ρ : Euc (k + 1) → ℝ :=
      fun x ↦ smoothedJacobian η U x - X * smoothedJacobian η (halfSpaceFamily (k + 1)) x
    have hρ_smooth : ContDiff ℝ ∞ ρ :=
      (contDiff_smoothedJacobian hη hUm).sub
        (contDiff_const.mul (contDiff_smoothedJacobian hη hHm))
    have hρ_supp : HasCompactSupport ρ :=
      (hasCompactSupport_smoothedJacobian hη hU).sub
        ((hasCompactSupport_smoothedJacobian hη hH).mul_left)
    have hρ_int : ∫ x, ρ x = 0 := by
      rw [show ρ = fun x ↦ smoothedJacobian η U x -
          X * smoothedJacobian η (halfSpaceFamily (k + 1)) x from rfl]
      rw [integral_sub (integrable_smoothedJacobian hη hU)
          ((integrable_smoothedJacobian hη hH).const_mul X),
        integral_const_mul, ← intersectionNumberWith_def, ← intersectionNumberWith_def,
        intersectionNumberWith_halfSpaceFamily hη, mul_one, sub_self]
    obtain ⟨β, hβ_s, hβ_c, hβ_d⟩ :=
      exists_compactlySupported_primitive_succ hρ_smooth hρ_supp hρ_int
    have h_cob : simplexIntegral (fun x ↦ ρ x • stdVolumeForm (k + 1)) =
        coboundary (simplexIntegral β) := by
      rw [← hβ_d]
      exact simplexIntegral_extDeriv (hβ_s.of_le (by simp))
    have h_tau_zero :
        tauP P (simplexIntegral (fun x ↦ ρ x • stdVolumeForm (k + 1))) = 0 := by
      rw [h_cob]
      exact (tauP_coboundary_and_self_eq_zero hd (Nat.succ_pos k) hP
        (isAlternating_simplexIntegral β)
        (isControlled_simplexIntegral_of_hasCompactSupport hβ_s hβ_c)).1
    have h_split : simplexIntegral (fun x ↦ ρ x • stdVolumeForm (k + 1)) =
        simplexIntegral (fun x ↦ smoothedJacobian η U x • stdVolumeForm (k + 1)) -
          (X : ℂ) • simplexIntegral
            (fun x ↦ smoothedJacobian η (halfSpaceFamily (k + 1)) x • stdVolumeForm (k + 1)) := by
      ext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simplexIntegral_apply,
        simplexIntegralReal_def]
      let y : Fin (k + 2) → Euc (k + 1) := fun i ↦ zToEuc (k + 1) (x i)
      let ω₀ := stdVolumeForm (k + 1) (fun j ↦ y j.succ - y 0)
      have hU_int : IntegrableOn
          (fun t ↦ smoothedJacobian η U (simplexAffine y t) * ω₀)
          (TauCeti.fullSimplex (k + 1)) :=
        (((contDiff_smoothedJacobian hη hUm).continuous.comp
          (simplexAffine y).continuous).mul continuous_const).continuousOn.integrableOn_compact
          (TauCeti.isCompact_fullSimplex (k + 1))
      have hH_int : IntegrableOn
          (fun t ↦ smoothedJacobian η (halfSpaceFamily (k + 1)) (simplexAffine y t) * ω₀)
          (TauCeti.fullSimplex (k + 1)) :=
        (((contDiff_smoothedJacobian hη hHm).continuous.comp
          (simplexAffine y).continuous).mul continuous_const).continuousOn.integrableOn_compact
          (TauCeti.isCompact_fullSimplex (k + 1))
      have hfn1 : (fun t ↦ (ρ (simplexAffine y t) • stdVolumeForm (k + 1))
            (fun j ↦ y j.succ - y 0)) =
          fun t ↦ smoothedJacobian η U (simplexAffine y t) * ω₀ -
            X * (smoothedJacobian η (halfSpaceFamily (k + 1)) (simplexAffine y t) * ω₀) := by
        funext t
        simp only [ρ, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ω₀]
        ring
      have hfn2 : (fun t ↦ (smoothedJacobian η U (simplexAffine y t) • stdVolumeForm (k + 1))
            (fun j ↦ y j.succ - y 0)) =
          fun t ↦ smoothedJacobian η U (simplexAffine y t) * ω₀ := by
        funext t; simp [ω₀]
      have hfn3 : (fun t ↦ (smoothedJacobian η (halfSpaceFamily (k + 1)) (simplexAffine y t) •
            stdVolumeForm (k + 1)) (fun j ↦ y j.succ - y 0)) =
          fun t ↦ smoothedJacobian η (halfSpaceFamily (k + 1)) (simplexAffine y t) * ω₀ := by
        funext t; simp [ω₀]
      rw [hfn1, hfn2, hfn3, integral_sub hU_int (hH_int.const_mul X), integral_const_mul]
      push_cast; rfl
    have hU_ctrl := isControlled_simplexIntegral_smoothedJacobian hη hU
    have hH_ctrl := isControlled_simplexIntegral_smoothedJacobian hη hH
    rw [h_split, tauP_sub hP hU_ctrl (isControlled_smul _ hH_ctrl), tauP_smul,
      ← geometricKubo_eq_tauP_simplexIntegral_smoothedJacobian hd (Nat.succ_pos k) hP hη hU,
      ← geometricKubo_eq_tauP_simplexIntegral_smoothedJacobian hd (Nat.succ_pos k) hP hη hH]
      at h_tau_zero
    exact eq_of_sub_eq_zero h_tau_zero

/-- **Main Theorem (`thm:main`, `eq:main`)**: for every even dimension `d`, short-range projector
`P` on `ℓ²(ℤ^d, ℂ^m)`, and transverse family `U = (U_1, ..., U_d)` of open subsets of `ℝ^d`,
`c_U(P) = X_U · c_H(P)`. -/
theorem geometricKubo_eq_intersectionNumber_mul_halfSpace {d m : ℕ} (hd : Even d)
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    geometricKubo P U =
      (intersectionNumber U : ℂ) * geometricKubo P (halfSpaceFamily d) := by
  rw [intersectionNumber_def]
  exact geometricKubo_eq_intersectionNumberWith_mul_halfSpace hd hP
    (isRadialMollifier_canonicalMollifier d) hU

/-- Integer-factor corollary combining `thm:main` with integrality of `X_U`. -/
theorem geometricKubo_eq_int_mul_halfSpace {d m : ℕ} (hd : Even d)
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    ∃ k : ℤ, intersectionNumber U = (k : ℝ) ∧
      geometricKubo P U = (k : ℂ) * geometricKubo P (halfSpaceFamily d) := by
  obtain ⟨k, hk⟩ := exists_int_intersectionNumber hU
  refine ⟨k, hk, ?_⟩
  rw [geometricKubo_eq_intersectionNumber_mul_halfSpace hd hP hU, hk, Complex.ofReal_intCast]

/-! ### Joint non-vacuity witness -/

private def sampleBlockProj :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  rankOne ℂ (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 0 (1 : ℂ))

private lemma norm_sampleBlockProj_le : ‖sampleBlockProj‖ ≤ 1 := by
  rw [sampleBlockProj, rankOne_def, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
  rw [h1, one_mul]

private lemma sampleBlockProj_apply (v : EuclideanSpace ℂ (Fin 2)) (a : Fin 2) :
    sampleBlockProj v a = if a = 0 then v 0 else 0 := by
  simp only [sampleBlockProj, rankOne_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs <;> simp

private def sampleShortRangeProj :
    LatticeHilbert 2 2 →L[ℂ] LatticeHilbert 2 2 :=
  lp.mapCLM 2 (fun _ : Fin 2 → ℤ ↦ sampleBlockProj) zero_le_one (fun _ ↦ norm_sampleBlockProj_le)

private lemma sampleShortRangeProj_apply (u : LatticeHilbert 2 2) (x : Fin 2 → ℤ) :
    sampleShortRangeProj u x = sampleBlockProj (u x) := by
  have h := congrArg (fun f : LatticeHilbert 2 2 →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ f u)
    (lp.evalCLM_comp_mapCLM (p := 2) (fun _ : Fin 2 → ℤ ↦ sampleBlockProj) zero_le_one
      (fun _ ↦ norm_sampleBlockProj_le) x)
  exact h

private def sampleFlippedFamily : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![{x | x 0 < 0}, halfSpace 2 1]

private lemma infEDist_frontier_flippedZero (x : Euc 2) :
    Metric.infEDist x (frontier (sampleFlippedFamily 0)) = ENNReal.ofReal |x 0| := by
  have hopen : IsOpen (sampleFlippedFamily 0) := by
    rw [show sampleFlippedFamily 0 = (EuclideanSpace.proj 0) ⁻¹' Iio 0 from by
      ext y; simp [sampleFlippedFamily]]
    exact isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous
  have hfr : frontier (sampleFlippedFamily 0) = {y : Euc 2 | y 0 = 0} := by
    have hcl : closure (sampleFlippedFamily 0) = {y : Euc 2 | y 0 ≤ 0} := by
      refine Subset.antisymm
        (closure_minimal (fun y hy ↦ by
            simp only [sampleFlippedFamily, Matrix.cons_val_zero, Set.mem_ofPred_eq] at hy
            exact hy.le)
          (by rw [show {y : Euc 2 | y 0 ≤ 0} = (EuclideanSpace.proj 0) ⁻¹' Iic 0 from by
                  ext y; simp]
              exact isClosed_Iic.preimage (EuclideanSpace.proj 0).continuous))
        fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨y - (ε / 2) • EuclideanSpace.single 0 1,
          by simp only [sampleFlippedFamily, Matrix.cons_val_zero, Set.mem_ofPred_eq,
               PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
             linarith [Set.mem_ofPred_eq.mp hy],
          by rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity),
               show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one]
             linarith⟩
    ext y
    rw [frontier, Set.mem_sdiff, hopen.interior_eq, hcl, Set.mem_ofPred_eq]
    simp only [sampleFlippedFamily, Matrix.cons_val_zero, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2),
      fun hy ↦ ⟨hy ▸ le_rfl, fun hlt ↦ lt_irrefl (0 : ℝ) (hy ▸ hlt)⟩⟩
  rw [hfr]
  refine le_antisymm ((Metric.infEDist_le_edist_of_mem (x := x)
      (y := x - (x 0) • EuclideanSpace.single 0 1) (by simp)).trans_eq ?_)
    (Metric.le_infEDist.mpr fun y hy ↦ ?_)
  · rw [edist_dist, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one]
  · rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal
      (by rw [show |x 0| = |(x - y) 0| by simp [Set.mem_ofPred_eq.mp hy]]
          exact PiLp.norm_apply_le (x - y) 0)

private lemma sampleShortRangeProj_proj :
    sampleShortRangeProj ∘L sampleShortRangeProj = sampleShortRangeProj := by
  ext u x a
  change sampleShortRangeProj (sampleShortRangeProj u) x a = sampleShortRangeProj u x a
  simp_rw [sampleShortRangeProj_apply, sampleBlockProj_apply]
  split_ifs <;> simp

private lemma sampleShortRangeProj_kern (x y : Fin 2 → ℤ) :
    opKernel sampleShortRangeProj x y = if x = y then sampleBlockProj else 0 := by
  ext v a
  rw [opKernel_apply, sampleShortRangeProj_apply, lp.coeFn_single, Pi.single_apply]
  by_cases hxy : x = y
  · subst hxy; simp [sampleBlockProj_apply]
  · simp [hxy]

private lemma isShortRangeProjector_sampleShortRangeProj :
    IsShortRangeProjector sampleShortRangeProj := by
  refine (isShortRangeProjector_iff _).mpr
    ⟨sampleShortRangeProj_proj, fun N ↦ ⟨1, zero_lt_one, fun x y ↦ ?_⟩⟩
  rw [sampleShortRangeProj_kern]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, zToEuc_zero, jBracket_def, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one, Real.one_rpow,
      mul_one]
    exact norm_sampleBlockProj_le
  · simp only [hxy, ↓reduceIte, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (jBracket_pos _).le _)

private lemma sampleShortRangeProj_eig (x : Fin 2 → ℤ) :
    sampleShortRangeProj (lp.single 2 x (EuclideanSpace.single 0 (1 : ℂ))) =
      lp.single 2 x (EuclideanSpace.single 0 (1 : ℂ)) := by
  ext y a
  rw [sampleShortRangeProj_apply, lp.coeFn_single, Pi.single_apply]
  by_cases hyx : y = x
  · subst hyx; simp [sampleBlockProj_apply, PiLp.single_apply]
  · simp [hyx]

private lemma sampleShortRangeProj_ne_zero : sampleShortRangeProj ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun L : LatticeHilbert 2 2 →L[ℂ] LatticeHilbert 2 2 ↦
    (L (lp.single 2 0 (EuclideanSpace.single 0 (1 : ℂ)))) 0 0) h0
  rw [sampleShortRangeProj_eig 0] at h
  simp at h

private lemma sampleShortRangeProj_ne_id :
    sampleShortRangeProj ≠ ContinuousLinearMap.id ℂ _ := fun hid ↦ by
  have h := congrArg (fun L : LatticeHilbert 2 2 →L[ℂ] LatticeHilbert 2 2 ↦
    (L (lp.single 2 0 (EuclideanSpace.single 1 (1 : ℂ)))) 0 1) hid
  simp only [ContinuousLinearMap.id_apply] at h
  change sampleShortRangeProj (lp.single 2 0 (EuclideanSpace.single 1 (1 : ℂ))) 0 1 =
    (lp.single (E := fun _ : Fin 2 → ℤ ↦ EuclideanSpace ℂ (Fin 2)) 2 0
      (EuclideanSpace.single 1 (1 : ℂ))) 0 1 at h
  rw [sampleShortRangeProj_apply, sampleBlockProj_apply, lp.coeFn_single, Pi.single_apply] at h
  simp at h

private lemma isTransverse_sampleFlippedFamily : IsTransverse sampleFlippedFamily := by
  have htrH := (isTransverse_iff (halfSpaceFamily 2)).mp (isTransverse_halfSpaceFamily 2)
  have h1_eq : sampleFlippedFamily 1 = halfSpaceFamily 2 1 :=
    (halfSpaceFamily_apply 2 1).symm
  refine (isTransverse_iff sampleFlippedFamily).mpr ⟨fun j ↦ ?_, 1 / 2, by norm_num, by norm_num,
    fun x hx ↦ ?_⟩
  · fin_cases j
    · change IsOpen (sampleFlippedFamily 0)
      rw [show sampleFlippedFamily 0 = (EuclideanSpace.proj 0) ⁻¹' Iio 0 from by
        ext y; simp [sampleFlippedFamily]]
      exact isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous
    · change IsOpen (sampleFlippedFamily 1)
      rw [h1_eq]; exact htrH.1 1
  · have hx1 : (1 : ℝ) ≤ ‖x‖ := by norm_num at hx; linarith
    have hrpow : ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖x‖ :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one ‖x‖)
    have hnorm_le : ‖x‖ ≤ ∑ j : Fin 2, |x j| := by
      have hsq : ‖x‖ ^ 2 ≤ (∑ j : Fin 2, |x j|) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          fun j _ ↦ abs_nonneg (x j)
      nlinarith [norm_nonneg x, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (x j)]
    have hfr1 : Metric.infEDist x (frontier (sampleFlippedFamily 1)) = ENNReal.ofReal |x 1| := by
      have hopen : IsOpen (sampleFlippedFamily 1) := h1_eq ▸ htrH.1 1
      have hfr : frontier (sampleFlippedFamily 1) = {y : Euc 2 | y 1 = 0} := by
        have hcl : closure (sampleFlippedFamily 1) = {y : Euc 2 | 0 ≤ y 1} := by
          refine Subset.antisymm
            (closure_minimal (fun y hy ↦ by
                simp only [sampleFlippedFamily, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                  mem_halfSpace] at hy
                exact hy.le)
              (by rw [show {y : Euc 2 | 0 ≤ y 1} = (EuclideanSpace.proj 1) ⁻¹' Ici 0 from by
                      ext y; simp]
                  exact isClosed_Ici.preimage (EuclideanSpace.proj 1).continuous))
            fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦
              ⟨y + (ε / 2) • EuclideanSpace.single 1 1,
                by simp only [sampleFlippedFamily, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                     mem_halfSpace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                     PiLp.single_apply, ↓reduceIte, mul_one]
                   linarith [Set.mem_ofPred_eq.mp hy],
                by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
                     Real.norm_of_nonneg (by positivity),
                     show ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one]
                   linarith⟩
        ext y
        rw [frontier, Set.mem_sdiff, hopen.interior_eq, hcl, Set.mem_ofPred_eq]
        simp only [sampleFlippedFamily, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mem_halfSpace, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1,
          fun hy ↦ ⟨hy ▸ le_rfl, fun hlt ↦ lt_irrefl (0 : ℝ) (hy ▸ hlt)⟩⟩
      rw [hfr]
      refine le_antisymm ((Metric.infEDist_le_edist_of_mem (x := x)
          (y := x - (x 1) • EuclideanSpace.single 1 1) (by simp)).trans_eq ?_)
        (Metric.le_infEDist.mpr fun y hy ↦ ?_)
      · rw [edist_dist, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
          show ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one]
      · rw [edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal
          (by rw [show |x 1| = |(x - y) 1| by simp [Set.mem_ofPred_eq.mp hy]]
              exact PiLp.norm_apply_le (x - y) 1)
    rw [psiU_def, Fin.sum_univ_two, infEDist_frontier_flippedZero, hfr1]
    calc ENNReal.ofReal (‖x‖ ^ (1 / 2 : ℝ))
        ≤ ENNReal.ofReal (1 + ∑ j : Fin 2, |x j|) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 + (ENNReal.ofReal |x 0| + ENNReal.ofReal |x 1|) := by
          rw [Fin.sum_univ_two, ENNReal.ofReal_add zero_le_one (by positivity),
            ENNReal.ofReal_one, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]

private lemma sampleFlippedFamily_ne_halfSpaceFamily :
    sampleFlippedFamily ≠ halfSpaceFamily 2 := fun heq ↦ by
  have hpt : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ halfSpaceFamily 2 0 := by
    simp [mem_halfSpace]
  rw [← heq] at hpt
  simp [sampleFlippedFamily] at hpt
  linarith

private def flipZeroEquiv : Euc 2 ≃ₗᵢ[ℝ] Euc 2 where
  toFun x := WithLp.toLp 2 ![-(x 0), x 1]
  invFun x := WithLp.toLp 2 ![-(x 0), x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma intersectionNumber_sampleFlippedFamily :
    intersectionNumber sampleFlippedFamily = -1 := by
  let η := canonicalMollifier 2
  have hη := isRadialMollifier_canonicalMollifier 2
  have hrad := ((isRadialMollifier_iff η).mp hη).2.2.1
  have hmem (j : Fin 2) (u : Euc 2) :
      flipZeroEquiv u ∈ sampleFlippedFamily j ↔ u ∈ halfSpaceFamily 2 j := by
    fin_cases j
    · simp [sampleFlippedFamily, flipZeroEquiv, mem_halfSpace]
    · simp [sampleFlippedFamily, flipZeroEquiv, mem_halfSpace]
  have hind (j : Fin 2) (x : Euc 2) :
      smoothedIndicator η (sampleFlippedFamily j) x =
        smoothedIndicator η (halfSpaceFamily 2 j) (flipZeroEquiv x) := by
    classical
    rw [smoothedIndicator_def, smoothedIndicator_def, convolution_def, convolution_def]
    rw [← MeasurePreserving.integral_comp' (f := flipZeroEquiv.toHomeomorph.toMeasurableEquiv)
      flipZeroEquiv.measurePreserving
      (fun t : Euc 2 ↦ (ContinuousLinearMap.lsmul ℝ ℝ)
        ((sampleFlippedFamily j).indicator (fun _ ↦ (1 : ℝ)) t) (η (x - t)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hi : (sampleFlippedFamily j).indicator (fun _ ↦ (1 : ℝ)) (flipZeroEquiv u) =
        (halfSpaceFamily 2 j).indicator (fun _ ↦ (1 : ℝ)) u := by
      by_cases hu : u ∈ halfSpaceFamily 2 j
      · rw [Set.indicator_of_mem ((hmem j u).mpr hu), Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem (mt (hmem j u).mp hu), Set.indicator_of_notMem hu]
    have hnorm : ‖x - flipZeroEquiv u‖ = ‖flipZeroEquiv x - u‖ := by
      have hsub : x - flipZeroEquiv u = flipZeroEquiv (flipZeroEquiv x - u) := by
        ext i; fin_cases i <;> simp [flipZeroEquiv, add_comm]
      rw [hsub, flipZeroEquiv.norm_map]
    change (sampleFlippedFamily j).indicator (fun _ ↦ (1 : ℝ)) (flipZeroEquiv u) *
        η (x - flipZeroEquiv u) =
      (halfSpaceFamily 2 j).indicator (fun _ ↦ (1 : ℝ)) u * η (flipZeroEquiv x - u)
    rw [hi, hrad _ _ hnorm]
  have hmap : smoothedMap η sampleFlippedFamily =
      smoothedMap η (halfSpaceFamily 2) ∘ flipZeroEquiv := by
    ext x j
    exact (smoothedMap_apply η sampleFlippedFamily x j).trans
      ((hind j x).trans (smoothedMap_apply η (halfSpaceFamily 2) (flipZeroEquiv x) j).symm)
  have hUm : ∀ j, MeasurableSet (halfSpaceFamily 2 j) :=
    fun j ↦ (((isTransverse_iff (halfSpaceFamily 2)).mp
      (isTransverse_halfSpaceFamily 2)).1 j).measurableSet
  have hF_diff : Differentiable ℝ (smoothedMap η (halfSpaceFamily 2)) :=
    (contDiff_smoothedMap hη hUm).differentiable (by simp)
  let L : Euc 2 →L[ℝ] Euc 2 := flipZeroEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hdet_flip : LinearMap.det L.toLinearMap = -1 := by
    rw [linearMap_det_eq_matrix_det]
    let M : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, 0], ![0, 1]]
    have hM : (fun i j : Fin 2 ↦ (L (EuclideanSpace.single j 1) i : ℝ)) = M := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, L, flipZeroEquiv]
    rw [hM, Matrix.det_fin_two]
    simp [M]
  have hjac (x : Euc 2) :
      smoothedJacobian η sampleFlippedFamily x =
        -smoothedJacobian η (halfSpaceFamily 2) (flipZeroEquiv x) := by
    rw [smoothedJacobian_def, smoothedJacobian_def]
    have hfd : fderiv ℝ (smoothedMap η sampleFlippedFamily) x =
        (fderiv ℝ (smoothedMap η (halfSpaceFamily 2)) (flipZeroEquiv x)).comp L := by
      rw [hmap]
      exact ((hF_diff (flipZeroEquiv x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
    rw [hfd,
      show ((fderiv ℝ (smoothedMap η (halfSpaceFamily 2)) (flipZeroEquiv x)).comp L).toLinearMap =
        (fderiv ℝ (smoothedMap η (halfSpaceFamily 2))
          (flipZeroEquiv x)).toLinearMap.comp L.toLinearMap from rfl,
      LinearMap.det_comp, hdet_flip, mul_neg_one]
  rw [intersectionNumber_def, intersectionNumberWith_def,
    show (fun x ↦ smoothedJacobian η sampleFlippedFamily x) =
      fun x ↦ -smoothedJacobian η (halfSpaceFamily 2) (flipZeroEquiv x) from funext hjac,
    integral_neg]
  change -(∫ x : Euc 2,
      smoothedJacobian η (halfSpaceFamily 2)
        (flipZeroEquiv.toHomeomorph.toMeasurableEquiv x)) = -1
  rw [MeasurePreserving.integral_comp' (f := flipZeroEquiv.toHomeomorph.toMeasurableEquiv)
      flipZeroEquiv.measurePreserving (smoothedJacobian η (halfSpaceFamily 2)),
    ← intersectionNumberWith_def, ← intersectionNumber_def, intersectionNumber_halfSpaceFamily 2]

/-- **Joint non-vacuity**: the standing hypotheses of `thm:main` (`Even d`,
`IsShortRangeProjector P`, `IsTransverse U`) are jointly inhabited by an infinite-rank nontrivial
short-range projector `P ≠ 0, 1` on `LatticeHilbert 2 2` and a transverse family
`U ≠ halfSpaceFamily 2`, and the main factorization holds. -/
theorem nonvacuity_main_theorem :
    ∃ (P : LatticeHilbert 2 2 →L[ℂ] LatticeHilbert 2 2)
      (U : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      IsShortRangeProjector P ∧ P ≠ 0 ∧ P ≠ ContinuousLinearMap.id ℂ _ ∧
        (∀ x : Fin 2 → ℤ,
          P (lp.single 2 x (EuclideanSpace.single 0 (1 : ℂ))) =
            lp.single 2 x (EuclideanSpace.single 0 (1 : ℂ))) ∧
        IsTransverse U ∧ U ≠ halfSpaceFamily 2 ∧
        geometricKubo P U = (intersectionNumber U : ℂ) * geometricKubo P (halfSpaceFamily 2) :=
  ⟨sampleShortRangeProj, sampleFlippedFamily, isShortRangeProjector_sampleShortRangeProj,
    sampleShortRangeProj_ne_zero, sampleShortRangeProj_ne_id, sampleShortRangeProj_eig,
    isTransverse_sampleFlippedFamily, sampleFlippedFamily_ne_halfSpaceFamily,
    geometricKubo_eq_intersectionNumber_mul_halfSpace even_two
      isShortRangeProjector_sampleShortRangeProj isTransverse_sampleFlippedFamily⟩

/-- **Strict joint non-vacuity**: in addition to `nonvacuity_main_theorem`, the witness family
`U` has nontrivial intersection number `X_U = -1` (distinct from `0` and `X_H = 1`). -/
theorem nonvacuity_main_theorem_strict :
    ∃ (P : LatticeHilbert 2 2 →L[ℂ] LatticeHilbert 2 2)
      (U : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      IsShortRangeProjector P ∧ P ≠ 0 ∧ P ≠ ContinuousLinearMap.id ℂ _ ∧
        (∀ x : Fin 2 → ℤ,
          P (lp.single 2 x (EuclideanSpace.single 0 (1 : ℂ))) =
            lp.single 2 x (EuclideanSpace.single 0 (1 : ℂ))) ∧
        IsTransverse U ∧ U ≠ halfSpaceFamily 2 ∧ intersectionNumber U = -1 ∧
        geometricKubo P U = (intersectionNumber U : ℂ) * geometricKubo P (halfSpaceFamily 2) :=
  ⟨sampleShortRangeProj, sampleFlippedFamily, isShortRangeProjector_sampleShortRangeProj,
    sampleShortRangeProj_ne_zero, sampleShortRangeProj_ne_id, sampleShortRangeProj_eig,
    isTransverse_sampleFlippedFamily, sampleFlippedFamily_ne_halfSpaceFamily,
    intersectionNumber_sampleFlippedFamily,
    geometricKubo_eq_intersectionNumber_mul_halfSpace even_two
      isShortRangeProjector_sampleShortRangeProj isTransverse_sampleFlippedFamily⟩

end Papers.arxiv_2610_16208

end
