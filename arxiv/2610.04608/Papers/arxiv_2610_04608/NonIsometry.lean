module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Kumar Ray, "Unique operator space
   structures on a family of two dimensional Banach spaces", arXiv:2610.04608,
   https://arxiv.org/abs/2610.04608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04608.ArcSpace
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Isometry Results for $E_\theta$ and $F_\theta$

This module formalizes Section 4 of `arXiv:2610.04608`, proving that for $0 < \theta < \pi$, the
two-dimensional circular-arc space $E_\theta = \mathrm{span}_{\mathbb{C}}\{1, z\} \subset
C(K_\theta)$ is neither complex-linearly isometric to $\ell_1^2(\mathbb{C})$ nor to
$\ell_\infty^2(\mathbb{C})$, and that $E_\theta$ and $E_\varphi$ are complex-linearly
isometrically isomorphic if and only if $\theta = \varphi$. All results are proved unconditionally
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04608.exists_realLinearIsometry_ellOne_of_norm_add_eq`: real restriction
  lemma showing that if $X$ is a two-dimensional complex Banach space isometric to
  $\ell_1^2(\mathbb{C})$ and $\|x + y\| = \|x\| + \|y\|$ for $\mathbb{C}$-linearly independent
  $x, y \in X$, then $\mathrm{span}_{\mathbb{R}}\{x, y\}$ is real-linearly isometric to
  $\ell_1^2(\mathbb{R})$.
- `Papers.arxiv_2610_04608.isEmpty_arcRealSubspace_linearIsometryEquiv_ellOne` and
  `Papers.arxiv_2610_04608.isEmpty_arcComplexSubspace_linearIsometryEquiv_ellOne`: non-isometry of
  $F_\theta$ with $\ell_1^2(\mathbb{R})$ and of $E_\theta$ with $\ell_1^2(\mathbb{C})$ for
  $0 < \theta < \pi$.
- `Papers.arxiv_2610_04608.isEmpty_arcComplexSubspace_linearIsometryEquiv_ellInfty`: non-isometry
  of $E_\theta$ with $\ell_\infty^2(\mathbb{C})$ for $0 < \theta < \pi$.
- `Papers.arxiv_2610_04608.nonempty_arcComplexSubspace_linearIsometryEquiv_iff`: pairwise
  non-isometry classification $E_\theta \simeq_{\mathrm{isom}} E_\varphi \iff \theta = \varphi$
  for $0 < \theta, \varphi < \pi$.

## Source correspondence

Cites `arXiv:2610.04608`, Section 4 (`sec:nonisometry`):
- Lemma `lem:real-restriction`: `exists_realLinearIsometry_ellOne_of_norm_add_eq`.
- Corollary `cor:not-ell1`: `isEmpty_arcRealSubspace_linearIsometryEquiv_ellOne`,
  `isEmpty_arcComplexSubspace_linearIsometryEquiv_ellOne`.
- Proposition `prop:not-ellinfty`: `isEmpty_arcComplexSubspace_linearIsometryEquiv_ellInfty`.
- Proposition `prop:pairwise-nonisometric`: `nonempty_arcComplexSubspace_linearIsometryEquiv_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04608

/-! ### Real Restriction Lemma (`lem:real-restriction`) -/

private lemma exists_unit_phase_of_norm_add_eq {z w : ℂ} (h : ‖z + w‖ = ‖z‖ + ‖w‖) :
    ∃ (ω : ℂ) (r s : ℝ), ‖ω‖ = 1 ∧ 0 ≤ r ∧ 0 ≤ s ∧ z = (r : ℂ) * ω ∧ w = (s : ℂ) * ω := by
  by_cases hz : z = 0
  · subst hz
    by_cases hw : w = 0
    · subst hw
      exact ⟨1, 0, 0, by simp, le_rfl, le_rfl, by simp, by simp⟩
    · refine ⟨w / (‖w‖ : ℂ), 0, ‖w‖, ?_, le_rfl, norm_nonneg w, by simp, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          div_self (by positivity)]
      · have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
        field_simp [hnw]
  · by_cases hw : w = 0
    · subst hw
      refine ⟨z / (‖z‖ : ℂ), ‖z‖, 0, ?_, norm_nonneg z, le_rfl, ?_, by simp⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (by positivity)]
      · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        field_simp [hnz]
    · have hsq : ‖z + w‖ ^ 2 = (‖z‖ + ‖w‖) ^ 2 := by rw [h]
      have hre : (z * star w).re = ‖z‖ * ‖w‖ := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add] at hsq
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
        have hre_eq : (z * star w).re = (z * (starRingEnd ℂ) w).re := rfl
        linarith
      have him : (z * star w).im = 0 := by
        have hnsq : Complex.normSq (z * star w) = ‖z * star w‖ ^ 2 := Complex.normSq_eq_norm_sq _
        rw [Complex.normSq_apply, norm_mul, norm_star, hre] at hnsq
        nlinarith
      have hzw : z * star w = ((‖z‖ * ‖w‖ : ℝ) : ℂ) := by
        apply Complex.ext
        · simpa using hre
        · simpa using him
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      refine ⟨z / (‖z‖ : ℂ), ‖z‖, ‖w‖, ?_, norm_nonneg z, norm_nonneg w, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (by positivity)]
      · field_simp [hnz]
      · have hrel : (‖w‖ : ℂ) * z = (‖z‖ : ℂ) * w := by
          have hstar : star z * ((‖w‖ : ℂ) * z - (‖z‖ : ℂ) * w) = 0 := by
            have h1 : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have h2 : star z * w = ((‖z‖ * ‖w‖ : ℝ) : ℂ) := by
              have h3 := congrArg star hzw
              simpa [mul_comm] using h3
            calc star z * ((‖w‖ : ℂ) * z - (‖z‖ : ℂ) * w)
                = (‖w‖ : ℂ) * (star z * z) - (‖z‖ : ℂ) * (star z * w) := by ring
              _ = (‖w‖ : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
                    (‖z‖ : ℂ) * ((‖z‖ * ‖w‖ : ℝ) : ℂ) := by rw [h1, h2]
              _ = 0 := by push_cast; ring
          have hsz : star z ≠ 0 := star_ne_zero.mpr hz
          exact sub_eq_zero.mp ((mul_eq_zero.mp hstar).resolve_left hsz)
        rw [mul_div_assoc', hrel]
        field_simp [hnz]

/-- If `X` is a two-dimensional complex Banach space isometric to `ℓ₁²(ℂ)` and `x, y ∈ X` are
`ℂ`-linearly independent with `‖x + y‖ = ‖x‖ + ‖y‖`, then `span ℝ {x, y}` is real-linearly
isometric to `ℓ₁²(ℝ)`. -/
theorem exists_realLinearIsometry_ellOne_of_norm_add_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x y : X}
    (hli : LinearIndependent ℂ ![x, y]) (hnorm : ‖x + y‖ = ‖x‖ + ‖y‖)
    (hT : Nonempty (X ≃ₗᵢ[ℂ] PiLp 1 (fun _ : Fin 2 ↦ ℂ))) :
    Nonempty (Submodule.span ℝ ({x, y} : Set X) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  obtain ⟨T⟩ := hT
  let u : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := T x
  let v : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := T y
  have huv_norm : ‖u + v‖ = ‖u‖ + ‖v‖ := by
    have h1 : T (x + y) = u + v := map_add T x y
    calc ‖u + v‖ = ‖T (x + y)‖ := by rw [h1]
      _ = ‖x + y‖ := T.norm_map (x + y)
      _ = ‖x‖ + ‖y‖ := hnorm
      _ = ‖u‖ + ‖v‖ := by rw [T.norm_map x, T.norm_map y]
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at huv_norm
  have hle0 : ‖u 0 + v 0‖ ≤ ‖u 0‖ + ‖v 0‖ := norm_add_le _ _
  have hle1 : ‖u 1 + v 1‖ ≤ ‖u 1‖ + ‖v 1‖ := norm_add_le _ _
  have hcoord : ∀ j : Fin 2, ‖u j + v j‖ = ‖u j‖ + ‖v j‖ := by
    intro j
    fin_cases j
    · change ‖u 0 + v 0‖ = ‖u 0‖ + ‖v 0‖
      simp only [PiLp.add_apply] at huv_norm
      linarith
    · change ‖u 1 + v 1‖ = ‖u 1‖ + ‖v 1‖
      simp only [PiLp.add_apply] at huv_norm
      linarith
  choose ω r s hω_norm hr_nonneg hs_nonneg hu_eq hv_eq using
    fun j : Fin 2 ↦ exists_unit_phase_of_norm_add_eq (hcoord j)
  let D : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] PiLp 1 (fun _ : Fin 2 ↦ ℂ) :=
    { toFun := fun w ↦ WithLp.toLp 1 (fun j : Fin 2 ↦ star (ω j) * w j)
      map_add' := fun w₁ w₂ ↦ by
        ext j
        simp [mul_add]
      map_smul' := fun c w ↦ by
        ext j
        simp [mul_left_comm] }
  have hD_norm : ∀ w : PiLp 1 (fun _ : Fin 2 ↦ ℂ), ‖D w‖ = ‖w‖ := by
    intro w
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖star (ω j) * w j‖ = ‖w j‖
    rw [norm_mul, norm_star, hω_norm j, one_mul]
  let DT : X →ₗ[ℂ] PiLp 1 (fun _ : Fin 2 ↦ ℂ) := D.comp T.toLinearMap
  have hDT_norm : ∀ z : X, ‖DT z‖ = ‖z‖ := fun z ↦ by
    change ‖D (T z)‖ = ‖z‖
    rw [hD_norm, T.norm_map]
  have hDT_x : ∀ j : Fin 2, (DT x) j = (r j : ℂ) := by
    intro j
    change star (ω j) * u j = (r j : ℂ)
    rw [hu_eq j, ← mul_assoc, mul_comm (star (ω j)) (r j : ℂ), mul_assoc]
    have hmul : star (ω j) * ω j = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hω_norm j]
      norm_num
    rw [hmul, mul_one]
  have hDT_y : ∀ j : Fin 2, (DT y) j = (s j : ℂ) := by
    intro j
    change star (ω j) * v j = (s j : ℂ)
    rw [hv_eq j, ← mul_assoc, mul_comm (star (ω j)) (s j : ℂ), mul_assoc]
    have hmul : star (ω j) * ω j = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hω_norm j]
      norm_num
    rw [hmul, mul_one]
  let F := Submodule.span ℝ ({x, y} : Set X)
  have hDT_real : ∀ z : F, ∀ j : Fin 2, (DT (z : X)) j = (((DT (z : X)) j).re : ℂ) := by
    intro z j
    have hz : (z : X) ∈ Submodule.span ℝ ({x, y} : Set X) := z.2
    rw [Submodule.mem_span_pair] at hz
    rcases hz with ⟨a, b, hab⟩
    have hlin : DT (z : X) = (a : ℂ) • DT x + (b : ℂ) • DT y := by
      rw [← hab, map_add, ← Complex.coe_smul a x, ← Complex.coe_smul b y, map_smul, map_smul]
    rw [hlin]
    simp [hDT_x j, hDT_y j]
  let Φ : F →ₗ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
    { toFun := fun z ↦ WithLp.toLp 1 (fun j : Fin 2 ↦ ((DT (z : X)) j).re)
      map_add' := fun z₁ z₂ ↦ by
        ext j
        simp
      map_smul' := fun c z ↦ by
        ext j
        have hsm : DT ((c • z : F) : X) = (c : ℂ) • DT (z : X) := by
          change DT (c • (z : X)) = (c : ℂ) • DT (z : X)
          rw [← Complex.coe_smul c (z : X), map_smul]
        simp }
  have hΦ_norm : ∀ z : F, ‖Φ z‖ = ‖z‖ := by
    intro z
    rw [PiLp.norm_eq_of_L1]
    have hsum : ∑ j : Fin 2, ‖Φ z j‖ = ∑ j : Fin 2, ‖(DT (z : X)) j‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ‖(DT (z : X)) j‖ = ‖((DT (z : X)) j).re‖ := by
        conv_lhs => rw [hDT_real z j]
        rw [Complex.norm_real]
      exact hj.symm
    rw [hsum, ← PiLp.norm_eq_of_L1, hDT_norm (z : X)]
    rfl
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hn : ‖z‖ = 0 := by rw [← hΦ_norm z, hz, norm_zero]
    exact norm_eq_zero.mp hn
  let fx : F := ⟨x, Submodule.subset_span (by simp)⟩
  let fy : F := ⟨y, Submodule.subset_span (by simp)⟩
  have hli_F : LinearIndependent ℝ ![fx, fy] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : Fin 2, (c i : ℂ) • ![x, y] i = 0 := by
      have hcoe := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, Complex.real_smul, fx, fy] using hcoe
    have h0 := Fintype.linearIndependent_iff.mp hli (fun i ↦ (c i : ℂ)) hc'
    intro i
    exact Complex.ofReal_injective (h0 i)
  have hspan_F : Submodule.span ℝ (Set.range ![fx, fy]) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : (z : X) ∈ Submodule.span ℝ ({x, y} : Set X) := z.2
    rw [Submodule.mem_span_pair] at hz
    rcases hz with ⟨a, b, hab⟩
    have hz' : z = a • fx + b • fy := Subtype.ext hab.symm
    rw [hz']
    refine Submodule.add_mem _ (Submodule.smul_mem _ a ?_) (Submodule.smul_mem _ b ?_)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  let bF := Module.Basis.mk hli_F hspan_F.ge
  have : Module.Finite ℝ F := Module.Finite.of_basis bF
  have hfin_F : Module.finrank ℝ F = 2 := by
    rw [Module.finrank_eq_card_basis bF, Fintype.card_fin]
  have hfin_R2 : Module.finrank ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hker_fin : Module.finrank ℝ (LinearMap.ker Φ) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hΦ_inj, finrank_bot]
  have hrange_fin : Module.finrank ℝ (LinearMap.range Φ) =
      Module.finrank ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    omega
  have htop_range : LinearMap.range Φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrange_fin
  have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp htop_range
  let e : F ≃ₗ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  refine ⟨LinearIsometryEquiv.ofBounds e (fun z ↦ (hΦ_norm z).le) (fun w ↦ ?_)⟩
  have hw := hΦ_norm (e.symm w)
  have hew : Φ (e.symm w) = w := e.apply_symm_apply w
  rw [hew] at hw
  exact hw.ge

/-! ### Non-Isometry with $\ell_1^2$ (`cor:not-ell1`) -/

private def arcTestPoly (θ t : ℝ) : ℝ :=
  1 + t ^ 2 - 2 * Real.cos θ * t

private lemma arcTestPoly_pos {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (t : ℝ) :
    0 < arcTestPoly θ t := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hid : arcTestPoly θ t = (t - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    unfold arcTestPoly
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linarith [show (t - Real.cos θ) ^ 2 = t ^ 2 - 2 * Real.cos θ * t + Real.cos θ ^ 2 by ring]
  rw [hid]
  positivity

private def arcTestNorm (θ t : ℝ) : ℝ :=
  Real.sqrt (arcTestPoly θ t)

private lemma hasDerivAt_arcTestNorm {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (t : ℝ) :
    HasDerivAt (arcTestNorm θ) ((t - Real.cos θ) / arcTestNorm θ t) t := by
  have hpoly : HasDerivAt (arcTestPoly θ) (2 * t - 2 * Real.cos θ) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_add 1).sub ((hasDerivAt_id t).const_mul (2 * Real.cos θ))
    have hfun : ((fun x : ℝ ↦ 1 + x ^ 2) - fun y : ℝ ↦ 2 * Real.cos θ * id y) =
        arcTestPoly θ := by
      ext s
      simp [arcTestPoly]
    rw [hfun] at h1
    convert h1 using 1
    ring
  have hpos := arcTestPoly_pos hθ0 hθπ t
  have hrpow := hpoly.rpow_const (p := (1 : ℝ) / 2) (Or.inl hpos.ne')
  have hfun : (fun s ↦ arcTestPoly θ s ^ ((1 : ℝ) / 2)) = arcTestNorm θ := by
    ext s
    exact (Real.sqrt_eq_rpow _).symm
  rw [hfun] at hrpow
  convert hrpow using 1
  have hsub : arcTestPoly θ t ^ ((1 : ℝ) / 2 - 1) = (arcTestNorm θ t)⁻¹ := by
    rw [Real.rpow_sub_one hpos.ne', ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hne : arcTestNorm θ t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : arcTestNorm θ t * arcTestNorm θ t = arcTestPoly θ t := Real.mul_self_sqrt hpos.le
    unfold arcTestNorm at hne hsq ⊢
    field_simp [hne]
    linarith
  rw [hsub]
  have hne : arcTestNorm θ t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma deriv2_arcTestNorm_pos {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (t : ℝ) :
    0 < (deriv^[2] (arcTestNorm θ)) t := by
  have hderiv1 : deriv (arcTestNorm θ) = fun s ↦ (s - Real.cos θ) / arcTestNorm θ s := by
    ext s
    exact (hasDerivAt_arcTestNorm hθ0 hθπ s).deriv
  have hpos := arcTestPoly_pos hθ0 hθπ t
  have hnorm_pos : 0 < arcTestNorm θ t := Real.sqrt_pos.mpr hpos
  have hne : arcTestNorm θ t ≠ 0 := hnorm_pos.ne'
  have hnum : HasDerivAt (fun s ↦ s - Real.cos θ) 1 t := (hasDerivAt_id t).sub_const _
  have hden := hasDerivAt_arcTestNorm hθ0 hθπ t
  have hdiv := hnum.div hden hne
  have hderiv2 : (deriv^[2] (arcTestNorm θ)) t =
      (1 * arcTestNorm θ t - (t - Real.cos θ) * ((t - Real.cos θ) / arcTestNorm θ t)) /
        arcTestNorm θ t ^ 2 := by
    change deriv (deriv (arcTestNorm θ)) t = _
    rw [hderiv1]
    exact hdiv.deriv
  rw [hderiv2]
  have hsq : arcTestNorm θ t ^ 2 = arcTestPoly θ t := Real.sq_sqrt hpos.le
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hnum_eq :
      1 * arcTestNorm θ t - (t - Real.cos θ) * ((t - Real.cos θ) / arcTestNorm θ t) =
        Real.sin θ ^ 2 / arcTestNorm θ t := by
    field_simp [hne]
    rw [hsq]
    unfold arcTestPoly
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [hnum_eq]
  positivity

private lemma strictConvexOn_arcTestNorm {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    StrictConvexOn ℝ (Set.Ioi 0) (arcTestNorm θ) := by
  have hcont : Continuous (arcTestNorm θ) := by
    unfold arcTestNorm arcTestPoly
    fun_prop
  exact strictConvexOn_of_deriv2_pos (convex_Ioi 0) hcont.continuousOn
    (fun t _ ↦ deriv2_arcTestNorm_pos hθ0 hθπ t)

private lemma exists_affine_abs_linear {r s : ℝ} :
    ∃ a b : ℝ, ∀ t : ℝ, |r / s| < t → |r - t * s| = a * t + b := by
  by_cases hs0 : s = 0
  · refine ⟨0, |r|, fun t _ ↦ ?_⟩
    simp [hs0]
  · rcases lt_trichotomy s 0 with hneg | hzero | hpos
    · refine ⟨-s, r, fun t ht ↦ ?_⟩
      have hts : |r| < -t * s := by
        have h1 : |r / s| * (-s) < t * (-s) := mul_lt_mul_of_pos_right ht (neg_pos.mpr hneg)
        rw [abs_div, abs_of_neg hneg, div_mul_cancel₀ _ (neg_ne_zero.mpr hneg.ne)] at h1
        linarith
      have hnonneg : 0 ≤ r - t * s := by
        have := neg_abs_le r
        linarith
      rw [abs_of_nonneg hnonneg]
      ring
    · exact absurd hzero hs0
    · refine ⟨s, -r, fun t ht ↦ ?_⟩
      have hts : |r| < t * s := by
        have h1 : |r / s| * s < t * s := mul_lt_mul_of_pos_right ht hpos
        rw [abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne'] at h1
        exact h1
      have hneg' : r - t * s < 0 := by
        have := le_abs_self r
        linarith
      rw [abs_of_neg hneg']
      ring

/-- For `0 < θ < π`, the real two-dimensional subspace `F_θ = span ℝ {1, z} ≤ E_θ` is not
real-linearly isometric to `ℓ₁²(ℝ)`. -/
theorem isEmpty_arcRealSubspace_linearIsometryEquiv_ellOne
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    IsEmpty (arcRealSubspace θ ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  refine ⟨fun V ↦ ?_⟩
  let v₀ : arcRealSubspace θ := ⟨arcOne θ, Submodule.subset_span (by simp)⟩
  let v₁ : arcRealSubspace θ := ⟨arcZ θ, Submodule.subset_span (by simp)⟩
  let r₀ := (V v₀) 0
  let r₁ := (V v₀) 1
  let s₀ := (V v₁) 0
  let s₁ := (V v₁) 1
  have hnorm_eq : ∀ t : ℝ, 0 ≤ t → arcTestNorm θ t = |r₀ - t * s₀| + |r₁ - t * s₁| := by
    intro t ht
    have hsq1 : ‖v₀ - t • v₁‖ ^ 2 = arcTestPoly θ t := by
      have hcoe : ((v₀ - t • v₁ : arcRealSubspace θ) : arcComplexSubspace θ) =
          arcOne θ - (t : ℂ) • arcZ θ := by
        simp [v₀, v₁]
      change ‖((v₀ - t • v₁ : arcRealSubspace θ) : arcComplexSubspace θ)‖ ^ 2 = _
      rw [hcoe]
      exact norm_one_sub_smul_arcZ_sq hθ0 hθπ ht
    have hq : arcTestNorm θ t = ‖v₀ - t • v₁‖ := by
      unfold arcTestNorm
      rw [← hsq1, Real.sqrt_sq (norm_nonneg (v₀ - t • v₁))]
    rw [hq, ← V.norm_map, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [r₀, r₁, s₀, s₁, Real.norm_eq_abs, map_sub, map_smul]
  obtain ⟨a₀, b₀, ha₀⟩ := exists_affine_abs_linear (r := r₀) (s := s₀)
  obtain ⟨a₁, b₁, ha₁⟩ := exists_affine_abs_linear (r := r₁) (s := s₁)
  let M : ℝ := 1 + |r₀ / s₀| + |r₁ / s₁|
  have hM0 : 0 < M := by positivity
  have haff : ∀ t : ℝ, M < t → arcTestNorm θ t = (a₀ + a₁) * t + (b₀ + b₁) := by
    intro t ht
    have ht0 : 0 ≤ t := (hM0.trans ht).le
    have h1 : |r₀ / s₀| < t := by linarith [abs_nonneg (r₁ / s₁)]
    have h2 : |r₁ / s₁| < t := by linarith [abs_nonneg (r₀ / s₀)]
    rw [hnorm_eq t ht0, ha₀ t h1, ha₁ t h2]
    ring
  have hsc := strictConvexOn_arcTestNorm hθ0 hθπ
  have ht₁ : M + 1 ∈ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
  have ht₂ : M + 2 ∈ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
  have hne : M + 1 ≠ M + 2 := by linarith
  have hstrict := hsc.2 ht₁ ht₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (M + 1) + (1 / 2 : ℝ) • (M + 2) = M + 3 / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hmid, haff (M + 3 / 2) (by linarith), haff (M + 1) (by linarith),
    haff (M + 2) (by linarith)] at hstrict
  simp only [smul_eq_mul] at hstrict
  linarith

/-- For `0 < θ < π`, the complex two-dimensional subspace `E_θ = span ℂ {1, z} ≤ C(K_θ)` is not
complex-linearly isometric to `ℓ₁²(ℂ)`. -/
theorem isEmpty_arcComplexSubspace_linearIsometryEquiv_ellOne
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    IsEmpty (arcComplexSubspace θ ≃ₗᵢ[ℂ] PiLp 1 (fun _ : Fin 2 ↦ ℂ)) := by
  refine ⟨fun T ↦ ?_⟩
  have hnorm : ‖arcOne θ + arcZ θ‖ = ‖arcOne θ‖ + ‖arcZ θ‖ := by
    rw [norm_arcOne_add_arcZ hθ0.le, norm_arcOne hθ0.le, norm_arcZ hθ0.le]
    norm_num
  obtain ⟨V⟩ := exists_realLinearIsometry_ellOne_of_norm_add_eq
    (linearIndependent_arcOne_arcZ hθ0) hnorm ⟨T⟩
  exact (isEmpty_arcRealSubspace_linearIsometryEquiv_ellOne hθ0 hθπ).false V

/-! ### Non-Isometry with $\ell_\infty^2$ (`prop:not-ellinfty`) -/

private lemma eq_mul_of_norm_add_star_mul_eq_two {a b ζ : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hζ : ‖ζ‖ = 1) (h : ‖a + star ζ * b‖ = 2) :
    ‖a‖ = 1 ∧ b = ζ * a := by
  set w : ℂ := star ζ * b
  have hw_le : ‖w‖ ≤ 1 := by
    rw [norm_mul, norm_star, hζ, one_mul]
    exact hb
  have haw_le : ‖a + w‖ ≤ ‖a‖ + ‖w‖ := norm_add_le a w
  have ha1 : ‖a‖ = 1 := by linarith
  have hw1 : ‖w‖ = 1 := by linarith
  have hpar : ‖a + w‖ ^ 2 + ‖a - w‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_sub]
    ring
  rw [h, ha1, hw1] at hpar
  have hdiff0 : ‖a - w‖ = 0 := by nlinarith [norm_nonneg (a - w)]
  have hwa : w = a := (sub_eq_zero.mp (norm_eq_zero.mp hdiff0)).symm
  refine ⟨ha1, ?_⟩
  have hmul : ζ * star ζ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  calc b = (ζ * star ζ) * b := by rw [hmul, one_mul]
    _ = ζ * w := by simp [w, mul_assoc]
    _ = ζ * a := by rw [hwa]

/-- For `0 < θ < π`, the complex two-dimensional subspace `E_θ = span ℂ {1, z} ≤ C(K_θ)` is not
complex-linearly isometric to `ℓ∞²(ℂ)`. -/
theorem isEmpty_arcComplexSubspace_linearIsometryEquiv_ellInfty
    {θ : ℝ} (hθ0 : 0 < θ) (_hθπ : θ < Real.pi) :
    IsEmpty (arcComplexSubspace θ ≃ₗᵢ[ℂ] PiLp ⊤ (fun _ : Fin 2 ↦ ℂ)) := by
  refine ⟨fun T ↦ ?_⟩
  let u : PiLp ⊤ (fun _ : Fin 2 ↦ ℂ) := T (arcOne θ)
  let v : PiLp ⊤ (fun _ : Fin 2 ↦ ℂ) := T (arcZ θ)
  have hu_le : ∀ j : Fin 2, ‖u j‖ ≤ 1 := fun j ↦ by
    calc ‖u j‖ ≤ ‖u‖ := PiLp.norm_apply_le u j
      _ = ‖arcOne θ‖ := T.norm_map _
      _ = 1 := norm_arcOne hθ0.le
  have hv_le : ∀ j : Fin 2, ‖v j‖ ≤ 1 := fun j ↦ by
    calc ‖v j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
      _ = ‖arcZ θ‖ := T.norm_map _
      _ = 1 := norm_arcZ hθ0.le
  have hex : ∀ ζ : arcSet θ, ∃ j : Fin 2, ‖u j‖ = 1 ∧ v j = (ζ : ℂ) * u j := by
    intro ζ
    have hnorm2 : ‖u + star (ζ : ℂ) • v‖ = 2 := by
      have hmap : T (arcOne θ + star (ζ : ℂ) • arcZ θ) = u + star (ζ : ℂ) • v := by
        rw [map_add, map_smul]
      rw [← hmap, T.norm_map, norm_arcOne_add_star_smul_arcZ hθ0.le ζ]
    rw [PiLp.norm_eq_ciSup] at hnorm2
    have hle0 : ‖(u + star (ζ : ℂ) • v) 0‖ ≤ 2 := by
      calc ‖(u + star (ζ : ℂ) • v) 0‖
          ≤ ‖u 0‖ + ‖star (ζ : ℂ) * v 0‖ := norm_add_le _ _
        _ = ‖u 0‖ + ‖(ζ : ℂ)‖ * ‖v 0‖ := by rw [norm_mul, norm_star]
        _ ≤ 1 + 1 * 1 := by
          gcongr
          · exact hu_le 0
          · exact (norm_eq_one_of_mem_arcSet ζ.2).le
          · exact hv_le 0
        _ = 2 := by norm_num
    have hle1 : ‖(u + star (ζ : ℂ) • v) 1‖ ≤ 2 := by
      calc ‖(u + star (ζ : ℂ) • v) 1‖
          ≤ ‖u 1‖ + ‖star (ζ : ℂ) * v 1‖ := norm_add_le _ _
        _ = ‖u 1‖ + ‖(ζ : ℂ)‖ * ‖v 1‖ := by rw [norm_mul, norm_star]
        _ ≤ 1 + 1 * 1 := by
          gcongr
          · exact hu_le 1
          · exact (norm_eq_one_of_mem_arcSet ζ.2).le
          · exact hv_le 1
        _ = 2 := by norm_num
    have hmax : max ‖(u + star (ζ : ℂ) • v) 0‖ ‖(u + star (ζ : ℂ) • v) 1‖ = 2 := by
      refine le_antisymm (max_le hle0 hle1) ?_
      rw [← hnorm2]
      refine ciSup_le fun j ↦ ?_
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    rcases le_max_iff.mp hmax.ge with h0 | h1
    · refine ⟨0, eq_mul_of_norm_add_star_mul_eq_two (hu_le 0) (hv_le 0)
        (norm_eq_one_of_mem_arcSet ζ.2) (le_antisymm hle0 h0)⟩
    · refine ⟨1, eq_mul_of_norm_add_star_mul_eq_two (hu_le 1) (hv_le 1)
        (norm_eq_one_of_mem_arcSet ζ.2) (le_antisymm hle1 h1)⟩
  choose f hf_norm hf_eq using hex
  have hf_inj : Function.Injective f := by
    intro ζ₁ ζ₂ hfeq
    have h1 := hf_eq ζ₁
    have h2 := hf_eq ζ₂
    rw [hfeq] at h1
    have hmul : (ζ₁ : ℂ) * u (f ζ₂) = (ζ₂ : ℂ) * u (f ζ₂) := h1.symm.trans h2
    have hne : u (f ζ₂) ≠ 0 := norm_ne_zero_iff.mp (by rw [hf_norm ζ₂]; exact one_ne_zero)
    exact Subtype.ext (mul_right_cancel₀ hne hmul)
  have hfin : Finite (arcSet θ) := Finite.of_injective f hf_inj
  have hinf : Infinite (arcSet θ) := (infinite_arcSet hθ0).to_subtype
  exact not_finite (arcSet θ)

/-! ### Pairwise Non-Isometry of $E_\theta$ (`prop:pairwise-nonisometric`) -/

private lemma mul_star_eq_zero_of_infinite_unit_circle {a b : ℂ} {S : Set ℂ}
    (hS : S.Infinite) (hmem : ∀ η ∈ S, ‖η‖ = 1 ∧ ‖a + b * η‖ = 1) :
    a * star b = 0 := by
  by_contra hw
  set w : ℂ := a * star b
  let r₀ : ℝ := (1 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2
  have hre_eq : ∀ η ∈ S, (w * star η).re = r₀ := by
    intro η hη
    obtain ⟨hη1, hab1⟩ := hmem η hη
    have hsq : ‖a + b * η‖ ^ 2 = 1 := by rw [hab1, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, hη1, mul_one] at hsq
    have hconj : a * (starRingEnd ℂ) (b * η) = w * star η := by
      change a * star (b * η) = (a * star b) * star η
      rw [star_mul, mul_comm (star η) (star b), mul_assoc]
    rw [hconj] at hsq
    change (w * star η).re = (1 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2
    linarith
  have him_sq : ∀ η ∈ S, (w * star η).im ^ 2 = ‖w‖ ^ 2 - r₀ ^ 2 := by
    intro η hη
    obtain ⟨hη1, _⟩ := hmem η hη
    have hnsq : Complex.normSq (w * star η) = ‖w * star η‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [Complex.normSq_apply, norm_mul, norm_star, hη1, mul_one, hre_eq η hη] at hnsq
    linarith
  let φ_map : S → Bool := fun η ↦ decide (0 ≤ (w * star (η : ℂ)).im)
  have hφ_inj : Function.Injective φ_map := by
    intro η₁ η₂ heq
    have him1 := him_sq η₁.1 η₁.2
    have him2 := him_sq η₂.1 η₂.2
    have hdiff : ((w * star (η₁ : ℂ)).im - (w * star (η₂ : ℂ)).im) *
        ((w * star (η₁ : ℂ)).im + (w * star (η₂ : ℂ)).im) = 0 := by
      linarith
    have him_eq : (w * star (η₁ : ℂ)).im = (w * star (η₂ : ℂ)).im := by
      rcases mul_eq_zero.mp hdiff with hsub | hadd
      · exact sub_eq_zero.mp hsub
      · by_cases h0 : (w * star (η₁ : ℂ)).im = 0
        · linarith
        · have hsign : (0 ≤ (w * star (η₁ : ℂ)).im) ↔ (0 ≤ (w * star (η₂ : ℂ)).im) := by
            simpa [φ_map] using heq
          rcases lt_or_gt_of_ne h0 with hlt | hgt
          · have h2 : ¬ (0 ≤ (w * star (η₂ : ℂ)).im) :=
              fun h ↦ absurd (hsign.mpr h) (not_le.mpr hlt)
            linarith
          · have h2 : 0 ≤ (w * star (η₂ : ℂ)).im := hsign.mp hgt.le
            linarith
    have hz_eq : w * star (η₁ : ℂ) = w * star (η₂ : ℂ) := by
      apply Complex.ext
      · rw [hre_eq η₁.1 η₁.2, hre_eq η₂.1 η₂.2]
      · exact him_eq
    have hstar_eq : star (η₁ : ℂ) = star (η₂ : ℂ) := mul_left_cancel₀ hw hz_eq
    exact Subtype.ext (star_injective hstar_eq)
  have hfin : Finite S := Finite.of_injective φ_map hφ_inj
  have hinf : Infinite S := hS.to_subtype
  exact not_finite S

private lemma angle_shift_le_of_arc_eq {θ φ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hφ0 : 0 < φ) (hφπ : φ < Real.pi) {ω : ℂ} (hω : ‖ω‖ = 1)
    (heq : ∀ ζ : ℂ, ‖ζ‖ = 1 → (Real.cos θ ≤ ζ.re ↔ Real.cos φ ≤ (star ω * ζ).re)) :
    θ ≤ φ := by
  let α : ℝ := Complex.arg ω
  have hα_mem : α ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc ω
  have hω_exp : Complex.exp ((α : ℂ) * Complex.I) = ω := by
    have h := Complex.norm_mul_exp_arg_mul_I ω
    rwa [hω, Complex.ofReal_one, one_mul] at h
  have hstar_mul_exp : ∀ s : ℝ,
      (star ω * Complex.exp ((s : ℂ) * Complex.I)).re = Real.cos (s - α) := by
    intro s
    have h1 : star ω = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
      rw [← hω_exp, RCLike.star_def, ← Complex.exp_conj]
      simp [map_mul]
    rw [h1, ← Complex.exp_add]
    have harg : (((-α : ℝ) : ℂ) * Complex.I + (s : ℂ) * Complex.I) =
        (((s - α : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hα_le_φ : |α| ≤ φ := by
    have h1 : Real.cos θ ≤ (1 : ℂ).re := by
      simpa using (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0).le
    have h2 : Real.cos φ ≤ (star ω * 1).re := (heq 1 norm_one).mp h1
    have h3 : (star ω * 1).re = Real.cos |α| := by
      have h0 := hstar_mul_exp 0
      simpa [Real.cos_abs] using h0
    rw [h3] at h2
    by_contra hgt
    push Not at hgt
    have habs_le : |α| ≤ Real.pi := abs_le.mpr ⟨hα_mem.1.le, hα_mem.2⟩
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le habs_le hgt
    linarith
  have hsum_le_pi : θ + |α| ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    by_cases hα0 : 0 ≤ α
    · rw [abs_of_nonneg hα0] at hgt
      let ζ := Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I)
      have hζ1 : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hζ_re : Real.cos θ ≤ ζ.re := by
        rw [Complex.exp_ofReal_mul_I_re]
        have habs : |α - Real.pi| ≤ θ := by
          rw [abs_of_nonpos (by linarith [hα_mem.2])]
          linarith
        rw [← Real.cos_abs (α - Real.pi)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθπ.le habs
      have hφ_le := (heq ζ hζ1).mp hζ_re
      rw [hstar_mul_exp (α - Real.pi)] at hφ_le
      have hcos_neg_pi : Real.cos (α - Real.pi - α) = -1 := by
        have : α - Real.pi - α = -Real.pi := by ring
        rw [this, Real.cos_neg, Real.cos_pi]
      rw [hcos_neg_pi] at hφ_le
      have hcos_gt : -1 < Real.cos φ := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le le_rfl hφπ
      linarith
    · push Not at hα0
      rw [abs_of_neg hα0] at hgt
      let ζ := Complex.exp (((Real.pi + α : ℝ) : ℂ) * Complex.I)
      have hζ1 : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hζ_re : Real.cos θ ≤ ζ.re := by
        rw [Complex.exp_ofReal_mul_I_re]
        have habs : |Real.pi + α| ≤ θ := by
          rw [abs_of_pos (by linarith [hα_mem.1])]
          linarith
        rw [← Real.cos_abs (Real.pi + α)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθπ.le habs
      have hφ_le := (heq ζ hζ1).mp hζ_re
      rw [hstar_mul_exp (Real.pi + α)] at hφ_le
      have hcos_pi : Real.cos (Real.pi + α - α) = -1 := by
        have : Real.pi + α - α = Real.pi := by ring
        rw [this, Real.cos_pi]
      rw [hcos_pi] at hφ_le
      have hcos_gt : -1 < Real.cos φ := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le le_rfl hφπ
      linarith
  have hcos_le : Real.cos φ ≤ Real.cos (θ + |α|) := by
    by_cases hα0 : 0 ≤ α
    · rw [abs_of_nonneg hα0]
      let ζ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
      have hζ1 : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hζ_re : Real.cos θ ≤ ζ.re := by
        rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hφ_le := (heq ζ hζ1).mp hζ_re
      rw [hstar_mul_exp (-θ)] at hφ_le
      have hcos_eq : Real.cos (-θ - α) = Real.cos (θ + α) := by
        rw [← Real.cos_neg]
        congr 1
        ring
      rwa [hcos_eq] at hφ_le
    · push Not at hα0
      rw [abs_of_neg hα0]
      let ζ := Complex.exp ((θ : ℂ) * Complex.I)
      have hζ1 : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hζ_re : Real.cos θ ≤ ζ.re := by rw [Complex.exp_ofReal_mul_I_re]
      have hφ_le := (heq ζ hζ1).mp hζ_re
      rw [hstar_mul_exp θ] at hφ_le
      have hcos_eq : Real.cos (θ - α) = Real.cos (θ + -α) := by
        congr 1
      rwa [hcos_eq] at hφ_le
  have hθ_abs_le_φ : θ + |α| ≤ φ := by
    by_contra hgt
    push Not at hgt
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le hsum_le_pi hgt
    linarith
  linarith [abs_nonneg α]

/-- For `0 < θ, φ < π`, the complex Banach spaces `E_θ` and `E_φ` are complex-linearly
isometrically isomorphic if and only if `θ = φ`. -/
theorem nonempty_arcComplexSubspace_linearIsometryEquiv_iff
    {θ φ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    Nonempty (arcComplexSubspace θ ≃ₗᵢ[ℂ] arcComplexSubspace φ) ↔ θ = φ := by
  refine ⟨fun ⟨T⟩ ↦ ?_, fun h ↦ h ▸ ⟨LinearIsometryEquiv.refl ℂ _⟩⟩
  have : Nonempty (arcSet θ) := nonempty_arcSet hθ0.le
  have : Nonempty (arcSet φ) := nonempty_arcSet hφ0.le
  let f : arcComplexSubspace φ := T (arcOne θ)
  let g : arcComplexSubspace φ := T (arcZ θ)
  obtain ⟨a, b, hf_eq⟩ := exists_eq_smul_arcOne_add_smul_arcZ f
  obtain ⟨c, d, hg_eq⟩ := exists_eq_smul_arcOne_add_smul_arcZ g
  have hf_norm : ‖f‖ = 1 := (T.norm_map (arcOne θ)).trans (norm_arcOne hθ0.le)
  have hg_norm : ‖g‖ = 1 := (T.norm_map (arcZ θ)).trans (norm_arcZ hθ0.le)
  have hf_val : ∀ η : arcSet φ, (f : C(arcSet φ, ℂ)) η = a + b * (η : ℂ) := by
    intro η
    simp [hf_eq]
  have hg_val : ∀ η : arcSet φ, (g : C(arcSet φ, ℂ)) η = c + d * (η : ℂ) := by
    intro η
    simp [hg_eq]
  have hf_le : ∀ η : arcSet φ, ‖a + b * (η : ℂ)‖ ≤ 1 := fun η ↦ by
    rw [← hf_val η, ← hf_norm]
    exact ContinuousMap.norm_coe_le_norm _ η
  have hg_le : ∀ η : arcSet φ, ‖c + d * (η : ℂ)‖ ≤ 1 := fun η ↦ by
    rw [← hg_val η, ← hg_norm]
    exact ContinuousMap.norm_coe_le_norm _ η
  have hex_η : ∀ ζ : arcSet θ,
      ∃ η ∈ arcSet φ, ‖a + b * η‖ = 1 ∧ ‖c + d * η‖ = 1 ∧ c + d * η = (ζ : ℂ) * (a + b * η) := by
    intro ζ
    let hφ_el : arcComplexSubspace φ := f + star (ζ : ℂ) • g
    have hh_norm : ‖hφ_el‖ = 2 := by
      have hmap : T (arcOne θ + star (ζ : ℂ) • arcZ θ) = hφ_el := by
        dsimp [hφ_el, f, g]
        rw [map_add, map_smul]
      rw [← hmap, T.norm_map, norm_arcOne_add_star_smul_arcZ hθ0.le ζ]
    obtain ⟨η₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp (hφ_el : C(arcSet φ, ℂ)).continuous).continuousOn
    have hat : ‖(hφ_el : C(arcSet φ, ℂ)) η₀‖ = 2 := by
      refine le_antisymm ?_ ?_
      · rw [← hh_norm]
        exact ContinuousMap.norm_coe_le_norm _ η₀
      · rw [← hh_norm]
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun η ↦ hmax (Set.mem_univ η)
    have hval0 : (hφ_el : C(arcSet φ, ℂ)) η₀ =
        (a + b * (η₀ : ℂ)) + star (ζ : ℂ) * (c + d * (η₀ : ℂ)) := by
      change (f : C(arcSet φ, ℂ)) η₀ + star (ζ : ℂ) * (g : C(arcSet φ, ℂ)) η₀ = _
      rw [hf_val η₀, hg_val η₀]
    rw [hval0] at hat
    obtain ⟨ha1, hceq⟩ := eq_mul_of_norm_add_star_mul_eq_two (hf_le η₀) (hg_le η₀)
      (norm_eq_one_of_mem_arcSet ζ.2) hat
    have hc1 : ‖c + d * (η₀ : ℂ)‖ = 1 := by
      rw [hceq, norm_mul, norm_eq_one_of_mem_arcSet ζ.2, ha1, mul_one]
    exact ⟨(η₀ : ℂ), η₀.2, ha1, hc1, hceq⟩
  let S : Set ℂ := { η ∈ arcSet φ | ‖a + b * η‖ = 1 ∧ ‖c + d * η‖ = 1 }
  have hS_inf : S.Infinite := by
    let q : ℂ → ℂ := fun η ↦ (c + d * η) / (a + b * η)
    have hsub : arcSet θ ⊆ q '' S := by
      intro ζ hζ
      obtain ⟨η, hη, ha1, hc1, hceq⟩ := hex_η ⟨ζ, hζ⟩
      refine ⟨η, ⟨hη, ha1, hc1⟩, ?_⟩
      have hne : a + b * η ≠ 0 := norm_ne_zero_iff.mp (by rw [ha1]; exact one_ne_zero)
      dsimp [q]
      rw [hceq]
      field_simp [hne]
    exact ((infinite_arcSet hθ0).mono hsub).of_image q
  have hab0 : a * star b = 0 := mul_star_eq_zero_of_infinite_unit_circle hS_inf
    fun η hη ↦ ⟨norm_eq_one_of_mem_arcSet hη.1, hη.2.1⟩
  have hcd0 : c * star d = 0 := mul_star_eq_zero_of_infinite_unit_circle hS_inf
    fun η hη ↦ ⟨norm_eq_one_of_mem_arcSet hη.1, hη.2.2⟩
  have hfg_li : LinearIndependent ℂ ![f, g] := by
    have hmap : (![f, g] : Fin 2 → arcComplexSubspace φ) = T.toLinearMap ∘ ![arcOne θ, arcZ θ] := by
      ext i
      fin_cases i <;> rfl
    rw [hmap]
    exact (linearIndependent_arcOne_arcZ hθ0).map' T.toLinearMap T.ker
  have ha_or_b : a = 0 ∨ b = 0 := by
    rcases mul_eq_zero.mp hab0 with ha | hb
    · exact Or.inl ha
    · exact Or.inr (star_eq_zero.mp hb)
  have hc_or_d : c = 0 ∨ d = 0 := by
    rcases mul_eq_zero.mp hcd0 with hc | hd
    · exact Or.inl hc
    · exact Or.inr (star_eq_zero.mp hd)
  have hnot_bd : ¬ (b = 0 ∧ d = 0) := by
    rintro ⟨hb0, hd0⟩
    have hdep := Fintype.linearIndependent_iff.mp hfg_li ![c, -a] (by
      simp [Fin.sum_univ_two, hf_eq, hg_eq, hb0, hd0]
      module)
    have hc0 : c = 0 := hdep 0
    have ha0 : a = 0 := neg_eq_zero.mp (hdep 1)
    have hf0 : f = 0 := by simp [hf_eq, ha0, hb0]
    rw [hf0, norm_zero] at hf_norm
    exact zero_ne_one hf_norm
  have hnot_ac : ¬ (a = 0 ∧ c = 0) := by
    rintro ⟨ha0, hc0⟩
    have hdep := Fintype.linearIndependent_iff.mp hfg_li ![d, -b] (by
      simp [Fin.sum_univ_two, hf_eq, hg_eq, ha0, hc0]
      module)
    have hd0 : d = 0 := hdep 0
    have hb0 : b = 0 := neg_eq_zero.mp (hdep 1)
    have hf0 : f = 0 := by simp [hf_eq, ha0, hb0]
    rw [hf0, norm_zero] at hf_norm
    exact zero_ne_one hf_norm
  have hunit_all : ∀ η : ℂ, ‖η‖ = 1 → ‖a + b * η‖ = 1 ∧ ‖c + d * η‖ = 1 := by
    intro η hη
    rcases ha_or_b with ha0 | hb0 <;> rcases hc_or_d with hc0 | hd0
    · exact absurd ⟨ha0, hc0⟩ hnot_ac
    · have hb1 : ‖b‖ = 1 := by
        have h1 : f = b • arcZ φ := by simp [hf_eq, ha0]
        rw [h1, norm_smul, norm_arcZ hφ0.le, mul_one] at hf_norm
        exact hf_norm
      have hc1 : ‖c‖ = 1 := by
        have h1 : g = c • arcOne φ := by simp [hg_eq, hd0]
        rw [h1, norm_smul, norm_arcOne hφ0.le, mul_one] at hg_norm
        exact hg_norm
      simp [ha0, hd0, hb1, hc1, hη]
    · have ha1 : ‖a‖ = 1 := by
        have h1 : f = a • arcOne φ := by simp [hf_eq, hb0]
        rw [h1, norm_smul, norm_arcOne hφ0.le, mul_one] at hf_norm
        exact hf_norm
      have hd1 : ‖d‖ = 1 := by
        have h1 : g = d • arcZ φ := by simp [hg_eq, hc0]
        rw [h1, norm_smul, norm_arcZ hφ0.le, mul_one] at hg_norm
        exact hg_norm
      simp [hb0, hc0, ha1, hd1, hη]
    · exact absurd ⟨hb0, hd0⟩ hnot_bd
  have hex_ω : ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ((∀ η : ℂ, ‖η‖ = 1 → (c + d * η) / (a + b * η) = ω * η) ∨
        (∀ η : ℂ, ‖η‖ = 1 → (c + d * η) / (a + b * η) = ω * star η)) := by
    rcases ha_or_b with ha0 | hb0 <;> rcases hc_or_d with hc0 | hd0
    · exact absurd ⟨ha0, hc0⟩ hnot_ac
    · have hb1 : ‖b‖ = 1 := by
        have h1 : f = b • arcZ φ := by simp [hf_eq, ha0]
        rw [h1, norm_smul, norm_arcZ hφ0.le, mul_one] at hf_norm
        exact hf_norm
      have hc1 : ‖c‖ = 1 := by
        have h1 : g = c • arcOne φ := by simp [hg_eq, hd0]
        rw [h1, norm_smul, norm_arcOne hφ0.le, mul_one] at hg_norm
        exact hg_norm
      refine ⟨c / b, by rw [norm_div, hc1, hb1, div_one], Or.inr fun η hη ↦ ?_⟩
      have hmul : η * star η = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]
        norm_num
      have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
      have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb1]; exact one_ne_zero)
      have hinv : star η = 1 / η := eq_div_of_mul_eq hη_ne (by rw [mul_comm, hmul])
      simp only [ha0, hd0, zero_mul, add_zero, zero_add]
      rw [hinv]
      field_simp [hb_ne, hη_ne]
    · have ha1 : ‖a‖ = 1 := by
        have h1 : f = a • arcOne φ := by simp [hf_eq, hb0]
        rw [h1, norm_smul, norm_arcOne hφ0.le, mul_one] at hf_norm
        exact hf_norm
      have hd1 : ‖d‖ = 1 := by
        have h1 : g = d • arcZ φ := by simp [hg_eq, hc0]
        rw [h1, norm_smul, norm_arcZ hφ0.le, mul_one] at hg_norm
        exact hg_norm
      refine ⟨d / a, by rw [norm_div, hd1, ha1, div_one], Or.inl fun η _ ↦ ?_⟩
      have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha1]; exact one_ne_zero)
      simp only [hb0, hc0, zero_mul, add_zero, zero_add]
      field_simp [ha_ne]
    · exact absurd ⟨hb0, hd0⟩ hnot_bd
  let q : ℂ → ℂ := fun η ↦ (c + d * η) / (a + b * η)
  have harc_iff : ∀ ζ : ℂ, ‖ζ‖ = 1 → (ζ ∈ arcSet θ ↔ ∃ η ∈ arcSet φ, ζ = q η) := by
    intro ζ hζ1
    refine ⟨fun hζ ↦ ?_, ?_⟩
    · obtain ⟨η, hη, ha1, _, hceq⟩ := hex_η ⟨ζ, hζ⟩
      have hne : a + b * η ≠ 0 := norm_ne_zero_iff.mp (by rw [ha1]; exact one_ne_zero)
      refine ⟨η, hη, ?_⟩
      dsimp [q]
      rw [hceq]
      field_simp [hne]
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨ha1, _⟩ := hunit_all η (norm_eq_one_of_mem_arcSet hη)
      have hne : a + b * η ≠ 0 := norm_ne_zero_iff.mp (by rw [ha1]; exact one_ne_zero)
      have hq_norm : ‖q η‖ = 1 := by
        dsimp [q]
        rw [norm_div, (hunit_all η (norm_eq_one_of_mem_arcSet hη)).2, ha1, div_one]
      let x : arcComplexSubspace θ := arcOne θ + star (q η) • arcZ θ
      have hx_norm : ‖x‖ = 2 := by
        rw [← T.norm_map x]
        have hTx : T x = f + star (q η) • g := by
          dsimp [x, f, g]
          rw [map_add, map_smul]
        rw [hTx]
        refine le_antisymm ((ContinuousMap.norm_le _ zero_le_two).mpr fun η' ↦ ?_) ?_
        · change ‖(f : C(arcSet φ, ℂ)) η' + star (q η) * (g : C(arcSet φ, ℂ)) η'‖ ≤ 2
          rw [hf_val η', hg_val η']
          calc ‖(a + b * (η' : ℂ)) + star (q η) * (c + d * (η' : ℂ))‖
              ≤ ‖a + b * (η' : ℂ)‖ + ‖star (q η) * (c + d * (η' : ℂ))‖ := norm_add_le _ _
            _ = ‖a + b * (η' : ℂ)‖ + ‖q η‖ * ‖c + d * (η' : ℂ)‖ := by rw [norm_mul, norm_star]
            _ ≤ 1 + 1 * 1 := by
              gcongr
              · exact hf_le η'
              · exact hq_norm.le
              · exact hg_le η'
            _ = 2 := by norm_num
        · let η₀ : arcSet φ := ⟨η, hη⟩
          have hat : ‖((f + star (q η) • g : arcComplexSubspace φ) : C(arcSet φ, ℂ)) η₀‖ = 2 := by
            change ‖(f : C(arcSet φ, ℂ)) η₀ + star (q η) * (g : C(arcSet φ, ℂ)) η₀‖ = 2
            rw [hf_val η₀, hg_val η₀]
            have hcd_eq : c + d * η = q η * (a + b * η) := by
              dsimp [q]
              exact (div_mul_cancel₀ _ hne).symm
            have hmul : (starRingEnd ℂ) (q η) * q η = 1 := by
              rw [Complex.conj_mul', hq_norm]
              norm_num
            have hsimp : (a + b * η) + (starRingEnd ℂ) (q η) * (c + d * η) = 2 * (a + b * η) := by
              rw [hcd_eq, ← mul_assoc, hmul]
              ring
            dsimp [η₀]
            rw [hsimp, norm_mul, ha1]
            norm_num
          rw [← hat]
          exact ContinuousMap.norm_coe_le_norm _ η₀
      obtain ⟨ξ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_norm.comp (x : C(arcSet θ, ℂ)).continuous).continuousOn
      have hat_ξ : ‖(x : C(arcSet θ, ℂ)) ξ₀‖ = 2 := by
        refine le_antisymm ?_ ?_
        · rw [← hx_norm]
          exact ContinuousMap.norm_coe_le_norm _ ξ₀
        · rw [← hx_norm]
          exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ξ ↦ hmax (Set.mem_univ ξ)
      have hval_ξ : (x : C(arcSet θ, ℂ)) ξ₀ = 1 + star (q η) * (ξ₀ : ℂ) := rfl
      rw [hval_ξ] at hat_ξ
      obtain ⟨_, hξ_eq⟩ := eq_mul_of_norm_add_star_mul_eq_two
        (by simp) (norm_eq_one_of_mem_arcSet ξ₀.2).le hq_norm hat_ξ
      have hq_eq : q η = (ξ₀ : ℂ) := by simpa using hξ_eq.symm
      rw [hq_eq]
      exact ξ₀.2
  obtain ⟨ω, hω1, hω_form⟩ := hex_ω
  have hcos_equiv : ∀ ζ : ℂ, ‖ζ‖ = 1 → (Real.cos θ ≤ ζ.re ↔ Real.cos φ ≤ (star ω * ζ).re) := by
    intro ζ hζ1
    have hζ_mem : ζ ∈ arcSet θ ↔ Real.cos θ ≤ ζ.re := by
      rw [mem_arcSet_iff_norm_eq_one_and_cos_le_re hθ0 hθπ ζ]
      exact and_iff_right hζ1
    rw [← hζ_mem, harc_iff ζ hζ1]
    have hstar_ω_mul : star ω * ω = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hω1]
      norm_num
    have hω_mul_star : ω * star ω = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]
      norm_num
    rcases hω_form with hq_rot | hq_conj
    · refine ⟨?_, ?_⟩
      · rintro ⟨η, hη, rfl⟩
        have hη1 : ‖η‖ = 1 := norm_eq_one_of_mem_arcSet hη
        have hq_val : q η = ω * η := hq_rot η hη1
        rw [hq_val, ← mul_assoc, hstar_ω_mul, one_mul]
        exact (mem_arcSet_iff_norm_eq_one_and_cos_le_re hφ0 hφπ η).mp hη |>.2
      · intro hre
        have hmul_norm : ‖star ω * ζ‖ = 1 := by rw [norm_mul, norm_star, hω1, hζ1, mul_one]
        have hmem : star ω * ζ ∈ arcSet φ :=
          (mem_arcSet_iff_norm_eq_one_and_cos_le_re hφ0 hφπ _).mpr ⟨hmul_norm, hre⟩
        refine ⟨star ω * ζ, hmem, ?_⟩
        have hq_val : q (star ω * ζ) = ω * (star ω * ζ) := hq_rot _ hmul_norm
        rw [hq_val, ← mul_assoc, hω_mul_star, one_mul]
    · refine ⟨?_, ?_⟩
      · rintro ⟨η, hη, rfl⟩
        have hη1 : ‖η‖ = 1 := norm_eq_one_of_mem_arcSet hη
        have hq_val : q η = ω * star η := hq_conj η hη1
        rw [hq_val, ← mul_assoc, hstar_ω_mul, one_mul]
        have hre : (star η).re = η.re := rfl
        rw [hre]
        exact (mem_arcSet_iff_norm_eq_one_and_cos_le_re hφ0 hφπ η).mp hη |>.2
      · intro hre
        have hmul_norm : ‖star ω * ζ‖ = 1 := by rw [norm_mul, norm_star, hω1, hζ1, mul_one]
        have hmem : star (star ω * ζ) ∈ arcSet φ := by
          refine (mem_arcSet_iff_norm_eq_one_and_cos_le_re hφ0 hφπ _).mpr ?_
          rw [norm_star, hmul_norm]
          exact ⟨rfl, hre⟩
        refine ⟨star (star ω * ζ), hmem, ?_⟩
        have hmem_norm : ‖star (star ω * ζ)‖ = 1 := by rw [norm_star, hmul_norm]
        have hq_val : q (star (star ω * ζ)) = ω * star (star (star ω * ζ)) :=
          hq_conj _ hmem_norm
        rw [hq_val, star_star, ← mul_assoc, hω_mul_star, one_mul]
  have hθ_le_φ : θ ≤ φ := angle_shift_le_of_arc_eq hθ0 hθπ hφ0 hφπ hω1 hcos_equiv
  have hcos_equiv' : ∀ η : ℂ, ‖η‖ = 1 →
      (Real.cos φ ≤ η.re ↔ Real.cos θ ≤ (star (star ω) * η).re) := by
    intro η hη1
    have hζ1 : ‖ω * η‖ = 1 := by rw [norm_mul, hω1, hη1, mul_one]
    have hstar_ω_mul : star ω * (ω * η) = η := by
      have h1 : star ω * ω = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', hω1]
        norm_num
      rw [← mul_assoc, h1, one_mul]
    have h1 := hcos_equiv (ω * η) hζ1
    rw [hstar_ω_mul] at h1
    rw [star_star]
    exact h1.symm
  have hφ_le_θ : φ ≤ θ :=
    angle_shift_le_of_arc_eq hφ0 hφπ hθ0 hθπ (by rw [norm_star]; exact hω1) hcos_equiv'
  exact le_antisymm hθ_le_φ hφ_le_θ

end Papers.arxiv_2610_04608
