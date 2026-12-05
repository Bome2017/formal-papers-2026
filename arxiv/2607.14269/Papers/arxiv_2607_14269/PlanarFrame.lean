module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic

/-!
# Low-Dimensional Escape Obstruction and Planar Orthonormal Frame

This module provides the `d = 1` escape obstruction, the planar orthonormal rotation `rot90`,
and the complex identification `toComplex` needed to prove the `d ≤ 2` non-blow-up criterion of
Proposition `prop:decomp` for Graf, Kevrekidis, and Townsend, *Blow-up Parameter Landscapes for
Polynomial Dynamical Systems* (`arXiv:2607.14269v1`).

## Main declarations

* `Papers.arxiv_2607_14269.dim_one_no_compactified_escape`: no compactified trajectory in `d = 1`
  can reach `y = 0` when every limit equilibrium at infinity has `radialEigenvalue f n e > 0`.
* `Papers.arxiv_2607_14269.rot90`, `Papers.arxiv_2607_14269.norm_sq_fin2`,
  `Papers.arxiv_2607_14269.inner_fin2`, `Papers.arxiv_2607_14269.fin2_eq_inner_smul_add`,
  `Papers.arxiv_2607_14269.norm_sq_fin2_unit`, `Papers.arxiv_2607_14269.toComplex`:
  `90°` counterclockwise orthonormal frame, Euclidean coordinate identities, and ℝ-linear
  identification `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ`.
* `Papers.arxiv_2607_14269.neg_div_toComplex_mem_slitPlane`: slit-plane criterion for tracking
  winding angles of planar trajectories.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Proposition `prop:decomp` (`d ≤ 2` clause, lines `273–274`) and
  Supplementary Material Section `subsec:decompproof` (line `900`).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_14269

/-! ### 1. Dimension `d = 1` Escape Obstruction -/

section DimOne

private lemma infTangentialField_eq_zero_fin_one (f : PolyField 1) (n : ℕ)
    {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1) : infTangentialField f n e = 0 := by
  have he0 : e 0 ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) he
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs] at h
    simpa using h
  ext i
  rw [Fin.eq_zero i]
  simp only [infTangentialField_apply, ODE.sphereProject_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
    PiLp.zero_apply]
  linear_combination -(evalPolyField (homogTerm f n) e 0) * he0

/-- In dimension `d = 1`, no compactified trajectory in the upper hemisphere can satisfy `y(τ) → 0`
if every approached equilibrium at infinity has strictly positive radial eigenvalue. -/
theorem dim_one_no_compactified_escape {f : PolyField 1} {n : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin 1)} {y : ℝ → ℝ}
    (hz_cont : ∀ s > 0, ContinuousAt z s)
    (hy_pos : ∀ s > 0, 0 < y s)
    (hy_deriv : ∀ s > 0, HasDerivAt y (-y s * ⟪z s, rescaledField f n (z s, y s)⟫) s)
    (hy_lim : Tendsto y atTop (𝓝 0))
    (hz_norm_lim : Tendsto (fun s ↦ ‖z s‖) atTop (𝓝 1))
    (hμ : ∀ e : EuclideanSpace ℝ (Fin 1),
      IsEquilibriumAtInf f n e → (∀ᶠ s in atTop, 0 < ⟪e, z s⟫) → 0 < radialEigenvalue f n e) :
    False := by
  have hz_abs : Tendsto (fun s ↦ |z s 0|) atTop (𝓝 1) := by
    refine hz_norm_lim.congr fun s ↦ ?_
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hnorm_ge : ∀ᶠ s in atTop, (1 / 2 : ℝ) ≤ |z s 0| :=
    hz_abs.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨S₁, hS₁_pos, hS₁⟩ : ∃ S₁ > 0, ∀ s ≥ S₁, (1 / 2 : ℝ) ≤ |z s 0| := by
    obtain ⟨S, hS⟩ := mem_atTop_sets.mp hnorm_ge
    exact ⟨max S 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun s hs ↦ hS s ((le_max_left _ _).trans hs)⟩
  have hconst_sign : (∀ s ≥ S₁, 0 < z s 0) ∨ (∀ s ≥ S₁, z s 0 < 0) := by
    have hcont : ContinuousOn (fun s ↦ z s 0) (Ici S₁) := fun s hs ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.comp
        (hz_cont s (lt_of_lt_of_le hS₁_pos hs))).continuousWithinAt
    have hne : ∀ s ≥ S₁, z s 0 ≠ 0 := fun s hs h0 ↦ by
      have hhalf := hS₁ s hs
      rw [h0, abs_zero] at hhalf
      linarith
    rcases lt_or_gt_of_ne (hne S₁ le_rfl) with hneg | hpos
    · right
      intro s hs
      by_contra hge
      have hge' : 0 < z s 0 := lt_of_le_of_ne (not_lt.mp hge) (hne s hs).symm
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hs (hcont.mono Icc_subset_Ici_self)
        ⟨hneg.le, hge'.le⟩
      exact hne c hc.1 hc0
    · left
      intro s hs
      by_contra hle
      have hle' : z s 0 < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne s hs)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs (hcont.mono Icc_subset_Ici_self)
        ⟨hle'.le, hpos.le⟩
      exact hne c hc.1 hc0
  obtain ⟨e, he_norm, hz_lim, he_inner⟩ : ∃ e : EuclideanSpace ℝ (Fin 1),
      ‖e‖ = 1 ∧ Tendsto z atTop (𝓝 e) ∧ ∀ᶠ s in atTop, 0 < ⟪e, z s⟫ := by
    rcases hconst_sign with hpos | hneg
    · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      have he_norm : ‖e‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [e]
      have hz0 : Tendsto (fun s ↦ z s 0) atTop (𝓝 1) := by
        refine hz_abs.congr' ?_
        filter_upwards [eventually_ge_atTop S₁] with s hs
        exact abs_of_pos (hpos s hs)
      have hz_lim : Tendsto z atTop (𝓝 e) := by
        have hpi : Tendsto (fun s (i : Fin 1) ↦ z s i) atTop (𝓝 fun i ↦ e i) :=
          tendsto_pi_nhds.mpr fun i ↦ by rw [Fin.eq_zero i]; simpa [e] using hz0
        exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto _).comp hpi
      refine ⟨e, he_norm, hz_lim, ?_⟩
      filter_upwards [eventually_ge_atTop S₁] with s hs
      simpa [e, PiLp.inner_apply, Fin.sum_univ_one] using hpos s hs
    · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
      have he_norm : ‖e‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [e]
      have hz0 : Tendsto (fun s ↦ z s 0) atTop (𝓝 (-1)) := by
        have hneg_abs : Tendsto (fun s ↦ -|z s 0|) atTop (𝓝 (-1)) := hz_abs.neg
        refine hneg_abs.congr' ?_
        filter_upwards [eventually_ge_atTop S₁] with s hs
        rw [abs_of_neg (hneg s hs), neg_neg]
      have hz_lim : Tendsto z atTop (𝓝 e) := by
        have hpi : Tendsto (fun s (i : Fin 1) ↦ z s i) atTop (𝓝 fun i ↦ e i) :=
          tendsto_pi_nhds.mpr fun i ↦ by rw [Fin.eq_zero i]; simpa [e] using hz0
        exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto _).comp hpi
      refine ⟨e, he_norm, hz_lim, ?_⟩
      filter_upwards [eventually_ge_atTop S₁] with s hs
      simpa [e, PiLp.inner_apply, Fin.sum_univ_one] using neg_pos.mpr (hneg s hs)
  have he_eq : IsEquilibriumAtInf f n e :=
    (isEquilibriumAtInf_iff f n e).mpr ⟨he_norm, infTangentialField_eq_zero_fin_one f n he_norm⟩
  have hμ_pos : 0 < radialEigenvalue f n e := hμ e he_eq he_inner
  let φ : ℝ → ℝ := fun s ↦ -⟪z s, rescaledField f n (z s, y s)⟫
  have hφ_lim : Tendsto φ atTop (𝓝 (radialEigenvalue f n e)) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        -⟪p.1, rescaledField f n p⟫) :=
      (continuous_fst.inner (contDiff_rescaledField f n (k := 0)).continuous).neg
    have hcomp := (hcont.tendsto (e, 0)).comp (hz_lim.prodMk_nhds hy_lim)
    simpa only [φ, Function.comp_def, rescaledField_zero_right, radialEigenvalue_apply] using hcomp
  obtain ⟨S₂, hS₂_pos, hφ_pos⟩ : ∃ S₂ ≥ S₁, ∀ s ≥ S₂, 0 < φ s := by
    obtain ⟨S, hS⟩ := mem_atTop_sets.mp (hφ_lim.eventually (lt_mem_nhds hμ_pos))
    exact ⟨max S S₁, le_max_right _ _, fun s hs ↦ hS s ((le_max_left _ _).trans hs)⟩
  have hy_mono : MonotoneOn y (Ici S₂) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici S₂)
    · exact fun s hs ↦
        (hy_deriv s (lt_of_lt_of_le (hS₁_pos.trans_le hS₂_pos) hs)).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : S₂ < s := by simpa only [interior_Ici, Set.mem_Ioi] using hs
      exact (hy_deriv s (hS₁_pos.trans (hS₂_pos.trans_lt hs'))).hasDerivWithinAt
    · intro s hs
      have hs' : S₂ ≤ s := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hs)
      have hs_pos : 0 < s := hS₁_pos.trans_le (hS₂_pos.trans hs')
      have heq : -y s * ⟪z s, rescaledField f n (z s, y s)⟫ = y s * φ s := by
        dsimp [φ]; ring
      rw [heq]
      exact mul_nonneg (hy_pos s hs_pos).le (hφ_pos s hs').le
  have hyS₂_pos : 0 < y S₂ := hy_pos S₂ (hS₁_pos.trans_le hS₂_pos)
  obtain ⟨S₃, hS₃⟩ := mem_atTop_sets.mp (hy_lim.eventually (gt_mem_nhds (half_pos hyS₂_pos)))
  have hle := hy_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_left S₂ S₃)) (le_max_left S₂ S₃)
  have hlt : y (max S₂ S₃) < y S₂ / 2 := hS₃ (max S₂ S₃) (le_max_right S₂ S₃)
  linarith

end DimOne

/-! ### 2. Planar Orthonormal Frame `rot90` and Complex Identification `toComplex` -/

section PlanarGeometry

/-- Counterclockwise `90°` rotation `(-v₁, v₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(v 1), v 0]

@[simp]
theorem rot90_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := (rfl)

@[simp]
theorem rot90_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := (rfl)

theorem continuous_rot90 : Continuous rot90 := by
  have heq : rot90 = fun v ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(v 1), v 0] := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

theorem norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

theorem inner_fin2 (v w : EuclideanSpace ℝ (Fin 2)) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin2, norm_sq_fin2]
  simp only [rot90_zero, rot90_one]
  ring

theorem inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot90 v⟫ = 0 := by
  rw [inner_fin2, rot90_zero, rot90_one]
  ring

theorem inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 v, v⟫ = 0 := by
  rw [real_inner_comm, inner_self_rot90]

theorem fin2_eq_inner_smul_add {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪e, v⟫ • e + ⟪rot90 e, v⟫ • rot90 e := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    rw [← norm_sq_fin2, he, one_pow]
  ext i
  fin_cases i <;> dsimp
  · simp only [inner_fin2, rot90_zero, rot90_one]
    linear_combination -(v 0) * he_sq
  · simp only [inner_fin2, rot90_zero, rot90_one]
    linear_combination -(v 1) * he_sq

theorem norm_sq_fin2_unit {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = ⟪e, v⟫ ^ 2 + ⟪rot90 e, v⟫ ^ 2 := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← norm_sq_fin2, he, one_pow]
  rw [norm_sq_fin2, inner_fin2, inner_fin2, rot90_zero, rot90_one]
  linear_combination -(v 0 ^ 2 + v 1 ^ 2) * he_sq

/-- Continuous ℝ-linear isomorphism `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ` identifying `(z₀, z₁)`
with `z₀ + i z₁`. -/
noncomputable def toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  ContinuousLinearMap.mk
    { toFun := fun v ↦ ⟨v 0, v 1⟩
      map_add' := fun _ _ ↦ Complex.ext rfl rfl
      map_smul' := fun _ _ ↦ Complex.ext (by simp) (by simp) }
    ((Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).congr
      fun v ↦ Complex.ext rfl rfl)

@[simp]
theorem toComplex_re (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).re = v 0 := (rfl)

@[simp]
theorem toComplex_im (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).im = v 1 := (rfl)

theorem toComplex_inj {v w : EuclideanSpace ℝ (Fin 2)} (h : toComplex v = toComplex w) :
    v = w := by
  ext i
  fin_cases i
  · exact congr_arg Complex.re h
  · exact congr_arg Complex.im h

theorem normSq_toComplex (v : EuclideanSpace ℝ (Fin 2)) :
    Complex.normSq (toComplex v) = ‖v‖ ^ 2 := by
  rw [Complex.normSq_apply, toComplex_re, toComplex_im, norm_sq_fin2]
  ring

theorem toComplex_ne_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex v ≠ 0 ↔ v ≠ 0 := by
  rw [ne_eq, ne_eq, ← Complex.normSq_eq_zero, normSq_toComplex, sq_eq_zero_iff, norm_eq_zero]

theorem im_div_toComplex (v w : EuclideanSpace ℝ (Fin 2)) :
    (toComplex v / toComplex w).im = ⟪rot90 w, v⟫ / ‖w‖ ^ 2 := by
  simp only [Complex.div_im, toComplex_re, toComplex_im, normSq_toComplex, inner_fin2,
    rot90_zero, rot90_one]
  ring

theorem neg_div_toComplex_mem_slitPlane {e v : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (hne : v ≠ ‖v‖ • e) :
    -(toComplex v / toComplex e) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  have hneg_im : (-(toComplex v / toComplex e)).im = 0 := him
  have him0 : (toComplex v / toComplex e).im = 0 := by simpa using hneg_im
  let r : ℝ := (toComplex v / toComplex e).re
  have hr_nonneg : 0 ≤ r := by
    have : (-r : ℝ) ≤ 0 := by simpa [r] using hre
    linarith
  have hdiv : toComplex v / toComplex e = (r : ℂ) := Complex.ext rfl (by simpa using him0)
  have he_ne : toComplex e ≠ 0 := (toComplex_ne_zero_iff e).mpr fun h0 ↦ by simp [h0] at he
  have hv_eq : toComplex v = (r : ℂ) * toComplex e := (div_eq_iff he_ne).mp hdiv
  have hv_vec : v = r • e := toComplex_inj (by simpa [map_smul] using hv_eq)
  have hr_norm : ‖v‖ = r := by
    rw [hv_vec, norm_smul, Real.norm_of_nonneg hr_nonneg, he, mul_one]
  exact hne (by rw [hr_norm, hv_vec])

end PlanarGeometry

end Papers.arxiv_2607_14269
