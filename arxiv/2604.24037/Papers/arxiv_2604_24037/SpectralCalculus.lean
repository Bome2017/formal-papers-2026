module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2604_24037.LipschitzNumbers
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Operator Spectral Radius, Fréchet Derivatives, and Proposition 1

This module formalizes the operator spectral radius `opSpectralRadius`, Fekete convergence
`‖A^n‖^{1/n} → ρ(A)`, complexification invariance `ρ(A_ℂ) = ρ(A)`, the Fréchet derivative
formula `L_D(T) = sup_{x ∈ interior D} ‖T'(x)‖` on convex sets, uniform iterate convergence
under `Lip_D(T) < 1`, and Proposition 1(i) (`Lip_D(T) = ρ(T'(x^*))` on bounded closed convex
domains with interior fixed point) for `arXiv:2604.24037v1` in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.24037».opSpectralRadius`,
  `Papers.«arxiv-2604.24037».tendsto_norm_pow_rpow_opSpectralRadius`,
  `Papers.«arxiv-2604.24037».opSpectralRadius_complexify`: operator spectral radius and Fekete
  convergence.
- `Papers.«arxiv-2604.24037».lubLip_eq_iSup_opNorm_fderiv`: Fréchet derivative characterization
  of `L_D(T)` on convex domains with nonempty interior.
- `Papers.«arxiv-2604.24037».opSpectralRadius_fderiv_fixedPt_le_lipNumber`,
  `Papers.«arxiv-2604.24037».tendstoUniformlyOn_iterate_of_lipNumber_lt_one`,
  `Papers.«arxiv-2604.24037».lipNumber_eq_opSpectralRadius_fderiv_of_lt_one`: Proposition 1(i)
  on bounded closed convex domains.

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`):
- Section 3.3 and Appendix A.1 (`\label{prop1}`, `\label{secA2}`, `\label{lemma2}`):
  `lubLip_eq_iSup_opNorm_fderiv`, `opSpectralRadius_fderiv_fixedPt_le_lipNumber`,
  `lipNumber_eq_opSpectralRadius_fderiv_of_lt_one`.
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_24037

section OpSpectralRadius

/-- Operator spectral radius `ρ(A) = lim_{n → ∞} ‖A^n‖^{1/n} = inf_{n ≥ 1} ‖A^n‖^{1/n}` of a real
or complex continuous linear endomorphism `A : E →L[𝕜] E`. -/
noncomputable def opSpectralRadius {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) : ℝ :=
  ⨅ n : ℕ+, ‖A ^ (n : ℕ)‖ ^ (1 / ((n : ℕ) : ℝ))

/-- Unfolding lemma for `opSpectralRadius`. -/
lemma opSpectralRadius_def {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) :
    opSpectralRadius A = ⨅ n : ℕ+, ‖A ^ (n : ℕ)‖ ^ (1 / ((n : ℕ) : ℝ)) :=
  rfl

/-- `opSpectralRadius A` is always nonnegative. -/
theorem opSpectralRadius_nonneg {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) :
    0 ≤ opSpectralRadius A :=
  Real.iInf_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- `opSpectralRadius A ≤ ‖A ^ n‖ ^ (1 / n)` for `n ≥ 1`. -/
theorem opSpectralRadius_le_rpow {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) {n : ℕ} (hn : n ≠ 0) :
    opSpectralRadius A ≤ ‖A ^ n‖ ^ (1 / (n : ℝ)) := by
  have hbdd : BddBelow (range fun k : ℕ+ ↦ ‖A ^ (k : ℕ)‖ ^ (1 / ((k : ℕ) : ℝ))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.rpow_nonneg (norm_nonneg _) _⟩
  exact ciInf_le hbdd ⟨n, Nat.pos_of_ne_zero hn⟩

/-- `opSpectralRadius A ≤ ‖A‖`. -/
theorem opSpectralRadius_le_norm {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) :
    opSpectralRadius A ≤ ‖A‖ := by
  simpa using opSpectralRadius_le_rpow A one_ne_zero

/-- For a continuous linear endomorphism `A : E →L[ℝ] E`,
`opSpectralRadius A = lipNumber Set.univ A`. -/
theorem opSpectralRadius_eq_lipNumber_univ {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) :
    opSpectralRadius A = lipNumber Set.univ A := by
  rw [opSpectralRadius_def, lipNumber_def]
  congr 1
  ext n
  have hpow : (A^[(n : ℕ)] : E → E) = (A ^ (n : ℕ) : E →L[ℝ] E) := by
    induction (n : ℕ) with
    | zero => rfl
    | succ k ih =>
      ext x
      rw [Function.iterate_succ_apply', pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ih]
  rw [hpow, lubLip_univ_clm]

/-- Fekete convergence `‖A^n‖^{1/n} → opSpectralRadius A`. -/
theorem tendsto_norm_pow_rpow_opSpectralRadius {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) :
    Tendsto (fun n : ℕ ↦ ‖A ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (opSpectralRadius A)) := by
  let u : ℕ → ℝ := fun n ↦ ‖A ^ n‖
  have hsub : Submultiplicative u := fun m n ↦ by
    dsimp [u]; rw [pow_add]; exact norm_mul_le _ _
  have hlim : hsub.lim = opSpectralRadius A := by
    rw [Submultiplicative.lim, opSpectralRadius_def]
    have himg : ((fun n : ℕ ↦ u n ^ (n : ℝ)⁻¹) '' Ici 1) =
        range (fun n : ℕ+ ↦ ‖A ^ (n : ℕ)‖ ^ (1 / ((n : ℕ) : ℝ))) := by
      ext y
      simp only [mem_image, mem_Ici, mem_range, one_div, u]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
      · rintro ⟨n, rfl⟩; exact ⟨n, n.pos, rfl⟩
    rw [himg, sInf_range]
  simpa only [u, one_div] using hlim ▸ hsub.tendsto_lim (fun n ↦ norm_nonneg _)

/-- Growth bound from `opSpectralRadius A < r`: there exists `C > 0` with `‖A^n‖ ≤ C * r^n`
for all `n : ℕ`. -/
theorem norm_pow_le_mul_pow_of_opSpectralRadius_lt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (A : E →L[𝕜] E) {r : ℝ}
    (hr : opSpectralRadius A < r) :
    ∃ C > 0, ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n := by
  have hr0 : 0 < r := (opSpectralRadius_nonneg A).trans_lt hr
  have h_ev : ∀ᶠ n : ℕ in atTop, ‖A ^ n‖ / r ^ n ≤ 1 := by
    filter_upwards [(tendsto_norm_pow_rpow_opSpectralRadius A).eventually_lt_const hr,
      eventually_gt_atTop 0] with n hn hn0
    have hpow : (‖A ^ n‖ ^ (1 / (n : ℝ))) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn.le n
    rw [← Real.rpow_natCast (‖A ^ n‖ ^ (1 / (n : ℝ))) n, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one] at hpow
    exact (div_le_one (pow_pos hr0 n)).mpr hpow
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
  let C' := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun n ↦ ‖A ^ n‖ / r ^ n))
  refine ⟨C', by positivity, fun n ↦ ?_⟩
  rw [← div_le_iff₀ (pow_pos hr0 n)]
  by_cases hn : n < N + 1
  · exact le_trans (Finset.le_sup' (fun k ↦ ‖A ^ k‖ / r ^ k) (Finset.mem_range.mpr hn))
      (le_max_right _ _)
  · have hge : N ≤ n := by omega
    exact (hN n hge).trans (le_max_left _ _)

/-- In particular, if `opSpectralRadius A < 1`, then `‖A^n‖ → 0` as `n → ∞`. -/
theorem tendsto_norm_pow_zero_of_opSpectralRadius_lt_one {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →L[𝕜] E) (hρ : opSpectralRadius A < 1) :
    Tendsto (fun n : ℕ ↦ ‖A ^ n‖) atTop (𝓝 0) := by
  let r := (opSpectralRadius A + 1) / 2
  have hr_lt : opSpectralRadius A < r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [opSpectralRadius_nonneg A]
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_opSpectralRadius_lt A hr_lt
  have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ norm_nonneg _) hbound

/-- For a real continuous linear endomorphism `A : E →L[ℝ] E`,
`opSpectralRadius A.complexify = opSpectralRadius A`. -/
@[simp]
theorem opSpectralRadius_complexify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) :
    opSpectralRadius A.complexify = opSpectralRadius A := by
  rw [opSpectralRadius_def, opSpectralRadius_def]
  congr 1
  ext n
  rw [← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.norm_complexify]

/-- **Lemma A.1 (Fréchet derivative characterization of `L_D(T)`)**: if `D` is convex with
nonempty interior, `T` is continuous on `D`, differentiable on `interior D`, and Lipschitz on `D`,
then `L_D(T) = sup_{x ∈ interior D} ‖T'(x)‖`. -/
theorem lubLip_eq_iSup_opNorm_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    {T : E → F} (hT_cont : ContinuousOn T D)
    (hT_diff : ∀ x ∈ interior D, DifferentiableAt ℝ T x)
    (hT_lip : IsLipschitzOn D T) :
    lubLip D T = ⨆ x : interior D, ‖fderiv ℝ T x.1‖ := by
  let S := iSup (fun x : interior D ↦ ‖fderiv ℝ T x.1‖)
  have : Nonempty (interior D) := hD_int.to_subtype
  have h_le_lub : ∀ x : interior D, ‖fderiv ℝ T x.1‖ ≤ lubLip D T := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (lubLip_nonneg D T) fun v ↦ ?_
    have hdiff : HasFDerivAt T (fderiv ℝ T x.1) x.1 := (hT_diff x.1 x.2).hasFDerivAt
    have hmem : ∀ᶠ n : ℕ in atTop, x.1 + ((n : ℝ)⁻¹) • v ∈ D := by
      have ht : Tendsto (fun n : ℕ ↦ x.1 + ((n : ℝ)⁻¹) • v) atTop (𝓝 (x.1 + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.smul tendsto_const_nhds)
      rw [zero_smul, add_zero] at ht
      exact (ht.eventually (isOpen_interior.mem_nhds x.2)).mono fun n hn ↦ interior_subset hn
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) • (T (x.1 + ((n : ℝ)⁻¹) • v) - T x.1))
        atTop (𝓝 (fderiv ℝ T x.1 v)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ‖(n : ℝ)‖) atTop atTop := by
        simpa only [Real.norm_natCast] using tendsto_natCast_atTop_atTop
      exact hdiff.lim v (c := fun n : ℕ ↦ (n : ℝ)) hdiv
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [hmem, eventually_gt_atTop 0] with n hmem_n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hx_in : x.1 ∈ D := interior_subset x.2
    have hdist : ‖T (x.1 + ((n : ℝ)⁻¹) • v) - T x.1‖ ≤
        lubLip D T * ‖(x.1 + ((n : ℝ)⁻¹) • v) - x.1‖ := by
      simpa only [dist_eq_norm] using dist_le_lubLip_mul_dist hT_lip hmem_n hx_in
    calc ‖(n : ℝ) • (T (x.1 + ((n : ℝ)⁻¹) • v) - T x.1)‖
        = (n : ℝ) * ‖T (x.1 + ((n : ℝ)⁻¹) • v) - T x.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
      _ ≤ (n : ℝ) * (lubLip D T * ‖(x.1 + ((n : ℝ)⁻¹) • v) - x.1‖) :=
          mul_le_mul_of_nonneg_left hdist hn_pos.le
      _ = (n : ℝ) * (lubLip D T * ((n : ℝ)⁻¹ * ‖v‖)) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
      _ = lubLip D T * ‖v‖ := by
          rw [mul_left_comm (n : ℝ), ← mul_assoc (n : ℝ), mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hbdd : BddAbove (range fun x : interior D ↦ ‖fderiv ℝ T x.1‖) :=
    ⟨lubLip D T, by rintro _ ⟨x, rfl⟩; exact h_le_lub x⟩
  have hS_nn : 0 ≤ S := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have h_int_bound : ∀ x ∈ interior D, ∀ y ∈ interior D, ‖T y - T x‖ ≤ S * ‖y - x‖ :=
    fun x hx y hy ↦
      hD_conv.interior.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ hT_diff z hz) (fun z hz ↦ le_ciSup hbdd ⟨z, hz⟩) hx hy
  have h_clos_bound : ∀ x ∈ D, ∀ y ∈ D, ‖T y - T x‖ ≤ S * ‖y - x‖ := by
    intro x hxD y hyD
    obtain ⟨w, hw⟩ := hD_int
    let ax : ℕ → E := fun n ↦ (1 - ((n : ℝ) + 1)⁻¹) • x + ((n : ℝ) + 1)⁻¹ • w
    let ay : ℕ → E := fun n ↦ (1 - ((n : ℝ) + 1)⁻¹) • y + ((n : ℝ) + 1)⁻¹ • w
    have hax_mem : ∀ n : ℕ, ax n ∈ interior D := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn_ne
      · simp [ax, hw]
      · have hn_gt1 : (1 : ℝ) < (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero hn_ne)
        have hb_pos : 0 < 1 - ((n : ℝ) + 1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn_gt1)
        exact hD_conv.combo_closure_interior_mem_interior (subset_closure hxD) hw hb_pos.le
          (inv_pos.mpr (by positivity)) (by ring)
    have hay_mem : ∀ n : ℕ, ay n ∈ interior D := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn_ne
      · simp [ay, hw]
      · have hn_gt1 : (1 : ℝ) < (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero hn_ne)
        have hb_pos : 0 < 1 - ((n : ℝ) + 1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn_gt1)
        exact hD_conv.combo_closure_interior_mem_interior (subset_closure hyD) hw hb_pos.le
          (inv_pos.mpr (by positivity)) (by ring)
    have hlim_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hax_lim : Tendsto ax atTop (𝓝 x) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) • x + ((n : ℝ) + 1)⁻¹ • w)
          atTop (𝓝 ((1 - (0 : ℝ)) • x + (0 : ℝ) • w)) :=
        ((tendsto_const_nhds.sub hlim_inv).smul tendsto_const_nhds).add
          (hlim_inv.smul tendsto_const_nhds)
      simpa [ax] using ht
    have hay_lim : Tendsto ay atTop (𝓝 y) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) • y + ((n : ℝ) + 1)⁻¹ • w)
          atTop (𝓝 ((1 - (0 : ℝ)) • y + (0 : ℝ) • w)) :=
        ((tendsto_const_nhds.sub hlim_inv).smul tendsto_const_nhds).add
          (hlim_inv.smul tendsto_const_nhds)
      simpa [ay] using ht
    have hTax : Tendsto (fun n ↦ T (ax n)) atTop (𝓝 (T x)) := by
      refine (hT_cont x hxD).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hax_lim, ?_⟩)
      exact Eventually.of_forall fun n ↦ interior_subset (hax_mem n)
    have hTay : Tendsto (fun n ↦ T (ay n)) atTop (𝓝 (T y)) := by
      refine (hT_cont y hyD).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hay_lim, ?_⟩)
      exact Eventually.of_forall fun n ↦ interior_subset (hay_mem n)
    have hlhs : Tendsto (fun n ↦ ‖T (ay n) - T (ax n)‖) atTop (𝓝 ‖T y - T x‖) :=
      (hTay.sub hTax).norm
    have hrhs : Tendsto (fun n ↦ S * ‖ay n - ax n‖) atTop (𝓝 (S * ‖y - x‖)) :=
      tendsto_const_nhds.mul (hay_lim.sub hax_lim).norm
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun n ↦ h_int_bound (ax n) (hax_mem n) (ay n) (hay_mem n))
  refine le_antisymm ?_ (ciSup_le h_le_lub)
  refine lubLip_le_of_forall hS_nn fun x hx y hy ↦ ?_
  simpa only [dist_eq_norm, norm_sub_rev] using h_clos_bound y hy x hx

/-- Spectral radius lower bound at any fixed point in `interior D`:
`opSpectralRadius (fderiv ℝ T x^*) ≤ lipNumber D T`. -/
theorem opSpectralRadius_fderiv_fixedPt_le_lipNumber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {T : E → E} (hT : IsLipschitzSelfMap D T)
    {xstar : E} (hx_int : xstar ∈ interior D) (hx_fix : T xstar = xstar)
    (hT_diff : DifferentiableAt ℝ T xstar) :
    opSpectralRadius (fderiv ℝ T xstar) ≤ lipNumber D T := by
  have hle_n : ∀ n : ℕ, 0 < n → ‖(fderiv ℝ T xstar) ^ n‖ ≤ lubLip D (T^[n]) := fun n _ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (lubLip_nonneg D _) fun v ↦ ?_
    have hiter : HasFDerivAt (T^[n]) ((fderiv ℝ T xstar) ^ n) xstar :=
      hT_diff.hasFDerivAt.iterate hx_fix n
    have hdiv : Tendsto (fun m : ℕ ↦ ‖(m : ℝ)‖) atTop atTop := by
      simpa only [Real.norm_natCast] using tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) • (T^[n] (xstar + ((m : ℝ)⁻¹) • v) - T^[n] xstar))
        atTop (𝓝 (((fderiv ℝ T xstar) ^ n) v)) := hiter.lim v (c := fun m : ℕ ↦ (m : ℝ)) hdiv
    have hmem : ∀ᶠ m : ℕ in atTop, xstar + ((m : ℝ)⁻¹) • v ∈ D := by
      have ht : Tendsto (fun m : ℕ ↦ xstar + ((m : ℝ)⁻¹) • v) atTop (𝓝 (xstar + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.smul tendsto_const_nhds)
      rw [zero_smul, add_zero] at ht
      exact (ht.eventually (isOpen_interior.mem_nhds hx_int)).mono fun m hm ↦ interior_subset hm
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [hmem, eventually_gt_atTop 0] with m hm hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hdist : ‖T^[n] (xstar + ((m : ℝ)⁻¹) • v) - T^[n] xstar‖ ≤
        lubLip D (T^[n]) * ‖(xstar + ((m : ℝ)⁻¹) • v) - xstar‖ := by
      simpa only [dist_eq_norm] using
        dist_le_lubLip_mul_dist (hT.iterate n).2 hm (interior_subset hx_int)
    calc ‖(m : ℝ) • (T^[n] (xstar + ((m : ℝ)⁻¹) • v) - T^[n] xstar)‖
        = (m : ℝ) * ‖T^[n] (xstar + ((m : ℝ)⁻¹) • v) - T^[n] xstar‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
      _ ≤ (m : ℝ) * (lubLip D (T^[n]) * ‖(xstar + ((m : ℝ)⁻¹) • v) - xstar‖) :=
          mul_le_mul_of_nonneg_left hdist hm_pos.le
      _ = (m : ℝ) * (lubLip D (T^[n]) * ((m : ℝ)⁻¹ * ‖v‖)) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm_pos]
      _ = lubLip D (T^[n]) * ‖v‖ := by
          rw [mul_left_comm (m : ℝ), ← mul_assoc (m : ℝ), mul_inv_cancel₀ hm_pos.ne', one_mul]
  refine le_of_tendsto_of_tendsto (tendsto_norm_pow_rpow_opSpectralRadius (fderiv ℝ T xstar))
    (tendsto_lubLip_iterate_rpow hT) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Real.rpow_le_rpow (norm_nonneg _) (hle_n n hn) (by positivity)

/-- **Uniform convergence of iterates on a bounded domain `D` when `lipNumber D T < 1`**:
`T^[n] x` converges uniformly on `D` to the unique fixed point `x^* ∈ D`. -/
theorem tendstoUniformlyOn_iterate_of_lipNumber_lt_one
    {M : Type*} [MetricSpace M] [CompleteSpace M]
    {D : Set M} (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_bdd : Bornology.IsBounded D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) (hlip : lipNumber D T < 1) :
    ∃ xstar ∈ D, T xstar = xstar ∧
      TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ xstar) atTop D := by
  obtain ⟨xstar, ⟨hxstar_mem, hxstar_fix, _⟩, _⟩ :=
    existsUnique_fixedPt_of_lipNumber_lt_one hD_ne hD_closed hT hlip
  obtain ⟨R, hR_sub⟩ := hD_bdd.subset_closedBall xstar
  let Rpos := max R 0
  have hdist_le : ∀ y ∈ D, dist y xstar ≤ Rpos := fun y hy ↦
    (mem_closedBall.mp (hR_sub hy)).trans (le_max_left R 0)
  let r := (lipNumber D T + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [lipNumber_nonneg D T]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrlip : lipNumber D T < r := by dsimp [r]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_lubLip_iterate_rpow hT).eventually_lt_const hrlip)
  have hfix_n : ∀ n : ℕ, T^[n] xstar = xstar := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hxstar_fix]
  have hbound : ∀ n ≥ max N 1, ∀ x ∈ D, dist (T^[n] x) xstar ≤ r ^ n * Rpos := fun n hn x hx ↦ by
    have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
    have hlt := hN n (le_trans (le_max_left N 1) hn)
    have hpow : lubLip D (T^[n]) ≤ r ^ n := by
      have hp := pow_le_pow_left₀ (Real.rpow_nonneg (lubLip_nonneg D _) _) hlt.le n
      rwa [← Real.rpow_natCast (lubLip D (T^[n]) ^ (1 / (n : ℝ))) n,
        ← Real.rpow_mul (lubLip_nonneg D _), one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'),
        Real.rpow_one] at hp
    calc dist (T^[n] x) xstar
        = dist (T^[n] x) (T^[n] xstar) := by rw [hfix_n n]
      _ ≤ lubLip D (T^[n]) * dist x xstar :=
          dist_le_lubLip_mul_dist (hT.iterate n).2 hx hxstar_mem
      _ ≤ r ^ n * Rpos := mul_le_mul hpow (hdist_le x hx) dist_nonneg (pow_nonneg hr0 n)
  refine ⟨xstar, hxstar_mem, hxstar_fix, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend_zero : Tendsto (fun n : ℕ ↦ r ^ n * Rpos) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const Rpos
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend_zero.eventually_lt_const hε)
  refine eventually_atTop.mpr ⟨max (max N 1) M₀, fun n hn x hx ↦ ?_⟩
  rw [dist_comm]
  exact (hbound n (le_trans (le_max_left _ _) hn) x hx).trans_lt
    (hM₀ n (le_trans (le_max_right _ _) hn))

/-- **Proposition 1(i) on bounded closed convex domains**: if `D` is nonempty, closed, bounded,
and convex in a real Banach space `E`, `T : E → E` is a `C¹` Lipschitz self-map on `D` with
`lipNumber D T < 1`, and the unique fixed point `x^*` lies in `interior D`, then
`lipNumber D T = opSpectralRadius (fderiv ℝ T x^*)`. -/
theorem lipNumber_eq_opSpectralRadius_fderiv_of_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD_closed : IsClosed D) (hD_bdd : Bornology.IsBounded D)
    (hD_conv : Convex ℝ D)
    {T : E → E} (hT : IsLipschitzSelfMap D T) (hlip : lipNumber D T < 1)
    (hT_diff : ∀ x ∈ interior D, DifferentiableAt ℝ T x)
    {xstar : E} (hxstar_int : xstar ∈ interior D) (hxstar_fix : T xstar = xstar)
    (hfderiv_cont : ContinuousAt (fderiv ℝ T) xstar) :
    lipNumber D T = opSpectralRadius (fderiv ℝ T xstar) := by
  have hxstar_mem : xstar ∈ D := interior_subset hxstar_int
  obtain ⟨x₀, _, _, hunif₀⟩ := tendstoUniformlyOn_iterate_of_lipNumber_lt_one
    ⟨xstar, hxstar_mem⟩ hD_closed hD_bdd hT hlip
  have hfix_j : ∀ j : ℕ, T^[j] xstar = xstar := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hxstar_fix]
  have hx₀_eq : x₀ = xstar := tendsto_nhds_unique (hunif₀.tendsto_at hxstar_mem)
    ((tendsto_const_nhds (x := xstar)).congr fun j ↦ (hfix_j j).symm)
  have hunif : TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ xstar) atTop D :=
    hx₀_eq ▸ hunif₀
  have hx_int : xstar ∈ interior D := hxstar_int
  have hle_right : opSpectralRadius (fderiv ℝ T xstar) ≤ lipNumber D T :=
    opSpectralRadius_fderiv_fixedPt_le_lipNumber hT hx_int hxstar_fix (hT_diff xstar hx_int)
  refine le_antisymm ?_ hle_right
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r := opSpectralRadius (fderiv ℝ T xstar) + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (opSpectralRadius_nonneg _) hε
  have hr_gt : opSpectralRadius (fderiv ℝ T xstar) < r := lt_add_of_pos_right _ hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_norm_pow_rpow_opSpectralRadius (fderiv ℝ T xstar)).eventually_lt_const hr_gt)
  let m := max N₁ 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₁ 1)
  have hm_lt : ‖(fderiv ℝ T xstar) ^ m‖ < r ^ m := by
    have h1 : ‖(fderiv ℝ T xstar) ^ m‖ ^ (1 / (m : ℝ)) < r := hN₁ m (le_max_left N₁ 1)
    have hp := pow_lt_pow_left₀ h1 (Real.rpow_nonneg (norm_nonneg _) _) hm_pos.ne'
    rwa [← Real.rpow_natCast (‖(fderiv ℝ T xstar) ^ m‖ ^ (1 / (m : ℝ))) m,
      ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (Nat.cast_ne_zero.mpr hm_pos.ne'),
      Real.rpow_one] at hp
  have hfix_j : ∀ j : ℕ, T^[j] xstar = xstar := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hxstar_fix]
  have hcont_at : (∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (T^[m]) y) ∧
      ContinuousAt (fun y : E ↦ fderiv ℝ (T^[m]) y) xstar ∧
      fderiv ℝ (T^[m]) xstar = (fderiv ℝ T xstar) ^ m := by
    suffices h : ∀ k : ℕ, (∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (T^[k]) y) ∧
        ContinuousAt (fun y : E ↦ fderiv ℝ (T^[k]) y) xstar ∧
        fderiv ℝ (T^[k]) xstar = (fderiv ℝ T xstar) ^ k from h m
    intro k
    induction k with
    | zero =>
      refine ⟨Eventually.of_forall fun _ ↦ differentiableAt_id, ?_, ?_⟩
      · have heq : (fun y : E ↦ fderiv ℝ (T^[0]) y) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
          ext1 y; simp
        rw [heq]
        exact continuousAt_const
      · simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rcases ih with ⟨hdiff_k, hcont_k, hval_k⟩
      have hT_ev_diff : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ T y := by
        filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
        exact hT_diff y hy
      have hTk_cont : ContinuousAt (T^[k]) xstar :=
        (hdiff_k.self_of_nhds).continuousAt
      have hT_comp_diff : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ T (T^[k] y) := by
        have ht : Tendsto (T^[k]) (𝓝 xstar) (𝓝 xstar) := by
          simpa only [hfix_j k] using hTk_cont.tendsto
        exact ht.eventually hT_ev_diff
      have hsucc_diff : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (T^[k + 1]) y := by
        filter_upwards [hdiff_k, hT_comp_diff] with y hyk hyT
        rw [Function.iterate_succ']
        exact hyT.comp y hyk
      have hcomp_eq : (fun y : E ↦ fderiv ℝ (T^[k + 1]) y) =ᶠ[𝓝 xstar]
          (fun y : E ↦ (fderiv ℝ T (T^[k] y)).comp (fderiv ℝ (T^[k]) y)) := by
        filter_upwards [hdiff_k, hT_comp_diff] with y hyk hyT
        rw [Function.iterate_succ']
        exact fderiv_comp y hyT hyk
      have hcont_prod : ContinuousAt
          (fun y : E ↦ (fderiv ℝ T (T^[k] y)).comp (fderiv ℝ (T^[k]) y)) xstar := by
        have h1 : ContinuousAt (fun y : E ↦ fderiv ℝ T (T^[k] y)) xstar := by
          refine ContinuousAt.comp ?_ hTk_cont
          simpa only [hfix_j k] using hfderiv_cont
        exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousAt.comp₂ h1 hcont_k
      refine ⟨hsucc_diff, hcont_prod.congr hcomp_eq.symm, ?_⟩
      have heq0 := hcomp_eq.self_of_nhds
      dsimp only at heq0
      rw [heq0, hfix_j k, hval_k, pow_succ', ContinuousLinearMap.mul_def]
  have hnorm_ev : ∀ᶠ y in 𝓝 xstar, DifferentiableAt ℝ (T^[m]) y ∧ ‖fderiv ℝ (T^[m]) y‖ < r ^ m :=
    hcont_at.1.and
      ((hcont_at.2.1.norm).eventually (by simpa only [hcont_at.2.2] using gt_mem_nhds hm_lt))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnorm_ev
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ_pos)
  have hball_lub : lubLip (D ∩ ball xstar δ) (T^[m]) ≤ r ^ m := by
    have hball_conv : Convex ℝ (D ∩ ball xstar δ) := hD_conv.inter (convex_ball xstar δ)
    have hball_int : (interior (D ∩ ball xstar δ)).Nonempty := by
      rw [interior_inter, isOpen_ball.interior_eq]
      exact ⟨xstar, hx_int, mem_ball_self hδ_pos⟩
    have : Nonempty (interior (D ∩ ball xstar δ)) := hball_int.to_subtype
    have hTm_lip_sub : IsLipschitzOn (D ∩ ball xstar δ) (T^[m]) := by
      rcases (hT.iterate m).2 with ⟨Km, hKm⟩
      exact ⟨Km, hKm.mono inter_subset_left⟩
    have hTm_cont_sub : ContinuousOn (T^[m]) (D ∩ ball xstar δ) := by
      rcases (isLipschitzOn_iff_exists_real D (T^[m])).mp (hT.iterate m).2 with ⟨L, _, hLL⟩
      rw [Metric.continuousOn_iff]
      intro x hx ε' hε'
      refine ⟨ε' / (L + 1), div_pos hε' (by positivity), fun y hy hxy ↦ ?_⟩
      calc dist (T^[m] y) (T^[m] x)
          ≤ L * dist y x := hLL y hy.1 x hx.1
        _ ≤ (L + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L + 1) * (ε' / (L + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε' := mul_div_cancel₀ _ (by positivity)
    have hTm_diff_int : ∀ y ∈ interior (D ∩ ball xstar δ), DifferentiableAt ℝ (T^[m]) y := by
      intro y hy
      rw [interior_inter, isOpen_ball.interior_eq] at hy
      exact (hδ_ball y (mem_ball.mp hy.2)).1
    rw [lubLip_eq_iSup_opNorm_fderiv hball_conv hball_int hTm_cont_sub hTm_diff_int hTm_lip_sub]
    refine ciSup_le fun y ↦ ?_
    have hy2 : y.1 ∈ ball xstar δ := (interior_subset y.2).2
    exact (hδ_ball y.1 (mem_ball.mp hy2)).2.le
  have hTm_lip_ball : IsLipschitzOn (D ∩ ball xstar δ) (T^[m]) := by
    rcases (hT.iterate m).2 with ⟨Km, hKm⟩
    exact ⟨Km, hKm.mono inter_subset_left⟩
  let C₀ := max (lubLip D (T^[K₀])) 1
  have hC₀_pos : 0 < C₀ := by positivity
  have h_block : ∀ q : ℕ, lubLip D (T^[q * m + K₀]) ≤ C₀ * (r ^ m) ^ q := by
    intro q
    induction q with
    | zero =>
      simpa only [zero_mul, zero_add, pow_zero, mul_one] using le_max_left (lubLip D (T^[K₀])) 1
    | succ q ih =>
      have hidx : (q + 1) * m + K₀ = m + (q * m + K₀) := by ring
      rw [hidx, Function.iterate_add]
      have hmaps : MapsTo (T^[q * m + K₀]) D (D ∩ ball xstar δ) := fun x hx ↦ by
        refine ⟨(hT.1.iterate _ hx), ?_⟩
        rw [mem_ball, dist_comm]
        exact hK₀ (q * m + K₀) (by omega) x hx
      calc lubLip D (T^[m] ∘ T^[q * m + K₀])
          ≤ lubLip (D ∩ ball xstar δ) (T^[m]) * lubLip D (T^[q * m + K₀]) :=
            lubLip_comp_le hTm_lip_ball (hT.iterate _).2 hmaps
        _ ≤ r ^ m * (C₀ * (r ^ m) ^ q) :=
            mul_le_mul hball_lub ih (lubLip_nonneg D _) (pow_nonneg hr_pos.le m)
        _ = C₀ * (r ^ m) ^ (q + 1) := by rw [pow_succ']; ring
  have hlim_pow : Tendsto (fun q : ℕ ↦ ((q : ℝ) * m + K₀)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hm_pos)).atTop_add
        tendsto_const_nhds
  have h1 : Tendsto (fun q : ℕ ↦ C₀ ^ (1 / ((q * m + K₀ : ℕ) : ℝ))) atTop (𝓝 1) := by
    have ht : Tendsto (fun q : ℕ ↦ C₀ ^ (((q : ℝ) * m + K₀)⁻¹)) atTop (𝓝 (C₀ ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow hC₀_pos.ne').tendsto 0).comp hlim_pow
    rw [Real.rpow_zero] at ht
    simpa only [one_div, Nat.cast_add, Nat.cast_mul] using ht
  have hexp_lim : Tendsto (fun q : ℕ ↦ ((q : ℝ) * m) / ((q * m + K₀ : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun q : ℕ ↦ (1 : ℝ) / (1 + (K₀ : ℝ) / ((q : ℝ) * (m : ℝ))))
        atTop (𝓝 (1 / (1 + 0))) := by
      refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by norm_num)
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hm_pos))
    rw [add_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hqm : (q : ℝ) * (m : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hm_pos.ne')
    push_cast
    field_simp [hqm]
  have h2 : Tendsto (fun q : ℕ ↦ ((r ^ m) ^ q) ^ (1 / ((q * m + K₀ : ℕ) : ℝ)))
      atTop (𝓝 r) := by
    have hrpow : Tendsto (fun q : ℕ ↦ r ^ (((q : ℝ) * m) / ((q * m + K₀ : ℕ) : ℝ)))
        atTop (𝓝 (r ^ (1 : ℝ))) :=
      ((Real.continuous_const_rpow hr_pos.ne').tendsto 1).comp hexp_lim
    rw [Real.rpow_one] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q _
    rw [← pow_mul, ← Real.rpow_natCast r (m * q), ← Real.rpow_mul hr_pos.le]
    congr 2
    rw [Nat.cast_mul, mul_comm (m : ℝ) (q : ℝ), one_div, div_eq_mul_inv]
  have hlim_rhs : Tendsto (fun q : ℕ ↦
      (C₀ * (r ^ m) ^ q) ^ (1 / ((q * m + K₀ : ℕ) : ℝ))) atTop (𝓝 r) := by
    have hm1 := h1.mul h2
    rw [one_mul] at hm1
    refine hm1.congr' (Eventually.of_forall fun q ↦ ?_)
    exact (Real.mul_rpow hC₀_pos.le (pow_nonneg (pow_nonneg hr_pos.le m) q)).symm
  have hlim_lhs : Tendsto (fun q : ℕ ↦
      (lubLip D (T^[q * m + K₀])) ^ (1 / ((q * m + K₀ : ℕ) : ℝ))) atTop (𝓝 (lipNumber D T)) := by
    have hidx_tend : Tendsto (fun q : ℕ ↦ q * m + K₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by
        have hqm : q ≤ q * m := Nat.le_mul_of_pos_right q hm_pos
        omega⟩
    exact (tendsto_lubLip_iterate_rpow hT).comp hidx_tend
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact Real.rpow_le_rpow (lubLip_nonneg D _) (h_block q) (by positivity)

end OpSpectralRadius

end Papers.arxiv_2604_24037
