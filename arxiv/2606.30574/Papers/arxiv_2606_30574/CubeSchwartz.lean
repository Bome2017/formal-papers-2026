module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.CubeBesovModel
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Schwartz Rescaling, Integration-by-Parts Witnesses, and Density Perturbations on `[0, 1]^d`

Formalization of Schwartz rescaling, dyadic subcube grid corners, disjoint-support `L^{p'}` norm
scaling, and the witness-pair construction used in Section 3.2 (Corollary 1) of Balakrishnan
(`arXiv:2606.30574v1`).

## Main declarations
* `Papers.«arxiv-2606.30574».schwartzRescale`, `schwartzRescale_apply`, `toComplex`, `gridCorner`
* `Papers.«arxiv-2606.30574».hasCompactSupport_iterate_lineDerivOp`,
  `Papers.«arxiv-2606.30574».hasCompactSupport_iterate_laplacian`,
  `Papers.«arxiv-2606.30574».iterate_lineDerivOp_schwartzRescale`,
  `iterate_laplacian_schwartzRescale`, `norm_toLp_sum_disjoint_schwartzRescale`
* `Papers.«arxiv-2606.30574».exists_witness_pair`, `mem_besovDensityClass_one_add`,
  `integral_withDensity_one_add_mul`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace Laplacian LineDeriv NNReal RealInnerProductSpace
open scoped SchwartzMap Topology

namespace Papers.arxiv_2606_30574

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev SR (d : ℕ) := 𝓢(Euc d, ℝ)
private abbrev SC (d : ℕ) := 𝓢(Euc d, ℂ)

section SchwartzRescalingAndIBP

private def affineHomeo {d : ℕ} (r : ℝ) (hr : r ≠ 0) (x₀ : Euc d) : Euc d ≃ₜ Euc d where
  toFun x := r • (x - x₀)
  invFun y := x₀ + r⁻¹ • y
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ hr]
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ hr]
  continuous_toFun := (continuous_id.sub continuous_const).const_smul r
  continuous_invFun := continuous_const.add (continuous_id.const_smul r⁻¹)

/-- Affine rescaling `x ↦ f (r • (x - x₀))` of a compactly supported real Schwartz function. -/
def schwartzRescale {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hcpt : HasCompactSupport (f : EuclideanSpace ℝ (Fin d) → ℝ))
    {r : ℝ} (hr : r ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  (hcpt.comp_homeomorph (affineHomeo r hr x₀)).toSchwartzMap
    ((f.smooth (⊤ : ℕ∞)).comp ((contDiff_id.sub contDiff_const).const_smul r))

/-- Pointwise evaluation of `schwartzRescale`. -/
@[simp]
theorem schwartzRescale_apply {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hcpt : HasCompactSupport (f : EuclideanSpace ℝ (Fin d) → ℝ)) {r : ℝ} (hr : r ≠ 0)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    schwartzRescale f hcpt hr x₀ x = f (r • (x - x₀)) := by rfl

/-- Support inclusion for iterated directional derivatives of a Schwartz function. -/
theorem tsupport_iterate_lineDerivOp_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ E] (v : E) (f : 𝓢(E, F)) (k : ℕ) :
    tsupport (((∂_{v})^[k] f : 𝓢(E, F)) : E → F) ⊆ tsupport (f : E → F) := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (SchwartzMap.tsupport_lineDerivOp_subset v _).trans ih

/-- Compactness of support for iterated directional derivatives of a compactly supported
Schwartz function. -/
theorem hasCompactSupport_iterate_lineDerivOp {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ E] (v : E) (f : 𝓢(E, F))
    (hcpt : HasCompactSupport (f : E → F)) (k : ℕ) :
    HasCompactSupport (((∂_{v})^[k] f : 𝓢(E, F)) : E → F) :=
  HasCompactSupport.of_support_subset_isCompact hcpt.isCompact fun _ hx ↦
    tsupport_iterate_lineDerivOp_subset v f k (subset_tsupport _ hx)

private theorem lineDerivOp_schwartzRescale {d : ℕ} (f : SR d)
    (hcpt : HasCompactSupport (f : Euc d → ℝ)) {r : ℝ} (hr : r ≠ 0) (x₀ v : Euc d) :
    ∂_{v} (schwartzRescale f hcpt hr x₀) = r • schwartzRescale (∂_{v} f)
      (by simpa only [Function.iterate_one] using hasCompactSupport_iterate_lineDerivOp v f hcpt 1)
      hr x₀ := by
  ext x; rw [smul_apply, smul_eq_mul, schwartzRescale_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h1 : HasFDerivAt (fun y : Euc d ↦ r • (y - x₀))
      (r • ContinuousLinearMap.id ℝ (Euc d)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).const_smul r
  rw [show (schwartzRescale f hcpt hr x₀ : _ → ℝ) = (f : _ → ℝ) ∘ fun y ↦ r • (y - x₀) from rfl,
    (f.differentiableAt.hasFDerivAt.comp x h1).fderiv]; simp [smul_eq_mul]

/-- Scaling identity for iterated directional derivatives of `schwartzRescale`. -/
theorem iterate_lineDerivOp_schwartzRescale {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hcpt : HasCompactSupport (f : EuclideanSpace ℝ (Fin d) → ℝ)) {r : ℝ} (hr : r ≠ 0)
    (x₀ v : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (hNcpt : HasCompactSupport
      (((∂_{v})^[N] f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (∂_{v})^[N] (schwartzRescale f hcpt hr x₀) =
      (r ^ N) • schwartzRescale ((∂_{v})^[N] f) hNcpt hr x₀ := by
  induction N with
  | zero => ext x; simp [schwartzRescale_apply]
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih (hasCompactSupport_iterate_lineDerivOp v f hcpt N),
      LineDerivSMul.lineDerivOp_smul, lineDerivOp_schwartzRescale]
    ext x; simp only [smul_apply, smul_eq_mul, schwartzRescale_apply]
    rw [Function.iterate_succ_apply', pow_succ']; ring

private theorem tsupport_laplacian_subset {d : ℕ} (f : SR d) :
    tsupport ((Δ f : SR d) : Euc d → ℝ) ⊆ tsupport (f : Euc d → ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
  rw [Function.mem_support, show ((Δ f : SR d) : _ → ℝ) x =
      ∑ i : Fin d, ((∂_{b i} (∂_{b i} f) : SR d) : _ → ℝ) x by
    rw [SchwartzMap.laplacian_eq_sum b f]; simp] at hx
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact SchwartzMap.tsupport_lineDerivOp_subset (b i) f
    (SchwartzMap.tsupport_lineDerivOp_subset (b i) (∂_{b i} f) (subset_tsupport _ hi))

/-- Support inclusion for iterated Laplacians of a Schwartz function. -/
theorem tsupport_iterate_laplacian_subset {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : ℕ) :
    tsupport (((Δ^[k] f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ)) ⊆
      tsupport (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (tsupport_laplacian_subset _).trans ih

/-- Compactness of support for iterated Laplacians of a compactly supported Schwartz function. -/
theorem hasCompactSupport_iterate_laplacian {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hcpt : HasCompactSupport (f : EuclideanSpace ℝ (Fin d) → ℝ)) (m : ℕ) :
    HasCompactSupport
      (((Δ^[m] f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ)) :=
  HasCompactSupport.of_support_subset_isCompact hcpt.isCompact fun _ hx ↦
    tsupport_iterate_laplacian_subset f m (subset_tsupport _ hx)

/-- Scaling identity for iterated Laplacians of `schwartzRescale`. -/
theorem iterate_laplacian_schwartzRescale {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hcpt : HasCompactSupport (f : EuclideanSpace ℝ (Fin d) → ℝ)) {r : ℝ} (hr : r ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    (Δ^[m] (schwartzRescale f hcpt hr x₀) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) = (r ^ (2 * m)) •
      schwartzRescale (Δ^[m] f) (hasCompactSupport_iterate_laplacian f hcpt m) hr x₀ := by
  induction m with
  | zero => ext x; simp [schwartzRescale_apply]
  | succ m ih =>
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hm := hasCompactSupport_iterate_laplacian f hcpt m
    have hL : (Δ^[m + 1] (schwartzRescale f hcpt hr x₀) : SR d) =
        ∑ i : Fin d, ∂_{b i} (∂_{b i} ((r ^ (2 * m)) • schwartzRescale (Δ^[m] f) hm hr x₀)) :=
      by rw [Function.iterate_succ_apply', ih, SchwartzMap.laplacian_eq_sum b]
    have hR : (Δ^[m + 1] f : SR d) = ∑ i : Fin d, ∂_{b i} (∂_{b i} (Δ^[m] f)) := by
      rw [Function.iterate_succ_apply', SchwartzMap.laplacian_eq_sum b]
    ext x; rw [congr_fun (congr_arg DFunLike.coe hL) x, smul_apply, smul_eq_mul,
      schwartzRescale_apply, congr_fun (congr_arg DFunLike.coe hR) (r • (x - x₀))]
    simp only [sum_apply, LineDerivSMul.lineDerivOp_smul, smul_apply, smul_eq_mul]
    have hterm : ∀ i : Fin d, ∂_{b i} (∂_{b i} (schwartzRescale (Δ^[m] f) hm hr x₀)) x =
        r ^ 2 * (∂_{b i} (∂_{b i} (Δ^[m] f))) (r • (x - x₀)) := fun i ↦ by
      simpa [Function.iterate_succ, Function.iterate_zero, schwartzRescale_apply] using
        congr_fun (congr_arg DFunLike.coe (iterate_lineDerivOp_schwartzRescale (Δ^[m] f)
          hm hr x₀ (b i) 2 (hasCompactSupport_iterate_lineDerivOp (b i) (Δ^[m] f) hm 2))) x
    simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, ← pow_add, show 2 * m + 2 = 2 * (m + 1) by ring]

/-- Change of variables `∫ f (r • (x - x₀)) dx = (r ^ d)⁻¹ * ∫ f(u) du` for `r > 0`. -/
theorem integral_comp_affine {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : 0 < r)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ∫ x, f (r • (x - x₀)) = (r ^ d)⁻¹ * ∫ u, f u := by
  rw [show (fun x : Euc d ↦ f (r • (x - x₀))) = fun x ↦ (fun y ↦ f (r • y)) (x - x₀) from rfl,
    integral_sub_right_eq_self (fun y : Euc d ↦ f (r • y)) x₀,
    Measure.integral_comp_smul volume f r]
  have hfr : Module.finrank ℝ (Euc d) = d := by simp
  rw [hfr, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d)), smul_eq_mul]

private theorem exists_unitCube_bump (d : ℕ) :
    ∃ η : SR d, HasCompactSupport (η : Euc d → ℝ) ∧
      tsupport (η : Euc d → ℝ) ⊆ interior (unitCube d) ∧ (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧
      η ((WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1 / 2) = 1 := by
  let c₀ : Euc d := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1 / 2
  have hc₀ : c₀ ∈ interior (unitCube d) := by
    rw [interior_unitCube]; intro _; change (1 / 2 : ℝ) ∈ Ioo 0 1; norm_num
  obtain ⟨_, hη_s, hη_r, hη_1, hη_c, hη_sup⟩ :=
    isCompact_singleton.exists_contDiff_cutoff isOpen_interior (singleton_subset_iff.mpr hc₀)
  exact ⟨hη_c.toSchwartzMap hη_s, hη_c, hη_sup, fun x ↦ (hη_r (mem_range_self x)).1,
    fun x ↦ (hη_r (mem_range_self x)).2, interior_subset (hη_1 (mem_singleton c₀))⟩

private theorem integral_lineDerivOp_eq_zero_of_hasCompactSupport {d : ℕ} (f : SR d)
    (hf_cpt : HasCompactSupport (f : Euc d → ℝ)) (v : Euc d) : ∫ x, ∂_{v} f x = 0 := by
  simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (f.smooth 1) hf_cpt v

private theorem integral_mul_iterate_lineDerivOp {d : ℕ} (f g : SR d) (v : Euc d) (m : ℕ) :
    ∫ x, f x * ((∂_{v})^[m] g) x = (-1 : ℝ) ^ m * ∫ x, ((∂_{v})^[m] f) x * g x := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih (∂_{v} g)]
    have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
      (μ := (volume : Measure (Euc d))) ((∂_{v})^[m] f) g (ContinuousLinearMap.mul ℝ ℝ) v
    simp only [ContinuousLinearMap.mul_apply'] at hibp; rw [hibp]; ring

private theorem integral_iterate_lineDerivOp_sq_pos {d : ℕ} (hd : 1 ≤ d) (η : SR d)
    (hη_supp : tsupport (η : Euc d → ℝ) ⊆ interior (unitCube d))
    (hη_one : η ((WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1 / 2) = 1) (m : ℕ) :
    0 < ∫ x, (((∂_{(PiLp.single 2 ⟨0, hd⟩ 1 : Euc d)})^[m] η) x) ^ 2 := by
  let e₀ : Euc d := PiLp.single 2 ⟨0, hd⟩ 1
  let c₀ : Euc d := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1 / 2
  let u : SR d := (∂_{e₀})^[m] η
  have huint : Integrable (fun x ↦ u x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (u.memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  change 0 < ∫ x, u x ^ 2
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) huint]
  have hne : ∃ x, u x ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hdown : ∀ k ≤ m, ∀ t : ℝ, ((∂_{e₀})^[m - k] η) (c₀ + t • e₀) = 0 := by
      intro k hk; induction k with
      | zero => intro t; simpa [u] using hzero (c₀ + t • e₀)
      | succ k ih =>
        intro t; let w := (∂_{e₀})^[m - (k + 1)] η
        have hg_d : ∀ s, HasDerivAt (fun r ↦ w (c₀ + r • e₀))
            (((∂_{e₀})^[m - k] η) (c₀ + s • e₀)) s := fun s ↦ by
          rw [show m - k = (m - (k + 1)) + 1 by omega, Function.iterate_succ_apply',
            SchwartzMap.lineDerivOp_apply_eq_fderiv]
          exact w.differentiableAt.hasFDerivAt.comp_hasDerivAt s
            (by simpa using ((hasDerivAt_id s).smul_const e₀).const_add c₀)
        have hout : c₀ + (2 : ℝ) • e₀ ∉ interior (unitCube d) := by
          rw [interior_unitCube]; intro hmem; have h0 := (hmem ⟨0, hd⟩).2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show c₀ ⟨0, hd⟩ = 1 / 2 from rfl,
            e₀, PiLp.single_apply, ↓reduceIte, mul_one] at h0; linarith
        rw [is_const_of_deriv_eq_zero (fun s ↦ (hg_d s).differentiableAt)
          (fun s ↦ by rw [(hg_d s).deriv, ih (Nat.le_of_succ_le hk) s]) t 2]
        exact image_eq_zero_of_notMem_tsupport fun h ↦
          hout (hη_supp (tsupport_iterate_lineDerivOp_subset e₀ η (m - (k + 1)) h))
    have h0 := hdown m le_rfl 0
    simp only [Nat.sub_self, Function.iterate_zero, id_eq, zero_smul, add_zero] at h0
    exact one_ne_zero (hη_one.symm.trans h0)
  obtain ⟨x₀, hx₀⟩ := hne
  exact (isClosed_singleton.isOpen_compl.preimage (u.continuous.pow 2)).measure_pos volume
    ⟨x₀, by simp [hx₀]⟩

/-- Embed a real Schwartz function into complex-valued Schwartz space via `Complex.ofRealCLM`. -/
def toComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E, ℝ)) : 𝓢(E, ℂ) := f.postcompCLM Complex.ofRealCLM

/-- Pointwise evaluation of `toComplex`. -/
@[simp]
theorem toComplex_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E, ℝ)) (x : E) : toComplex f x = (f x : ℂ) := by rfl

/-- Real scalar multiplication commutes with `toComplex`. -/
theorem toComplex_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : 𝓢(E, ℝ)) : toComplex (c • f) = (c : ℂ) • toComplex f := by
  ext x; simp [toComplex_apply]

/-- Iterated directional derivatives commute with `toComplex`. -/
theorem toComplex_iterate_lineDerivOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E) (N : ℕ) (f : 𝓢(E, ℝ)) :
    toComplex ((∂_{v})^[N] f) = (∂_{v})^[N] (toComplex f) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [toComplex]; rw [← TauCeti.lineDerivOp_postcompCLM v Complex.ofRealCLM]
    exact congr_arg (∂_{v}) ih

/-- Iterated Laplacians commute with `toComplex`. -/
theorem toComplex_iterate_laplacian {d : ℕ} (m : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    toComplex (Δ^[m] f) = Δ^[m] (toComplex f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [toComplex]; rw [← TauCeti.laplacian_postcompCLM Complex.ofRealCLM]; exact congr_arg Δ ih

/-- Tempered-distribution pairing of `toComplex f` against a complex Schwartz test function. -/
theorem toTemperedDistribution_toComplex_apply {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ((toComplex f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) ψ) = ∫ x, (f x : ℂ) * ψ x := by
  rw [SchwartzMap.coe_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [toComplex_apply, smul_eq_mul, mul_comm])

/-- Lower-left corner `a / 2^k` of a dyadic subcube indexed by `a : Fin d → Fin (2 ^ k)`. -/
def gridCorner (d k : ℕ) (a : Fin d → Fin (2 ^ k)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ ((a i : ℝ) / (2 ^ k : ℝ))

/-- Coordinate evaluation of `gridCorner`. -/
@[simp]
theorem gridCorner_apply {d k : ℕ} (a : Fin d → Fin (2 ^ k)) (i : Fin d) :
    gridCorner d k a i = (a i : ℝ) / (2 ^ k : ℝ) := by rfl

/-- If `2^k • (x - gridCorner d k a)` lies in `(0, 1)^d`, then `x ∈ (0, 1)^d`. -/
theorem mem_interior_unitCube_of_smul_sub_mem {d k : ℕ} (a : Fin d → Fin (2 ^ k))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : (2 : ℝ) ^ k • (x - gridCorner d k a) ∈ interior (unitCube d)) :
    x ∈ interior (unitCube d) := by
  rw [interior_unitCube] at hx ⊢; intro i; have hi := hx i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, gridCorner_apply, mem_Ioo] at hi ⊢
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have ha1 : (a i : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (a i).isLt
  rw [mul_sub, mul_div_cancel₀ _ h2k.ne'] at hi
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (a i)]

/-- Disjointness of open dyadic subcubes: if `x` maps inside `(0, 1)^d` for both `a` and `b`,
then `a = b`. -/
theorem eq_of_smul_sub_mem_interior {d k : ℕ} {a b : Fin d → Fin (2 ^ k)}
    {x : EuclideanSpace ℝ (Fin d)}
    (ha : (2 : ℝ) ^ k • (x - gridCorner d k a) ∈ interior (unitCube d))
    (hb : (2 : ℝ) ^ k • (x - gridCorner d k b) ∈ interior (unitCube d)) : a = b := by
  ext i; rw [interior_unitCube] at ha hb; have hai := ha i; have hbi := hb i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, gridCorner_apply, mem_Ioo] at hai hbi
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)] at hai hbi
  exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith [hai.1, hbi.2] :
    ((a i : ℕ) : ℝ) < ((b i : ℕ) : ℝ) + 1))) (Nat.lt_succ_iff.mp (by exact_mod_cast
      (by linarith [hbi.1, hai.2] : ((b i : ℕ) : ℝ) < ((a i : ℕ) : ℝ) + 1)))

/-- On subcube `a₀`, a dyadic sum reduces to its single `a₀` term. -/
theorem dyadic_sum_eq_single_of_mem {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_supp : tsupport f ⊆ interior (unitCube d)) (c : (Fin d → Fin (2 ^ k)) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {a₀ : Fin d → Fin (2 ^ k)}
    (ha₀ : (2 : ℝ) ^ k • (x - gridCorner d k a₀) ∈ interior (unitCube d)) :
    ∑ a, c a * f ((2 : ℝ) ^ k • (x - gridCorner d k a)) =
      c a₀ * f ((2 : ℝ) ^ k • (x - gridCorner d k a₀)) :=
  Finset.sum_eq_single a₀ (fun b _ hba ↦ by
    have hnb : (2 : ℝ) ^ k • (x - gridCorner d k b) ∉ interior (unitCube d) := fun hb ↦
      hba (eq_of_smul_sub_mem_interior hb ha₀)
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hnb (hf_supp hm)])
    (fun h ↦ absurd (Finset.mem_univ a₀) h)

private theorem dyadic_sum_eq_zero_of_notMem {d k : ℕ} {f : Euc d → ℝ}
    (hf_supp : tsupport f ⊆ interior (unitCube d)) (c : (Fin d → Fin (2 ^ k)) → ℝ) (x : Euc d)
    (hnot : ¬∃ a₀, (2 : ℝ) ^ k • (x - gridCorner d k a₀) ∈ interior (unitCube d)) :
    ∑ a, c a * f ((2 : ℝ) ^ k • (x - gridCorner d k a)) = 0 :=
  Finset.sum_eq_zero fun b _ ↦ by
    have hnb : (2 : ℝ) ^ k • (x - gridCorner d k b) ∉ interior (unitCube d) := fun hb ↦ hnot ⟨b, hb⟩
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hnb (hf_supp hm)]

/-- Pointwise `L^∞` bound on a dyadic linear combination with coefficients bounded by `1`. -/
theorem dyadic_sum_abs_le {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_supp : tsupport f ⊆ interior (unitCube d)) {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ x, |f x| ≤ M) (c : (Fin d → Fin (2 ^ k)) → ℝ) (hc : ∀ a, |c a| ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |∑ a, c a * f ((2 : ℝ) ^ k • (x - gridCorner d k a))| ≤ M := by
  by_cases hex : ∃ a₀, (2 : ℝ) ^ k • (x - gridCorner d k a₀) ∈ interior (unitCube d)
  · obtain ⟨a₀, ha₀⟩ := hex; rw [dyadic_sum_eq_single_of_mem hf_supp c x ha₀, abs_mul]
    exact (mul_le_mul (hc a₀) (hf_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [dyadic_sum_eq_zero_of_notMem hf_supp c x hex, abs_zero]; exact hM

/-- `L^{p'}` norm invariance of a sum of disjointly supported dyadic rescalings. -/
theorem norm_toLp_sum_disjoint_schwartzRescale {d k : ℕ} (p' : ℝ≥0∞) [Fact (1 ≤ p')]
    (hp' : p' ≠ ⊤) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hu : HasCompactSupport (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hu_supp : tsupport (u : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d))
    (c : (Fin d → Fin (2 ^ k)) → ℝ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ a, |c a| ≤ M) :
    ‖(toComplex (∑ a : Fin d → Fin (2 ^ k),
        c a • schwartzRescale u hu (by positivity : (2 : ℝ) ^ k ≠ 0)
          (gridCorner d k a))).toLp p'‖ ≤ M * ‖(toComplex u).toLp p'‖ := by
  let r : ℝ := (2 : ℝ) ^ k; have hr : 0 < r := by positivity
  let f_a : (Fin d → Fin (2 ^ k)) → Euc d → ℂ :=
    fun a x ↦ (c a : ℂ) * (u (r • (x - gridCorner d k a)) : ℂ)
  have hsum_eq : (toComplex (∑ a : Fin d → Fin (2 ^ k),
      c a • schwartzRescale u hu hr.ne' (gridCorner d k a)) : _ → ℂ) = fun x ↦ ∑ a, f_a a x := by
    ext x; simp [toComplex_apply, schwartzRescale_apply, f_a, r]
  have hdisj : ∀ a b : Fin d → Fin (2 ^ k), a ≠ b → ∀ x, f_a a x ≠ 0 → f_a b x = 0 := by
    intro a b hab x ha
    have hua : u (r • (x - gridCorner d k a)) ≠ 0 := fun hz ↦ ha (by simp [f_a, hz])
    by_contra hzb
    have hub : u (r • (x - gridCorner d k b)) ≠ 0 := fun hz ↦ hzb (by simp [f_a, hz])
    exact hab (eq_of_smul_sub_mem_interior
      (hu_supp (subset_tsupport _ hua)) (hu_supp (subset_tsupport _ hub)))
  have hf_meas : ∀ a, AEStronglyMeasurable (f_a a) volume := fun a ↦
    (continuous_const.mul (Complex.continuous_ofReal.comp (u.continuous.comp
      ((continuous_id.sub continuous_const).const_smul r)))).aestronglyMeasurable
  have hp0 : p' ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hpr : 0 < p'.toReal := ENNReal.toReal_pos hp0 hp'
  have hfa_norm : ∀ a, eLpNorm (f_a a) p' volume ≤ ENNReal.ofReal M *
      ENNReal.ofReal (r ^ (-((d : ℝ) / p'.toReal))) * eLpNorm (toComplex u) p' volume := fun a ↦ by
    have hm : eLpNorm (fun x ↦ (toComplex u) (r • (x - gridCorner d k a))) p' volume =
        eLpNorm (fun y : Euc d ↦ (toComplex u) (r • y)) p' volume :=
      eLpNorm_comp_measurePreserving
        ((toComplex u).continuous.comp (continuous_id.const_smul r)).aestronglyMeasurable
        (measurePreserving_sub_right _ (gridCorner d k a))
    rw [show f_a a = (c a : ℂ) • fun x ↦ (toComplex u) (r • (x - gridCorner d k a)) from rfl,
      eLpNorm_const_smul, hm, show (fun y : Euc d ↦ (toComplex u) (r • y)) =
        fun y ↦ (toComplex u) ((r⁻¹)⁻¹ • y) by simp,
      Measure.eLpNorm_comp_inv_smul volume (toComplex u) (inv_ne_zero hr.ne') p']
    have hfr : Module.finrank ℝ (Euc d) = d := by simp
    rw [hfr, abs_of_nonneg (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ zero_le) zero_le
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hc a)
  have hpt : ∀ x, ‖∑ a, f_a a x‖ₑ ^ p'.toReal = ∑ a, ‖f_a a x‖ₑ ^ p'.toReal := fun x ↦ by
    by_cases hex : ∃ a₀, f_a a₀ x ≠ 0
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [Finset.sum_eq_single a₀ (fun b _ hba ↦ hdisj a₀ b hba.symm x ha₀)
          (fun h ↦ absurd (Finset.mem_univ a₀) h),
        Finset.sum_eq_single a₀ (fun b _ hba ↦ by rw [hdisj a₀ b hba.symm x ha₀, eNorm_zero,
          ENNReal.zero_rpow_of_pos hpr]) (fun h ↦ absurd (Finset.mem_univ a₀) h)]
    · push Not at hex; simp [hex, ENNReal.zero_rpow_of_pos hpr]
  have hsum_le : ∫⁻ x, ‖∑ a, f_a a x‖ₑ ^ p'.toReal ∂volume ≤
      (ENNReal.ofReal M * eLpNorm (toComplex u) p' volume) ^ p'.toReal := by
    simp_rw [hpt]; rw [lintegral_finsetSum' Finset.univ fun a _ ↦
      (hf_meas a).aemeasurable.eNorm.pow_const p'.toReal]
    have hterm : ∀ a, ∫⁻ x, ‖f_a a x‖ₑ ^ p'.toReal ∂volume ≤
        (ENNReal.ofReal M * ENNReal.ofReal (r ^ (-((d : ℝ) / p'.toReal))) *
          eLpNorm (toComplex u) p' volume) ^ p'.toReal := fun a ↦ by
      have h1 := eLpNorm_eq_eLpNorm' hp0 hp' (hf_meas a); rw [eLpNorm'_eq_lintegral_eNorm] at h1
      have h2 := congr_arg (fun z : ℝ≥0∞ ↦ z ^ p'.toReal) h1
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h2
      exact h2.symm ▸ ENNReal.rpow_le_rpow (hfa_norm a) hpr.le
    have hrp :
        ENNReal.ofReal (r ^ (-((d : ℝ) / p'.toReal))) ^ p'.toReal = ENNReal.ofReal ((r ^ d)⁻¹) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hr.le, neg_mul,
        div_mul_cancel₀ _ hpr.ne', Real.rpow_neg hr.le, Real.rpow_natCast]
    refine (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul,
      show (((2 ^ k) ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (r ^ d) by dsimp [r]; norm_cast,
      ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hpr.le,
      hrp, mul_left_comm (ENNReal.ofReal (r ^ d)), ← ENNReal.ofReal_mul (pow_nonneg hr.le d),
      mul_inv_cancel₀ (pow_pos hr d).ne', ENNReal.ofReal_one, mul_one,
      ← ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
  have hle_enn : eLpNorm (fun x ↦ ∑ a, f_a a x) p' volume ≤
      ENNReal.ofReal M * eLpNorm (toComplex u) p' volume := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp'
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦ hf_meas a),
      eLpNorm'_eq_lintegral_eNorm]
    refine (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, hsum_eq]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((toComplex u).memLp p' volume).eLpNorm_lt_top.ne) hle_enn).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

/-- Existence of a mean-zero oscillatory Schwartz perturbation `ψ₀` and `1`-Lipschitz witness `Φ₀`
supported in `(0, 1)^d` with strictly positive pairing `∫ Φ₀ ψ₀ > 0`. -/
theorem exists_witness_pair (d : ℕ) (hd : 1 ≤ d) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∃ (η ψ₀ Φ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (M_ψ c_lip c_pair : ℝ),
      HasCompactSupport (η : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d) ∧
      HasCompactSupport (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      tsupport (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d) ∧
      HasCompactSupport (Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      tsupport (Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d) ∧
      ψ₀ = (∂_{(PiLp.single 2 ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d))})^[2 * k₀] η ∧
      ∫ x, ψ₀ x = 0 ∧ 0 < M_ψ ∧ (∀ x, |ψ₀ x| ≤ M_ψ) ∧ 0 < c_lip ∧
      LipschitzWith 1 (Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ∧ (∀ x, |Φ₀ x| ≤ c_lip) ∧
      0 < c_pair ∧ ∫ x, Φ₀ x * ψ₀ x = c_pair := by
  obtain ⟨η, hη_cpt, hη_supp, hη_nn, hη_le1, hη_one⟩ := exists_unitCube_bump d
  let e₀ : Euc d := PiLp.single 2 ⟨0, hd⟩ 1; let ψ₀ : SR d := (∂_{e₀})^[2 * k₀] η
  have hψ₀_int0 : ∫ x, ψ₀ x = 0 := by
    dsimp [ψ₀]; rw [show 2 * k₀ = (2 * k₀ - 1) + 1 by omega, Function.iterate_succ_apply']
    exact integral_lineDerivOp_eq_zero_of_hasCompactSupport _
      (hasCompactSupport_iterate_lineDerivOp e₀ η hη_cpt _) e₀
  let M_ψ : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ₀ + 1
  have hψ₀_bdd : ∀ x, |ψ₀ x| ≤ M_ψ := fun x ↦ by
    have hle := SchwartzMap.le_seminorm ℝ 0 0 ψ₀ x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hle; linarith
  let M_grad : ℝ := SchwartzMap.seminorm ℝ 0 1 η + 1
  have hM_grad_pos : 0 < M_grad := add_pos_of_nonneg_of_pos (apply_nonneg _ _) one_pos
  let c_lip : ℝ := M_grad⁻¹; have hc_lip_pos : 0 < c_lip := inv_pos.mpr hM_grad_pos
  let α : ℝ := (-1 : ℝ) ^ k₀ * c_lip; let Φ₀ : SR d := α • η
  have hα_abs : |α| = c_lip := by
    dsimp [α]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hc_lip_pos]
  have hΦ₀_lip : LipschitzWith 1 (Φ₀ : Euc d → ℝ) := lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (Φ₀.smooth 1 |>.differentiable one_ne_zero) fun x ↦ by
    have hder : fderiv ℝ (Φ₀ : _ → ℝ) x = α • fderiv ℝ (η : _ → ℝ) x :=
      (η.differentiableAt.hasFDerivAt.const_smul α).fderiv
    rw [← NNReal.coe_le_coe, coe_nnNorm, hder, norm_smul, Real.norm_eq_abs, hα_abs]
    have hle := SchwartzMap.le_seminorm ℝ 0 1 η x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
    rw [show c_lip = M_grad⁻¹ from rfl, NNReal.coe_one, inv_mul_le_one₀ hM_grad_pos]; linarith
  let c_pair : ℝ := c_lip * ∫ x, (((∂_{e₀})^[k₀] η) x) ^ 2
  have hpair_eq : ∫ x, Φ₀ x * ψ₀ x = c_pair := by
    have hibp := integral_mul_iterate_lineDerivOp η ((∂_{e₀})^[k₀] η) e₀ k₀
    have h2k : ψ₀ = (∂_{e₀})^[k₀] ((∂_{e₀})^[k₀] η) := by
      dsimp [ψ₀]; rw [two_mul, Function.iterate_add_apply]
    calc ∫ x, Φ₀ x * ψ₀ x = α * ∫ x, η x * ((∂_{e₀})^[k₀] ((∂_{e₀})^[k₀] η)) x := by
          rw [← integral_const_mul]; congr 1; ext x; rw [h2k]
          simp only [Φ₀, smul_apply, smul_eq_mul, mul_assoc]
      _ = α * ((-1 : ℝ) ^ k₀ * ∫ x, (((∂_{e₀})^[k₀] η) x) ^ 2) := by rw [hibp]; simp_rw [sq]
      _ = c_pair := by
          dsimp [c_pair, α]; rw [← mul_assoc, mul_comm _ ((-1 : ℝ) ^ k₀), ← mul_assoc, ← mul_pow]
          simp
  exact ⟨η, ψ₀, Φ₀, M_ψ, c_lip, c_pair, hη_cpt, hη_supp,
    hasCompactSupport_iterate_lineDerivOp e₀ η hη_cpt (2 * k₀),
    (tsupport_iterate_lineDerivOp_subset e₀ η (2 * k₀)).trans hη_supp, hη_cpt.smul_left,
    (closure_mono (Function.support_const_smul_subset α (η : _ → ℝ))).trans hη_supp, rfl,
    hψ₀_int0, add_pos_of_nonneg_of_pos (apply_nonneg _ _) one_pos, hψ₀_bdd, hc_lip_pos,
    hΦ₀_lip, fun x ↦ by
      change |α * η x| ≤ c_lip; rw [abs_mul, hα_abs, abs_of_nonneg (hη_nn x)]
      exact mul_le_of_le_one_right hc_lip_pos.le (hη_le1 x),
    mul_pos hc_lip_pos (integral_iterate_lineDerivOp_sq_pos hd η hη_supp hη_one k₀), hpair_eq⟩

/-- Perturbing the constant density `1` on `[0, 1]^d` by a small mean-zero Schwartz function `h`
supported in `(0, 1)^d` stays in `besovDensityClass d φ s p' q L m`. -/
theorem mem_besovDensityClass_one_add {d : ℕ} {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))}
    {s : ℝ} {p' q : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q)] {L m : ℝ}
    {g₀ : TauCeti.BesovSpace ℂ φ s p' q}
    (hg₀_eq : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), tsupport ψ ⊆ interior (unitCube d) →
      g₀.toDistr ψ = ∫ x, ψ x)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hh_supp : tsupport (h : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d))
    (hh_int0 : ∫ x, h x = 0) (hh_bd : ∀ x, |h x| ≤ min ((1 - m) / 2) (1 / 2))
    (hh_bes : ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q (toComplex h)‖ ≤ L - ‖g₀‖) :
    let P := volume.withDensity fun x ↦ ENNReal.ofReal ((unitCube d).indicator (fun y ↦ 1 + h y) x)
    IsProbabilityMeasure P ∧ P ∈ besovDensityClass d φ s p' q L m := by
  let f : Euc d → ℝ := (unitCube d).indicator fun x ↦ 1 + h x
  have hf_meas : Measurable f :=
    (measurable_const.add h.continuous.measurable).indicator (measurableSet_unitCube d)
  have hf0 : ∀ x ∉ unitCube d, f x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hh_ge_m : ∀ x ∈ unitCube d, m ≤ 1 + h x := fun x _ ↦ by
    have h1 := (hh_bd x).trans (min_le_left _ _); linarith [abs_nonneg (h x), h1, (abs_le.mp h1).1]
  have hh_nn : ∀ x ∈ unitCube d, 0 ≤ 1 + h x := fun x _ ↦ by
    linarith [(abs_le.mp ((hh_bd x).trans (min_le_right _ _))).1]
  have hf_int : ∫ x in unitCube d, f x = 1 := by
    have h1_on : IntegrableOn (fun _ : Euc d ↦ (1 : ℝ)) (unitCube d) volume :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_lt_top.ne)
    have hh_set : ∫ x in unitCube d, h x = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (interior_subset (hh_supp hx')), hh_int0]
    rw [setIntegral_congr_fun (measurableSet_unitCube d) fun _ hx ↦ Set.indicator_of_mem hx _,
      integral_add h1_on h.integrable.integrableOn, hh_set, add_zero, setIntegral_const,
      smul_eq_mul, Measure.real, volume_unitCube]; norm_num
  have hrepr : RepresentsDensityOnCube φ s p' q L f := by
    rw [representsDensityOnCube_def]
    let g₁ := g₀ + SchwartzMap.toBesovSpaceCLM ℂ φ s p' q (toComplex h)
    refine ⟨g₁, (norm_add_le _ _).trans (by linarith), fun ψ hψ ↦ ?_⟩
    have hprod_int : Integrable (fun x ↦ (h x : ℂ) * ψ x) volume :=
      ψ.integrable.bdd_mul (Complex.continuous_ofReal.comp h.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          have hle := SchwartzMap.le_seminorm ℝ 0 0 h x
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hle
          simpa [Complex.norm_real] using hle)
    rw [show g₁.toDistr ψ = g₀.toDistr ψ + (toComplex h : 𝓢'(_, ℂ)) ψ by
        dsimp [g₁]; rw [TauCeti.BesovSpace.toDistr_add, SchwartzMap.toDistr_toBesovSpaceCLM]; rfl,
      hg₀_eq ψ hψ, toTemperedDistribution_toComplex_apply, ← integral_add ψ.integrable hprod_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ unitCube d
    · dsimp only; rw [show f x = 1 + h x from Set.indicator_of_mem hx _, Complex.ofReal_add,
        Complex.ofReal_one]; ring
    · simp [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (interior_subset (hψ hx'))]
  exact ⟨isProbabilityMeasure_withDensity_unitCube
      (fun x hx ↦ by simpa [f, hx] using hh_nn x hx) hf0 hf_int,
    by rw [besovDensityClass_def]
       exact ⟨f, hf_meas, fun x hx ↦ by simpa [f, hx] using hh_ge_m x hx, hf0, hf_int, hrepr, rfl⟩⟩

/-- Expectation difference against `unifUnitCube d` for a `1 + h` density perturbation. -/
theorem integral_withDensity_one_add_mul {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_cont : Continuous Φ) {B : ℝ} (hΦ_bdd : ∀ x, |Φ x| ≤ B)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hh_supp : tsupport (h : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d))
    (hh_nn : ∀ x ∈ unitCube d, 0 ≤ 1 + h x) :
    ∫ x, Φ x ∂(volume.withDensity fun x ↦
        ENNReal.ofReal ((unitCube d).indicator (fun y ↦ 1 + h y) x)) -
      ∫ x, Φ x ∂(unifUnitCube d) = ∫ x, Φ x * h x := by
  let f : Euc d → ℝ := (unitCube d).indicator fun y ↦ 1 + h y
  have hf_meas : Measurable f :=
    (measurable_const.add h.continuous.measurable).indicator (measurableSet_unitCube d)
  have hv₁ : ∫ x, Φ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ x in unitCube d, (Φ x + Φ x * h x) := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) Φ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [show f x = 0 from Set.indicator_of_notMem hx _]]
    exact setIntegral_congr_fun (measurableSet_unitCube d) fun x hx ↦ by
      rw [smul_eq_mul, show f x = 1 + h x from Set.indicator_of_mem hx _,
        ENNReal.toReal_ofReal (hh_nn x hx)]; ring
  have hΦh_int : Integrable (fun x ↦ Φ x * h x) volume :=
    h.integrable.bdd_mul hΦ_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd x)
  rw [hv₁, integral_add (hΦ_cont.continuousOn.integrableOn_compact (isCompact_unitCube d))
      hΦh_int.integrableOn, unifUnitCube_def, add_sub_cancel_left]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (interior_subset (hh_supp hx'))]

/-- Amplitude scaling helper ensuring `|ε * v| ≤ min ((1 - m) / 2) (1 / 2)`. -/
theorem abs_mul_le_min_half {m M ε c₀ v : ℝ}
    (hc₀ : c₀ ≤ min ((1 - m) / (2 * M)) (1 / (2 * M))) (hM : 0 < M) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c₀) (hv : |v| ≤ M) : |ε * v| ≤ min ((1 - m) / 2) (1 / 2) := by
  rw [abs_mul, abs_of_nonneg hε0]
  have hm1 : ε * |v| ≤ c₀ * M := mul_le_mul hε hv (abs_nonneg _) (hε0.trans hε)
  exact le_min
    (hm1.trans <| (mul_le_mul_of_nonneg_right (hc₀.trans (min_le_left _ _)) hM.le).trans_eq
      (by field_simp [hM.ne']))
    (hm1.trans <| (mul_le_mul_of_nonneg_right (hc₀.trans (min_le_right _ _)) hM.le).trans_eq
      (by field_simp [hM.ne']))

/-- Besov budget helper `ε * B ≤ L - g₀_norm`. -/
theorem mul_le_sub_of_le_div {ε c₀ B L g₀_norm : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ c₀)
    (hc₀ : c₀ ≤ (L - g₀_norm) / (2 * (B + 1))) (hB : 0 ≤ B) (hL : g₀_norm < L) :
    ε * B ≤ L - g₀_norm :=
  calc ε * B ≤ c₀ * (B + 1) := mul_le_mul hε (by linarith) hB (hε0.trans hε)
    _ ≤ ((L - g₀_norm) / (2 * (B + 1))) * (B + 1) := mul_le_mul_of_nonneg_right hc₀ (by positivity)
    _ = (L - g₀_norm) / 2 := by field_simp [(by positivity : B + 1 ≠ 0)]
    _ ≤ L - g₀_norm := by linarith

end SchwartzRescalingAndIBP

end Papers.arxiv_2606_30574

end
