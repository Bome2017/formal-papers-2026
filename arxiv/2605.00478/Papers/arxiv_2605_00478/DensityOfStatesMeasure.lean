module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Papers.arxiv_2605_00478.Model
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Root-Averaged Density of States Measure and Stieltjes Transform

This module establishes holomorphicity of the disorder-averaged diagonal resolvent
$m_\lambda(z) = \mathbb{E}[G_{\lambda,\omega}(0,0;z)]$ on $\mathbb{C}_+$, constructs the
single-configuration root spectral measure
$\langle \delta_0, E_{H_{\lambda,\omega}}(\cdot)\delta_0 \rangle$ and the root-averaged
density of states measure
$N_\lambda(B) = \mathbb{E}[\langle \delta_0, E_{H_{\lambda,\omega}}(B)\delta_0 \rangle]$,
and proves the Stieltjes transform relation
$m_\lambda(z) = \int_{\mathbb{R}} (E - z)^{-1}\,dN_\lambda(E)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00478.differentiableOn_avgDiagResolvent`: holomorphicity of $m_\lambda(z)$
  on $\{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$.
* `Papers.arxiv_2605_00478.rootSpectralMeasure`,
  `Papers.arxiv_2605_00478.resolventTransform_rootSpectralMeasure_eq`: single-configuration
  root spectral measure and its Stieltjes transform identity.
* `Papers.arxiv_2605_00478.dosMeasure`, `Papers.arxiv_2605_00478.dosMeasure_apply`,
  `Papers.arxiv_2605_00478.isProbabilityMeasure_dosMeasure`,
  `Papers.arxiv_2605_00478.resolventTransform_dosMeasure_eq`: root-averaged density of states
  measure $N_\lambda$ and its Stieltjes transform identity.

## Source correspondence

* `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`):
  * Sections 1–2 (lines 112–123, 378–383): `rootSpectralMeasure`, `dosMeasure`.
  * Section 5, equation `\label{eq:dos-stieltjes}` (lines 1092–1102):
    `isProbabilityMeasure_dosMeasure`, `resolventTransform_dosMeasure_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00478

open scoped InnerProductSpace ENNReal Topology Polynomial
open MeasureTheory Set Filter

/-! ### Strong-operator continuity and measurability in the disorder configuration -/

section ConfigMeasurability

private abbrev PotentialBall (q : ℕ) (B : ℝ) : Type :=
  {v : BetheVertex q → ℝ // ∀ x, |v x| ≤ B}

private noncomputable def potentialOpOfVal (q : ℕ) (B : ℝ) (v : PotentialBall q B) :
    BetheL2 q →L[ℂ] BetheL2 q :=
  diagMulOp q (fun x ↦ (v.1 x : ℂ)) ⟨B, fun x ↦ by simpa using v.2 x⟩

private noncomputable def andersonOpOfVal (q : ℕ) (B : ℝ) (lam : ℝ) (v : PotentialBall q B) :
    BetheL2 q →L[ℂ] BetheL2 q :=
  adjacencyOp q + (lam : ℂ) • potentialOpOfVal q B v

private lemma isSelfAdjoint_andersonOpOfVal (q : ℕ) (B : ℝ) (lam : ℝ) (v : PotentialBall q B) :
    IsSelfAdjoint (andersonOpOfVal q B lam v) := by
  refine (isSelfAdjoint_adjacencyOp q).add ?_
  rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal]
  dsimp [potentialOpOfVal]
  rw [(isSelfAdjoint_diagMulOp q _ _ fun _ ↦ Complex.ofReal_im _).star_eq]

private lemma norm_andersonOpOfVal_le (q : ℕ) {B : ℝ} (hB : 0 ≤ B) (lam : ℝ)
    (v : PotentialBall q B) :
    ‖andersonOpOfVal q B lam v‖ ≤ (q + 1 : ℝ) + |lam| * B := by
  calc
    ‖andersonOpOfVal q B lam v‖
        ≤ ‖adjacencyOp q‖ + ‖(lam : ℂ) • potentialOpOfVal q B v‖ := norm_add_le _ _
    _ ≤ (q + 1 : ℝ) + |lam| * B := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        · exact norm_adjacencyOp_le q
        · exact norm_diagMulOp_le q _ _ hB fun x ↦ by simpa using v.2 x

private lemma isUnit_sub_smul_of_isSelfAdjoint {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) := by
  have hz_not_mem : z ∉ spectrum ℂ H := by
    intro hmem
    obtain ⟨r, -, hr⟩ := hH.spectrumRestricts.algebraMap_image ▸ hmem
    have him := congrArg Complex.im hr; simp at him; linarith
  have hres : IsUnit (z • (1 : BetheL2 q →L[ℂ] BetheL2 q) - H) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact not_not.mp hz_not_mem
  rw [show H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q) = -(z • 1 - H) by abel]
  exact hres.neg

private lemma cfc_inv_sub_eq_ringInverse {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : 0 < z.im) :
    cfc (fun w : ℂ ↦ (w - z)⁻¹) H =
      Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) := by
  have := hH.isStarNormal
  have hspec : ∀ w ∈ spectrum ℂ H, w - z ≠ 0 := by
    intro w hw h0
    obtain ⟨r, -, hr⟩ := hH.spectrumRestricts.algebraMap_image ▸ hw
    have him := congrArg Complex.im (hr.trans (sub_eq_zero.mp h0)); simp at him; linarith
  have hsub : cfc (fun w : ℂ ↦ w - z) H = H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q) := by
    rw [show (fun w : ℂ ↦ w - z) = fun w : ℂ ↦ id w - z from rfl,
      cfc_sub (a := H) id (fun _ : ℂ ↦ z), cfc_id ℂ H, cfc_const z H,
      Algebra.algebraMap_eq_smul_one]
  rw [cfc_inv (fun w : ℂ ↦ w - z) H hspec, hsub]

private lemma opNorm_ringInverse_sub_smul_le {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : 0 < z.im) :
    ‖Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q))‖ ≤ (z.im)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hz.le) fun φ ↦ ?_
  set ψ := Ring.inverse (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) φ
  have hHψ : (H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) ψ = φ := by
    change ((H - z • 1) * Ring.inverse (H - z • 1)) φ = φ
    rw [Ring.mul_inverse_cancel _ (isUnit_sub_smul_of_isSelfAdjoint hH hz)]; rfl
  have him_inner : (⟪(H - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) ψ, ψ⟫_ℂ).im =
      z.im * ‖ψ‖ ^ 2 := by
    have hsymm : (⟪H ψ, ψ⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact (hH.isSymmetric ψ ψ).symm)
    have hself : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.sub_im, hsymm, Complex.mul_im, Complex.conj_re, Complex.conj_im, hself,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hineq : z.im * ‖ψ‖ ^ 2 ≤ ‖φ‖ * ‖ψ‖ := by
    calc
      z.im * ‖ψ‖ ^ 2 = (⟪φ, ψ⟫_ℂ).im := by rw [← hHψ, him_inner]
      _ ≤ |((⟪φ, ψ⟫_ℂ)).im| := le_abs_self _
      _ ≤ ‖⟪φ, ψ⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm φ ψ
  have hmul : z.im * ‖ψ‖ ≤ ‖φ‖ := by
    rcases eq_or_lt_of_le (norm_nonneg ψ) with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg φ
    · nlinarith
  calc
    ‖ψ‖ = (z.im)⁻¹ * (z.im * ‖ψ‖) := by rw [inv_mul_cancel_left₀ hz.ne']
    _ ≤ (z.im)⁻¹ * ‖φ‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hz.le)

private lemma norm_root_matrix_le {q : ℕ} (T : BetheL2 q →L[ℂ] BetheL2 q) :
    ‖⟪deltaVertex q (betheRoot q), T (deltaVertex q (betheRoot q))⟫_ℂ‖ ≤ ‖T‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_deltaVertex, one_mul]
  exact (ContinuousLinearMap.le_opNorm T _).trans (by rw [norm_deltaVertex, mul_one])

private lemma continuous_andersonOpOfVal_apply (q : ℕ) (B : ℝ) (lam : ℝ) (ψ : BetheL2 q) :
    Continuous fun v : PotentialBall q B ↦ andersonOpOfVal q B lam v ψ := by
  rw [continuous_iff_continuousAt]
  intro v₀
  have hdiff_bdd (v : PotentialBall q B) (x : BetheVertex q) :
      |v.1 x - v₀.1 x| ≤ 2 * |B| := by
    calc
      |v.1 x - v₀.1 x| ≤ |v.1 x| + |v₀.1 x| := abs_sub _ _
      _ ≤ B + B := add_le_add (v.2 x) (v₀.2 x)
      _ ≤ |B| + |B| := add_le_add (le_abs_self B) (le_abs_self B)
      _ = 2 * |B| := by ring
  have h_sum : Summable fun x : BetheVertex q ↦ (2 * |B|) ^ 2 * ‖ψ x‖ ^ 2 := by
    have hψ := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hψ
    exact hψ.mul_left ((2 * |B|) ^ 2)
  have h_lim : Tendsto (fun v : PotentialBall q B ↦
      ∑' x : BetheVertex q, (v.1 x - v₀.1 x) ^ 2 * ‖ψ x‖ ^ 2) (𝓝 v₀)
      (𝓝 (∑' _x : BetheVertex q, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence h_sum (fun x ↦ ?_) ?_
    · have hvx : Continuous fun v : PotentialBall q B ↦ v.1 x :=
        (continuous_apply x).comp continuous_subtype_val
      have hcont_x : Continuous fun v : PotentialBall q B ↦
          (v.1 x - v₀.1 x) ^ 2 * ‖ψ x‖ ^ 2 :=
        ((hvx.sub continuous_const).pow 2).mul continuous_const
      simpa using hcont_x.tendsto v₀
    · filter_upwards with v x
      rw [norm_mul, norm_pow, Real.norm_eq_abs, norm_pow, norm_norm]
      have hsq : |v.1 x - v₀.1 x| ^ 2 ≤ (2 * |B|) ^ 2 := sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |B|)]
        exact hdiff_bdd v x)
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  rw [tsum_zero] at h_lim
  have hsqrt : Tendsto (fun v : PotentialBall q B ↦
      Real.sqrt (lam ^ 2 * ∑' x : BetheVertex q,
        (v.1 x - v₀.1 x) ^ 2 * ‖ψ x‖ ^ 2)) (𝓝 v₀) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (h_lim.const_mul (lam ^ 2)).sqrt
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun _ ↦ norm_nonneg _) fun v ↦ ?_)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  let hf : ∃ M : ℝ, ∀ x : BetheVertex q, ‖((v.1 x - v₀.1 x : ℝ) : ℂ)‖ ≤ M :=
    ⟨2 * |B|, fun x ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hdiff_bdd v x⟩
  have hdiff_eq : andersonOpOfVal q B lam v ψ - andersonOpOfVal q B lam v₀ ψ =
      (lam : ℂ) • diagMulOp q (fun x ↦ ((v.1 x - v₀.1 x : ℝ) : ℂ)) hf ψ := by
    ext x
    simp only [andersonOpOfVal, potentialOpOfVal, add_apply, smul_apply, lp.coeFn_sub,
      lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      diagMulOp_apply, Complex.ofReal_sub]
    ring
  rw [hdiff_eq, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (diagMulOp q (fun x ↦ ((v.1 x - v₀.1 x : ℝ) : ℂ)) hf ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm2
  rw [hnorm2]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sq_nonneg _)
  refine tsum_congr fun x ↦ ?_
  simp only [diagMulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma continuous_andersonOpOfVal_pow_apply (q : ℕ) {B : ℝ} (hB : 0 ≤ B) (lam : ℝ)
    (n : ℕ) (ψ : BetheL2 q) :
    Continuous fun v : PotentialBall q B ↦ (andersonOpOfVal q B lam v ^ n) ψ := by
  induction n generalizing ψ with
  | zero => simpa using continuous_const
  | succ n ih =>
    rw [continuous_iff_continuousAt]
    intro v₀
    let M : ℝ := (q + 1 : ℝ) + |lam| * B
    have hM : 0 ≤ M := by positivity
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ((ih ψ).tendsto v₀)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
      ((continuous_andersonOpOfVal_apply q B lam ((andersonOpOfVal q B lam v₀ ^ n) ψ)).tendsto v₀)
    have hsum := (h1.const_mul M).add h2
    rw [mul_zero, zero_add] at hsum
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ norm_nonneg _) fun v ↦ ?_)
    have hsplit : (andersonOpOfVal q B lam v ^ (n + 1)) ψ -
        (andersonOpOfVal q B lam v₀ ^ (n + 1)) ψ =
        andersonOpOfVal q B lam v
          ((andersonOpOfVal q B lam v ^ n) ψ - (andersonOpOfVal q B lam v₀ ^ n) ψ) +
        (andersonOpOfVal q B lam v ((andersonOpOfVal q B lam v₀ ^ n) ψ) -
          andersonOpOfVal q B lam v₀ ((andersonOpOfVal q B lam v₀ ^ n) ψ)) := by
      simp [pow_succ', map_sub]
    rw [hsplit]
    have hterm1 : ‖andersonOpOfVal q B lam v
        ((andersonOpOfVal q B lam v ^ n) ψ - (andersonOpOfVal q B lam v₀ ^ n) ψ)‖ ≤
        M * ‖(andersonOpOfVal q B lam v ^ n) ψ - (andersonOpOfVal q B lam v₀ ^ n) ψ‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_andersonOpOfVal_le q hB lam v) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add hterm1 le_rfl)

private noncomputable def resolventOfVal (q : ℕ) (B : ℝ) (lam : ℝ) (z : ℂ)
    (v : PotentialBall q B) : BetheL2 q →L[ℂ] BetheL2 q :=
  Ring.inverse (andersonOpOfVal q B lam v - z • (1 : BetheL2 q →L[ℂ] BetheL2 q))

private lemma norm_resolventOfVal_le (q : ℕ) (B : ℝ) (lam : ℝ) {z : ℂ} (hz : 0 < z.im)
    (v : PotentialBall q B) :
    ‖resolventOfVal q B lam z v‖ ≤ (z.im)⁻¹ :=
  opNorm_ringInverse_sub_smul_le (isSelfAdjoint_andersonOpOfVal q B lam v) hz

private lemma continuous_resolventOfVal_apply (q : ℕ) (B : ℝ) (lam : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ψ : BetheL2 q) :
    Continuous fun v : PotentialBall q B ↦ resolventOfVal q B lam z v ψ := by
  rw [continuous_iff_continuousAt]
  intro v₀
  have h2 : Tendsto (fun v : PotentialBall q B ↦
      (z.im)⁻¹ * ‖andersonOpOfVal q B lam v₀ (resolventOfVal q B lam z v₀ ψ) -
        andersonOpOfVal q B lam v (resolventOfVal q B lam z v₀ ψ)‖) (𝓝 v₀) (𝓝 0) := by
    have hlim := tendsto_iff_norm_sub_tendsto_zero.mp
      ((continuous_andersonOpOfVal_apply q B lam (resolventOfVal q B lam z v₀ ψ)).tendsto v₀)
    simpa [norm_sub_rev] using hlim.const_mul (z.im)⁻¹
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ ↦ norm_nonneg _) fun v ↦ ?_)
  let x₀ := resolventOfVal q B lam z v₀ ψ
  have hR0 : (andersonOpOfVal q B lam v₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) x₀ = ψ := by
    change ((andersonOpOfVal q B lam v₀ - z • 1) *
      Ring.inverse (andersonOpOfVal q B lam v₀ - z • 1)) ψ = ψ
    rw [Ring.mul_inverse_cancel _ (isUnit_sub_smul_of_isSelfAdjoint
      (isSelfAdjoint_andersonOpOfVal q B lam v₀) hz)]
    rfl
  have hRv : ∀ φ : BetheL2 q,
      resolventOfVal q B lam z v
        ((andersonOpOfVal q B lam v - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) φ) = φ := by
    intro φ
    change (Ring.inverse (andersonOpOfVal q B lam v - z • 1) *
      (andersonOpOfVal q B lam v - z • 1)) φ = φ
    rw [Ring.inverse_mul_cancel _ (isUnit_sub_smul_of_isSelfAdjoint
      (isSelfAdjoint_andersonOpOfVal q B lam v) hz)]
    rfl
  have hid : resolventOfVal q B lam z v ψ - x₀ =
      resolventOfVal q B lam z v
        (andersonOpOfVal q B lam v₀ x₀ - andersonOpOfVal q B lam v x₀) := by
    have hsub : andersonOpOfVal q B lam v₀ x₀ - andersonOpOfVal q B lam v x₀ =
        ψ - (andersonOpOfVal q B lam v - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)) x₀ := by
      rw [← hR0]
      simp only [sub_apply, smul_apply, one_apply_eq_self]
      abel
    rw [hsub, map_sub, hRv x₀]
  rw [hid]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_resolventOfVal_le q B lam hz v) (norm_nonneg _))

private lemma measurable_potentialPack (q : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (ω : BetheVertex q → Ω → ℝ) (hω_meas : ∀ x, Measurable (ω x))
    (B : ℝ) (hωB : ∀ x ω₀, |ω x ω₀| ≤ B) :
    Measurable fun ω₀ : Ω ↦ (⟨fun x ↦ ω x ω₀, fun x ↦ hωB x ω₀⟩ : PotentialBall q B) :=
  (measurable_pi_iff.mpr hω_meas).subtype_mk

private lemma continuous_inner_deltaRoot (q : ℕ) {α : Type*} [TopologicalSpace α]
    {f : α → BetheL2 q} (hf : Continuous f) :
    Continuous fun a : α ↦ ⟪deltaVertex q (betheRoot q), f a⟫_ℂ := by
  rw [continuous_iff_continuousAt]
  intro a₀
  let δ₀ := deltaVertex q (betheRoot q)
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto a₀)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) fun a ↦ ?_)
  rw [← inner_sub_right]
  exact (norm_inner_le_norm δ₀ (f a - f a₀)).trans (by rw [norm_deltaVertex, one_mul])

private lemma diagGreen_eq_ofVal (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (B : ℝ)
    (hωB : ∀ x ω₀, |ω x ω₀| ≤ B) (ω₀ : Ω) (z : ℂ) :
    diagGreen q ω hω_bdd lam ω₀ z =
      ⟪deltaVertex q (betheRoot q),
        resolventOfVal q B lam z ⟨fun x ↦ ω x ω₀, fun x ↦ hωB x ω₀⟩
          (deltaVertex q (betheRoot q))⟫_ℂ := by
  have hop : andersonOp q ω hω_bdd lam ω₀ =
      andersonOpOfVal q B lam ⟨fun x ↦ ω x ω₀, fun x ↦ hωB x ω₀⟩ := by
    ext ψ x
    simp only [andersonOp_def, andersonOpOfVal, potentialOpOfVal, add_apply, smul_apply,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      potentialOp_apply, diagMulOp_apply]
  rw [diagGreen_def, andersonResolventOp_def, resolventOfVal, hop]

private lemma measurable_diagGreen_in_omega (q : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (ω : BetheVertex q → Ω → ℝ) (hω_meas : ∀ x, Measurable (ω x))
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Measurable fun ω₀ : Ω ↦ diagGreen q ω hω_bdd lam ω₀ z := by
  have ⟨B, hωB⟩ := hω_bdd
  have hf_cont : Continuous fun v : PotentialBall q B ↦
      ⟪deltaVertex q (betheRoot q),
        resolventOfVal q B lam z v (deltaVertex q (betheRoot q))⟫_ℂ :=
    continuous_inner_deltaRoot q (continuous_resolventOfVal_apply q B lam hz _)
  have heq : (fun ω₀ : Ω ↦ diagGreen q ω hω_bdd lam ω₀ z) =
      (fun v : PotentialBall q B ↦
        ⟪deltaVertex q (betheRoot q),
          resolventOfVal q B lam z v (deltaVertex q (betheRoot q))⟫_ℂ) ∘
        fun ω₀ : Ω ↦ (⟨fun x ↦ ω x ω₀, fun x ↦ hωB x ω₀⟩ : PotentialBall q B) := by
    ext ω₀; exact diagGreen_eq_ofVal q ω hω_bdd lam B hωB ω₀ z
  rw [heq]
  exact hf_cont.measurable.comp (measurable_potentialPack q ω hω_meas B hωB)

/-- The averaged diagonal resolvent $z \mapsto m_\lambda(z)$ is holomorphic on the upper
half-plane $\{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$. -/
theorem differentiableOn_avgDiagResolvent (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : BetheVertex q → Ω → ℝ) (hω_meas : ∀ x, Measurable (ω x))
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) :
    DifferentiableOn ℂ (avgDiagResolvent q P ω hω_bdd lam) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz_mem : z ∈ {z : ℂ | 0 < z.im} := hz
  let r : ℝ := z.im / 2
  have h2r : 2 * r = z.im := by dsimp [r]; ring
  have hr : 0 < r := half_pos hz_mem
  let s : Set ℂ := Metric.ball z r
  have hs_nhds : s ∈ 𝓝 z := Metric.ball_mem_nhds z hr
  have hs_im : ∀ w ∈ s, r < w.im := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have habs : |z.im - w.im| < r := by
      have h1 : |z.im - w.im| ≤ ‖z - w‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
      exact h1.trans_lt (norm_sub_rev z w ▸ hw)
    have hlt := abs_lt.mp habs
    linarith [hlt.1, hlt.2, h2r]
  let F : ℂ → Ω → ℂ := fun w ω₀ ↦ diagGreen q ω hω_bdd lam ω₀ w
  let F' : ℂ → Ω → ℂ := fun w ω₀ ↦
    ⟪deltaVertex q (betheRoot q),
      (andersonResolventOp q ω hω_bdd lam ω₀ w * andersonResolventOp q ω hω_bdd lam ω₀ w)
        (deltaVertex q (betheRoot q))⟫_ℂ
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) P := by
    filter_upwards [hs_nhds] with w hw
    exact (measurable_diagGreen_in_omega q ω hω_meas hω_bdd lam
      (hr.trans (hs_im w hw))).aestronglyMeasurable
  have hF_int : Integrable (F z) P :=
    ⟨(measurable_diagGreen_in_omega q ω hω_meas hω_bdd lam hz_mem).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded
        (Filter.Eventually.of_forall fun ω₀ ↦ norm_diagGreen_le q ω hω_bdd lam ω₀ hz_mem)⟩
  have h_diff : ∀ᵐ ω₀ ∂P, ∀ w ∈ s, HasDerivAt (F · ω₀) (F' w ω₀) w :=
    Filter.Eventually.of_forall fun ω₀ w hw ↦
      hasDerivAt_diagGreen q ω hω_bdd lam ω₀ (hr.trans (hs_im w hw))
  have hF'_meas : AEStronglyMeasurable (F' z) P := by
    have ht : ∀ ω₀ : Ω, Tendsto (fun n : ℕ ↦
        ((n : ℂ) + 1) • (F (z + ((n : ℂ) + 1)⁻¹) ω₀ - F z ω₀)) atTop (𝓝 (F' z ω₀)) := by
      intro ω₀
      have hd := (hasDerivAt_diagGreen q ω hω_bdd lam ω₀ hz_mem).tendsto_slope_zero
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦
          inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)⟩
        have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero.comp hnat)
      exact (hd.comp hseq).congr fun n ↦ by simp [F]
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (Filter.Eventually.of_forall ht)
    have him_pos : 0 < (z + ((n : ℂ) + 1)⁻¹).im := by
      have him_eq : (((n : ℂ) + 1)⁻¹).im = 0 := by
        have : ((n : ℂ) + 1) = (((n + 1 : ℝ)) : ℂ) := by push_cast; rfl
        rw [this, ← Complex.ofReal_inv, Complex.ofReal_im]
      simp [show (0 : ℝ) < z.im from hz_mem, him_eq]
    exact (((measurable_diagGreen_in_omega q ω hω_meas hω_bdd lam him_pos).sub
      (measurable_diagGreen_in_omega q ω hω_meas hω_bdd lam hz_mem)).const_smul
      ((n : ℂ) + 1)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω₀ ∂P, ∀ w ∈ s, ‖F' w ω₀‖ ≤ (r⁻¹) ^ 2 := by
    refine Filter.Eventually.of_forall fun ω₀ w hw ↦ ?_
    have hw_im : r < w.im := hs_im w hw
    have hw_pos : 0 < w.im := hr.trans hw_im
    calc
      ‖F' w ω₀‖
          ≤ ‖andersonResolventOp q ω hω_bdd lam ω₀ w *
              andersonResolventOp q ω hω_bdd lam ω₀ w‖ := norm_root_matrix_le _
      _ ≤ ‖andersonResolventOp q ω hω_bdd lam ω₀ w‖ *
            ‖andersonResolventOp q ω hω_bdd lam ω₀ w‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (w.im)⁻¹ * (w.im)⁻¹ := mul_self_le_mul_self (norm_nonneg _)
            (norm_andersonResolventOp_le q ω hω_bdd lam ω₀ hw_pos)
      _ ≤ (r⁻¹) ^ 2 := by
            rw [sq]; exact mul_self_le_mul_self (inv_nonneg.mpr hw_pos.le) (inv_anti₀ hr hw_im.le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound (integrable_const _) h_diff).2.differentiableAt.differentiableWithinAt

end ConfigMeasurability

/-! ### Root-averaged density of states measure $N_\lambda$ and Stieltjes transform -/

section DensityOfStates

private noncomputable def selfAdjointRootMeasure {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) : Measure ℝ :=
  (@ContinuousLinearMap.diagMeasure _ _ _ _ H hH.isStarNormal
    (deltaVertex q (betheRoot q))).map (fun x ↦ x.1.re)

private lemma isProbabilityMeasure_selfAdjointRootMeasure {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) : IsProbabilityMeasure (selfAdjointRootMeasure hH) where
  measure_univ := by
    have := hH.isStarNormal
    rw [selfAdjointRootMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, ContinuousLinearMap.diagMeasure_univ, ← ofReal_norm, norm_deltaVertex]
    simp

private lemma selfAdjointRootMeasure_Icc_compl_eq_zero {q : ℕ} {H : BetheL2 q →L[ℂ] BetheL2 q}
    (hH : IsSelfAdjoint H) {M : ℝ} (hHM : ‖H‖ ≤ M) :
    selfAdjointRootMeasure hH (Set.Icc (-M) M)ᶜ = 0 := by
  have := hH.isStarNormal
  have hne : deltaVertex q (betheRoot q) ≠ 0 := fun h ↦ by
    have h1 := congrArg norm h
    rw [norm_deltaVertex, norm_zero] at h1
    norm_num at h1
  have : Nontrivial (BetheL2 q) := ⟨⟨deltaVertex q (betheRoot q), 0, hne⟩⟩
  rw [selfAdjointRootMeasure, Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  have hemp : (fun x : spectrum ℂ H ↦ x.1.re) ⁻¹' (Set.Icc (-M) M)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not]
    exact abs_le.mp ((Complex.abs_re_le_norm x.1).trans
      ((spectrum.norm_le_norm_of_mem x.2).trans hHM))
  rw [hemp, measure_empty]

/-- The single-configuration root spectral measure
$\langle \delta_0, E_{H_{\lambda,\omega}}(\cdot)\delta_0 \rangle$ pushed forward to $\mathbb{R}$. -/
noncomputable def rootSpectralMeasure (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) : Measure ℝ :=
  (@ContinuousLinearMap.diagMeasure _ _ _ _ (andersonOp q ω hω_bdd lam ω₀)
    (isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀).isStarNormal
    (deltaVertex q (betheRoot q))).map (fun x ↦ x.1.re)

/-- Definitional unfolding of `rootSpectralMeasure`. -/
theorem rootSpectralMeasure_def (q : ℕ) {Ω : Type*} (ω : BetheVertex q → Ω → ℝ)
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) (ω₀ : Ω) :
    rootSpectralMeasure q ω hω_bdd lam ω₀ =
      (@ContinuousLinearMap.diagMeasure _ _ _ _ (andersonOp q ω hω_bdd lam ω₀)
        (isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀).isStarNormal
        (deltaVertex q (betheRoot q))).map (fun x ↦ x.1.re) := rfl

/-- Each single-configuration root spectral measure is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureRootSpectralMeasure (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (ω₀ : Ω) : IsProbabilityMeasure (rootSpectralMeasure q ω hω_bdd lam ω₀) :=
  isProbabilityMeasure_selfAdjointRootMeasure (isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀)

/-- For each configuration $\omega_0$, the resolvent transform of the root spectral measure
equals the diagonal Green function $G_{\lambda,\omega}(0,0;z)$ for $\mathrm{Im}\, z > 0$. -/
theorem resolventTransform_rootSpectralMeasure_eq (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    MeasureTheory.resolventTransform (rootSpectralMeasure q ω hω_bdd lam ω₀) z =
      diagGreen q ω hω_bdd lam ω₀ z := by
  let H := andersonOp q ω hω_bdd lam ω₀
  have hH : IsSelfAdjoint H := isSelfAdjoint_andersonOp q ω hω_bdd lam ω₀
  have := hH.isStarNormal
  let δ₀ := deltaVertex q (betheRoot q)
  have hcont_f : Continuous fun r : ℝ ↦ ((r : ℂ) - z)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun r h0 ↦ ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hres : (fun r : ℝ ↦ resolvent z r) = fun r : ℝ ↦ ((r : ℂ) - z)⁻¹ := by
    ext r; simp [resolvent, Ring.inverse_eq_inv']
  rw [MeasureTheory.resolventTransform_apply, hres, rootSpectralMeasure_def,
    MeasureTheory.integral_map (Continuous.aemeasurable (by fun_prop))
      hcont_f.aestronglyMeasurable]
  have hintegrand :
      (fun x : spectrum ℂ H ↦ ((x.1.re : ℂ) - z)⁻¹) = fun x : spectrum ℂ H ↦ (x.1 - z)⁻¹ := by
    ext x
    let w : ℂ := x.1
    have hw : w ∈ spectrum ℂ H := x.2
    obtain ⟨r, -, hr⟩ := hH.spectrumRestricts.algebraMap_image ▸ hw
    have hre : (w.re : ℂ) = w := by rw [← hr]; simp
    exact congrArg (fun u : ℂ ↦ (u - z)⁻¹) hre
  rw [hintegrand]
  have hcont_spec : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (spectrum ℂ H) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun w hw h0 ↦ ?_
    obtain ⟨r, -, hr⟩ := hH.spectrumRestricts.algebraMap_image ▸ hw
    have him := congrArg Complex.im (hr.trans (sub_eq_zero.mp h0))
    simp at him
    linarith
  rw [H.integral_diagMeasure_eq_inner_cfc δ₀ (fun w : ℂ ↦ (w - z)⁻¹) hcont_spec,
    cfc_inv_sub_eq_ringInverse hH hz, diagGreen_def, andersonResolventOp_def]

private noncomputable def rootSpectralMeasureOfVal (q : ℕ) (B : ℝ) (lam : ℝ)
    (v : PotentialBall q B) : Measure ℝ :=
  selfAdjointRootMeasure (isSelfAdjoint_andersonOpOfVal q B lam v)

private lemma continuous_inner_cfc_poly (q : ℕ) {B : ℝ} (hB : 0 ≤ B) (lam : ℝ) (p : ℝ[X]) :
    Continuous fun v : PotentialBall q B ↦
      ⟪deltaVertex q (betheRoot q),
        cfc (fun w : ℂ ↦ Polynomial.eval w (p.map (algebraMap ℝ ℂ)))
          (andersonOpOfVal q B lam v) (deltaVertex q (betheRoot q))⟫_ℂ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    refine (ih₁.add ih₂).congr fun v ↦ ?_
    have := (isSelfAdjoint_andersonOpOfVal q B lam v).isStarNormal
    rw [Polynomial.map_add]
    simp only [Polynomial.eval_add]
    rw [cfc_add (andersonOpOfVal q B lam v)
      (fun w : ℂ ↦ Polynomial.eval w (p₁.map (algebraMap ℝ ℂ)))
      (fun w : ℂ ↦ Polynomial.eval w (p₂.map (algebraMap ℝ ℂ)))
      (hf := (Polynomial.continuous _).continuousOn)
      (hg := (Polynomial.continuous _).continuousOn),
      add_apply, inner_add_right]
    rfl
  | monomial n c =>
    have hcont : Continuous fun v : PotentialBall q B ↦
        (c : ℂ) * ⟪deltaVertex q (betheRoot q),
          (andersonOpOfVal q B lam v ^ n) (deltaVertex q (betheRoot q))⟫_ℂ :=
      continuous_const.mul (continuous_inner_deltaRoot q
        (continuous_andersonOpOfVal_pow_apply q hB lam n _))
    refine hcont.congr fun v ↦ ?_
    have := (isSelfAdjoint_andersonOpOfVal q B lam v).isStarNormal
    have hmon : (fun w : ℂ ↦
        Polynomial.eval w ((Polynomial.monomial n c).map (algebraMap ℝ ℂ))) =
        fun w : ℂ ↦ (c : ℂ) * w ^ n := by
      ext w; simp [Polynomial.eval_monomial]
    have hpow : cfc (fun w : ℂ ↦ w ^ n) (andersonOpOfVal q B lam v) =
        andersonOpOfVal q B lam v ^ n := by
      have h1 := cfc_pow (id : ℂ → ℂ) n (andersonOpOfVal q B lam v)
      rw [cfc_id ℂ (andersonOpOfVal q B lam v)] at h1
      exact h1
    rw [hmon, cfc_const_mul (c : ℂ) (fun w : ℂ ↦ w ^ n) (andersonOpOfVal q B lam v)
      (hf := (continuous_pow n).continuousOn), hpow, smul_apply, inner_smul_right]

private lemma continuous_integral_poly_rootSpectralMeasureOfVal (q : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (lam : ℝ) (p : ℝ[X]) :
    Continuous fun v : PotentialBall q B ↦
      ∫ r : ℝ, p.eval r ∂(rootSpectralMeasureOfVal q B lam v) := by
  have hC : (fun v : PotentialBall q B ↦
      ∫ r : ℝ, ((p.eval r : ℝ) : ℂ) ∂(rootSpectralMeasureOfVal q B lam v)) =
      fun v ↦ ⟪deltaVertex q (betheRoot q),
        cfc (fun w : ℂ ↦ Polynomial.eval w (p.map (algebraMap ℝ ℂ)))
          (andersonOpOfVal q B lam v) (deltaVertex q (betheRoot q))⟫_ℂ := by
    ext v
    have hH := isSelfAdjoint_andersonOpOfVal q B lam v
    have := hH.isStarNormal
    rw [rootSpectralMeasureOfVal, selfAdjointRootMeasure,
      MeasureTheory.integral_map (Continuous.aemeasurable (by fun_prop))
        (Continuous.aestronglyMeasurable (by fun_prop))]
    have hcongr : (fun x : spectrum ℂ (andersonOpOfVal q B lam v) ↦ ((p.eval x.1.re : ℝ) : ℂ)) =
        fun x : spectrum ℂ (andersonOpOfVal q B lam v) ↦
          Polynomial.eval x.1 (p.map (algebraMap ℝ ℂ)) := by
      ext x
      let w : ℂ := x.1
      have hw : w ∈ spectrum ℂ (andersonOpOfVal q B lam v) := x.2
      obtain ⟨r, -, hr⟩ := hH.spectrumRestricts.algebraMap_image ▸ hw
      have hre : (w.re : ℂ) = w := by rw [← hr]; simp
      have hev : ((p.eval w.re : ℝ) : ℂ) =
          Polynomial.eval ((w.re : ℝ) : ℂ) (p.map (algebraMap ℝ ℂ)) := by
        rw [Polynomial.eval_map]
        simpa using Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) w.re
      exact hev.trans (congrArg (fun u : ℂ ↦ Polynomial.eval u (p.map (algebraMap ℝ ℂ))) hre)
    rw [hcongr]
    exact (andersonOpOfVal q B lam v).integral_diagMeasure_eq_inner_cfc
      (deltaVertex q (betheRoot q))
      (fun w : ℂ ↦ Polynomial.eval w (p.map (algebraMap ℝ ℂ)))
      (Polynomial.continuous _).continuousOn
  have hre (v : PotentialBall q B) :
      (∫ r : ℝ, ((p.eval r : ℝ) : ℂ) ∂(rootSpectralMeasureOfVal q B lam v)).re =
        ∫ r : ℝ, p.eval r ∂(rootSpectralMeasureOfVal q B lam v) := by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  convert Complex.continuous_re.comp (continuous_inner_cfc_poly q hB lam p) using 1
  ext v
  simp only [Function.comp_apply, ← congrFun hC v]
  exact (hre v).symm

private lemma continuous_integral_continuous_rootSpectralMeasureOfVal (q : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (lam : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous fun v : PotentialBall q B ↦ ∫ r : ℝ, g r ∂(rootSpectralMeasureOfVal q B lam v) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := (q + 1 : ℝ) + |lam| * B
  have hM : 0 ≤ M := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M g hg.continuousOn
    (ε / 3) (by linarith)
  have happrox (v : PotentialBall q B) :
      |∫ r : ℝ, g r ∂(rootSpectralMeasureOfVal q B lam v) -
        ∫ r : ℝ, p.eval r ∂(rootSpectralMeasureOfVal q B lam v)| ≤ ε / 3 := by
    let ν := rootSpectralMeasureOfVal q B lam v
    have hprob : IsProbabilityMeasure ν :=
      isProbabilityMeasure_selfAdjointRootMeasure (isSelfAdjoint_andersonOpOfVal q B lam v)
    have hsupp : ∀ᵐ r ∂ν, r ∈ Set.Icc (-M) M := by
      rw [ae_iff]
      exact selfAdjointRootMeasure_Icc_compl_eq_zero _ (norm_andersonOpOfVal_le q hB lam v)
    have hint_of_cont {f : ℝ → ℝ} (hf : Continuous f) : Integrable f ν := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
      refine ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) ?_⟩
      filter_upwards [hsupp] with r hr
      exact hC r hr
    have hg_int := hint_of_cont hg
    have hp_int := hint_of_cont p.continuous
    rw [← integral_sub hg_int hp_int]
    calc
      |∫ r : ℝ, (g r - p.eval r) ∂ν| ≤ ∫ r : ℝ, |g r - p.eval r| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _r : ℝ, ε / 3 ∂ν := by
        refine integral_mono_ae (hg_int.sub hp_int).abs (integrable_const _) ?_
        filter_upwards [hsupp] with r hr
        exact abs_sub_comm (g r) (p.eval r) ▸ (hp r hr).le
      _ = ε / 3 := by simp
  have hp_near : ∀ᶠ v in 𝓝 v₀,
      dist (∫ r : ℝ, p.eval r ∂(rootSpectralMeasureOfVal q B lam v))
        (∫ r : ℝ, p.eval r ∂(rootSpectralMeasureOfVal q B lam v₀)) < ε / 3 :=
    Metric.tendsto_nhds.mp
      ((continuous_integral_poly_rootSpectralMeasureOfVal q hB lam p).tendsto v₀)
      (ε / 3) (by linarith)
  filter_upwards [hp_near] with v hv
  rw [Real.dist_eq] at hv ⊢
  set Iv := ∫ r : ℝ, g r ∂(rootSpectralMeasureOfVal q B lam v)
  set Iv₀ := ∫ r : ℝ, g r ∂(rootSpectralMeasureOfVal q B lam v₀)
  set Pv := ∫ r : ℝ, p.eval r ∂(rootSpectralMeasureOfVal q B lam v)
  set Pv₀ := ∫ r : ℝ, p.eval r ∂(rootSpectralMeasureOfVal q B lam v₀)
  have htri : |Iv - Iv₀| ≤ |Iv - Pv| + |Pv - Pv₀| + |Pv₀ - Iv₀| := by
    calc
      |Iv - Iv₀| = |(Iv - Pv) + (Pv - Pv₀) + (Pv₀ - Iv₀)| := by ring_nf
      _ ≤ |(Iv - Pv) + (Pv - Pv₀)| + |Pv₀ - Iv₀| := abs_add_le _ _
      _ ≤ |Iv - Pv| + |Pv - Pv₀| + |Pv₀ - Iv₀| := add_le_add (abs_add_le _ _) le_rfl
  have h1 : |Iv - Pv| ≤ ε / 3 := happrox v
  have h3 : |Pv₀ - Iv₀| ≤ ε / 3 := abs_sub_comm Iv₀ Pv₀ ▸ happrox v₀
  have hsum3 : ε / 3 + ε / 3 + ε / 3 = ε := by ring
  linarith

private lemma measurable_rootSpectralMeasureOfVal_open (q : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (lam : ℝ) {U : Set ℝ} (hU : IsOpen U) :
    Measurable fun v : PotentialBall q B ↦ rootSpectralMeasureOfVal q B lam v U := by
  by_cases hUc : Uᶜ.Nonempty
  · let g : ℕ → ℝ → ℝ := fun n r ↦ min 1 ((n : ℝ) * Metric.infDist r Uᶜ)
    have hg_cont (n : ℕ) : Continuous (g n) :=
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
    have hg_nonneg (n : ℕ) (r : ℝ) : 0 ≤ g n r :=
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg)
    have hg_le_one (n : ℕ) (r : ℝ) : g n r ≤ 1 := min_le_left _ _
    have hg_mono (r : ℝ) : Monotone fun n : ℕ ↦ ENNReal.ofReal (g n r) := fun m n hmn ↦
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) Metric.infDist_nonneg))
    have hg_sup (r : ℝ) : (⨆ n : ℕ, ENNReal.ofReal (g n r)) = U.indicator 1 r := by
      by_cases hr : r ∈ U
      · rw [Set.indicator_of_mem hr, Pi.one_apply]
        have hpos : 0 < Metric.infDist r Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (Set.notMem_compl_iff.mpr hr)
        obtain ⟨N, hN⟩ := exists_nat_ge (Metric.infDist r Uᶜ)⁻¹
        have hgN : g N r = 1 := min_eq_left ((inv_le_iff_one_le_mul₀ hpos).mp hN)
        exact le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (hg_le_one n r))
          (le_iSup_of_le N (by simp [hgN]))
      · rw [Set.indicator_of_notMem hr]
        simp [g, Metric.infDist_zero_of_mem (Set.mem_compl hr)]
    have heq : (fun v : PotentialBall q B ↦ rootSpectralMeasureOfVal q B lam v U) =
        fun v ↦ ⨆ n : ℕ, ENNReal.ofReal (∫ r : ℝ, g n r ∂(rootSpectralMeasureOfVal q B lam v)) := by
      ext v
      let ν := rootSpectralMeasureOfVal q B lam v
      have hprob : IsProbabilityMeasure ν :=
        isProbabilityMeasure_selfAdjointRootMeasure (isSelfAdjoint_andersonOpOfVal q B lam v)
      have hsup_eq : (fun r ↦ ⨆ n : ℕ, ENNReal.ofReal (g n r)) =
          fun r ↦ ⨆ n : ℕ, (ENNReal.ofReal ∘ g n) r := rfl
      rw [← lintegral_indicator_one hU.measurableSet]
      simp_rw [← hg_sup]
      rw [hsup_eq, lintegral_iSup
        (fun n ↦ ENNReal.measurable_ofReal.comp (hg_cont n).measurable)
        (fun m n hmn r ↦ hg_mono r hmn)]
      refine iSup_congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      have hint : Integrable (g n) ν :=
        ⟨(hg_cont n).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
          (Filter.Eventually.of_forall fun r ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg n r)]; exact hg_le_one n r)⟩
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hg_nonneg n))]
    rw [heq]
    exact Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      (continuous_integral_continuous_rootSpectralMeasureOfVal q hB lam (g n)
        (hg_cont n)).measurable
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
    subst hUc
    have heq : (fun v : PotentialBall q B ↦ rootSpectralMeasureOfVal q B lam v Set.univ) =
        fun _ ↦ 1 := by
      ext v
      have hprob : IsProbabilityMeasure (rootSpectralMeasureOfVal q B lam v) :=
        isProbabilityMeasure_selfAdjointRootMeasure (isSelfAdjoint_andersonOpOfVal q B lam v)
      exact measure_univ
    rw [heq]
    exact measurable_const

private lemma measurable_rootSpectralMeasureOfVal_apply (q : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (lam : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable fun v : PotentialBall q B ↦ rootSpectralMeasureOfVal q B lam v S := by
  refine MeasurableSpace.induction_on_inter BorelSpace.measurable_eq isPiSystem_isOpen
    (by simp) (fun _ hU ↦ measurable_rootSpectralMeasureOfVal_open q hB lam hU)
    (fun A hA ih ↦ ?_) (fun f hdisj hf ih ↦ ?_) S hS
  · have heq : (fun v : PotentialBall q B ↦ rootSpectralMeasureOfVal q B lam v Aᶜ) =
        fun v ↦ 1 - rootSpectralMeasureOfVal q B lam v A := by
      ext v
      have hprob : IsProbabilityMeasure (rootSpectralMeasureOfVal q B lam v) :=
        isProbabilityMeasure_selfAdjointRootMeasure (isSelfAdjoint_andersonOpOfVal q B lam v)
      exact prob_compl_eq_one_sub hA
    rw [heq]
    exact measurable_const.sub ih
  · have heq : (fun v : PotentialBall q B ↦ rootSpectralMeasureOfVal q B lam v (⋃ i, f i)) =
        fun v ↦ ∑' i, rootSpectralMeasureOfVal q B lam v (f i) := by
      ext v; exact measure_iUnion hdisj hf
    rw [heq]
    exact Measurable.tsum ih

/-- Measurability of the configuration-dependent root spectral measure
$\omega_0 \mapsto \langle \delta_0, E_{H_{\lambda,\omega}}(\cdot)\delta_0 \rangle$ when each
$\omega_x$ is measurable. -/
theorem measurable_rootSpectralMeasure (q : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (ω : BetheVertex q → Ω → ℝ) (hω_meas : ∀ x, Measurable (ω x))
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) :
    Measurable (rootSpectralMeasure q ω hω_bdd lam) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    have ⟨B, hωB⟩ := hω_bdd
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hωB (betheRoot q) ω₀)
    have heq : (fun ω₀' : Ω ↦ rootSpectralMeasure q ω hω_bdd lam ω₀' S) =
        (fun v : PotentialBall q B ↦ rootSpectralMeasureOfVal q B lam v S) ∘
          fun ω₀' ↦ (⟨fun x ↦ ω x ω₀', fun x ↦ hωB x ω₀'⟩ : PotentialBall q B) := by
      ext ω₀'; rfl
    rw [heq]
    exact (measurable_rootSpectralMeasureOfVal_apply q hB0 lam hS).comp
      (measurable_potentialPack q ω hω_meas B hωB)
  · rw [not_nonempty_iff] at hΩ
    exact measurable_of_empty _

/-- The root-averaged density of states measure $N_\lambda$ on $\mathbb{R}$, defined by
$N_\lambda(B) = \mathbb{E}[\langle \delta_0, E_{H_{\lambda,\omega}}(B)\delta_0 \rangle]$. -/
noncomputable def dosMeasure (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) :
    Measure ℝ :=
  P.bind (rootSpectralMeasure q ω hω_bdd lam)

/-- Evaluation of `dosMeasure` on any Borel measurable set $B \subseteq \mathbb{R}$:
$N_\lambda(B) = \int^- \langle \delta_0, E_{H_{\lambda,\omega}}(B)\delta_0 \rangle\,d\mathbb{P}$. -/
theorem dosMeasure_apply (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : BetheVertex q → Ω → ℝ) (hω_meas : ∀ x, Measurable (ω x))
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    dosMeasure q P ω hω_bdd lam B =
      ∫⁻ ω₀, rootSpectralMeasure q ω hω_bdd lam ω₀ B ∂P :=
  Measure.bind_apply hB (measurable_rootSpectralMeasure q ω hω_meas hω_bdd lam).aemeasurable

/-- The root-averaged density of states measure $N_\lambda$ is a probability measure on
$\mathbb{R}$ whenever $\mathbb{P}$ is a probability measure and each $\omega_x$ is measurable. -/
theorem isProbabilityMeasure_dosMeasure (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : BetheVertex q → Ω → ℝ) (hω_meas : ∀ x, Measurable (ω x))
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) :
    IsProbabilityMeasure (dosMeasure q P ω hω_bdd lam) where
  measure_univ := by
    rw [dosMeasure_apply q P ω hω_meas hω_bdd lam MeasurableSet.univ]
    simp

private lemma integrable_of_bounded_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) (Filter.Eventually.of_forall hfC)⟩

private lemma integral_bind_of_bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ν : Ω → Measure ℝ} (hν : Measurable ν)
    (hν_prob : ∀ ω₀, IsProbabilityMeasure (ν ω₀)) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ r, |f r| ≤ C) :
    ∫ r : ℝ, f r ∂(P.bind ν) = ∫ ω₀ : Ω, (∫ r : ℝ, f r ∂(ν ω₀)) ∂P := by
  have hbind_prob : IsProbabilityMeasure (P.bind ν) :=
    ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hν.aemeasurable]
      have huniv : (fun ω₀ ↦ ν ω₀ Set.univ) = fun _ ↦ 1 := by
        ext ω₀; have := hν_prob ω₀; exact measure_univ
      rw [huniv]; simp⟩
  have hnonneg : ∀ {g : ℝ → ℝ}, Measurable g → (∀ r, 0 ≤ g r) → (∀ r, g r ≤ C) →
      ∫ r : ℝ, g r ∂(P.bind ν) = ∫ ω₀ : Ω, (∫ r : ℝ, g r ∂(ν ω₀)) ∂P := by
    intro g hg hg0 hgC
    let G : Ω → ℝ := fun ω₀ ↦ (∫⁻ r : ℝ, ENNReal.ofReal (g r) ∂(ν ω₀)).toReal
    have hG_meas : Measurable G :=
      ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg)).comp hν).ennreal_toReal
    have hG_lt_top (ω₀ : Ω) : (∫⁻ r : ℝ, ENNReal.ofReal (g r) ∂(ν ω₀)) ≠ ⊤ := by
      have := hν_prob ω₀
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
      calc
        ∫⁻ r : ℝ, ENNReal.ofReal (g r) ∂(ν ω₀)
            ≤ ∫⁻ _r : ℝ, ENNReal.ofReal C ∂(ν ω₀) :=
              lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal (hgC r)
        _ = ENNReal.ofReal C := by simp
    have hinner_eq : (fun ω₀ ↦ ∫ r : ℝ, g r ∂(ν ω₀)) = G := by
      ext ω₀; have := hν_prob ω₀
      exact integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall hg0) hg.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
        hg.aestronglyMeasurable,
      Measure.lintegral_bind (f := fun r ↦ ENNReal.ofReal (g r))
        hν.aemeasurable (ENNReal.measurable_ofReal.comp hg).aemeasurable,
      hinner_eq,
      integral_eq_lintegral_of_nonneg_ae (f := G)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hG_meas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun ω₀ ↦ ?_
    rw [ENNReal.ofReal_toReal (hG_lt_top ω₀)]
  let fpos : ℝ → ℝ := fun r ↦ max (f r) 0
  let fneg : ℝ → ℝ := fun r ↦ max (-f r) 0
  have hfpos_meas : Measurable fpos := hf.max measurable_const
  have hfneg_meas : Measurable fneg := hf.neg.max measurable_const
  have hfpos_le : ∀ r, fpos r ≤ C := fun r ↦ max_le ((le_abs_self (f r)).trans (hfC r)) hC
  have hfneg_le : ∀ r, fneg r ≤ C := fun r ↦ max_le ((neg_le_abs (f r)).trans (hfC r)) hC
  have hfpos_abs : ∀ r, |fpos r| ≤ C := fun r ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact hfpos_le r
  have hfneg_abs : ∀ r, |fneg r| ≤ C := fun r ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact hfneg_le r
  have hf_eq : f = fun r ↦ fpos r - fneg r := by
    ext r; simp only [fpos, fneg]
    rcases le_total 0 (f r) with hr | hr
    · rw [max_eq_left hr, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hr, max_eq_left (by linarith), zero_sub, neg_neg]
  have hinner_int (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ r, 0 ≤ g r) (hgC : ∀ r, |g r| ≤ C) :
      Integrable (fun ω₀ ↦ ∫ r : ℝ, g r ∂(ν ω₀)) P := by
    have hmeas : Measurable fun ω₀ ↦ ∫ r : ℝ, g r ∂(ν ω₀) := by
      have heq : (fun ω₀ ↦ ∫ r : ℝ, g r ∂(ν ω₀)) =
          fun ω₀ ↦ (∫⁻ r : ℝ, ENNReal.ofReal (g r) ∂(ν ω₀)).toReal := by
        ext ω₀; have := hν_prob ω₀
        exact integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall hg0) hg.aestronglyMeasurable
      rw [heq]
      exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg)).comp
        hν).ennreal_toReal
    refine integrable_of_bounded_prob P hmeas (C := C) fun ω₀ ↦ ?_
    have := hν_prob ω₀
    calc
      |∫ r : ℝ, g r ∂(ν ω₀)| ≤ ∫ r : ℝ, |g r| ∂(ν ω₀) := abs_integral_le_integral_abs
      _ ≤ ∫ _r : ℝ, C ∂(ν ω₀) :=
        integral_mono_ae (integrable_of_bounded_prob (ν ω₀) hg hgC).abs (integrable_const _)
          (Filter.Eventually.of_forall hgC)
      _ = C := by simp
  rw [hf_eq, integral_sub (integrable_of_bounded_prob _ hfpos_meas hfpos_abs)
      (integrable_of_bounded_prob _ hfneg_meas hfneg_abs),
    hnonneg hfpos_meas (fun _ ↦ le_max_right _ _) hfpos_le,
    hnonneg hfneg_meas (fun _ ↦ le_max_right _ _) hfneg_le,
    ← integral_sub (hinner_int fpos hfpos_meas (fun _ ↦ le_max_right _ _) hfpos_abs)
      (hinner_int fneg hfneg_meas (fun _ ↦ le_max_right _ _) hfneg_abs)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
  have := hν_prob ω₀
  exact (integral_sub (integrable_of_bounded_prob _ hfpos_meas hfpos_abs)
    (integrable_of_bounded_prob _ hfneg_meas hfneg_abs)).symm

/-- Stieltjes transform relation for the root-averaged density of states measure $N_\lambda$:
$m_\lambda(z) = \int_{\mathbb{R}} \frac{dN_\lambda(E)}{E - z}$ for $\mathrm{Im}\, z > 0$. -/
theorem resolventTransform_dosMeasure_eq (q : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : BetheVertex q → Ω → ℝ) (hω_meas : ∀ x, Measurable (ω x))
    (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B) (lam : ℝ) {z : ℂ} (hz : 0 < z.im) :
    MeasureTheory.resolventTransform (dosMeasure q P ω hω_bdd lam) z =
      avgDiagResolvent q P ω hω_bdd lam z := by
  let ν := rootSpectralMeasure q ω hω_bdd lam
  have hν_meas : Measurable ν := measurable_rootSpectralMeasure q ω hω_meas hω_bdd lam
  have hν_prob : ∀ ω₀, IsProbabilityMeasure (ν ω₀) :=
    fun ω₀ ↦ instIsProbabilityMeasureRootSpectralMeasure q ω hω_bdd lam ω₀
  have hcont_f : Continuous fun r : ℝ ↦ ((r : ℂ) - z)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun r h0 ↦ ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hbound_f (r : ℝ) : ‖((r : ℂ) - z)⁻¹‖ ≤ (z.im)⁻¹ := by
    have him : z.im ≤ ‖(r : ℂ) - z‖ :=
      (by simp [abs_of_pos hz] : z.im ≤ |((r : ℂ) - z).im|).trans (Complex.abs_im_le_norm _)
    rw [norm_inv]
    exact inv_anti₀ hz him
  have hprob_dos := isProbabilityMeasure_dosMeasure q P ω hω_meas hω_bdd lam
  have hint_f (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      Integrable (fun r : ℝ ↦ ((r : ℂ) - z)⁻¹) μ :=
    ⟨hcont_f.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := (z.im)⁻¹)
      (Filter.Eventually.of_forall hbound_f)⟩
  have hint_green : Integrable (fun ω₀ : Ω ↦ diagGreen q ω hω_bdd lam ω₀ z) P :=
    ⟨(measurable_diagGreen_in_omega q ω hω_meas hω_bdd lam hz).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := (z.im)⁻¹)
        (Filter.Eventually.of_forall fun ω₀ ↦ norm_diagGreen_le q ω hω_bdd lam ω₀ hz)⟩
  have hres : (fun r : ℝ ↦ resolvent z r) = fun r : ℝ ↦ ((r : ℂ) - z)⁻¹ := by
    ext r; simp [resolvent, Ring.inverse_eq_inv']
  have hpart (L : ℂ →L[ℝ] ℝ) (hL1 : ‖L‖ ≤ 1) :
      L (∫ r : ℝ, ((r : ℂ) - z)⁻¹ ∂(dosMeasure q P ω hω_bdd lam)) =
        L (∫ ω₀ : Ω, diagGreen q ω hω_bdd lam ω₀ z ∂P) := by
    have hL_bind : ∫ r : ℝ, L (((r : ℂ) - z)⁻¹) ∂(dosMeasure q P ω hω_bdd lam) =
        ∫ ω₀ : Ω, (∫ r : ℝ, L (((r : ℂ) - z)⁻¹) ∂(ν ω₀)) ∂P :=
      integral_bind_of_bounded P hν_meas hν_prob (L.continuous.comp hcont_f).measurable
        (inv_nonneg.mpr hz.le) fun r ↦
          (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hbound_f r) (norm_nonneg L)).trans
            (mul_le_of_le_one_left (inv_nonneg.mpr hz.le) hL1))
    rw [← L.integral_comp_comm (hint_f _), ← L.integral_comp_comm hint_green, hL_bind]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
    dsimp only
    have h1 := resolventTransform_rootSpectralMeasure_eq q ω hω_bdd lam ω₀ hz
    rw [MeasureTheory.resolventTransform_apply, hres] at h1
    rw [L.integral_comp_comm (hint_f (ν ω₀)), h1]
  have hre1 : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa using Complex.abs_re_le_norm w
  have him1 : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa using Complex.abs_im_le_norm w
  rw [MeasureTheory.resolventTransform_apply, avgDiagResolvent_def, hres]
  exact Complex.ext (hpart Complex.reCLM hre1) (hpart Complex.imCLM him1)

end DensityOfStates

end Papers.arxiv_2605_00478
