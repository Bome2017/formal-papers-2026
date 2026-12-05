module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02649.Winding

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2604_02649.NestedSequence
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Key Ballmann-Distance Bound After Winding (Proposition 9)

Formalizes Proposition 9 of Burniol Clotet, Dal'Bo, and Herrero Vila
(`arXiv:2604.02649`, Section 3):

* If $\gamma \in \mathrm{PSL}(2, \mathbb{R})$ is hyperbolic and $\tilde u(\mathbb{R}^+)$ meets
  the axis $(\gamma^-, \gamma^+)$, then for every $t \ge 0$,
  $$\min\bigl\{d_1(g_{t+\tau_{\gamma,\tilde u}}\mathrm{Wind}_\gamma(\tilde u), g_t\tilde u),\;
  d_1(g_{t+\tau_{\gamma,\tilde u}}\mathrm{Wind}_\gamma(\tilde u), \gamma g_t\tilde u)\bigr\}
  \le 8\ell(\gamma).$$

## Main declarations

* `Papers.arxiv_2604_02649.key_proposition`

## Source correspondence

* `STRONG_STABLE_SETS.tex` (`arXiv:2604.02649`, Section 3):
  - Proposition 9 (`STRONG_STABLE_SETS.tex:462-710`, ): `key_proposition`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_02649

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real
open Matrix.ProjectiveSpecialLinearGroup (mk_smul_infty_eq_coe_iff upperRightHom
  upperRightHom_smul_coe upperRightHom_smul_infty)
open Matrix.SpecialLinearGroup (coe_dilation dilation dilation_add dilation_inv dilation_zero)
open TauCeti.UpperHalfPlane (IsHyperbolic attractingFixedPoint
  attractingFixedPoint_ne_repellingFixedPoint dilation_smul_coe dilation_smul_infty
  eq_conj_dilation_translationLength exists_eq_upperRightHom_mul_dilation geodesicLine
  geodesicLine_def geodesicLine_mul_dilation geodesicLine_one_apply
  geodesicLine_one_eq_dilation_smul_I geodesicLine_zero hyperbolicAxis hyperbolicAxis_smul_infty
  hyperbolicAxis_smul_zero isHyperbolic_conj mem_range_geodesicLine_iff
  repellingFixedPoint smul_geodesicLine smul_geodesicLine_hyperbolicAxis
  strictMono_re_geodesicLine translationLength translationLength_pos upperRightHom_smul)

private theorem key_proposition_tildeU0_of_eq_dilation {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {s : ℝ} (hs : γ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))) (t : ℝ) :
    min (distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
          (geodesicFlow t tildeU0))
        (distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
          (γ * geodesicFlow t tildeU0)) ≤ 8 * translationLength hγ := by
  have hinv : γ⁻¹ = ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [hs, ← QuotientGroup.mk_inv, dilation_inv]
  have hw : windingTime γ tildeU0 = s := by
    rw [windingTime_def, forwardEndpoint_tildeU0, basepoint_tildeU0, hinv, busemann_infty,
      UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I,
      geodesicLine_one_apply, UpperHalfPlane.I_im, UpperHalfPlane.mk_im,
      Real.log_one, Real.log_exp, zero_sub, neg_neg]
  have hwind : wind γ tildeU0 = tildeU0 := by
    apply TauCeti.UpperHalfPlane.eq_of_geodesicLine_zero_eq_of_smul_infty_eq
    · rw [← basepoint_def, basepoint_wind, basepoint_def]
    · rw [← forwardEndpoint_def, forwardEndpoint_wind, forwardEndpoint_tildeU0, hs,
        dilation_smul_infty, ← forwardEndpoint_def, forwardEndpoint_tildeU0]
  have heq : geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0) =
      γ * geodesicFlow t tildeU0 := by
    rw [hw, hwind, geodesicFlow_def, geodesicFlow_def, tildeU0_def, one_mul, one_mul, hs,
      ← QuotientGroup.mk_mul, ← dilation_add, add_comm]
  refine (min_le_right _ _).trans ?_
  rw [heq, distOne_self]
  linarith [translationLength_pos hγ]

/-- Explicit rotation matrix in `SL(2, ℝ)` fixing `I` and sending `∞ ↦ y` for `y > 0`. -/
private def windMatrix {y : ℝ} (hy : 0 < y) : SL(2, ℝ) :=
  let s := Real.sqrt (1 + y ^ 2)
  ⟨Matrix.of ![![y / s, -(1 / s)], ![1 / s, y / s]], by
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : s ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    simp only [Matrix.det_fin_two_of]
    field_simp [hs0]
    linarith⟩

@[simp]
private theorem coe_windMatrix {y : ℝ} (hy : 0 < y) :
    (windMatrix hy : Matrix (Fin 2) (Fin 2) ℝ) =
      !![y / Real.sqrt (1 + y ^ 2), -(1 / Real.sqrt (1 + y ^ 2));
         1 / Real.sqrt (1 + y ^ 2), y / Real.sqrt (1 + y ^ 2)] :=
  rfl

private theorem windMatrix_psl_smul_I {y : ℝ} (hy : 0 < y) :
    ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [UpperHalfPlane.pslMk_smul, MulAction.compHom_smul_def,
    UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (by simp)]
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, Algebra.algebraMap_self_apply]
  refine ⟨?_, ?_⟩
  · simp [coe_windMatrix]
  · simp [coe_windMatrix]

private theorem windMatrix_psl_smul_infty {y : ℝ} (hy : 0 < y) :
    ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = (y : OnePoint ℝ) := by
  rw [mk_smul_infty_eq_coe_iff]
  have hs0 : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp [windMatrix]
  refine ⟨by positivity, ?_⟩
  field_simp [hs0]

private theorem wind_tildeU0_eq_windMatrix {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b)
    (ha : repellingFixedPoint hγ = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hγ = (b : OnePoint ℝ)) :
    let ℓ := translationLength hγ
    let y := (b * Real.exp ℓ - a) / (Real.exp ℓ - 1)
    ∃ hy : 0 < y, wind γ tildeU0 = ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) := by
  intro ℓ y
  obtain ⟨hby, hginf⟩ := hyperbolic_smul_infty_eq hγ (ha_neg.trans hb_pos) ha hb
  have hy : 0 < y := hb_pos.trans hby
  refine ⟨hy, TauCeti.UpperHalfPlane.eq_of_geodesicLine_zero_eq_of_smul_infty_eq ?_ ?_⟩
  · rw [← basepoint_def, basepoint_wind, basepoint_tildeU0, geodesicLine_zero,
      windMatrix_psl_smul_I hy]
  · rw [← forwardEndpoint_def, forwardEndpoint_wind, forwardEndpoint_tildeU0, hginf,
      windMatrix_psl_smul_infty hy]

private theorem re_geodesicLine_windMatrix {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (geodesicLine ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) t).re =
      y * (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + y ^ 2) := by
  rw [geodesicLine_def, UpperHalfPlane.pslMk_smul, UpperHalfPlane.re,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.div_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, mul_zero, Complex.ofReal_im, zero_mul, sub_self, zero_add,
    Complex.normSq_apply, Complex.add_im, Complex.mul_im, add_zero]
  obtain ⟨s, hs_eq⟩ : ∃ s, s = Real.sqrt (1 + y ^ 2) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := hs_eq ▸ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [two_mul, Real.exp_add, sq]
  dsimp [windMatrix]
  rw [← hs_eq]
  field_simp [hs0]
  rw [hexp]
  ring

private theorem im_geodesicLine_windMatrix {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (geodesicLine ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) t).im =
      (1 + y ^ 2) * Real.exp t / (Real.exp (2 * t) + y ^ 2) := by
  rw [geodesicLine_def, UpperHalfPlane.pslMk_smul, UpperHalfPlane.im,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.div_im, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, mul_zero, Complex.ofReal_im, zero_mul, add_zero,
    Complex.normSq_apply, Complex.add_re, Complex.mul_re, sub_self, zero_add]
  obtain ⟨s, hs_eq⟩ : ∃ s, s = Real.sqrt (1 + y ^ 2) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := hs_eq ▸ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [two_mul, Real.exp_add, sq]
  dsimp [windMatrix]
  rw [← hs_eq]
  field_simp [hs0]
  rw [hexp]
  ring

/-- Intersection of `wind γ tildeU0 (ℝ≥0)` with the axis `(a, b)` and localization between
`tildeU0(tγ)` and `γ • tildeU0(tγ)`. -/
private theorem exists_wind_crossing_bounds {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {a b tγ : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) (htγ : 0 ≤ tγ)
    (ha : repellingFixedPoint hγ = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hγ = (b : OnePoint ℝ))
    (hp : geodesicLine tildeU0 tγ ∈ Set.range (geodesicLine (hyperbolicAxis hγ))) :
    ∃ t'γ ≥ 0,
      |tγ - t'γ| ≤ translationLength hγ ∧
      dist (geodesicLine (wind γ tildeU0) t'γ) (geodesicLine tildeU0 tγ) ≤
        translationLength hγ ∧
      dist (geodesicLine (wind γ tildeU0) t'γ) (γ • geodesicLine tildeU0 tγ) ≤
        translationLength hγ := by
  have hab : a < b := ha_neg.trans hb_pos
  set ℓ := translationLength hγ
  have hℓ : 0 < ℓ := translationLength_pos hγ
  have him_sq := (mem_range_axis_iff_im_sq_eq hγ hab ha hb (geodesicLine tildeU0 tγ)).mp hp
  rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
    zero_sub] at him_sq
  have hexp_ge : 1 ≤ Real.exp tγ ^ 2 := one_le_pow₀ (Real.one_le_exp htγ)
  have hab_ge : 1 ≤ -a * b := by linarith
  set y := (b * Real.exp ℓ - a) / (Real.exp ℓ - 1)
  obtain ⟨hby, _⟩ := hyperbolic_smul_infty_eq hγ hab ha hb
  obtain ⟨hy, hv_eq⟩ := wind_tildeU0_eq_windMatrix hγ ha_neg hb_pos ha hb
  set v := wind γ tildeU0
  -- Find `t'γ ≥ 0` where `geodesicLine v t'γ` meets the semicircle `(a, b)`
  let f : ℝ → ℝ := fun t ↦
    (geodesicLine v t).im ^ 2 - ((geodesicLine v t).re - a) * (b - (geodesicLine v t).re)
  have hf_cont : Continuous f := by
    have hg : Continuous (geodesicLine v) :=
      (TauCeti.UpperHalfPlane.isometry_geodesicLine v).continuous
    fun_prop
  have hf0 : f 0 ≤ 0 := by
    dsimp [f]
    rw [← basepoint_def, basepoint_wind, basepoint_tildeU0,
      UpperHalfPlane.I_re, UpperHalfPlane.I_im]
    linarith
  have hyb_pos : 0 < y - b := sub_pos.mpr hby
  set R := (y + b * y ^ 2) / (y - b) + 1
  have hR_gt_one : 1 < R := by
    have : 0 < (y + b * y ^ 2) / (y - b) := by positivity
    dsimp [R]
    linarith
  have hR_pos : 0 < R := by linarith
  set t₁ := Real.log R / 2 + 1
  have ht₁_pos : 0 < t₁ := by
    have : 0 < Real.log R := Real.log_pos hR_gt_one
    positivity
  have hf1 : 0 ≤ f t₁ := by
    have hre1 : b < (geodesicLine v t₁).re := by
      rw [show geodesicLine v t₁ =
          geodesicLine ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) t₁ from
            congrArg (geodesicLine · t₁) hv_eq,
        re_geodesicLine_windMatrix hy, lt_div_iff₀ (by positivity)]
      have hexp1 : R < Real.exp (2 * t₁) := by
        have hlt : Real.log R < 2 * t₁ := by dsimp [t₁]; linarith
        exact (Real.log_lt_iff_lt_exp hR_pos).mp hlt
      have hmul : (y + b * y ^ 2) / (y - b) * (y - b) < R * (y - b) := by
        have : (y + b * y ^ 2) / (y - b) < R := by simp only [R]; linarith
        exact mul_lt_mul_of_pos_right this hyb_pos
      rw [div_mul_cancel₀ _ hyb_pos.ne'] at hmul
      nlinarith
    dsimp [f]
    have hprod_neg : ((geodesicLine v t₁).re - a) * (b - (geodesicLine v t₁).re) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have him_pos : 0 < (geodesicLine v t₁).im ^ 2 := sq_pos_of_pos (geodesicLine v t₁).im_pos
    linarith
  obtain ⟨t'γ, ht'γ_mem, hft'γ⟩ :=
    intermediate_value_Icc ht₁_pos.le hf_cont.continuousOn ⟨hf0, hf1⟩
  have ht'γ : 0 ≤ t'γ := ht'γ_mem.1
  have hv_mem : geodesicLine v t'γ ∈ Set.range (geodesicLine (hyperbolicAxis hγ)) := by
    refine (mem_range_axis_iff_im_sq_eq hγ hab ha hb (geodesicLine v t'γ)).mpr ?_
    dsimp [f] at hft'γ
    linarith
  -- Locate `geodesicLine v t'γ` between `geodesicLine tildeU0 tγ` and `γ • geodesicLine tildeU0 tγ`
  set α := hyperbolicAxis hγ
  have hα0 : α • ((0 : ℝ) : OnePoint ℝ) = (a : OnePoint ℝ) :=
    (hyperbolicAxis_smul_zero hγ).trans ha
  have hαi : α • (∞ : OnePoint ℝ) = (b : OnePoint ℝ) :=
    (hyperbolicAxis_smul_infty hγ).trans hb
  have hre_mono : StrictMono fun s : ℝ ↦ (geodesicLine α s).re :=
    strictMono_re_geodesicLine hα0 hαi hab
  obtain ⟨s₀, hs₀⟩ := hp
  obtain ⟨s₁, hs₁⟩ := hv_mem
  have hs₀_le_s₁ : s₀ ≤ s₁ := by
    refine hre_mono.le_iff_le.mp ?_
    rw [hs₀, hs₁, tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re,
      show geodesicLine v t'γ =
        geodesicLine ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) t'γ from
          congrArg (geodesicLine · t'γ) hv_eq,
      re_geodesicLine_windMatrix hy]
    have hexp_ge1 : 1 ≤ Real.exp (2 * t'γ) := Real.one_le_exp (by positivity)
    exact div_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hexp_ge1)) (by positivity)
  have hs₁_le_shift : s₁ ≤ s₀ + ℓ := by
    have hinv_mem : γ⁻¹ • geodesicLine v t'γ = geodesicLine α (s₁ - ℓ) := by
      rw [← hs₁, inv_smul_eq_iff, smul_geodesicLine_hyperbolicAxis hγ, sub_add_cancel]
    have hinv_re : (γ⁻¹ • geodesicLine v t'γ).re < 0 := by
      have hvert : (γ⁻¹ * v) • (∞ : OnePoint ℝ) = ∞ := by
        rw [mul_smul, ← forwardEndpoint_def, forwardEndpoint_wind, forwardEndpoint_tildeU0,
          inv_smul_smul]
      obtain ⟨c₀, r₀, hcr⟩ := exists_eq_upperRightHom_mul_dilation hvert
      have hre_const (t : ℝ) : (γ⁻¹ • geodesicLine v t).re = (γ⁻¹ • UpperHalfPlane.I).re := by
        have hstep (s : ℝ) : (γ⁻¹ • geodesicLine v s).re = c₀ := by
          rw [smul_geodesicLine, hcr, geodesicLine_mul_dilation, geodesicLine_def,
            upperRightHom_smul, UpperHalfPlane.vadd_re, UpperHalfPlane.mk_re, add_zero]
        have h0 := hstep 0
        rw [← basepoint_def, basepoint_wind, basepoint_tildeU0] at h0
        rw [hstep t, h0]
      rw [hre_const t'γ]
      exact (inv_smul_I_bounds hγ ha_neg hb_pos hab_ge ha hb).2.1
    have hle_re : (geodesicLine α (s₁ - ℓ)).re ≤ (geodesicLine α s₀).re := by
      rw [← hinv_mem, hs₀, tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re]
      exact hinv_re.le
    have := hre_mono.le_iff_le.mp hle_re
    linarith
  have hd1 : dist (geodesicLine v t'γ) (geodesicLine tildeU0 tγ) ≤ ℓ := by
    rw [← hs₁, ← hs₀, TauCeti.UpperHalfPlane.dist_geodesicLine,
      abs_of_nonneg (sub_nonneg.mpr hs₀_le_s₁)]
    linarith
  have hd2 : dist (geodesicLine v t'γ) (γ • geodesicLine tildeU0 tγ) ≤ ℓ := by
    rw [← hs₁, ← hs₀, smul_geodesicLine_hyperbolicAxis hγ,
      TauCeti.UpperHalfPlane.dist_geodesicLine, abs_of_nonpos (sub_nonpos.mpr hs₁_le_shift),
      neg_sub]
    linarith
  have htime : |tγ - t'γ| ≤ ℓ := by
    have htri := dist_triangle (geodesicLine tildeU0 tγ) (geodesicLine v t'γ) UpperHalfPlane.I
    have hd_u : dist (geodesicLine tildeU0 tγ) UpperHalfPlane.I = tγ := by
      rw [← basepoint_tildeU0, basepoint_def, TauCeti.UpperHalfPlane.dist_geodesicLine, sub_zero,
        abs_of_nonneg htγ]
    have hd_v : dist (geodesicLine v t'γ) UpperHalfPlane.I = t'γ := by
      rw [← basepoint_tildeU0, ← basepoint_wind γ tildeU0, basepoint_def,
        TauCeti.UpperHalfPlane.dist_geodesicLine, sub_zero, abs_of_nonneg ht'γ]
    rw [hd_u, hd_v, dist_comm] at htri
    have htri' := dist_triangle (geodesicLine v t'γ) (geodesicLine tildeU0 tγ) UpperHalfPlane.I
    rw [hd_v, hd_u] at htri'
    rw [abs_le]
    constructor <;> linarith
  exact ⟨t'γ, ht'γ, htime, hd1, hd2⟩

/-- Case 1 ($0 \le t \le t_\gamma$): $d(\tilde v(t), \tilde u_0(t)) \le 2\ell(\gamma)$. -/
private theorem dist_geodesicLine_wind_tildeU0_le {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {a b tγ : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) (htγ : 0 ≤ tγ)
    (ha : repellingFixedPoint hγ = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hγ = (b : OnePoint ℝ))
    (hp : geodesicLine tildeU0 tγ ∈ Set.range (geodesicLine (hyperbolicAxis hγ)))
    {t : ℝ} (ht0 : 0 ≤ t) (httγ : t ≤ tγ) :
    dist (geodesicLine (wind γ tildeU0) t) (geodesicLine tildeU0 t) ≤ 2 * translationLength hγ := by
  obtain ⟨hy, hv_eq⟩ := wind_tildeU0_eq_windMatrix hγ ha_neg hb_pos ha hb
  obtain ⟨t'γ, _, htime, hd1, _⟩ :=
    exists_wind_crossing_bounds hγ ha_neg hb_pos htγ ha hb hp
  set v := wind γ tildeU0
  -- Monotonicity of `s ↦ dist (geodesicLine v s) (geodesicLine tildeU0 s)` on `[0, +∞)`
  have hmono : dist (geodesicLine v t) (geodesicLine tildeU0 t) ≤
      dist (geodesicLine v tγ) (geodesicLine tildeU0 tγ) := by
    have hcosh_formula (s : ℝ) :
        Real.cosh (dist (geodesicLine v s) (geodesicLine tildeU0 s)) =
          1 + (1 / (1 + ((b * Real.exp (translationLength hγ) - a) /
            (Real.exp (translationLength hγ) - 1)) ^ 2)) * (Real.cosh (2 * s) - 1) := by
      obtain ⟨y, hy_eq⟩ : ∃ y,
          y = (b * Real.exp (translationLength hγ) - a) / (Real.exp (translationLength hγ) - 1) :=
        ⟨_, rfl⟩
      rw [← hy_eq]
      have hdist : dist (geodesicLine v s) (geodesicLine tildeU0 s) =
          dist (((dilation (-s) * windMatrix hy * dilation s : SL(2, ℝ))) • UpperHalfPlane.I)
            UpperHalfPlane.I := by
        have hv_s : geodesicLine v s =
            ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ)) • geodesicLine 1 s := by
          rw [hv_eq]
          conv_lhs => arg 1; rw [← mul_one ((windMatrix hy : SL(2, ℝ)) : PSL(2, ℝ))]
          rw [smul_geodesicLine]
        have hu_s : geodesicLine tildeU0 s = (dilation s : SL(2, ℝ)) • UpperHalfPlane.I := by
          rw [tildeU0_def, geodesicLine_one_eq_dilation_smul_I]
        rw [hv_s, geodesicLine_one_eq_dilation_smul_I, hu_s, UpperHalfPlane.pslMk_smul,
          ← (isometry_smul ℍ (dilation (-s) : SL(2, ℝ))).dist_eq, ← mul_smul, ← mul_smul,
          ← mul_smul, ← Matrix.SpecialLinearGroup.dilation_add, neg_add_cancel,
          dilation_zero, one_smul, mul_assoc]
      rw [hdist, Matrix.SpecialLinearGroup.cosh_dist_smul_I]
      obtain ⟨r, hr_eq⟩ : ∃ r, r = Real.sqrt (1 + y ^ 2) := ⟨_, rfl⟩
      have hr0 : r ≠ 0 := hr_eq ▸ (Real.sqrt_pos.mpr (by positivity)).ne'
      have hr2 : r ^ 2 = 1 + y ^ 2 := hr_eq ▸ Real.sq_sqrt (by positivity)
      have h00 :
          ((dilation (-s) * windMatrix hy * dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
            y / r := by
        simp [Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_windMatrix, Matrix.mul_apply,
          Fin.sum_univ_two, ← hy_eq, ← hr_eq]
        field_simp [hr0]
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have h01 :
          ((dilation (-s) * windMatrix hy * dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
            -Real.exp (-s) / r := by
        simp [Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_windMatrix, Matrix.mul_apply,
          Fin.sum_univ_two, ← hy_eq, ← hr_eq]
        have he : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        field_simp [hr0]
        rw [he]
      have h10 :
          ((dilation (-s) * windMatrix hy * dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
            Real.exp s / r := by
        simp [Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_windMatrix, Matrix.mul_apply,
          Fin.sum_univ_two, ← hy_eq, ← hr_eq]
        have he : Real.exp (s / 2) ^ 2 = Real.exp s := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        field_simp [hr0]
        rw [he]
      have h11 :
          ((dilation (-s) * windMatrix hy * dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
            y / r := by
        simp [Matrix.SpecialLinearGroup.coe_mul, coe_dilation, coe_windMatrix, Matrix.mul_apply,
          Fin.sum_univ_two, ← hy_eq, ← hr_eq]
        field_simp [hr0]
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h00, h01, h10, h11, Real.cosh_eq]
      have hinv_exp : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
      have hinv_2s : Real.exp (-(2 * s)) = (Real.exp (2 * s))⁻¹ := Real.exp_neg (2 * s)
      have hsq1 : Real.exp s ^ 2 = Real.exp (2 * s) := by
        rw [two_mul, Real.exp_add, sq]
      rw [hinv_exp, hinv_2s, ← hsq1]
      field_simp [hr0, Real.exp_ne_zero s]
      rw [hr2]
      ring
    have hcosh_le : Real.cosh (dist (geodesicLine v t) (geodesicLine tildeU0 t)) ≤
        Real.cosh (dist (geodesicLine v tγ) (geodesicLine tildeU0 tγ)) := by
      rw [hcosh_formula t, hcosh_formula tγ]
      have h2t : Real.cosh (2 * t) ≤ Real.cosh (2 * tγ) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      gcongr
    have h := Real.cosh_le_cosh.mp hcosh_le
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h
  have htγ_le : dist (geodesicLine v tγ) (geodesicLine tildeU0 tγ) ≤ 2 * translationLength hγ := by
    calc
      dist (geodesicLine v tγ) (geodesicLine tildeU0 tγ)
          ≤ dist (geodesicLine v tγ) (geodesicLine v t'γ) +
              dist (geodesicLine v t'γ) (geodesicLine tildeU0 tγ) :=
            dist_triangle _ _ _
      _ = |tγ - t'γ| + dist (geodesicLine v t'γ) (geodesicLine tildeU0 tγ) := by
            rw [TauCeti.UpperHalfPlane.dist_geodesicLine]
      _ ≤ translationLength hγ + translationLength hγ := add_le_add htime hd1
      _ = 2 * translationLength hγ := by ring
  exact hmono.trans htγ_le

/-- Case 2 ($t \ge t_\gamma$): $d(\tilde v(t), \gamma \tilde u_0(t)) \le 2\ell(\gamma)$. -/
private theorem dist_geodesicLine_wind_smul_tildeU0_le {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {a b tγ : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) (htγ : 0 ≤ tγ)
    (ha : repellingFixedPoint hγ = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hγ = (b : OnePoint ℝ))
    (hp : geodesicLine tildeU0 tγ ∈ Set.range (geodesicLine (hyperbolicAxis hγ)))
    {t : ℝ} (htγ_le_t : tγ ≤ t) :
    dist (geodesicLine (wind γ tildeU0) t) (γ • geodesicLine tildeU0 t) ≤
      2 * translationLength hγ := by
  obtain ⟨t'γ, _, htime, _, hd2⟩ :=
    exists_wind_crossing_bounds hγ ha_neg hb_pos htγ ha hb hp
  set v := wind γ tildeU0
  have hvert : (γ⁻¹ * v) • (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, ← forwardEndpoint_def, forwardEndpoint_wind, forwardEndpoint_tildeU0,
      inv_smul_smul]
  obtain ⟨c₀, r₀, hcr⟩ := exists_eq_upperRightHom_mul_dilation hvert
  have hanti : dist (geodesicLine v t) (γ • geodesicLine tildeU0 t) ≤
      dist (geodesicLine v tγ) (γ • geodesicLine tildeU0 tγ) := by
    have hcosh_formula (s : ℝ) :
        Real.cosh (dist (geodesicLine v s) (γ • geodesicLine tildeU0 s)) =
          (c₀ ^ 2 / (2 * Real.exp r₀)) * Real.exp (-2 * s) +
            ((Real.exp r₀ - 1) ^ 2 / (2 * Real.exp r₀) + 1) := by
      have hdist : dist (geodesicLine v s) (γ • geodesicLine tildeU0 s) =
          dist (geodesicLine (γ⁻¹ * v) s) (geodesicLine tildeU0 s) := by
        rw [← (isometry_smul ℍ γ⁻¹).dist_eq, smul_geodesicLine, inv_smul_smul]
      rw [hdist, hcr, geodesicLine_mul_dilation, geodesicLine_def, upperRightHom_smul,
        tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.cosh_dist']
      simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, UpperHalfPlane.mk_re,
        UpperHalfPlane.mk_im, sub_zero]
      have hexp1 : Real.exp (r₀ + s) = Real.exp r₀ * Real.exp s := Real.exp_add r₀ s
      have hexp2 : Real.exp s ^ 2 * Real.exp (-(2 * s)) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      rw [hexp1]
      field_simp [Real.exp_ne_zero r₀, Real.exp_ne_zero s]
      rw [show Real.exp s ^ 2 * (c₀ ^ 2 * Real.exp (-(2 * s)) +
          ((Real.exp r₀ - 1) ^ 2 + Real.exp r₀ * 2)) =
          c₀ ^ 2 * (Real.exp s ^ 2 * Real.exp (-(2 * s))) +
            Real.exp s ^ 2 * ((Real.exp r₀ - 1) ^ 2 + Real.exp r₀ * 2) by ring, hexp2]
      ring
    have hcosh_le : Real.cosh (dist (geodesicLine v t) (γ • geodesicLine tildeU0 t)) ≤
        Real.cosh (dist (geodesicLine v tγ) (γ • geodesicLine tildeU0 tγ)) := by
      rw [hcosh_formula t, hcosh_formula tγ]
      have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-2 * tγ) :=
        Real.exp_le_exp.mpr (by linarith)
      have hcoeff : 0 ≤ c₀ ^ 2 / (2 * Real.exp r₀) := by positivity
      nlinarith
    have h := Real.cosh_le_cosh.mp hcosh_le
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h
  have htγ_le : dist (geodesicLine v tγ) (γ • geodesicLine tildeU0 tγ) ≤
      2 * translationLength hγ := by
    calc
      dist (geodesicLine v tγ) (γ • geodesicLine tildeU0 tγ)
          ≤ dist (geodesicLine v tγ) (geodesicLine v t'γ) +
              dist (geodesicLine v t'γ) (γ • geodesicLine tildeU0 tγ) :=
            dist_triangle _ _ _
      _ = |tγ - t'γ| + dist (geodesicLine v t'γ) (γ • geodesicLine tildeU0 tγ) := by
            rw [TauCeti.UpperHalfPlane.dist_geodesicLine]
      _ ≤ translationLength hγ + translationLength hγ := add_le_add htime hd2
      _ = 2 * translationLength hγ := by ring
  exact hanti.trans htγ_le

/-- Displacement bound for $t_\gamma - 1 < t < t_\gamma$:
$d(\gamma \tilde u_0(t + 1), \tilde u_0(t + 1)) \le 2\ell(\gamma)$. -/
private theorem dist_smul_geodesicLine_tildeU0_le {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {tγ : ℝ} (hp : geodesicLine tildeU0 tγ ∈ Set.range (geodesicLine (hyperbolicAxis hγ)))
    {t : ℝ} (ht_lo : tγ - 1 < t) (ht_hi : t < tγ) :
    dist (γ • geodesicLine tildeU0 (t + 1)) (geodesicLine tildeU0 (t + 1)) ≤
      2 * translationLength hγ := by
  set z := geodesicLine tildeU0 (t + 1)
  set p := geodesicLine tildeU0 tγ
  set α := hyperbolicAxis hγ
  set ℓ := translationLength hγ
  set w := α⁻¹ • z
  set w₀ := α⁻¹ • p
  have hw₀_re : w₀.re = 0 := (mem_range_geodesicLine_iff α p).mp hp
  have hd_w : dist w w₀ ≤ 1 := by
    dsimp [w, w₀, z, p]
    rw [(isometry_smul ℍ α⁻¹).dist_eq, TauCeti.UpperHalfPlane.dist_geodesicLine,
      abs_of_pos (by linarith)]
    linarith
  have hcosh_w : 1 + (w.re / w.im) ^ 2 ≤ Real.cosh 2 := by
    have h1 : 1 + (w.re / w.im) ^ 2 ≤ 2 * Real.cosh (dist w w₀) ^ 2 - 1 := by
      rw [UpperHalfPlane.cosh_dist', hw₀_re, sub_zero]
      have him : w.im ≠ 0 := w.im_pos.ne'
      have him0 : w₀.im ≠ 0 := w₀.im_pos.ne'
      rw [le_sub_iff_add_le]
      field_simp [him, him0]
      nlinarith [sq_nonneg w.re, sq_nonneg (w.im ^ 2 - w₀.im ^ 2),
        mul_pos (sq_pos_of_pos w.im_pos) (sq_pos_of_pos w₀.im_pos)]
    have h2 : 2 * Real.cosh (dist w w₀) ^ 2 - 1 = Real.cosh (2 * dist w w₀) := by
      have := Real.cosh_two_mul (dist w w₀)
      have hsq := Real.cosh_sq (dist w w₀)
      linarith
    have h3 : Real.cosh (2 * dist w w₀) ≤ Real.cosh 2 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      linarith
    linarith
  have hcosh_2 : Real.cosh 2 ≤ 4 := by
    have he1_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he1_lo : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hen2_hi : Real.exp (-2) < 0.25 := by
      rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
    rw [Real.cosh_eq]; nlinarith
  have hdisp : dist (γ • z) z = dist (dilation ℓ • w) w := by
    rw [eq_conj_dilation_translationLength hγ]
    dsimp [α, ℓ, w]
    rw [mul_smul, mul_smul, ← (isometry_smul ℍ (hyperbolicAxis hγ)⁻¹).dist_eq,
      inv_smul_smul, UpperHalfPlane.pslMk_smul]
  have hcosh_disp : Real.cosh (dist (γ • z) z) ≤ Real.cosh (2 * ℓ) := by
    rw [hdisp, Matrix.SpecialLinearGroup.cosh_dist_dilation_smul]
    have hC1 : 0 ≤ Real.cosh ℓ - 1 := sub_nonneg.mpr (Real.one_le_cosh ℓ)
    have hstep1 : 1 + (Real.cosh ℓ - 1) * (1 + (w.re / w.im) ^ 2) ≤
        2 * Real.cosh ℓ ^ 2 - 1 := by nlinarith [sq_nonneg (Real.cosh ℓ - 1)]
    have hstep2 : 2 * Real.cosh ℓ ^ 2 - 1 = Real.cosh (2 * ℓ) := by
      have := Real.cosh_two_mul ℓ; have hsq := Real.cosh_sq ℓ; linarith
    linarith
  have h := Real.cosh_le_cosh.mp hcosh_disp
  rwa [abs_of_nonneg dist_nonneg,
    abs_of_nonneg (mul_nonneg zero_le_two (translationLength_pos hγ).le)] at h

/-- Proposition 9 specialized to `u = tildeU0` and `γ⁻ < 0 < γ⁺`. -/
private theorem key_proposition_tildeU0_of_neg_lt_pos {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b)
    (ha : repellingFixedPoint hγ = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hγ = (b : OnePoint ℝ))
    (hcross : ∃ t ≥ 0, geodesicLine tildeU0 t ∈ Set.range (geodesicLine (hyperbolicAxis hγ)))
    (t : ℝ) (ht : 0 ≤ t) :
    min (distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
          (geodesicFlow t tildeU0))
        (distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
          (γ * geodesicFlow t tildeU0)) ≤ 8 * translationLength hγ := by
  obtain ⟨tγ, htγ, hp⟩ := hcross
  set v := wind γ tildeU0
  set τ := windingTime γ tildeU0
  set ℓ := translationLength hγ
  have hℓ_pos : 0 < ℓ := translationLength_pos hγ
  have hτ : |τ| ≤ ℓ := abs_windingTime_le_translationLength hγ ⟨tγ, htγ, hp⟩
  have hshift : distOne (geodesicFlow (t + τ) v) (geodesicFlow t v) ≤ 2 * ℓ := by
    rw [distOne_geodesicFlow, add_sub_cancel_left]
    linarith
  rcases le_or_gt t (tγ - 1) with hle1 | hgt1
  · -- Scenario (a): `t ≤ tγ - 1`
    have hd0 := dist_geodesicLine_wind_tildeU0_le hγ ha_neg hb_pos htγ ha hb hp (t := t) ht
      (by linarith)
    have hd1 := dist_geodesicLine_wind_tildeU0_le hγ ha_neg hb_pos htγ ha hb hp (t := t + 1)
      (by linarith) (by linarith)
    have hgt : distOne (geodesicFlow t v) (geodesicFlow t tildeU0) ≤ 4 * ℓ := by
      rw [distOne_def, geodesicLine_geodesicFlow, geodesicLine_geodesicFlow,
        geodesicLine_geodesicFlow, geodesicLine_geodesicFlow, add_zero]
      linarith
    refine (min_le_left _ _).trans ?_
    linarith [distOne_triangle (geodesicFlow (t + τ) v) (geodesicFlow t v) (geodesicFlow t tildeU0)]
  · rcases le_or_gt tγ t with hge2 | hlt2
    · -- Scenario (b): `t ≥ tγ`
      have hd0 := dist_geodesicLine_wind_smul_tildeU0_le hγ ha_neg hb_pos htγ ha hb hp (t := t) hge2
      have hd1 := dist_geodesicLine_wind_smul_tildeU0_le hγ ha_neg hb_pos htγ ha hb hp (t := t + 1)
        (by linarith)
      have hgt : distOne (geodesicFlow t v) (γ * geodesicFlow t tildeU0) ≤ 4 * ℓ := by
        rw [distOne_def, geodesicLine_geodesicFlow, geodesicLine_geodesicFlow,
          ← smul_geodesicLine, ← smul_geodesicLine, geodesicLine_geodesicFlow,
          geodesicLine_geodesicFlow, add_zero]
        linarith
      refine (min_le_right _ _).trans ?_
      linarith [distOne_triangle (geodesicFlow (t + τ) v) (geodesicFlow t v)
        (γ * geodesicFlow t tildeU0)]
    · -- Scenario (c): `tγ - 1 < t < tγ`
      have hd0 := dist_geodesicLine_wind_tildeU0_le hγ ha_neg hb_pos htγ ha hb hp (t := t) ht
        hlt2.le
      have hd1 := dist_geodesicLine_wind_smul_tildeU0_le hγ ha_neg hb_pos htγ ha hb hp (t := t + 1)
        (by linarith)
      have hdisp := dist_smul_geodesicLine_tildeU0_le hγ hp hgt1 hlt2
      have htri1 := dist_triangle (geodesicLine v (t + 1)) (γ • geodesicLine tildeU0 (t + 1))
        (geodesicLine tildeU0 (t + 1))
      have hgt : distOne (geodesicFlow t v) (geodesicFlow t tildeU0) ≤ 6 * ℓ := by
        rw [distOne_def, geodesicLine_geodesicFlow, geodesicLine_geodesicFlow,
          geodesicLine_geodesicFlow, geodesicLine_geodesicFlow, add_zero]
        linarith
      refine (min_le_left _ _).trans ?_
      linarith [distOne_triangle (geodesicFlow (t + τ) v) (geodesicFlow t v)
        (geodesicFlow t tildeU0)]

/-- Proposition 9 specialized to `u = tildeU0` for arbitrary axis orientation. -/
private theorem key_proposition_tildeU0 {γ : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    (hcross : ∃ t ≥ 0, geodesicLine tildeU0 t ∈ Set.range (geodesicLine (hyperbolicAxis hγ)))
    (t : ℝ) (ht : 0 ≤ t) :
    min (distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
          (geodesicFlow t tildeU0))
        (distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
          (γ * geodesicFlow t tildeU0)) ≤ 8 * translationLength hγ := by
  by_cases hinf : repellingFixedPoint hγ = ∞ ∨ attractingFixedPoint hγ = ∞
  · obtain ⟨s, hs, _⟩ := exists_eq_dilation_of_endpoint_eq_infty hγ hcross hinf
    exact key_proposition_tildeU0_of_eq_dilation hγ hs t
  · push Not at hinf
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hinf.1
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hinf.2
    obtain ⟨t₀, ht₀, hp⟩ := hcross
    have hne : a ≠ b := fun hab_eq ↦ attractingFixedPoint_ne_repellingFixedPoint hγ
      (hb.symm.trans (hab_eq ▸ ha))
    rcases lt_or_gt_of_ne hne with hab | hba
    · have him_sq :=
        (mem_range_axis_iff_im_sq_eq hγ hab ha.symm hb.symm (geodesicLine tildeU0 t₀)).mp hp
      rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
        zero_sub] at him_sq
      have hexp_ge : 1 ≤ Real.exp t₀ ^ 2 := one_le_pow₀ (Real.one_le_exp ht₀)
      have ha_neg : a < 0 := by nlinarith
      have hb_pos : 0 < b := by nlinarith
      exact key_proposition_tildeU0_of_neg_lt_pos hγ ha_neg hb_pos ha.symm hb.symm
        ⟨t₀, ht₀, hp⟩ t ht
    · -- Reflection `conjJ` reduces `b < 0 < a` to `-a < 0 < -b`
      set γ' := conjJ γ
      have hγ' : IsHyperbolic γ' := isHyperbolic_conjJ hγ
      have ha' : repellingFixedPoint hγ' = ((-a : ℝ) : OnePoint ℝ) := by
        rw [repellingFixedPoint_conjJ hγ, ← ha, reflBoundary_coe]
      have hb' : attractingFixedPoint hγ' = ((-b : ℝ) : OnePoint ℝ) := by
        rw [attractingFixedPoint_conjJ hγ, ← hb, reflBoundary_coe]
      have hp' : geodesicLine tildeU0 t₀ ∈ Set.range (geodesicLine (hyperbolicAxis hγ')) :=
        mem_range_axis_conjJ_tildeU0 hγ hp
      have him_sq :=
        (mem_range_axis_iff_im_sq_eq hγ' (by linarith) ha' hb' (geodesicLine tildeU0 t₀)).mp hp'
      rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
        zero_sub] at him_sq
      have hexp_ge : 1 ≤ Real.exp t₀ ^ 2 := one_le_pow₀ (Real.one_le_exp ht₀)
      have ha'_neg : -a < 0 := by nlinarith
      have hb'_pos : 0 < -b := by nlinarith
      have hmain := key_proposition_tildeU0_of_neg_lt_pos hγ' ha'_neg hb'_pos ha' hb'
        ⟨t₀, ht₀, hp'⟩ t ht
      have hwt : windingTime γ' tildeU0 = windingTime γ tildeU0 :=
        windingTime_conjJ_tildeU0 γ
      have hwd : wind γ' tildeU0 = conjJ (wind γ tildeU0) :=
        (conjJ_wind_tildeU0 γ).symm
      have h1 : geodesicFlow (t + windingTime γ' tildeU0) (wind γ' tildeU0) =
          conjJ (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0)) := by
        rw [hwt, hwd, geodesicFlow_def, geodesicFlow_def, map_mul, conjJ_dilation]
      have h2 : geodesicFlow t tildeU0 = conjJ (geodesicFlow t tildeU0) := by
        rw [geodesicFlow_def, map_mul, conjJ_dilation, tildeU0_def, map_one]
      have h3 : γ' * geodesicFlow t tildeU0 = conjJ (γ * geodesicFlow t tildeU0) := by
        rw [map_mul, ← h2]
      have hd1 :
          distOne (geodesicFlow (t + windingTime γ' tildeU0) (wind γ' tildeU0))
            (geodesicFlow t tildeU0) =
          distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
            (geodesicFlow t tildeU0) := by
        rw [h1]
        conv_lhs => arg 2; rw [h2]
        rw [distOne_conjJ]
      have hd2 :
          distOne (geodesicFlow (t + windingTime γ' tildeU0) (wind γ' tildeU0))
            (γ' * geodesicFlow t tildeU0) =
          distOne (geodesicFlow (t + windingTime γ tildeU0) (wind γ tildeU0))
            (γ * geodesicFlow t tildeU0) := by
        rw [h1, h3, distOne_conjJ]
      rwa [hd1, hd2, translationLength_conjJ] at hmain

/-- **Key bound on Ballmann distance after winding** (`arXiv:2604.02649`, Proposition 9
): if $\gamma$ is hyperbolic and $\tilde u(\mathbb{R}^+)$ meets
$(\gamma^-, \gamma^+)$, then for every $t \ge 0$,
$\min\{d_1(g_{t+\tau_{\gamma,\tilde u}}\mathrm{Wind}_\gamma(\tilde u), g_t\tilde u),\,
d_1(g_{t+\tau_{\gamma,\tilde u}}\mathrm{Wind}_\gamma(\tilde u), \gamma g_t\tilde u)\}
\le 8\ell(\gamma)$. -/
theorem key_proposition {γ u : PSL(2, ℝ)} (hγ : IsHyperbolic γ)
    (hcross : ∃ t ≥ 0, geodesicLine u t ∈ Set.range (geodesicLine (hyperbolicAxis hγ)))
    (t : ℝ) (ht : 0 ≤ t) :
    min (distOne (geodesicFlow (t + windingTime γ u) (wind γ u)) (geodesicFlow t u))
        (distOne (geodesicFlow (t + windingTime γ u) (wind γ u)) (γ * geodesicFlow t u)) ≤
      8 * translationLength hγ := by
  set γ' := u⁻¹ * γ * u⁻¹⁻¹
  have hγ' : IsHyperbolic γ' := isHyperbolic_conj u⁻¹ hγ
  have hcross' : ∃ s ≥ 0, geodesicLine tildeU0 s ∈
      Set.range (geodesicLine (hyperbolicAxis hγ')) :=
    exists_geodesicLine_tildeU0_mem_axis_conj hγ hcross
  have hmain := key_proposition_tildeU0 hγ' hcross' t ht
  have hw_eq : windingTime γ' tildeU0 = windingTime γ u := by
    rw [← windingTime_conj u⁻¹ γ u, inv_mul_cancel, tildeU0_def]
  have hv_eq : wind γ' tildeU0 = u⁻¹ * wind γ u := by
    rw [mul_wind u⁻¹ γ u, inv_mul_cancel, tildeU0_def]
  have hd1 :
      distOne (geodesicFlow (t + windingTime γ' tildeU0) (wind γ' tildeU0))
        (geodesicFlow t tildeU0) =
      distOne (geodesicFlow (t + windingTime γ u) (wind γ u)) (geodesicFlow t u) := by
    rw [hw_eq, hv_eq, ← mul_geodesicFlow,
      ← distOne_mul_left u (u⁻¹ * geodesicFlow (t + windingTime γ u) (wind γ u))
        (geodesicFlow t tildeU0), mul_inv_cancel_left]
    congr 2
    rw [tildeU0_def, geodesicFlow_def, one_mul]
  have hd2 :
      distOne (geodesicFlow (t + windingTime γ' tildeU0) (wind γ' tildeU0))
        (γ' * geodesicFlow t tildeU0) =
      distOne (geodesicFlow (t + windingTime γ u) (wind γ u)) (γ * geodesicFlow t u) := by
    rw [hw_eq, hv_eq, ← mul_geodesicFlow,
      ← distOne_mul_left u (u⁻¹ * geodesicFlow (t + windingTime γ u) (wind γ u))
        (γ' * geodesicFlow t tildeU0), mul_inv_cancel_left]
    congr 1
    rw [show γ' = u⁻¹ * γ * u⁻¹⁻¹ from rfl, tildeU0_def, geodesicFlow_def, geodesicFlow_def,
      one_mul, inv_inv]
    group
  rwa [hd1, hd2, translationLength_conj u⁻¹ hγ] at hmain

end Papers.arxiv_2604_02649
