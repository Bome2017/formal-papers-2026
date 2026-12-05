module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Vali Siadat, Wilfredo Urbina-Romero,
   "Notes on Orlicz Spaces and Interpolation", arXiv:2610.38455,
   https://arxiv.org/abs/2610.38455v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38455.OrliczCoupleInterpolation
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic

import PaperLib.Analysis.OrliczSobolev.Duality
import PaperLib.Analysis.Interpolation.OrliczStein
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Calderón's Complex Interpolation: Deformation Kernel and Forward Map

Calderón–Lozanovskii holomorphic strip deformation kernel and the canonical bounded embedding
`[L^{Φ₀}(μ), L^{Φ₁}(μ)]_θ →L[ℂ] L^Φ(μ)` (`Φ⁻¹ = (Φ₀⁻¹)^{1-θ} (Φ₁⁻¹)^θ`) for compatible
complex Orlicz couples on `σ`-finite measure spaces in Section 4 of M. Vali Siadat &
W. Urbina-Romero, *Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`,
`OrliczSpacesVali.tex`, lines 687–702).

## Main declarations

* `Papers.arxiv_2610_38455.orliczDeformAux`:
  Calderón holomorphic strip deformation kernel on `verticalClosedStrip 0 1`.
* `Papers.arxiv_2610_38455.orliczComplexMethodToOrlicz`:
  canonical continuous linear map `(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ →L[ℂ]
  OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ` of operator norm at most `4`.
* `Papers.arxiv_2610_38455.norm_orliczComplexMethodToOrlicz_le`:
  explicit operator norm bound `‖orliczComplexMethodToOrlicz hθ w‖ ≤ 4 * ‖w‖`.
* `Papers.arxiv_2610_38455.orliczAmbientEmbed_orliczComplexMethodToOrlicz`:
  compatibility of `orliczComplexMethodToOrlicz` with `orliczAmbientEmbed` and
  `sumSpaceEmbed`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 4, lines 687–702):
* Complex interpolation space inclusion `[L^{Φ₀}, L^{Φ₁}]_θ ↪ L^Φ` with
  `Φ⁻¹ = (Φ₀⁻¹)^{1-θ} (Φ₁⁻¹)^θ`: `orliczDeformAux`,
  `orliczComplexMethodToOrlicz`, `norm_orliczComplexMethodToOrlicz_le`.

## Formalization Notes

* Line 689 prints `[L^{\Phi_0}, L^{\Phi_1}]\theta` (missing subscript `_θ`). Formalized on
  `(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ`.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2610_38455

section DeformAux

/-- Holomorphic strip deformation kernel `(z, v) ↦ c · (v / ‖v‖) · Φ₀⁻¹(Φ(‖v‖/c))^(1-z) ·
Φ₁⁻¹(Φ(‖v‖/c))^z` at `Φ = interpNFunction Φ₀ Φ₁ θ`. -/
@[expose] def orliczDeformAux (Φ₀ Φ₁ : ℝ → ℝ) (θ c : ℝ) (z v : ℂ) : ℂ :=
  if v = 0 then 0 else (c : ℂ) * (v / (‖v‖ : ℂ)) *
    ((nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)) : ℝ) : ℂ) ^ (1 - z) *
    ((nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)) : ℝ) : ℂ) ^ z

/-- Value of `orliczDeformAux` at `v = 0`. -/
lemma orliczDeformAux_zero (Φ₀ Φ₁ : ℝ → ℝ) (θ c : ℝ) (z : ℂ) :
    orliczDeformAux Φ₀ Φ₁ θ c z 0 = 0 := by simp [orliczDeformAux]

/-- Holomorphicity of `z ↦ orliczDeformAux Φ₀ Φ₁ θ c z v` on `ℂ`. -/
lemma differentiable_orliczDeformAux {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) (v : ℂ) :
    Differentiable ℂ (fun z ↦ orliczDeformAux Φ₀ Φ₁ θ c z v) := by
  by_cases hv : v = 0; · simp only [orliczDeformAux, ite_eq_left hv]; exact differentiable_const 0
  have hu := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).pos_of_ne_zero
    (div_pos (norm_pos_iff.2 hv) hc).ne'
  simp only [orliczDeformAux, ite_eq_right hv]
  exact (((differentiable_const _ |>.sub differentiable_id).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.2 (hΦ₀.pos_nFunctionInv hu).ne'))).const_mul _).mul
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 (hΦ₁.pos_nFunctionInv hu).ne')))

/-- Uniform norm bound for `orliczDeformAux` across the closed vertical strip
`verticalClosedStrip 0 1`. -/
lemma norm_orliczDeformAux_le {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) (v : ℂ) :
    ‖orliczDeformAux Φ₀ Φ₁ θ c z v‖ ≤ if v = 0 then 0 else
      c * max (nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
        (nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c))) := by
  by_cases hv : v = 0; · simp [orliczDeformAux, hv]
  have hvpos := norm_pos_iff.2 hv
  have hu := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).pos_of_ne_zero (div_pos hvpos hc).ne'
  have ha0 := hΦ₀.pos_nFunctionInv hu; have ha1 := hΦ₁.pos_nFunctionInv hu
  set m := max (nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
    (nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
  have hm_pos : 0 < m := lt_of_lt_of_le ha0 (le_max_left _ _)
  simp only [orliczDeformAux, ite_eq_right hv, norm_mul, norm_div, norm_real,
    Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (norm_nonneg v), div_self hvpos.ne',
    one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0, Complex.norm_cpow_eq_rpow_re_of_pos ha1,
    Complex.sub_re, Complex.one_re, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  calc _ ≤ m ^ (1 - z.re) * m ^ z.re := mul_le_mul
          (Real.rpow_le_rpow ha0.le (le_max_left _ _) (sub_nonneg.2 hz.2))
          (Real.rpow_le_rpow ha1.le (le_max_right _ _) hz.1)
          (Real.rpow_nonneg ha1.le _) (Real.rpow_nonneg hm_pos.le _)
    _ = m := by rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]

/-- Recovery identity `orliczDeformAux Φ₀ Φ₁ θ c (θ : ℂ) v = v` at the interpolation point
`z = θ`. -/
lemma orliczDeformAux_theta_apply {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) (v : ℂ) :
    orliczDeformAux Φ₀ Φ₁ θ c (θ : ℂ) v = v := by
  simp only [orliczDeformAux]
  by_cases hv : v = 0; · simp [hv]
  have hvpos := norm_pos_iff.2 hv
  have hu := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).pos_of_ne_zero (div_pos hvpos hc).ne'
  rw [ite_eq_right hv, show (1 - (θ : ℂ)) = ((1 - θ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (hΦ₀.nFunctionInv_nonneg _),
    ← Complex.ofReal_cpow (hΦ₁.nFunctionInv_nonneg _), mul_assoc (_ * (_ / _)),
    ← Complex.ofReal_mul, show (nFunctionInv Φ₀ _) ^ (1 - θ) * (nFunctionInv Φ₁ _) ^ θ =
        interpNFunctionInv Φ₀ Φ₁ θ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)) from
      (interpNFunctionInv_of_pos _ _ _ hu).symm,
    hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ, abs_of_nonneg (div_nonneg hvpos.le hc.le)]
  push_cast; field_simp [hc.ne', Complex.ofReal_ne_zero.2 hvpos.ne']

/-- Boundary-line norm identities for `orliczDeformAux` along `z.re = 0` and `z.re = 1`. -/
lemma orliczDeformAux_norm_boundary {Φa Φb : ℝ → ℝ} (hΦa : IsNFunction Φa)
    (hΦb : IsNFunction Φb) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {r : ℝ≥0} (hr : 0 < r) {z v : ℂ} (hv : v ≠ 0) :
    (z.re = 0 → ‖orliczDeformAux Φa Φb θ r z v‖ =
      (r : ℝ) * nFunctionInv Φa (interpNFunction Φa Φb θ (‖v‖ / (r : ℝ)))) ∧
    (z.re = 1 → ‖orliczDeformAux Φa Φb θ r z v‖ =
      (r : ℝ) * nFunctionInv Φb (interpNFunction Φa Φb θ (‖v‖ / (r : ℝ)))) := by
  have hvpos := norm_pos_iff.2 hv
  have hu := (hΦa.isNFunction_interpNFunction hΦb hθ).pos_of_ne_zero
    (div_pos hvpos (NNReal.coe_pos.2 hr)).ne'
  have ha := Complex.norm_cpow_eq_rpow_re_of_pos (hΦa.pos_nFunctionInv hu) (1 - z)
  have hb := Complex.norm_cpow_eq_rpow_re_of_pos (hΦb.pos_nFunctionInv hu) z
  constructor <;> intro hz
  · rw [orliczDeformAux, ite_eq_right hv, norm_mul, norm_mul, norm_mul, norm_div, norm_real,
      norm_real, Real.norm_of_nonneg r.coe_nonneg, Real.norm_of_nonneg hvpos.le,
      div_self hvpos.ne', mul_one, ha, hb, Complex.sub_re, Complex.one_re, hz, sub_zero,
      Real.rpow_one, Real.rpow_zero, mul_one]
  · rw [orliczDeformAux, ite_eq_right hv, norm_mul, norm_mul, norm_mul, norm_div, norm_real,
      norm_real, Real.norm_of_nonneg r.coe_nonneg, Real.norm_of_nonneg hvpos.le,
      div_self hvpos.ne', mul_one, ha, hb, Complex.sub_re, Complex.one_re, hz, sub_self,
      Real.rpow_zero, Real.rpow_one, mul_one]

/-- Endpoint Luxemburg norm bound for `f.map (orliczDeformAux Φ₀ Φ₁ θ c z)` on
`z.re ∈ {0, 1}`. -/
lemma orliczDeformAux_eLuxemburgNorm_boundary {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Φ₀ Φ₁ Φb : ℝ → ℝ} (hΦb : IsNFunction Φb)
    {θ : ℝ} (f : SimpleFunc α ℂ) {c : ℝ≥0} (hc : 0 < c)
    (hint : ∫⁻ x, toYoungFunction (interpNFunction Φ₀ Φ₁ θ) (‖f x‖₊ / c) ∂μ ≤ 1)
    {z : ℂ} (hnorm : ∀ x, f x ≠ 0 → ‖orliczDeformAux Φ₀ Φ₁ θ c z (f x)‖ =
      (c : ℝ) * nFunctionInv Φb (interpNFunction Φ₀ Φ₁ θ (‖f x‖ / (c : ℝ)))) :
    eLuxemburgNorm (toYoungFunction Φb) (f.map (orliczDeformAux Φ₀ Φ₁ θ c z)) μ ≤ c := by
  rw [eLuxemburgNorm_le_coe_iff hΦb.isYoungFunction (f.map _).aestronglyMeasurable hc]
  refine (lintegral_mono fun x ↦ ?_).trans hint
  simp only [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, SimpleFunc.map_apply]
  by_cases hx : f x = 0; · simp [orliczDeformAux, hx, hΦb.map_zero, interpNFunction_zero]
  · rw [hnorm x hx, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hc.ne'),
      hΦb.apply_nFunctionInv (interpNFunction_nonneg _ _ _ _)]

/-- Finite sum closure for `DiffContOnCl ℂ` on a subset `U ⊆ ℂ`. -/
lemma diffContOnCl_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {U : Set ℂ} (F : ι → ℂ → E)
    (hF : ∀ i ∈ s, DiffContOnCl ℂ (F i) U) :
    DiffContOnCl ℂ (fun z ↦ ∑ i ∈ s, F i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (diffContOnCl_const (c := (0 : E)) : DiffContOnCl ℂ _ U)
  | @insert j t hj ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert j t, F i z) =
        (fun z ↦ F j z) + (fun z ↦ ∑ i ∈ t, F i z) := by
      ext z; simp [Finset.sum_insert hj]
    rw [hsum]
    exact (hF j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

end DeformAux

section ComplexMethodOrlicz

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-! ### Forward Continuous Linear Map `[L^{Φ₀}, L^{Φ₁}]_θ →L[ℂ] L^Φ` -/

omit [SigmaFinite μ] in
private lemma integrableOn_orliczSpace_of_finite {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {E : Set α} (hEm : MeasurableSet E) (hμE : μ E ≠ ∞) (u : OrliczSpace ℂ Φ μ) :
    IntegrableOn (u : α → ℂ) E μ := by
  have : Fact (IsNFunction (nComplement Φ)) := ⟨hΦ.out.nComplement⟩
  let g_ind : OrliczSpace ℂ (nComplement Φ) μ := OrliczSpace.indicatorConst hEm hμE (1 : ℂ)
  rw [← integrable_indicator_iff hEm]
  have hprod := hΦ.out.integrable_mul_of_eLuxemburgNorm_lt_top
    (OrliczSpace.aestronglyMeasurable u) (OrliczSpace.aestronglyMeasurable g_ind)
    (OrliczSpace.eLuxemburgNorm_lt_top u) (OrliczSpace.eLuxemburgNorm_lt_top g_ind)
  refine hprod.congr ((OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) hEm hμE
    (1 : ℂ)).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]; by_cases hxE : x ∈ E <;> simp [hxE]

omit [SigmaFinite μ] in
private def orliczSetIntegralEndpoint {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {E : Set α} (hEm : MeasurableSet E) (hμE : μ E ≠ ∞) :
    OrliczSpace ℂ Φ μ →L[ℂ] ℂ := by
  have : Fact (IsNFunction (nComplement Φ)) := ⟨hΦ.out.nComplement⟩
  let g_ind : OrliczSpace ℂ (nComplement Φ) μ := OrliczSpace.indicatorConst hEm hμE (1 : ℂ)
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x in E, (f : α → ℂ) x ∂μ
      map_add' := fun f₁ f₂ ↦ by
        calc ∫ x in E, ((f₁ + f₂ : OrliczSpace ℂ Φ μ) : α → ℂ) x ∂μ
            = ∫ x in E, ((f₁ : α → ℂ) x + (f₂ : α → ℂ) x) ∂μ :=
              setIntegral_congr_ae hEm
                ((OrliczSpace.coeFn_add f₁ f₂).mono fun x hx _ ↦ hx)
          _ = (∫ x in E, (f₁ : α → ℂ) x ∂μ) + ∫ x in E, (f₂ : α → ℂ) x ∂μ :=
              integral_add (integrableOn_orliczSpace_of_finite hEm hμE f₁)
                (integrableOn_orliczSpace_of_finite hEm hμE f₂)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        exact setIntegral_congr_ae hEm
          ((OrliczSpace.coeFn_smul c f).mono fun x hx _ ↦ hx) }
    (2 * ‖g_ind‖) fun f ↦ by
      change ‖∫ x in E, (f : α → ℂ) x ∂μ‖ ≤ 2 * ‖g_ind‖ * ‖f‖
      have heq : ∫ x in E, (f : α → ℂ) x ∂μ = ∫ x, (f : α → ℂ) x * (g_ind : α → ℂ) x ∂μ := by
        rw [← integral_indicator hEm]
        refine integral_congr_ae
          ((OrliczSpace.coeFn_indicatorConst (Φ := nComplement Φ) hEm hμE (1 : ℂ)).symm.mono
            fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [← hx]; by_cases hxE : x ∈ E <;> simp [hxE]
      rw [heq]
      have hholder := hΦ.out.enorm_integral_mul_le_two_mul_eLuxemburgNorm
        (OrliczSpace.aestronglyMeasurable f) (OrliczSpace.aestronglyMeasurable g_ind)
      rw [← OrliczSpace.enorm_def f, ← OrliczSpace.enorm_def g_ind, ← ofReal_norm,
        ← ofReal_norm f, ← ofReal_norm g_ind] at hholder
      have hrhs : (2 : ℝ≥0∞) * ENNReal.ofReal ‖f‖ * ENNReal.ofReal ‖g_ind‖ =
          ENNReal.ofReal (2 * ‖g_ind‖ * ‖f‖) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
        ring
      rw [hrhs] at hholder
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hholder

omit [SigmaFinite μ] in
private lemma orliczSetIntegralEndpoint_apply {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)]
    {E : Set α} (hEm : MeasurableSet E) (hμE : μ E ≠ ∞) (f : OrliczSpace ℂ Φ μ) :
    orliczSetIntegralEndpoint hEm hμE f = ∫ x in E, (f : α → ℂ) x ∂μ := rfl

private def orliczSetIntegralSum {Φ₀ Φ₁ : ℝ → ℝ} [Fact (IsNFunction Φ₀)] [Fact (IsNFunction Φ₁)]
    {E : Set α} (hEm : MeasurableSet E) (hμE : μ E ≠ ∞) :
    (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).SumSpace →L[ℂ] ℂ :=
  (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumLift
    (orliczSetIntegralEndpoint (Φ := Φ₀) hEm hμE)
    (orliczSetIntegralEndpoint (Φ := Φ₁) hEm hμE) fun x ↦ by
      rw [orliczSetIntegralEndpoint_apply, orliczSetIntegralEndpoint_apply]
      have h_emb := (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).embed₀_interFst x
      simp only [orliczCompatibleCouple_embed₀, orliczCompatibleCouple_embed₁] at h_emb
      have hae : (((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).interFst x : OrliczSpace ℂ Φ₀ μ) : α → ℂ)
          =ᵐ[μ] (((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).interSnd x : OrliczSpace ℂ Φ₁ μ) : α → ℂ) :=
        (coeFn_orliczAmbientEmbed (𝕜 := ℂ) _).symm.trans
          (Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℂ 1 _ ↦ (v : α → ℂ)) h_emb) |>.trans
            (coeFn_orliczAmbientEmbed (𝕜 := ℂ) _))
      exact setIntegral_congr_ae hEm (hae.mono fun y hy _ ↦ hy)

private lemma aestronglyMeasurable_sumSpaceEmbed {Φ₀ Φ₁ : ℝ → ℝ} [Fact (IsNFunction Φ₀)]
    [Fact (IsNFunction Φ₁)] (u : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).SumSpace) :
    AEStronglyMeasurable (((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed u :
      Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) μ := by
  let C := orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ
  obtain ⟨f₀, f₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  have hsum : C.sumSpaceEmbed (C.fstToSum f₀ + C.sndToSum f₁) =
      orliczAmbientEmbed (𝕜 := ℂ) f₀ + orliczAmbientEmbed (𝕜 := ℂ) f₁ := by
    rw [map_add, C.sumSpaceEmbed_fstToSum, C.sumSpaceEmbed_sndToSum,
      orliczCompatibleCouple_embed₀, orliczCompatibleCouple_embed₁]
  have hae_add_w := Lp.coeFn_add (orliczAmbientEmbed (𝕜 := ℂ) f₀) (orliczAmbientEmbed (𝕜 := ℂ) f₁)
  rw [EventuallyEq, ae_withDensity_iff (measurable_sigmaFiniteDensity μ)] at hae_add_w
  have hae_add : (((orliczAmbientEmbed (𝕜 := ℂ) f₀ + orliczAmbientEmbed (𝕜 := ℂ) f₁ :
      Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ)) =ᵐ[μ]
      fun x ↦ (f₀ : α → ℂ) x + (f₁ : α → ℂ) x := by
    filter_upwards [hae_add_w, coeFn_orliczAmbientEmbed (𝕜 := ℂ) f₀,
      coeFn_orliczAmbientEmbed (𝕜 := ℂ) f₁] with x hx h0 h1
    rw [hx (sigmaFiniteDensity_pos μ x).ne', Pi.add_apply, h0, h1]
  rw [hsum]
  exact ((OrliczSpace.aestronglyMeasurable f₀).add
    (OrliczSpace.aestronglyMeasurable f₁)).congr hae_add.symm

private lemma integrableOn_sumSpaceEmbed {Φ₀ Φ₁ : ℝ → ℝ} [Fact (IsNFunction Φ₀)]
    [Fact (IsNFunction Φ₁)] (u : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).SumSpace)
    {E : Set α} (hEm : MeasurableSet E) (hμE : μ E ≠ ∞) :
    IntegrableOn (((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed u :
      Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) E μ ∧
    orliczSetIntegralSum hEm hμE u =
      ∫ x in E, (((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed u :
        Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) x ∂μ := by
  obtain ⟨f₀, f₁, rfl⟩ := (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).exists_fstToSum_add_sndToSum_eq u
  have hsum : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum f₀ +
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sndToSum f₁) =
      orliczAmbientEmbed (𝕜 := ℂ) f₀ + orliczAmbientEmbed (𝕜 := ℂ) f₁ := by
    rw [map_add, (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_fstToSum,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_sndToSum,
      orliczCompatibleCouple_embed₀, orliczCompatibleCouple_embed₁]
  have hae_add_w := Lp.coeFn_add (orliczAmbientEmbed (𝕜 := ℂ) f₀) (orliczAmbientEmbed (𝕜 := ℂ) f₁)
  rw [EventuallyEq, ae_withDensity_iff (measurable_sigmaFiniteDensity μ)] at hae_add_w
  have hae_add : ((((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum f₀ +
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sndToSum f₁) :
      Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ)) =ᵐ[μ]
      fun x ↦ (f₀ : α → ℂ) x + (f₁ : α → ℂ) x := by
    rw [hsum]
    filter_upwards [hae_add_w, coeFn_orliczAmbientEmbed (𝕜 := ℂ) f₀,
      coeFn_orliczAmbientEmbed (𝕜 := ℂ) f₁] with x hx h0 h1
    rw [hx (sigmaFiniteDensity_pos μ x).ne', Pi.add_apply, h0, h1]
  have hint_u : IntegrableOn ((((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum f₀ +
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sndToSum f₁) :
      Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ)) E μ :=
    ((integrableOn_orliczSpace_of_finite hEm hμE f₀).add
      (integrableOn_orliczSpace_of_finite hEm hμE f₁)).congr_fun_ae
      (ae_restrict_of_ae hae_add.symm)
  refine ⟨hint_u, ?_⟩
  have hlhs : orliczSetIntegralSum hEm hμE
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum f₀ +
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sndToSum f₁) =
      (∫ x in E, (f₀ : α → ℂ) x ∂μ) + ∫ x in E, (f₁ : α → ℂ) x ∂μ := by
    rw [map_add, orliczSetIntegralSum, (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumLift_fstToSum,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumLift_sndToSum,
      orliczSetIntegralEndpoint_apply, orliczSetIntegralEndpoint_apply]
  rw [hlhs, ← integral_add (integrableOn_orliczSpace_of_finite hEm hμE f₀)
    (integrableOn_orliczSpace_of_finite hEm hμE f₁)]
  exact setIntegral_congr_ae hEm (hae_add.symm.mono fun x hx _ ↦ hx)

private lemma sum_fiber_setIntegral_eq_integral_mul {Φ₀ Φ₁ : ℝ → ℝ} [Fact (IsNFunction Φ₀)]
    [Fact (IsNFunction Φ₁)] (u : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).SumSpace)
    (ψ : SimpleFunc α ℂ) (hψ : ∀ w ∈ ψ.range, w ≠ 0 → μ (ψ ⁻¹' {w}) < ∞)
    (φ : ℂ → ℂ) (hφ0 : φ 0 = 0) :
    (∑ w ∈ ψ.range.attach, if hw0 : w.1 = 0 then (0 : ℂ) else
        φ w.1 * orliczSetIntegralSum (ψ.measurableSet_fiber w.1) (hψ w.1 w.2 hw0).ne u) =
      ∫ x, (((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed u :
        Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) x * (ψ.map φ) x ∂μ := by
  let v : α → ℂ := ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed u :
    Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ)))
  have hterm_int : ∀ w : ψ.range,
      Integrable (fun x ↦ if w.1 = 0 then (0 : ℂ) else
        (ψ ⁻¹' {w.1}).indicator (fun x ↦ v x * φ w.1) x) μ := fun w ↦ by
    by_cases hw0 : w.1 = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceIte]
      exact (integrable_indicator_iff (ψ.measurableSet_fiber w.1)).2
        ((integrableOn_sumSpaceEmbed u (ψ.measurableSet_fiber w.1)
          (hψ w.1 w.2 hw0).ne).1.mul_const (φ w.1))
  have hterm_eq : ∀ w : ψ.range,
      (if hw0 : w.1 = 0 then (0 : ℂ) else
        φ w.1 * orliczSetIntegralSum (ψ.measurableSet_fiber w.1) (hψ w.1 w.2 hw0).ne u) =
      ∫ x, (if w.1 = 0 then (0 : ℂ) else
        (ψ ⁻¹' {w.1}).indicator (fun x ↦ v x * φ w.1) x) ∂μ := fun w ↦ by
    by_cases hw0 : w.1 = 0
    · simp [hw0]
    · rw [dite_eq_right hw0]
      simp only [hw0, ↓reduceIte]
      rw [(integrableOn_sumSpaceEmbed u (ψ.measurableSet_fiber w.1) (hψ w.1 w.2 hw0).ne).2,
        integral_indicator (ψ.measurableSet_fiber w.1), ← integral_const_mul]
      exact setIntegral_congr_ae (ψ.measurableSet_fiber w.1)
        (Eventually.of_forall fun x _ ↦ mul_comm _ _)
  have hsum_int : (∑ w ∈ ψ.range.attach, if hw0 : w.1 = 0 then (0 : ℂ) else
      φ w.1 * orliczSetIntegralSum (ψ.measurableSet_fiber w.1) (hψ w.1 w.2 hw0).ne u) =
      ∑ w ∈ ψ.range.attach, ∫ x, (if w.1 = 0 then (0 : ℂ) else
        (ψ ⁻¹' {w.1}).indicator (fun x ↦ v x * φ w.1) x) ∂μ :=
    Finset.sum_congr rfl fun w _ ↦ hterm_eq w
  rw [hsum_int, ← integral_finsetSum _ fun w _ ↦ hterm_int w]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [SimpleFunc.map_apply]
  by_cases hx0 : ψ x = 0
  · rw [hx0, hφ0, mul_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw0 : w.1 = 0
    · simp [hw0]
    · simp [hw0, indicator_of_notMem (show x ∉ ψ ⁻¹' {w.1} by simp [hx0, Ne.symm hw0])]
  · rw [Finset.sum_eq_single ⟨ψ x, ψ.mem_range_self x⟩]
    · simp only [hx0, ↓reduceIte, indicator_of_mem (show x ∈ ψ ⁻¹' {ψ x} from rfl)]
      dsimp only [v]
    · intro w _ hw_ne
      by_cases hw0 : w.1 = 0
      · simp [hw0]
      · have hx_ne : ψ x ≠ w.1 := fun h ↦ hw_ne (Subtype.ext h.symm)
        simp [hw0, indicator_of_notMem (show x ∉ ψ ⁻¹' {w.1} by simp [hx_ne])]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim

private lemma eLuxemburgNorm_stripEval_step_aux {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (C : TauCeti.CompatibleCouple ℂ (OrliczSpace ℂ Φ₀ μ) (OrliczSpace ℂ Φ₁ μ)
      (Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))))
    (hC₀ : ∀ x₀, C.embed₀ x₀ = orliczAmbientEmbed (𝕜 := ℂ) x₀)
    (hC₁ : ∀ x₁, C.embed₁ x₁ = orliczAmbientEmbed (𝕜 := ℂ) x₁)
    (S : ∀ {E : Set α}, MeasurableSet E → μ E ≠ ∞ → C.SumSpace →L[ℂ] ℂ)
    (hS : ∀ (u : C.SumSpace) (ψ : SimpleFunc α ℂ)
      (hψ : ∀ w ∈ ψ.range, w ≠ 0 → μ (ψ ⁻¹' {w}) < ∞) (φ : ℂ → ℂ), φ 0 = 0 →
      (∑ w ∈ ψ.range.attach, if hw0 : w.1 = 0 then (0 : ℂ) else
        φ w.1 * S (ψ.measurableSet_fiber w.1) (hψ w.1 w.2 hw0).ne u) =
      ∫ x, ((C.sumSpaceEmbed u : Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) x *
        (ψ.map φ) x ∂μ)
    (g : C.stripTraces)
    (ψ : SimpleFunc α ℂ) (hψ_fib : ∀ w ∈ ψ.range, w ≠ 0 → μ (ψ ⁻¹' {w}) < ∞)
    {c : ℝ≥0} (hc : 0 < c)
    (hψ_mod : ∫⁻ x, toYoungFunction (interpNFunction (nComplement Φ₀) (nComplement Φ₁) θ)
      (‖ψ x‖₊ / c) ∂μ ≤ 1) :
    ‖∫ x, ((C.sumSpaceEmbed (C.stripEval θ g) :
        Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) x * ψ x ∂μ‖ₑ ≤
      ENNReal.ofReal (2 * ‖g‖) * (c : ℝ≥0∞) := by
  set Ψ₀ := nComplement Φ₀
  set Ψ₁ := nComplement Φ₁
  have hΨ₀ : IsNFunction Ψ₀ := hΦ₀.out.nComplement
  have hΨ₁ : IsNFunction Ψ₁ := hΦ₁.out.nComplement
  have hc_real : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.2 hc
  have h2g_nn : 0 ≤ 2 * ‖g‖ := mul_nonneg zero_le_two (norm_nonneg g)
  have hF := C.isStripFunction_stripFunction g
  let H : ℂ → ℂ := fun z ↦ ∑ w ∈ ψ.range.attach, if hw0 : w.1 = 0 then (0 : ℂ) else
    orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z w.1 *
      S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne (C.stripFunction g z)
  have hH_dc : DiffContOnCl ℂ H (verticalStrip 0 1) := by
    refine diffContOnCl_finset_sum _ _ fun w _ ↦ ?_
    by_cases hw0 : w.1 = 0
    · simp only [hw0, ↓reduceDIte]; exact diffContOnCl_const (c := 0)
    · simp only [hw0, ↓reduceDIte]
      have h1 : DiffContOnCl ℂ (fun z ↦ orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z w.1)
          (verticalStrip 0 1) :=
        (differentiable_orliczDeformAux hΨ₀ hΨ₁ hθ hc_real w.1).diffContOnCl
      have h2 : DiffContOnCl ℂ
          (fun z ↦ S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne (C.stripFunction g z))
          (verticalStrip 0 1) :=
        (S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne).differentiable.comp_diffContOnCl
          hF.diffContOnCl
      exact ⟨h1.differentiableOn.mul h2.differentiableOn, h1.continuousOn.mul h2.continuousOn⟩
  have hH_bdd : BddAbove ((norm ∘ H) '' verticalClosedStrip 0 1) := by
    let Bw : ψ.range → ℝ := fun w ↦ if hw0 : w.1 = 0 then 0 else
      (c : ℝ) * max (nFunctionInv Ψ₀ (interpNFunction Ψ₀ Ψ₁ θ (‖w.1‖ / (c : ℝ))))
        (nFunctionInv Ψ₁ (interpNFunction Ψ₀ Ψ₁ θ (‖w.1‖ / (c : ℝ)))) *
        (‖S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne‖ * ‖g‖)
    refine ⟨∑ w ∈ ψ.range.attach, Bw w, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    by_cases hw0 : w.1 = 0
    · simp [Bw, hw0]
    · simp only [Bw, hw0, ↓reduceDIte, norm_mul]
      have hd := norm_orliczDeformAux_le hΨ₀ hΨ₁ hθ hc_real hz w.1
      simp only [hw0, ↓reduceIte] at hd
      have hs : ‖S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne (C.stripFunction g z)‖ ≤
          ‖S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne‖ * ‖g‖ :=
        ((S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (C.norm_stripFunction_le g z) (norm_nonneg _))
      have hd_nn : 0 ≤ (c : ℝ) * max (nFunctionInv Ψ₀ (interpNFunction Ψ₀ Ψ₁ θ (‖w.1‖ / (c : ℝ))))
          (nFunctionInv Ψ₁ (interpNFunction Ψ₀ Ψ₁ θ (‖w.1‖ / (c : ℝ)))) :=
        mul_nonneg hc_real.le (le_trans (hΨ₀.nFunctionInv_nonneg _) (le_max_left _ _))
      exact mul_le_mul hd hs (norm_nonneg _) hd_nn
  have hb_re : ∀ {Φb Ψb : ℝ → ℝ} [Fact (IsNFunction Φb)] (hΨb_eq : Ψb = nComplement Φb)
      {z : ℂ} (g_t : OrliczSpace ℂ Φb μ)
      (hstrip : C.sumSpaceEmbed (C.stripFunction g z) = orliczAmbientEmbed (𝕜 := ℂ) g_t)
      (hg_le : ‖g_t‖ ≤ ‖g‖)
      (hnorm_bd : ∀ x, ψ x ≠ 0 → ‖orliczDeformAux Ψ₀ Ψ₁ θ c z (ψ x)‖ =
        (c : ℝ) * nFunctionInv Ψb (interpNFunction Ψ₀ Ψ₁ θ (‖ψ x‖ / (c : ℝ)))),
      ‖H z‖ ≤ 2 * ‖g‖ * (c : ℝ) := by
    intro Φb Ψb hΦb_f hΨb_eq z g_t hstrip hg_le hnorm_bd
    subst hΨb_eq
    have hH_eq : H z = ∫ x, (g_t : α → ℂ) x *
        (ψ.map (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z)) x ∂μ := by
      refine (hS (C.stripFunction g z) ψ hψ_fib
        (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z) (orliczDeformAux_zero _ _ _ _ _)).trans ?_
      rw [hstrip]
      exact integral_congr_ae ((coeFn_orliczAmbientEmbed (𝕜 := ℂ) g_t).mono fun x hx ↦
        congrArg (· * _) hx)
    have hbd_ψ : eLuxemburgNorm (toYoungFunction (nComplement Φb))
        (ψ.map (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z)) μ ≤ c :=
      orliczDeformAux_eLuxemburgNorm_boundary hΦb_f.out.nComplement ψ hc hψ_mod hnorm_bd
    have hholder := hΦb_f.out.enorm_integral_mul_le_two_mul_eLuxemburgNorm
      (OrliczSpace.aestronglyMeasurable g_t)
      (ψ.map (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z)).aestronglyMeasurable
    have hle_e : ‖∫ x, (g_t : α → ℂ) x *
        (ψ.map (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z)) x ∂μ‖ₑ ≤
        ENNReal.ofReal (2 * ‖g‖ * (c : ℝ)) := by
      refine hholder.trans ?_
      rw [← OrliczSpace.enorm_def g_t, ← ofReal_norm g_t]
      calc 2 * ENNReal.ofReal ‖g_t‖ *
            eLuxemburgNorm (toYoungFunction (nComplement Φb))
              (ψ.map (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) z)) μ
          ≤ 2 * ENNReal.ofReal ‖g‖ * (c : ℝ≥0∞) :=
            mul_le_mul' (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hg_le) zero_le) hbd_ψ
        _ = ENNReal.ofReal (2 * ‖g‖ * (c : ℝ)) := by
            rw [ENNReal.ofReal_mul h2g_nn, ENNReal.ofReal_mul zero_le_two,
              ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h2g_nn hc_real.le), ofReal_norm, hH_eq]
    exact hle_e
  have hb0 : ∀ z : ℂ, z.re = 0 → ‖H z‖ ≤ 2 * ‖g‖ * (c : ℝ) := fun z hz0 ↦ by
    have hz_eq : C.stripFunction g z = C.stripFunction g ((z.im : ℂ) * I) := by
      congr 1; have h := re_add_im z; rw [hz0, ofReal_zero, zero_add] at h; exact h.symm
    refine hb_re (Φb := Φ₀) (Ψb := Ψ₀) rfl
      ((g : C₀(ℝ, OrliczSpace ℂ Φ₀ μ) × C₀(ℝ, OrliczSpace ℂ Φ₁ μ)).1 z.im) ?_ ?_ fun x hx ↦
      (orliczDeformAux_norm_boundary hΨ₀ hΨ₁ hθ hc hx).1 hz0
    · rw [hz_eq, C.stripFunction_mul_I g z.im, C.sumSpaceEmbed_fstToSum, hC₀]
    · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ z.im).trans
        (norm_fst_le (g : C₀(ℝ, OrliczSpace ℂ Φ₀ μ) × C₀(ℝ, OrliczSpace ℂ Φ₁ μ)))
  have hb1 : ∀ z : ℂ, z.re = 1 → ‖H z‖ ≤ 2 * ‖g‖ * (c : ℝ) := fun z hz1 ↦ by
    have hz_eq : C.stripFunction g z = C.stripFunction g (1 + (z.im : ℂ) * I) := by
      congr 1; have h := re_add_im z; rw [hz1, ofReal_one] at h; exact h.symm
    refine hb_re (Φb := Φ₁) (Ψb := Ψ₁) rfl
      ((g : C₀(ℝ, OrliczSpace ℂ Φ₀ μ) × C₀(ℝ, OrliczSpace ℂ Φ₁ μ)).2 z.im) ?_ ?_ fun x hx ↦
      (orliczDeformAux_norm_boundary hΨ₀ hΨ₁ hθ hc hx).2 hz1
    · rw [hz_eq, C.stripFunction_one_add_mul_I g z.im, C.sumSpaceEmbed_sndToSum, hC₁]
    · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ z.im).trans
        (norm_snd_le (g : C₀(ℝ, OrliczSpace ℂ Φ₀ μ) × C₀(ℝ, OrliczSpace ℂ Φ₁ μ)))
  have h3lines := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' H
    (z := (θ : ℂ)) (by simpa [verticalClosedStrip] using hθ) hH_dc hH_bdd hb0 hb1
  have hrpow : ∀ {x : ℝ}, 0 ≤ x → x ^ (1 - (θ : ℂ).re) * x ^ (θ : ℂ).re = x := fun {x} hx ↦ by
    rw [Complex.ofReal_re]
    rcases eq_or_lt_of_le hx with hx0 | hx_pos
    · rw [← hx0]
      by_cases hθ0 : θ = 0
      · subst hθ0; simp
      · by_cases hθ1 : θ = 1
        · subst hθ1; simp
        · rw [Real.zero_rpow hθ0, Real.zero_rpow (sub_ne_zero.2 (Ne.symm hθ1)), mul_zero]
    · rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
  have hH_le : ‖H (θ : ℂ)‖ ≤ 2 * ‖g‖ * (c : ℝ) :=
    h3lines.trans_eq (hrpow (mul_nonneg h2g_nn hc_real.le))
  have hH_theta : H (θ : ℂ) =
      ∫ x, ((C.sumSpaceEmbed (C.stripEval θ g) :
        Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) x * ψ x ∂μ := by
    have hev : C.stripFunction g (θ : ℂ) = C.stripEval θ g := (C.stripEval_apply θ g).symm
    have h1 := hS (C.stripEval θ g) ψ hψ_fib
      (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) (θ : ℂ)) (orliczDeformAux_zero _ _ _ _ _)
    have hmap : ψ.map (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) (θ : ℂ)) = ψ := by
      ext x; exact orliczDeformAux_theta_apply hΨ₀ hΨ₁ hθ hc_real (ψ x)
    rw [hmap] at h1
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans h1
    by_cases hw0 : w.1 = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceDIte]
      exact congrArg (orliczDeformAux Ψ₀ Ψ₁ θ (c : ℝ) (θ : ℂ) w.1 *
        S (ψ.measurableSet_fiber w.1) (hψ_fib w.1 w.2 hw0).ne ·) hev
  rw [← hH_theta, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul h2g_nn]
  exact ENNReal.ofReal_le_ofReal hH_le

private lemma eLuxemburgNorm_stripEval_le {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (g : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).stripTraces) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
      (((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).stripEval θ g) :
          Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ) μ ≤
      ENNReal.ofReal (4 * ‖g‖) := by
  let C := orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ
  let v : α → ℂ := (C.sumSpaceEmbed (C.stripEval θ g) :
    Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ)))
  have hv_meas : AEStronglyMeasurable v μ := aestronglyMeasurable_sumSpaceEmbed (C.stripEval θ g)
  have hΦθ : IsNFunction (interpNFunction Φ₀ Φ₁ θ) :=
    hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ
  set Ψ₀ := nComplement Φ₀
  set Ψ₁ := nComplement Φ₁
  have hΨ₀ : IsNFunction Ψ₀ := hΦ₀.out.nComplement
  have hΨ₁ : IsNFunction Ψ₁ := hΦ₁.out.nComplement
  have hΨθ : IsNFunction (interpNFunction Ψ₀ Ψ₁ θ) := hΨ₀.isNFunction_interpNFunction hΨ₁ hθ
  refine hΦθ.eLuxemburgNorm_le_of_forall_enorm_integral_mul_le hv_meas fun ψ hψ2 ↦ ?_
  have hψ_fib : ∀ w ∈ ψ.range, w ≠ 0 → μ (ψ ⁻¹' {w}) < ∞ := fun w _ hw0 ↦
    SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top ψ hψ2 w hw0
  have hψ_supp : μ {x | ψ x ≠ 0} < ∞ :=
    (measure_mono fun x hx ↦ Set.mem_iUnion₂.2
      ⟨ψ x, Finset.mem_erase.2 ⟨hx, ψ.mem_range_self x⟩, rfl⟩).trans_lt
      (measure_biUnion_lt_top (Finset.finite_toSet _) fun w hw ↦
        hψ_fib w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw))
  have hψ_lt_top : eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) ψ μ < ∞ := by
    refine eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΨθ.isYoungFunction ?_
    rw [orliczModular_def]
    obtain ⟨M, hM0, hM⟩ : ∃ M ≥ 0, ∀ x, ‖ψ x‖ ≤ M := by
      rcases (ψ.range.image norm).eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, le_rfl, fun x ↦ by
          have := Finset.mem_image_of_mem norm (ψ.mem_range_self x); simp [hemp] at this⟩
      · exact ⟨max ((ψ.range.image norm).max' hne) 0, le_max_right _ _, fun x ↦
          (Finset.le_max' _ _ (Finset.mem_image_of_mem norm (ψ.mem_range_self x))).trans
            (le_max_left _ _)⟩
    calc ∫⁻ x, toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ) ‖ψ x‖₊ ∂μ
        = ∫⁻ x in {x | ψ x ≠ 0}, toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ) ‖ψ x‖₊ ∂μ := by
          rw [show {x | ψ x ≠ 0} = (⇑ψ ⁻¹' {0}ᶜ) from rfl,
            ← lintegral_indicator (ψ.measurableSet_preimage {0}ᶜ)]
          exact lintegral_congr fun x ↦ by
            by_cases hx : ψ x = 0 <;> simp [hx, toYoungFunction_apply, hΨθ.map_zero]
      _ ≤ ∫⁻ _ in {x | ψ x ≠ 0}, ENNReal.ofReal (interpNFunction Ψ₀ Ψ₁ θ M) ∂μ :=
          setLIntegral_mono' (ψ.measurableSet_preimage {0}ᶜ) fun x _ ↦ by
            rw [toYoungFunction_apply, coe_nnNorm]
            exact ENNReal.ofReal_le_ofReal
              (hΨθ.strictMonoOn_Ici.monotoneOn (norm_nonneg _) hM0 (hM x))
      _ = ENNReal.ofReal (interpNFunction Ψ₀ Ψ₁ θ M) * μ {x | ψ x ≠ 0} := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ_supp
  set eψ := eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) ψ μ
  have heψ_eq : ENNReal.ofNNReal eψ.toNNReal = eψ :=
    ENNReal.coe_toNNReal hψ_lt_top.ne
  have hr_bound : ‖∫ x, v x * ψ x ∂μ‖ₑ ≤ ENNReal.ofReal (2 * ‖g‖) * eψ := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ eψ.toNNReal) with hr0 | hr_pos
    · have hψ0 : (ψ : α → ℂ) =ᵐ[μ] 0 :=
        (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΨθ.isYoungFunction
          ψ.aestronglyMeasurable).1 (by
            change eψ = 0
            rw [← heψ_eq, ← hr0, ENNReal.coe_zero])
      rw [integral_eq_zero_of_ae (hψ0.mono fun x hx ↦ by simp [hx]), eNorm_zero]
      exact zero_le
    · have hψ_mod : ∫⁻ x, toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ) (‖ψ x‖₊ / eψ.toNNReal) ∂μ ≤
          1 :=
        (eLuxemburgNorm_le_coe_iff hΨθ.isYoungFunction ψ.aestronglyMeasurable hr_pos).1
          (by change eψ ≤ (eψ.toNNReal : ℝ≥0∞); exact heψ_eq.symm.le)
      have hst := eLuxemburgNorm_stripEval_step_aux hθ C
        (fun x₀ ↦ by rw [orliczCompatibleCouple_embed₀])
        (fun x₁ ↦ by rw [orliczCompatibleCouple_embed₁])
        (fun hE hμE ↦ orliczSetIntegralSum (Φ₀ := Φ₀) (Φ₁ := Φ₁) hE hμE)
        (fun u ψ' hψ' φ hφ0 ↦ sum_fiber_setIntegral_eq_integral_mul u ψ' hψ' φ hφ0)
        g ψ hψ_fib hr_pos hψ_mod
      rwa [heψ_eq] at hst
  have hcomp_le := hΦ₀.out.eLuxemburgNorm_interpNFunction_nComplement_le hΦ₁.out hθ ψ μ
  have h4 : ENNReal.ofReal (2 * ‖g‖) * 2 = ENNReal.ofReal (4 * ‖g‖) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    ring
  calc ‖∫ x, v x * ψ x ∂μ‖ₑ
      ≤ ENNReal.ofReal (2 * ‖g‖) *
          eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) ψ μ := hr_bound
    _ ≤ ENNReal.ofReal (2 * ‖g‖) *
          (2 * eLuxemburgNorm (toYoungFunction (nComplement (interpNFunction Φ₀ Φ₁ θ))) ψ μ) :=
        mul_le_mul_of_nonneg_left hcomp_le zero_le
    _ = ENNReal.ofReal (4 * ‖g‖) *
          eLuxemburgNorm (toYoungFunction (nComplement (interpNFunction Φ₀ Φ₁ θ))) ψ μ := by
        rw [← mul_assoc, h4]

private lemma memOrlicz_complexMethodToSum {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ) :
    MemOrlicz (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
      ((((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) :
          Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ)) μ := by
  obtain ⟨g, rfl⟩ := TauCeti.CompatibleCouple.ComplexMethodSpace.mk_surjective w
  rw [TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_mk]
  exact memOrlicz_iff.2 ⟨aestronglyMeasurable_sumSpaceEmbed
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).stripEval θ g),
    (eLuxemburgNorm_stripEval_le hθ g).trans_lt ENNReal.ofReal_lt_top⟩

/-- Canonical continuous linear map from Calderón's complex interpolation space
`(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ` into
`OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ` (`θ ∈ [0, 1]`), of operator norm at most `4`. -/
def orliczComplexMethodToOrlicz {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ →L[ℂ]
      OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  refine LinearMap.mkContinuous
    { toFun := fun w ↦ (memOrlicz_complexMethodToSum hθ w).toOrliczSpace
        ((((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
          (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) :
            Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ))) : α → ℂ))
      map_add' := fun w₁ w₂ ↦ OrliczSpace.ext <| by
        have hadd_lp : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
            (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum (w₁ + w₂)) =
            (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
              (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w₁) +
              (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
                (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w₂) := by
          rw [map_add, map_add]
        have hae_w := Lp.coeFn_add
          ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
            (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w₁))
          ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
            (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w₂))
        rw [EventuallyEq, ae_withDensity_iff (measurable_sigmaFiniteDensity μ)] at hae_w
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (memOrlicz_complexMethodToSum hθ (w₁ + w₂)),
          OrliczSpace.coeFn_add ((memOrlicz_complexMethodToSum hθ w₁).toOrliczSpace _)
            ((memOrlicz_complexMethodToSum hθ w₂).toOrliczSpace _),
          OrliczSpace.coeFn_toOrliczSpace (memOrlicz_complexMethodToSum hθ w₁),
          OrliczSpace.coeFn_toOrliczSpace (memOrlicz_complexMethodToSum hθ w₂), hae_w]
          with x h1 h2 h3 h4 hw
        rw [h1, h2, Pi.add_apply, h3, h4, hadd_lp, hw (sigmaFiniteDensity_pos μ x).ne',
          Pi.add_apply]
      map_smul' := fun c w ↦ OrliczSpace.ext <| by
        have hsmul_lp : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
            (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum (c • w)) =
            c • (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
              (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) := by
          rw [map_smul, map_smul]
        have hae_w := Lp.coeFn_smul c
          ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
            (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w))
        rw [EventuallyEq, ae_withDensity_iff (measurable_sigmaFiniteDensity μ)] at hae_w
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (memOrlicz_complexMethodToSum hθ (c • w)),
          OrliczSpace.coeFn_smul c ((memOrlicz_complexMethodToSum hθ w).toOrliczSpace _),
          OrliczSpace.coeFn_toOrliczSpace (memOrlicz_complexMethodToSum hθ w), hae_w]
          with x h1 h2 h3 hw
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hsmul_lp,
          hw (sigmaFiniteDensity_pos μ x).ne', Pi.smul_apply] }
    4 fun w ↦ by
      change ‖(memOrlicz_complexMethodToSum hθ w).toOrliczSpace _‖ ≤ 4 * ‖w‖
      refine le_of_forall_gt fun R hR ↦ ?_
      have hR4 : ‖w‖ < R / 4 := by linarith
      obtain ⟨g, rfl, hg_lt⟩ := TauCeti.CompatibleCouple.ComplexMethodSpace.norm_lt_iff.1 hR4
      have hle : ‖(memOrlicz_complexMethodToSum hθ
          (TauCeti.CompatibleCouple.ComplexMethodSpace.mk θ g)).toOrliczSpace _‖ ≤
          4 * ‖g‖ := by
        rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def,
          TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_mk]
        have he := eLuxemburgNorm_stripEval_le hθ g
        simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * ‖g‖)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top he
      linarith

/-- Norm bound `‖orliczComplexMethodToOrlicz hθ w‖ ≤ 4 * ‖w‖`. -/
theorem norm_orliczComplexMethodToOrlicz_le {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    ‖orliczComplexMethodToOrlicz hθ w‖ ≤ 4 * ‖w‖ := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  change ‖(memOrlicz_complexMethodToSum hθ w).toOrliczSpace _‖ ≤ 4 * ‖w‖
  refine le_of_forall_gt fun R hR ↦ ?_
  have hR4 : ‖w‖ < R / 4 := by linarith
  obtain ⟨g, rfl, hg_lt⟩ := TauCeti.CompatibleCouple.ComplexMethodSpace.norm_lt_iff.1 hR4
  have hle : ‖(memOrlicz_complexMethodToSum hθ
      (TauCeti.CompatibleCouple.ComplexMethodSpace.mk θ g)).toOrliczSpace _‖ ≤
      4 * ‖g‖ := by
    rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def,
      TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_mk]
    have he := eLuxemburgNorm_stripEval_le hθ g
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * ‖g‖)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  linarith

/-- `orliczComplexMethodToOrlicz` commutes with the ambient weighted-`L¹` embeddings. -/
theorem orliczAmbientEmbed_orliczComplexMethodToOrlicz {Φ₀ Φ₁ : ℝ → ℝ}
    [hΦ₀ : Fact (IsNFunction Φ₀)] [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    orliczAmbientEmbed (𝕜 := ℂ) (orliczComplexMethodToOrlicz hθ w) =
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  apply Lp.ext
  have hac : μ.withDensity (sigmaFiniteDensity μ) ≪ μ := withDensity_absolutelyContinuous μ _
  exact hac.ae_le ((coeFn_orliczAmbientEmbed (𝕜 := ℂ) (orliczComplexMethodToOrlicz hθ w)).trans
    (OrliczSpace.coeFn_toOrliczSpace (memOrlicz_complexMethodToSum hθ w)))


end ComplexMethodOrlicz

end Papers.arxiv_2610_38455
