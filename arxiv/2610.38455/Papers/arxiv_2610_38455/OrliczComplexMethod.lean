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

public import Papers.arxiv_2610_38455.OrliczComplexMethodForward

import PaperLib.Analysis.OrliczSobolev.Duality
import PaperLib.Analysis.Interpolation.OrliczStein
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Calderón's Complex Interpolation of Orlicz Spaces

Space-level identification `[L^{Φ₀}(μ), L^{Φ₁}(μ)]_θ ≃L[ℂ] L^Φ(μ)`
(`Φ⁻¹ = (Φ₀⁻¹)^{1-θ} (Φ₁⁻¹)^θ`) for compatible complex Orlicz couples on `σ`-finite measure
spaces under the `Δ₂`-condition, formalizing the complex interpolation identification in Section 4
of M. Vali Siadat & W. Urbina-Romero, *Notes on Orlicz Spaces and Interpolation*
(`arXiv:2610.38455`, `OrliczSpacesVali.tex`, lines 687–702).

## Main declarations

* `Papers.arxiv_2610_38455.orliczToComplexMethod`:
  continuous linear inverse `OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ →L[ℂ]
  (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ` of operator norm at most `1`
  under `Δ₂(Φ₀)` and `Δ₂(Φ₁)`.
* `Papers.arxiv_2610_38455.norm_orliczToComplexMethod_le`:
  explicit norm bound `‖orliczToComplexMethod hθ hΔ₀ hΔ₁ f‖ ≤ ‖f‖`.
* `Papers.arxiv_2610_38455.orliczComplexMethodEquiv`:
  Calderón's continuous linear equivalence `[L^{Φ₀}(μ), L^{Φ₁}(μ)]_θ ≃L[ℂ] L^Φ(μ)` under
  `Δ₂(Φ₀)` and `Δ₂(Φ₁)`.
* `Papers.arxiv_2610_38455.norm_orliczComplexMethodEquiv`:
  two-sided norm bounds `‖w‖ ≤ ‖orliczComplexMethodEquiv hθ hΔ₀ hΔ₁ w‖ ≤ 4 * ‖w‖`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 4, lines 687–702):
* Complex interpolation space identification `[L^{Φ₀}, L^{Φ₁}]_θ = L^Φ` with
  `Φ⁻¹ = (Φ₀⁻¹)^{1-θ} (Φ₁⁻¹)^θ`: `orliczToComplexMethod`,
  `norm_orliczToComplexMethod_le`, `orliczComplexMethodEquiv`,
  `norm_orliczComplexMethodEquiv`.

## Formalization Notes

* Line 689 prints `[L^{\Phi_0}, L^{\Phi_1}]\theta` (missing subscript `_θ`). Formalized on
  `(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ`.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2610_38455

section StripGaussian

private def stripGaussian (δ θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (δ * (z - θ) ^ 2)

private lemma differentiable_stripGaussian (δ θ : ℝ) :
    Differentiable ℂ (stripGaussian δ θ) := by
  unfold stripGaussian
  fun_prop

private lemma norm_stripGaussian (δ θ : ℝ) (z : ℂ) :
    ‖stripGaussian δ θ z‖ = Real.exp (δ * ((z.re - θ) ^ 2 - z.im ^ 2)) := by
  rw [stripGaussian, Complex.norm_exp]
  congr 1
  simp [sq]

private lemma norm_stripGaussian_le {δ : ℝ} (hδ : 0 ≤ δ) (θ : ℝ) {z : ℂ} (hz : z.re ∈ Icc 0 1) :
    ‖stripGaussian δ θ z‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) := by
  rw [norm_stripGaussian]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ)
  have h : (z.re - θ) ^ 2 ≤ (|θ| + 1) ^ 2 :=
    sq_le_sq' (by linarith [hz.1, le_abs_self θ]) (by linarith [hz.2, neg_abs_le θ])
  nlinarith [sq_nonneg z.im]

private lemma tendsto_norm_stripGaussian {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) :
    Tendsto (fun t : ℝ ↦ ‖stripGaussian δ θ (a + t * I)‖) (cocompact ℝ) (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (cocompact ℝ) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
      fun t ↦ by simp
  have h : Tendsto (fun t : ℝ ↦ δ * ((a - θ) ^ 2 - t ^ 2)) (cocompact ℝ) atBot :=
    ((tendsto_atBot_add_const_left _ ((a - θ) ^ 2)
      (tendsto_neg_atTop_atBot.comp hsq)).const_mul_atBot hδ).congr fun t ↦ by
        simp [sub_eq_add_neg]
  have heq : (fun t : ℝ ↦ ‖stripGaussian δ θ (a + t * I)‖) =
      Real.exp ∘ fun t ↦ δ * ((a - θ) ^ 2 - t ^ 2) := by
    funext t
    simp [norm_stripGaussian]
  rw [heq]
  exact Real.tendsto_exp_atBot.comp h

end StripGaussian

section ComplexMethodEquiv

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma ae_sum_indicatorConst_eq_map {Φ₀ Φ₁ Φb : ℝ → ℝ} [Fact (IsNFunction Φb)]
    {θ : ℝ} (s : SimpleFunc α ℂ) {A : Set α} (hsupp : ∀ x, x ∉ A → s x = 0)
    (hfib_meas : ∀ v : ℂ, MeasurableSet ((s ⁻¹' {v}) ∩ A))
    (hfib_fin : ∀ v : ℂ, μ ((s ⁻¹' {v}) ∩ A) ≠ ∞)
    (ind : ℂ → OrliczSpace ℂ Φb μ)
    (hind_eq : ∀ v, ind v = OrliczSpace.indicatorConst (hfib_meas v) (hfib_fin v) (1 : ℂ))
    (δ : ℝ) (c : ℝ≥0) (z : ℂ) :
    ((∑ v ∈ s.range,
      (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) • ind v :
        OrliczSpace ℂ Φb μ) : α → ℂ) =ᵐ[μ]
      fun x ↦ stripGaussian δ θ z * (s.map (orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z) x) := by
  filter_upwards [OrliczSpace.coeFn_finsetSum s.range
      (fun v ↦ (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) • ind v),
    ae_all_iff.2 fun v : s.range ↦ (OrliczSpace.coeFn_smul
      (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v.1) (ind v.1)).trans
      ((hind_eq v.1 ▸ OrliczSpace.coeFn_indicatorConst (Φ := Φb) (hfib_meas v.1) (hfib_fin v.1)
        (1 : ℂ)).mono fun x hx ↦ congrArg
          (fun y : ℂ ↦ (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v.1) • y) hx)]
    with x hsum hind
  rw [hsum, Finset.sum_apply, SimpleFunc.map_apply]
  have hind' : ∀ v ∈ s.range,
      (((stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) • ind v :
        OrliczSpace ℂ Φb μ) : α → ℂ) x =
      stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v *
        ((s ⁻¹' {v} ∩ A).indicator (fun _ ↦ (1 : ℂ)) x) := fun v hv ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using hind ⟨v, hv⟩
  rw [Finset.sum_congr rfl hind']
  by_cases hxA : x ∈ A
  · rw [Finset.sum_eq_single (s x)]
    · simp [hxA]
    · intro v _ hv; simp [Set.indicator, hv.symm]
    · intro hnot; exact (hnot (s.mem_range_self x)).elim
  · rw [hsupp x hxA, orliczDeformAux_zero, mul_zero]
    exact Finset.sum_eq_zero fun v _ ↦ by simp [Set.indicator, hxA]

variable [SigmaFinite μ]

private lemma exists_complexMethod_of_simpleFunc {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (s : SimpleFunc α ℂ) {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    (hsupp : ∀ x, x ∉ A → s x = 0)
    (hs_mem : MemOrlicz (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) s μ) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    ∃ w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) =
        orliczAmbientEmbed (𝕜 := ℂ) (hs_mem.toOrliczSpace s) ∧
      ‖w‖ ≤ ‖hs_mem.toOrliczSpace s‖ := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  have hΦθ : IsNFunction (interpNFunction Φ₀ Φ₁ θ) :=
    hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ
  have hfib_fin : ∀ v : ℂ, μ ((s ⁻¹' {v}) ∩ A) ≠ ∞ := fun v ↦
    ne_top_of_le_ne_top hμA (measure_mono inter_subset_right)
  have hfib_meas : ∀ v : ℂ, MeasurableSet ((s ⁻¹' {v}) ∩ A) := fun v ↦
    (s.measurableSet_fiber v).inter hA
  let ind₀ : ℂ → OrliczSpace ℂ Φ₀ μ := fun v ↦
    OrliczSpace.indicatorConst (hfib_meas v) (hfib_fin v) (1 : ℂ)
  let ind₁ : ℂ → OrliczSpace ℂ Φ₁ μ := fun v ↦
    OrliczSpace.indicatorConst (hfib_meas v) (hfib_fin v) (1 : ℂ)
  have hind_sum_eq : ∀ v : ℂ,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum (ind₀ v) =
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sndToSum (ind₁ v) := fun v ↦ by
    apply (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpace_ext
    rw [(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_fstToSum,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_sndToSum,
      orliczCompatibleCouple_embed₀, orliczCompatibleCouple_embed₁]
    apply Lp.ext
    have hac : μ.withDensity (sigmaFiniteDensity μ) ≪ μ := withDensity_absolutelyContinuous μ _
    refine hac.ae_le ?_
    filter_upwards [coeFn_orliczAmbientEmbed (𝕜 := ℂ) (ind₀ v),
      coeFn_orliczAmbientEmbed (𝕜 := ℂ) (ind₁ v),
      OrliczSpace.coeFn_indicatorConst (Φ := Φ₀) (hfib_meas v) (hfib_fin v) (1 : ℂ),
      OrliczSpace.coeFn_indicatorConst (Φ := Φ₁) (hfib_meas v) (hfib_fin v) (1 : ℂ)]
      with x h0 h1 hc0 hc1
    exact h0.trans (hc0.trans (hc1.symm.trans h1.symm))
  have hs0_mem : MemOrlicz (toYoungFunction Φ₀) s μ := by
    obtain ⟨M, hM0, hM⟩ : ∃ M ≥ 0, ∀ x, ‖s x‖ ≤ M := by
      rcases (s.range.image norm).eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, le_rfl, fun x ↦ by
          have := Finset.mem_image_of_mem norm (s.mem_range_self x); simp [hemp] at this⟩
      · exact ⟨max ((s.range.image norm).max' hne) 0, le_max_right _ _, fun x ↦
          (Finset.le_max' _ _ (Finset.mem_image_of_mem norm (s.mem_range_self x))).trans
            (le_max_left _ _)⟩
    exact memOrlicz_of_bdd_support (Φ := Φ₀) s.aestronglyMeasurable hA hμA hM0 hM hsupp
  let u_sum : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).SumSpace :=
    (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum (hs0_mem.toOrliczSpace s)
  have hu_emb : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed u_sum =
      orliczAmbientEmbed (𝕜 := ℂ) (hs_mem.toOrliczSpace s) := by
    rw [(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_fstToSum,
      orliczCompatibleCouple_embed₀]
    apply Lp.ext
    have hac : μ.withDensity (sigmaFiniteDensity μ) ≪ μ := withDensity_absolutelyContinuous μ _
    refine hac.ae_le ?_
    filter_upwards [coeFn_orliczAmbientEmbed (𝕜 := ℂ) (hs0_mem.toOrliczSpace s),
      coeFn_orliczAmbientEmbed (𝕜 := ℂ) (hs_mem.toOrliczSpace s),
      OrliczSpace.coeFn_toOrliczSpace hs0_mem,
      OrliczSpace.coeFn_toOrliczSpace hs_mem] with x h0 hθ' hc0 hcθ
    exact h0.trans (hc0.trans (hcθ.symm.trans hθ'.symm))
  have hconstruct : ∀ (c : ℝ≥0) (hc : 0 < c)
      (hmod : ∫⁻ x, toYoungFunction (interpNFunction Φ₀ Φ₁ θ) (‖s x‖₊ / c) ∂μ ≤ 1)
      (δ : ℝ) (hδ : 0 < δ),
      ∃ F g, (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).IsStripFunction F g ∧
        F (θ : ℂ) = u_sum ∧ ‖g‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ) := by
    intro c hc hmod δ hδ
    have hc_real : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.2 hc
    let F : ℂ → (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).SumSpace := fun z ↦
      ∑ v ∈ s.range, (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) •
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum (ind₀ v)
    let g0_fun : ℝ → OrliczSpace ℂ Φ₀ μ := fun t ↦
      ∑ v ∈ s.range,
        (stripGaussian δ θ ((t : ℂ) * I) * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) ((t : ℂ) * I) v) •
          ind₀ v
    let g1_fun : ℝ → OrliczSpace ℂ Φ₁ μ := fun t ↦
      ∑ v ∈ s.range,
        (stripGaussian δ θ (1 + (t : ℂ) * I) *
          orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) (1 + (t : ℂ) * I) v) • ind₁ v
    have hbd_deform : ∀ v : ℂ, ∃ Mv ≥ 0, ∀ z ∈ verticalClosedStrip 0 1,
        ‖orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v‖ ≤ Mv := fun v ↦
      ⟨if v = 0 then 0 else (c : ℝ) *
          max (nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / (c : ℝ))))
            (nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / (c : ℝ)))),
        by split_ifs; · exact le_rfl
           · exact mul_nonneg hc_real.le
               (le_trans (hΦ₀.out.nFunctionInv_nonneg _) (le_max_left _ _)),
        fun z hz ↦ norm_orliczDeformAux_le hΦ₀.out hΦ₁.out hθ hc_real hz v⟩
    choose Mv hMv_nn hMv using hbd_deform
    have hg_cont_zero : ∀ {Φb : ℝ → ℝ} [Fact (IsNFunction Φb)] (indb : ℂ → OrliczSpace ℂ Φb μ)
        {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1),
        Continuous (fun t : ℝ ↦ ∑ v ∈ s.range,
          (stripGaussian δ θ (a + (t : ℂ) * I) *
            orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) (a + (t : ℂ) * I) v) • indb v) ∧
        Tendsto (fun t : ℝ ↦ ∑ v ∈ s.range,
          (stripGaussian δ θ (a + (t : ℂ) * I) *
            orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) (a + (t : ℂ) * I) v) • indb v)
          (cocompact ℝ) (𝓝 0) := fun {Φb} _ indb {a} ha ↦ by
      refine ⟨continuous_finsetSum _ fun v _ ↦ ?_, ?_⟩
      · have hc1 : Continuous (fun t : ℝ ↦ stripGaussian δ θ (a + (t : ℂ) * I)) :=
          (differentiable_stripGaussian δ θ).continuous.comp (by fun_prop)
        have hc2 : Continuous (fun t : ℝ ↦
            orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) (a + (t : ℂ) * I) v) :=
          (differentiable_orliczDeformAux hΦ₀.out hΦ₁.out hθ hc_real v).continuous.comp
            (by fun_prop)
        exact (hc1.mul hc2).smul continuous_const
      · rw [show (0 : OrliczSpace ℂ Φb μ) = ∑ _v ∈ s.range, (0 : OrliczSpace ℂ Φb μ) by simp]
        refine tendsto_finsetSum _ fun v _ ↦ squeeze_zero_norm (fun t ↦ ?_)
          (by simpa using (tendsto_norm_stripGaussian hδ θ a).mul_const (Mv v * ‖indb v‖))
        rw [norm_smul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hMv v _ (by simpa [verticalClosedStrip] using ha))
            (norm_nonneg _))
          (norm_nonneg _)
    have hg0_cont : Continuous g0_fun := by
      simpa [g0_fun] using (hg_cont_zero ind₀ ⟨le_rfl, zero_le_one⟩).1
    have hg1_cont : Continuous g1_fun := by
      simpa [g1_fun] using (hg_cont_zero ind₁ ⟨zero_le_one, le_rfl⟩).1
    have hg0_zero : Tendsto g0_fun (cocompact ℝ) (𝓝 0) := by
      simpa [g0_fun] using (hg_cont_zero ind₀ ⟨le_rfl, zero_le_one⟩).2
    have hg1_zero : Tendsto g1_fun (cocompact ℝ) (𝓝 0) := by
      simpa [g1_fun] using (hg_cont_zero ind₁ ⟨zero_le_one, le_rfl⟩).2
    let g : C₀(ℝ, OrliczSpace ℂ Φ₀ μ) × C₀(ℝ, OrliczSpace ℂ Φ₁ μ) :=
      (⟨⟨g0_fun, hg0_cont⟩, hg0_zero⟩, ⟨⟨g1_fun, hg1_cont⟩, hg1_zero⟩)
    have hF_strip : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).IsStripFunction F g :=
      { diffContOnCl := diffContOnCl_finset_sum _ _ fun v _ ↦ by
          have hd : Differentiable ℂ
              (fun z ↦ (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) •
                (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum (ind₀ v)) :=
            ((differentiable_stripGaussian δ θ).mul
              (differentiable_orliczDeformAux hΦ₀.out hΦ₁.out hθ hc_real v)).smul_const _
          exact hd.diffContOnCl
        isBounded := by
          refine isBounded_iff_forall_norm_le.2
            ⟨∑ v ∈ s.range, Real.exp (δ * (|θ| + 1) ^ 2) * (Mv v *
              ‖(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum (ind₀ v)‖), ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
          rw [norm_smul, norm_mul, mul_assoc]
          exact mul_le_mul (norm_stripGaussian_le hδ.le θ hz)
            (mul_le_mul_of_nonneg_right (hMv v z hz) (norm_nonneg _))
            (by positivity) (Real.exp_pos _).le
        apply_mul_I := fun t ↦ by
          change F ((t : ℂ) * I) = (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).fstToSum (g0_fun t)
          simp only [F, g0_fun, map_sum, map_smul]
        apply_one_add_mul_I := fun t ↦ by
          change F (1 + (t : ℂ) * I) = (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sndToSum (g1_fun t)
          simp only [F, g1_fun, map_sum, map_smul, hind_sum_eq] }
    have hF_theta : F (θ : ℂ) = u_sum := by
      have hg_one : stripGaussian δ θ (θ : ℂ) = 1 := by simp [stripGaussian]
      have h_eq_s : hs0_mem.toOrliczSpace s = ∑ v ∈ s.range, v • ind₀ v := by
        rw [simpleFunc_eq_sum_indicatorConst (Φ := Φ₀) hA hμA hsupp hs0_mem]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have h1 := OrliczSpace.indicatorConst_smul (Φ := Φ₀) (hfib_meas v) (hfib_fin v) v (1 : ℂ)
        simpa [ind₀] using h1.symm
      dsimp only [F, u_sum]
      rw [h_eq_s, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hg_one, one_mul, orliczDeformAux_theta_apply hΦ₀.out hΦ₁.out hθ hc_real v, map_smul]
    have hg_norm : ‖g‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ) := by
      refine norm_prod_le_iff.2
        ⟨(ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun t ↦ ?_,
         (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun t ↦ ?_⟩
      · change ‖g0_fun t‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ)
        let z := (t : ℂ) * I
        have hz0 : z.re = 0 := by simp [z]
        have hae_g0 : (g0_fun t : α → ℂ) =ᵐ[μ]
            fun x ↦ stripGaussian δ θ z * (s.map (orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z) x) := by
          filter_upwards [OrliczSpace.coeFn_finsetSum s.range
            (fun v ↦ (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) • ind₀ v),
            ae_all_iff.2 fun v : s.range ↦ (OrliczSpace.coeFn_smul
              (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v.1) (ind₀ v.1)).trans
              (((OrliczSpace.coeFn_indicatorConst (Φ := Φ₀) (hfib_meas v.1) (hfib_fin v.1)
                (1 : ℂ)).mono fun x hx ↦ congrArg
                (fun y : ℂ ↦ (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v.1) • y)
                hx))] with x hsum hind
          rw [hsum, Finset.sum_apply, SimpleFunc.map_apply]
          have hind' : ∀ v ∈ s.range,
              (((stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) • ind₀ v :
                OrliczSpace ℂ Φ₀ μ) : α → ℂ) x =
              stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v *
                ((s ⁻¹' {v} ∩ A).indicator (fun _ ↦ (1 : ℂ)) x) := fun v hv ↦ by
            simpa [Pi.smul_apply, smul_eq_mul] using hind ⟨v, hv⟩
          rw [Finset.sum_congr rfl hind']
          by_cases hxA : x ∈ A
          · rw [Finset.sum_eq_single (s x)]
            · simp [hxA]
            · intro v _ hv; simp [Set.indicator, hv.symm]
            · intro hnot; exact (hnot (s.mem_range_self x)).elim
          · rw [hsupp x hxA, orliczDeformAux_zero, mul_zero]
            exact Finset.sum_eq_zero fun v _ ↦ by simp [Set.indicator, hxA]
        have he_le : eLuxemburgNorm (toYoungFunction Φ₀) (g0_fun t) μ ≤
            ENNReal.ofReal ‖stripGaussian δ θ z‖ * (c : ℝ≥0∞) := by
          rw [eLuxemburgNorm_congr_ae hae_g0]
          have hsmul : (fun x ↦ stripGaussian δ θ z *
              (s.map (orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z) x)) =
              stripGaussian δ θ z • ⇑(s.map (orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z)) := rfl
          rw [hsmul, eLuxemburgNorm_const_smul hΦ₀.out.isYoungFunction, ofReal_norm]
          exact mul_le_mul_of_nonneg_left
            (orliczDeformAux_eLuxemburgNorm_boundary hΦ₀.out s hc hmod fun x hx ↦
              (orliczDeformAux_norm_boundary hΦ₀.out hΦ₁.out hθ hc hx).1 hz0) zero_le
        rw [OrliczSpace.norm_def, luxemburgNorm_def]
        have hrhs : ENNReal.ofReal ‖stripGaussian δ θ z‖ * (c : ℝ≥0∞) ≤
            ENNReal.ofReal (Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (norm_stripGaussian_le hδ.le θ (by simp [hz0]))) zero_le
        simpa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le c.coe_nonneg)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (he_le.trans hrhs)
      · change ‖g1_fun t‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ)
        let z := 1 + (t : ℂ) * I
        have hz1 : z.re = 1 := by simp [z]
        have hae_g1 : (g1_fun t : α → ℂ) =ᵐ[μ]
            fun x ↦ stripGaussian δ θ z * (s.map (orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z) x) := by
          filter_upwards [OrliczSpace.coeFn_finsetSum s.range
            (fun v ↦ (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) • ind₁ v),
            ae_all_iff.2 fun v : s.range ↦ (OrliczSpace.coeFn_smul
              (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v.1) (ind₁ v.1)).trans
              (((OrliczSpace.coeFn_indicatorConst (Φ := Φ₁) (hfib_meas v.1) (hfib_fin v.1)
                (1 : ℂ)).mono fun x hx ↦ congrArg
                (fun y : ℂ ↦ (stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v.1) • y)
                hx))] with x hsum hind
          rw [hsum, Finset.sum_apply, SimpleFunc.map_apply]
          have hind' : ∀ v ∈ s.range,
              (((stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v) • ind₁ v :
                OrliczSpace ℂ Φ₁ μ) : α → ℂ) x =
              stripGaussian δ θ z * orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z v *
                ((s ⁻¹' {v} ∩ A).indicator (fun _ ↦ (1 : ℂ)) x) := fun v hv ↦ by
            simpa [Pi.smul_apply, smul_eq_mul] using hind ⟨v, hv⟩
          rw [Finset.sum_congr rfl hind']
          by_cases hxA : x ∈ A
          · rw [Finset.sum_eq_single (s x)]
            · simp [hxA]
            · intro v _ hv; simp [Set.indicator, hv.symm]
            · intro hnot; exact (hnot (s.mem_range_self x)).elim
          · rw [hsupp x hxA, orliczDeformAux_zero, mul_zero]
            exact Finset.sum_eq_zero fun v _ ↦ by simp [Set.indicator, hxA]
        have he_le : eLuxemburgNorm (toYoungFunction Φ₁) (g1_fun t) μ ≤
            ENNReal.ofReal ‖stripGaussian δ θ z‖ * (c : ℝ≥0∞) := by
          rw [eLuxemburgNorm_congr_ae hae_g1]
          have hsmul : (fun x ↦ stripGaussian δ θ z *
              (s.map (orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z) x)) =
              stripGaussian δ θ z • ⇑(s.map (orliczDeformAux Φ₀ Φ₁ θ (c : ℝ) z)) := rfl
          rw [hsmul, eLuxemburgNorm_const_smul hΦ₁.out.isYoungFunction, ofReal_norm]
          exact mul_le_mul_of_nonneg_left
            (orliczDeformAux_eLuxemburgNorm_boundary hΦ₁.out s hc hmod fun x hx ↦
              (orliczDeformAux_norm_boundary hΦ₀.out hΦ₁.out hθ hc hx).2 hz1) zero_le
        rw [OrliczSpace.norm_def, luxemburgNorm_def]
        have hrhs : ENNReal.ofReal ‖stripGaussian δ θ z‖ * (c : ℝ≥0∞) ≤
            ENNReal.ofReal (Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (norm_stripGaussian_le hδ.le θ (by simp [hz1]))) zero_le
        simpa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le c.coe_nonneg)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (he_le.trans hrhs)
    exact ⟨F, g, hF_strip, hF_theta, hg_norm⟩
  have h_mod_of_ge : ∀ (r : ℝ≥0), 0 < r → ‖hs_mem.toOrliczSpace s‖ ≤ (r : ℝ) →
      ∫⁻ x, toYoungFunction (interpNFunction Φ₀ Φ₁ θ) (‖s x‖₊ / r) ∂μ ≤ 1 := fun r hr hle ↦ by
    refine (eLuxemburgNorm_le_coe_iff hΦθ.isYoungFunction s.aestronglyMeasurable hr).1 ?_
    have hnorm_eq : (eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) s μ).toReal =
        ‖hs_mem.toOrliczSpace s‖ := by
      rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def]
    rw [← ENNReal.ofReal_toReal hs_mem.eLuxemburgNorm_lt_top.ne, hnorm_eq,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  let c₁ : ℝ≥0 := ⟨‖hs_mem.toOrliczSpace s‖ + 1, add_nonneg (norm_nonneg _) zero_le_one⟩
  have hc₁_pos : 0 < c₁ := by
    change (0 : ℝ) < ‖hs_mem.toOrliczSpace s‖ + 1; linarith [norm_nonneg (hs_mem.toOrliczSpace s)]
  obtain ⟨F₁, g₁, hF₁_strip, hF₁_theta, _⟩ :=
    hconstruct c₁ hc₁_pos (h_mod_of_ge c₁ hc₁_pos (by change _ ≤ _ + 1; linarith)) 1 zero_lt_one
  obtain ⟨w, hw_sum⟩ := (TauCeti.CompatibleCouple.ComplexMethodSpace.exists_toSum_eq_iff hθ).2
    ⟨F₁, g₁, hF₁_strip, hF₁_theta⟩
  refine ⟨w, by rw [hw_sum, hu_emb], ?_⟩
  have hw_le_c : ∀ (c : ℝ≥0), 0 < c →
      ∫⁻ x, toYoungFunction (interpNFunction Φ₀ Φ₁ θ) (‖s x‖₊ / c) ∂μ ≤ 1 →
      ‖w‖ ≤ (c : ℝ) := fun c hc hmod ↦ by
    have key : ∀ δ : ℝ, 0 < δ → ‖w‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ) := fun δ hδ ↦ by
      obtain ⟨F, g, hF_strip, hF_theta, hg_norm⟩ := hconstruct c hc hmod δ hδ
      exact (TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_of_toSum_eq hθ hF_strip
        (hw_sum.trans hF_theta.symm)).trans hg_norm
    have hlim : Tendsto (fun δ : ℝ ↦ Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ))
        (𝓝[>] 0) (𝓝 (c : ℝ)) := by
      have hcont : Continuous (fun δ : ℝ ↦ Real.exp (δ * (|θ| + 1) ^ 2) * (c : ℝ)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let cε : ℝ≥0 := ⟨‖hs_mem.toOrliczSpace s‖ + ε, add_nonneg (norm_nonneg _) hε.le⟩
  have hcε_pos : 0 < cε := by
    change (0 : ℝ) < ‖hs_mem.toOrliczSpace s‖ + ε; linarith [norm_nonneg (hs_mem.toOrliczSpace s)]
  exact hw_le_c cε hcε_pos (h_mod_of_ge cε hcε_pos (by change _ ≤ _ + ε; linarith))

private lemma dense_simpleFunc_orliczSpace {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ)) (f : OrliczSpace ℂ Φ μ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (s : SimpleFunc α ℂ) (A : Set α) (hs_mem : MemOrlicz (toYoungFunction Φ) s μ),
        MeasurableSet A ∧ μ A ≠ ∞ ∧ (∀ x, x ∉ A → s x = 0) ∧
          ‖f - hs_mem.toOrliczSpace s‖ < ε := by
  intro ε hε
  let Aseq : ℕ → Set α := fun k ↦ spanningSets μ k ∩ {x | ‖(f : α → ℂ) x‖ ≤ (k : ℝ)}
  have hA_meas : ∀ k, MeasurableSet (Aseq k) := fun k ↦
    (measurableSet_spanningSets μ k).inter
      (measurableSet_le (OrliczSpace.stronglyMeasurable f).norm.measurable measurable_const)
  have hA_fin : ∀ k, μ (Aseq k) ≠ ∞ := fun k ↦
    ne_top_of_le_ne_top (measure_spanningSets_lt_top μ k).ne (measure_mono inter_subset_left)
  let gseq : ℕ → α → ℂ := fun k ↦ (Aseq k).indicator f
  have hg_mem : ∀ k, MemOrlicz (toYoungFunction Φ) (gseq k) μ := fun k ↦
    memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable f).indicator (hA_meas k),
      (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
        dsimp [gseq]; by_cases hx : x ∈ Aseq k <;> simp [hx])).trans_lt
        (OrliczSpace.eLuxemburgNorm_lt_top f)⟩
  have hg_tend : Tendsto (fun k ↦ (hg_mem k).toOrliczSpace (gseq k)) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let c : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩
    have hc : 0 < c := half_pos hδ
    have hdom : ∫⁻ x, toYoungFunction Φ (‖(f : α → ℂ) x‖₊ / c) ∂μ ≠ ∞ :=
      ((eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦ.out.isYoungFunction hΔ
        (OrliczSpace.aestronglyMeasurable f)).1 (OrliczSpace.eLuxemburgNorm_lt_top f) c hc).ne
    have hlim : Tendsto (fun k ↦ ∫⁻ x, toYoungFunction Φ (‖(f : α → ℂ) x - gseq k x‖₊ / c) ∂μ)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∫⁻ _ : α, (0 : ℝ≥0∞) ∂μ by simp]
      refine tendsto_lintegral_of_dominated_convergence
        (fun x ↦ toYoungFunction Φ (‖(f : α → ℂ) x‖₊ / c))
        (fun k ↦ hΦ.out.isYoungFunction.measurable.comp
          ((((OrliczSpace.stronglyMeasurable f).sub
            ((OrliczSpace.stronglyMeasurable f).indicator (hA_meas k))).nnNorm).measurable.div_const
            c))
        (fun k ↦ Eventually.of_forall fun x ↦ hΦ.out.isYoungFunction.monotone
          (div_le_div_of_nonneg_right (by dsimp [gseq]; by_cases hx : x ∈ Aseq k <;> simp [hx])
            zero_le))
        hdom (Eventually.of_forall fun x ↦ ?_)
      obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖(f : α → ℂ) x‖
      refine tendsto_atTop_of_eventually_const (i₀ := max k₁ k₂) fun k hk ↦ ?_
      have hxA : x ∈ Aseq k := ⟨monotone_spanningSets μ (le_of_max_le_left hk) hk₁,
        hk₂.trans (Nat.cast_le.2 (le_of_max_le_right hk))⟩
      simp [gseq, hxA, hΦ.out.map_zero]
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlim.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle := (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction
      ((OrliczSpace.aestronglyMeasurable f).sub (hg_mem k).aestronglyMeasurable) hc).2 (hN k hk).le
    have hdist : dist ((hg_mem k).toOrliczSpace (gseq k)) f ≤ (c : ℝ) := by
      rw [dist_comm, dist_eq_norm, OrliczSpace.norm_def, luxemburgNorm_def,
        eLuxemburgNorm_congr_ae ((OrliczSpace.coeFn_sub _ _).trans
          (EventuallyEq.rfl.sub (OrliczSpace.coeFn_toOrliczSpace (hg_mem k))))]
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle
    exact hdist.trans_lt (half_lt_self hδ)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hg_tend (ε / 2) (half_pos hε)
  let fk : OrliczSpace ℂ Φ μ := (hg_mem k).toOrliczSpace (gseq k)
  have hfk_bdd : ∀ᵐ x ∂μ, ‖(fk : α → ℂ) x‖ ≤ (k : ℝ) := by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hg_mem k)] with x hx
    rw [hx]; dsimp [gseq]; by_cases hxa : x ∈ Aseq k
    · rw [indicator_of_mem hxa]; exact hxa.2
    · simp [indicator_of_notMem hxa]
  have hfk_supp : ∀ᵐ x ∂μ, x ∉ Aseq k → (fk : α → ℂ) x = 0 := by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hg_mem k)] with x hx hna
    rw [hx]; exact indicator_of_notMem hna _
  obtain ⟨hs_mem, _, hs_supp, _, hs_tend⟩ := tendsto_approxBounded_orlicz (f := fk)
    (hA_meas k) (hA_fin k) (Nat.cast_nonneg k) hfk_bdd hfk_supp
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hs_tend (ε / 2) (half_pos hε)
  refine ⟨_, Aseq k, hs_mem n, hA_meas k, hA_fin k, hs_supp n, ?_⟩
  rw [← dist_eq_norm]
  calc dist f ((hs_mem n).toOrliczSpace _)
      ≤ dist f fk + dist fk ((hs_mem n).toOrliczSpace _) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hk k le_rfl)
        (by rw [dist_comm]; exact hn n le_rfl)
    _ = ε := add_halves ε

private lemma exists_complexMethod_of_orliczSpace_step {Φ₀ Φ₁ : ℝ → ℝ}
    [hΦ₀ : Fact (IsNFunction Φ₀)] [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    [Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ))]
    (hΔθ : SatisfiesDelta2 (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)))
    (g : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ,
      ∃ w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ,
        ‖g - u‖ < δ ∧
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
          (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) =
          orliczAmbientEmbed (𝕜 := ℂ) u ∧
        ‖w‖ ≤ ‖u‖ := by
  obtain ⟨s, A, hs_mem, hA, hμA, hsupp, hdist⟩ :=
    dense_simpleFunc_orliczSpace hΔθ g δ hδ
  obtain ⟨w, hw_emb, hw_norm⟩ := exists_complexMethod_of_simpleFunc hθ s hA hμA hsupp hs_mem
  exact ⟨hs_mem.toOrliczSpace s, w, hdist, hw_emb, hw_norm⟩

private lemma exists_complexMethod_of_orliczSpace_add_eps {Φ₀ Φ₁ : ℝ → ℝ}
    [hΦ₀ : Fact (IsNFunction Φ₀)] [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    [Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ))]
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀))
    (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁))
    (f : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) =
        orliczAmbientEmbed (𝕜 := ℂ) f ∧
      ‖w‖ ≤ ‖f‖ + ε := by
  have hΔθ : SatisfiesDelta2 (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    satisfiesDelta2_complexInterpYoung hΦ₀.out hΦ₁.out hθ hΔ₀ hΔ₁
  let step : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ → ℝ →
      OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ ×
        (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ := fun g δ ↦
    if hδ : 0 < δ then
      let h := exists_complexMethod_of_orliczSpace_step hθ hΔθ g hδ
      (h.choose, h.choose_spec.choose)
    else (0, 0)
  have hstep : ∀ (g : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ) {δ : ℝ} (hδ : 0 < δ),
      ‖g - (step g δ).1‖ < δ ∧
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum (step g δ).2) =
        orliczAmbientEmbed (𝕜 := ℂ) (step g δ).1 ∧
      ‖(step g δ).2‖ ≤ ‖(step g δ).1‖ := by
    intro g δ hδ
    dsimp [step]
    rw [dite_eq_left hδ]
    exact (exists_complexMethod_of_orliczSpace_step hθ hΔθ g hδ).choose_spec.choose_spec
  let rem : ℕ → OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ := fun n ↦
    Nat.recOn n f fun k rk ↦ rk - (step rk (ε / 2 ^ (k + 3))).1
  let u : ℕ → OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ := fun k ↦
    (step (rem k) (ε / 2 ^ (k + 3))).1
  let wseq : ℕ → (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ := fun k ↦
    (step (rem k) (ε / 2 ^ (k + 3))).2
  have hrem_norm : ∀ k : ℕ, ‖rem (k + 1)‖ < ε / 2 ^ (k + 3) := fun k ↦
    (hstep (rem k) (by positivity)).1
  have hw_emb : ∀ k : ℕ,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum (wseq k)) =
        orliczAmbientEmbed (𝕜 := ℂ) (u k) := fun k ↦ (hstep (rem k) (by positivity)).2.1
  have hpow : ∀ k : ℕ, ε / 2 ^ (k + 3) + ε / 2 ^ (k + 1 + 3) ≤ ε * (1 / 2 : ℝ) ^ (k + 2) :=
    fun k ↦ by
      have h316 : ε / (2 : ℝ) ^ (k + 3) + ε / 2 ^ (k + 1 + 3) = ε * (3 / 16) / 2 ^ k := by ring
      have h14 : ε * (1 / 2 : ℝ) ^ (k + 2) = ε * (1 / 4) / 2 ^ k := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]; ring
      rw [h316, h14]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by norm_num) hε.le) (by positivity)
  have hu_norm0 : ‖wseq 0‖ ≤ ‖f‖ + ε / 8 := by
    have hδ0 : 0 < ε / 2 ^ (0 + 3) := by positivity
    have h0 := (hstep f hδ0).2.2; have hd0 := (hstep f hδ0).1
    have htri : ‖(step f (ε / 2 ^ (0 + 3))).1‖ ≤ ‖f‖ + ‖f - (step f (ε / 2 ^ (0 + 3))).1‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le f (f - (step f (ε / 2 ^ (0 + 3))).1)
    change ‖(step (rem 0) (ε / 2 ^ (0 + 3))).2‖ ≤ ‖f‖ + ε / 8
    dsimp [rem]
    have h8 : ε / 2 ^ (0 + 3) = ε / 8 := by norm_num
    rw [h8] at h0 hd0 htri ⊢; linarith
  have hw_norm_succ : ∀ k : ℕ, ‖wseq (k + 1)‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    have hδk : 0 < ε / 2 ^ (k + 1 + 3) := by positivity
    have h1 := (hstep (rem (k + 1)) hδk).2.2; have hd1 := (hstep (rem (k + 1)) hδk).1
    have htri : ‖(step (rem (k + 1)) (ε / 2 ^ (k + 1 + 3))).1‖ ≤
        ‖rem (k + 1)‖ + ‖rem (k + 1) - (step (rem (k + 1)) (ε / 2 ^ (k + 1 + 3))).1‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le (rem (k + 1)) (rem (k + 1) - (step (rem (k + 1)) (ε / 2 ^ (k + 1 + 3))).1)
    exact h1.trans (htri.trans ((add_lt_add (hrem_norm k) hd1).le.trans (hpow k)))
  have hgeom2 : Summable (fun k : ℕ ↦ ε * (1 / 2 : ℝ) ^ (k + 2)) :=
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp_injective (add_left_injective 2)).mul_left ε
  have hsum_tail_norm : Summable (fun k ↦ ‖wseq (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hw_norm_succ hgeom2
  have hsum_norm : Summable (fun k ↦ ‖wseq k‖) := (summable_nat_add_iff 1).1 hsum_tail_norm
  have hsum_w : Summable wseq := hsum_norm.of_norm
  have hsum_u_norm : Summable (fun k ↦ ‖u k‖) := by
    refine (summable_nat_add_iff 1).1
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom2)
    have hδk : 0 < ε / 2 ^ (k + 1 + 3) := by positivity
    have hd1 := (hstep (rem (k + 1)) hδk).1
    have htri : ‖(step (rem (k + 1)) (ε / 2 ^ (k + 1 + 3))).1‖ ≤
        ‖rem (k + 1)‖ + ‖rem (k + 1) - (step (rem (k + 1)) (ε / 2 ^ (k + 1 + 3))).1‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le (rem (k + 1)) (rem (k + 1) - (step (rem (k + 1)) (ε / 2 ^ (k + 1 + 3))).1)
    exact htri.trans ((add_lt_add (hrem_norm k) hd1).le.trans (hpow k))
  have hsum_u : Summable u := hsum_u_norm.of_norm
  have hsum_u_eq : ∑' k, u k = f := by
    have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, u k = f - rem N := fun N ↦ by
      induction N with
      | zero => simp [rem]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change (f - rem k) + u k = f - (rem k - u k)
        abel
    have hrem_lim : Tendsto rem atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine squeeze_zero_norm' (a := fun k : ℕ ↦ ε * (1 / 2 : ℝ) ^ (k + 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hlt := hrem_norm m
        have heq : ε / (2 : ℝ) ^ (m + 3) = ε * (1 / 2 : ℝ) ^ (1 + m + 2) := by
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          congr 2; ring
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simpa only [Nat.add_comm 1 m] using hlt.le.trans_eq heq
      · simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 2)).const_mul ε
    have hlim_sub : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u k) atTop (𝓝 f) := by
      simp_rw [hpartial]
      simpa using tendsto_const_nhds.sub hrem_lim
    exact tendsto_nhds_unique hsum_u.hasSum.tendsto_sum_nat hlim_sub
  let w := ∑' k, wseq k
  refine ⟨w, ?_, ?_⟩
  · let L₁ : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ →L[ℂ]
        Lp ℂ 1 (μ.withDensity (sigmaFiniteDensity μ)) :=
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed.comp
        TauCeti.CompatibleCouple.ComplexMethodSpace.toSum
    have h1 := L₁.map_tsum hsum_w
    have h2 := (orliczAmbientEmbed (𝕜 := ℂ) (Φ := interpNFunction Φ₀ Φ₁ θ) (μ := μ)).map_tsum
      hsum_u
    change L₁ (∑' k, wseq k) = orliczAmbientEmbed (𝕜 := ℂ) f
    rw [h1, ← hsum_u_eq, h2]
    exact tsum_congr hw_emb
  · calc ‖∑' k, wseq k‖ ≤ ∑' k, ‖wseq k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ‖wseq 0‖ + ∑' k, ‖wseq (k + 1)‖ := hsum_norm.tsum_eq_zero_add
      _ ≤ (‖f‖ + ε / 8) + ∑' k, ε * (1 / 2 : ℝ) ^ (k + 2) :=
          add_le_add hu_norm0 (hsum_tail_norm.tsum_le_tsum hw_norm_succ hgeom2)
      _ = (‖f‖ + ε / 8) + ε / 2 := by
          congr 1; rw [tsum_mul_left]
          have hhalf : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 := by
            have h : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = (1 - (1 / 2 : ℝ))⁻¹ :=
              tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            have hstep' : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) =
                fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := funext fun k ↦ by ring
            rw [hstep', tsum_mul_left, h]; norm_num
          rw [hhalf]; ring
      _ ≤ ‖f‖ + ε := by linarith

private lemma exists_complexMethod_of_orliczSpace {Φ₀ Φ₁ : ℝ → ℝ}
    [hΦ₀ : Fact (IsNFunction Φ₀)] [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) [Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ))]
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀)) (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁))
    (f : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ) :
    ∃! w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) =
        orliczAmbientEmbed (𝕜 := ℂ) f ∧ ‖w‖ ≤ ‖f‖ := by
  obtain ⟨w, hw_emb, _⟩ := exists_complexMethod_of_orliczSpace_add_eps hθ hΔ₀ hΔ₁ f zero_lt_one
  exact ⟨w, ⟨hw_emb, le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨wε, hwε_emb, hwε_norm⟩ := exists_complexMethod_of_orliczSpace_add_eps hθ hΔ₀ hΔ₁ f hε
    rwa [TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_injective
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_injective (hw_emb.trans hwε_emb.symm))]⟩,
    fun w₂ hw₂ ↦ TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_injective
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_injective (hw₂.1.trans hw_emb.symm))⟩

/-- Continuous linear inverse `OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ →L[ℂ]`
`(orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ` of operator norm at most `1`,
assuming the `Δ₂`-condition for both `Φ₀` and `Φ₁`. -/
def orliczToComplexMethod {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀))
    (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁)) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ →L[ℂ]
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  let fn : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ →
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ := fun f ↦
    (exists_complexMethod_of_orliczSpace hθ hΔ₀ hΔ₁ f).choose
  have hfn_spec : ∀ f : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ,
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum (fn f)) =
        orliczAmbientEmbed (𝕜 := ℂ) f ∧ ‖fn f‖ ≤ ‖f‖ := fun f ↦
    (exists_complexMethod_of_orliczSpace hθ hΔ₀ hΔ₁ f).choose_spec.1
  have hfn_uniq : ∀ (f : OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ)
      (w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ),
      (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
        (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum w) =
        orliczAmbientEmbed (𝕜 := ℂ) f → w = fn f := fun f w hw ↦
    TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_injective
      ((orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_injective
        (hw.trans (hfn_spec f).1.symm))
  refine LinearMap.mkContinuous
    { toFun := fn
      map_add' := fun f₁ f₂ ↦ (hfn_uniq (f₁ + f₂) (fn f₁ + fn f₂) (by
        rw [map_add, map_add, (hfn_spec f₁).1, (hfn_spec f₂).1, ← map_add])).symm
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        exact (hfn_uniq (c • f) (c • fn f) (by
          rw [map_smul, map_smul, (hfn_spec f).1, ← map_smul])).symm }
    1 fun f ↦ by simpa using (hfn_spec f).2

/-- `orliczToComplexMethod` is compatible with the ambient `L¹(w dμ)` embedding. -/
theorem orliczAmbientEmbed_orliczToComplexMethod {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀))
    (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁))
    (f : let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
        ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
      OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed
      (TauCeti.CompatibleCouple.ComplexMethodSpace.toSum
        (orliczToComplexMethod hθ hΔ₀ hΔ₁ f)) =
      orliczAmbientEmbed (𝕜 := ℂ) f := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  exact (exists_complexMethod_of_orliczSpace hθ hΔ₀ hΔ₁ f).choose_spec.1.1

/-- Norm bound `‖orliczToComplexMethod ... f‖ ≤ ‖f‖`. -/
theorem norm_orliczToComplexMethod_le {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀))
    (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁))
    (f : let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
        ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
      OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ) :
    ‖orliczToComplexMethod hθ hΔ₀ hΔ₁ f‖ ≤ ‖f‖ := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  simpa using (orliczToComplexMethod hθ hΔ₀ hΔ₁).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one fun g ↦ by
      simpa using (exists_complexMethod_of_orliczSpace hθ hΔ₀ hΔ₁ g).choose_spec.1.2) f

/-- Calderón's complex interpolation identification `[L^{Φ₀}(μ), L^{Φ₁}(μ)]_θ ≃L[ℂ] L^Φ(μ)`
(`Φ⁻¹ = (Φ₀⁻¹)^{1-θ} (Φ₁⁻¹)^θ`) on a `σ`-finite measure space under `Δ₂(Φ₀)` and `Δ₂(Φ₁)`. -/
@[expose] def orliczComplexMethodEquiv {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀))
    (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁)) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ ≃L[ℂ]
      OrliczSpace ℂ (interpNFunction Φ₀ Φ₁ θ) μ := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  let toFun := orliczComplexMethodToOrlicz (Φ₀ := Φ₀) (Φ₁ := Φ₁) (μ := μ) hθ
  let invFun := orliczToComplexMethod (Φ₀ := Φ₀) (Φ₁ := Φ₁) (μ := μ) hθ hΔ₀ hΔ₁
  have hleft : Function.LeftInverse invFun toFun := fun w ↦ by
    apply TauCeti.CompatibleCouple.ComplexMethodSpace.toSum_injective
    apply (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).sumSpaceEmbed_injective
    rw [orliczAmbientEmbed_orliczToComplexMethod hθ hΔ₀ hΔ₁,
      orliczAmbientEmbed_orliczComplexMethodToOrlicz hθ w]
  have hright : Function.RightInverse invFun toFun := fun f ↦ by
    apply orliczAmbientEmbed_injective (𝕜 := ℂ)
    rw [orliczAmbientEmbed_orliczComplexMethodToOrlicz hθ,
      orliczAmbientEmbed_orliczToComplexMethod hθ hΔ₀ hΔ₁]
  exact ContinuousLinearEquiv.equivOfInverse toFun invFun hleft hright

/-- Two-sided norm equivalence `‖w‖ ≤ ‖orliczComplexMethodEquiv ... w‖ ≤ 4 * ‖w‖` for Calderón's
complex interpolation equivalence under `Δ₂(Φ₀)` and `Δ₂(Φ₁)`. -/
theorem norm_orliczComplexMethodEquiv {Φ₀ Φ₁ : ℝ → ℝ} [hΦ₀ : Fact (IsNFunction Φ₀)]
    [hΦ₁ : Fact (IsNFunction Φ₁)] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hΔ₀ : SatisfiesDelta2 (toYoungFunction Φ₀))
    (hΔ₁ : SatisfiesDelta2 (toYoungFunction Φ₁))
    (w : (orliczCompatibleCouple ℂ ℂ Φ₀ Φ₁ μ).ComplexMethodSpace θ) :
    let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
      ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
    ‖w‖ ≤ ‖orliczComplexMethodEquiv hθ hΔ₀ hΔ₁ w‖ ∧
      ‖orliczComplexMethodEquiv hθ hΔ₀ hΔ₁ w‖ ≤ 4 * ‖w‖ := by
  let _ : Fact (IsNFunction (interpNFunction Φ₀ Φ₁ θ)) :=
    ⟨hΦ₀.out.isNFunction_interpNFunction hΦ₁.out hθ⟩
  change ‖w‖ ≤ ‖orliczComplexMethodToOrlicz hθ w‖ ∧
    ‖orliczComplexMethodToOrlicz hθ w‖ ≤ 4 * ‖w‖
  have h4 : ‖orliczComplexMethodToOrlicz hθ w‖ ≤ 4 * ‖w‖ := norm_orliczComplexMethodToOrlicz_le hθ w
  have hleft : orliczToComplexMethod hθ hΔ₀ hΔ₁ (orliczComplexMethodToOrlicz hθ w) = w :=
    (orliczComplexMethodEquiv hθ hΔ₀ hΔ₁).symm_apply_apply w
  have hnorm : ‖orliczToComplexMethod hθ hΔ₀ hΔ₁ (orliczComplexMethodToOrlicz hθ w)‖ ≤
      ‖orliczComplexMethodToOrlicz hθ w‖ :=
    norm_orliczToComplexMethod_le hθ hΔ₀ hΔ₁ (orliczComplexMethodToOrlicz hθ w)
  rw [hleft] at hnorm
  exact ⟨hnorm, h4⟩

end ComplexMethodEquiv

end Papers.arxiv_2610_38455
