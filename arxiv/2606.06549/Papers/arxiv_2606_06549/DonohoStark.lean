module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The
   uncertainty principles of random signals related to the linear canonical transform",
   arXiv:2606.06549 (v1), https://arxiv.org/abs/2606.06549. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06549.Transforms

/-!
# Donoho–Stark Uncertainty Principle for Random Signals in the LCT Domain

This module formalizes Section 4, Part 1 of Jia-Yin Peng and Bing-Zhao Li,
*The uncertainty principles of random signals related to the linear canonical transform*
(`arXiv:2606.06549v1`), establishing time-limiting and LCT-frequency-limiting operators on
`Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`, Hilbert–Schmidt and operator norm bounds for their
composition, and the Donoho–Stark uncertainty principles for random signals in the LCT, FrFT,
and Fourier domains.

## Main declarations

* `Papers.arxiv_2606_06549.IsTimeLimited`, `Papers.arxiv_2606_06549.IsLCTFreqLimited`:
  almost-everywhere time-limiting and LCT-frequency-limiting predicates.
* `Papers.arxiv_2606_06549.timeLimitingOp`, `Papers.arxiv_2606_06549.lctFreqLimitingOp`:
  orthogonal projection operators `\tau_{B_T \times T}` and `\tau_{B_U \times U}` on `Lp (α := ℝ
  × Ω) ℂ 2 (volume.prod P)`.
* `Papers.arxiv_2606_06549.hilbertSchmidtNormSq`,
  `Papers.arxiv_2606_06549.opNorm_sq_le_hilbertSchmidtNormSq`,
  `opNorm_le_sqrt_hilbertSchmidtNormSq`: Hilbert–Schmidt norm and operator-norm domination
  (Lemma 2).
* `Papers.arxiv_2606_06549.lctFreqTimeKernel`,
  `Papers.arxiv_2606_06549.hilbertSchmidtNormSq_lctFreqLimiting_comp_timeLimiting`,
  `Papers.arxiv_2606_06549.opNorm_sq_lctFreqLimiting_comp_timeLimiting`: exact Hilbert–Schmidt
  norm and operator-norm bound for `\tau_{B_U \times U} \tau_{B_T \times T}` (Lemma 3, eq.
  `\label{th3}`).
* `Papers.arxiv_2606_06549.IsTimeConcentrated`,
  `Papers.arxiv_2606_06549.IsLCTFreqConcentrated`: `\varepsilon`-concentration in time and in
  the LCT domain (Definition 6).
* `Papers.arxiv_2606_06549.lct_random_donoho_stark`,
  `Papers.arxiv_2606_06549.frft_random_donoho_stark`,
  `Papers.arxiv_2606_06549.fourier_random_donoho_stark`,
  `Papers.arxiv_2606_06549.lct_random_donoho_stark_counterexample_of_large_eps`: LCT, FrFT, and
  Fourier random-signal Donoho–Stark uncertainty principles (Theorem 2, and
  Corollaries 3–4), together with a counterexample when `\varepsilon_T + \varepsilon_U > 1`.

## Source correspondence

* `elsarticle-template-num-names.tex`:
  * Eqs. `\label{tl}`–`\label{fl}`: `IsTimeLimited`, `IsLCTFreqLimited`, `timeLimitingOp`,
    `lctFreqLimitingOp`, `lctFreqLimitingOp_apply_ae_of_ne_zero`.
  * Eq. `\label{qhs}` & Lemma 2: `hilbertSchmidtNormSq`,
    `opNorm_sq_le_hilbertSchmidtNormSq`, `opNorm_le_sqrt_hilbertSchmidtNormSq`.
  * Lemma 3 & eq. `\label{th3}`: `lctFreqTimeKernel`,
    `hilbertSchmidtNormSq_lctFreqLimiting_comp_timeLimiting`,
    `opNorm_sq_lctFreqLimiting_comp_timeLimiting`.
  * Definition 6: `IsTimeConcentrated`, `IsLCTFreqConcentrated`.
  * Theorem 2 & Corollaries 3–4: `lct_random_donoho_stark`,
    `frft_random_donoho_stark`, `fourier_random_donoho_stark`.

## Formalization Notes

* In `arXiv:2606.06549v1`, Theorem 2 and Corollaries 3–4 omit the standing
  hypothesis `\varepsilon_T + \varepsilon_U \le 1`; when `\varepsilon_T + \varepsilon_U > 1`,
  `(1 - \varepsilon_T - \varepsilon_U)^2 > 0` while the left-hand side can vanish (see
  `lct_random_donoho_stark_counterexample_of_large_eps`).
* In Lemma 2 and Lemma 3, `Q` acts fiberwise over `\Omega`, so
  `\|Q\|^2` is bounded by the `P`-essential supremum of the fiber Hilbert–Schmidt norms rather
  than their `P`-expectation `hilbertSchmidtNormSq P q` unless the fiber norm is a.e. bounded by
  the expectation (e.g., `P (B_T \cap B_U) = 1` on a probability space or `P = Measure.count`).
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Real

namespace Papers.arxiv_2606_06549

/-! ### Private `L²` norm and Cauchy–Schwarz helpers -/

section Helpers

private lemma ae_ae_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α × β → Prop} (hp : ∀ᵐ x : α × β ∂(μ.prod ν), p x) :
    ∀ᵐ b : β ∂ν, ∀ᵐ a : α ∂μ, p (a, b) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hp)

private lemma aestronglyMeasurable_snd_ae {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∀ᵐ b : β ∂ν, AEStronglyMeasurable (fun a : α ↦ f (a, b)) μ := by
  rcases hf with ⟨g, hg, hfg⟩
  filter_upwards [ae_ae_swap hfg] with b hb
  exact (hg.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
    (hb.mono fun _ h ↦ h.symm)

private lemma aestronglyMeasurable_fst_ae {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∀ᵐ a : α ∂μ, AEStronglyMeasurable (fun b : β ↦ f (a, b)) ν := by
  rcases hf with ⟨g, hg, hfg⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hfg] with a ha
  exact (hg.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
    (ha.mono fun _ h ↦ h.symm)

private lemma norm_lp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp (α := α) ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : α, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = Complex.re ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma norm_toLp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x : α, ‖g x‖ ^ 2 ∂μ := by
  rw [norm_lp_two_sq]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private lemma norm_integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : α → ℂ} (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    ‖∫ x : α, g₁ x * g₂ x ∂μ‖ ^ 2 ≤
      (∫ x : α, ‖g₁ x‖ ^ 2 ∂μ) * (∫ x : α, ‖g₂ x‖ ^ 2 ∂μ) := by
  have hg₁_star : MemLp (fun x : α ↦ starRingEnd ℂ (g₁ x)) 2 μ := by
    refine hg₁.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg₁.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [RCLike.norm_conj]
  let u₁ : Lp (α := α) ℂ 2 μ := hg₁_star.toLp (fun x : α ↦ starRingEnd ℂ (g₁ x))
  let u₂ : Lp (α := α) ℂ 2 μ := hg₂.toLp g₂
  have hinner : ⟪u₁, u₂⟫_ℂ = ∫ x : α, g₁ x * g₂ x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_star.coeFn_toLp, hg₂.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
    simp [mul_comm]
  have hcs : ‖∫ x : α, g₁ x * g₂ x ∂μ‖ ≤ ‖u₁‖ * ‖u₂‖ := by
    rw [← hinner]
    exact norm_inner_le_norm u₁ u₂
  have hsq : ‖∫ x : α, g₁ x * g₂ x ∂μ‖ ^ 2 ≤ ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := by
    nlinarith [norm_nonneg (∫ x : α, g₁ x * g₂ x ∂μ), norm_nonneg u₁, norm_nonneg u₂]
  rw [norm_toLp_two_sq hg₁_star, norm_toLp_two_sq hg₂] at hsq
  have hstar_sq : (∫ x : α, ‖starRingEnd ℂ (g₁ x)‖ ^ 2 ∂μ) = ∫ x : α, ‖g₁ x‖ ^ 2 ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.norm_conj]
  rwa [hstar_sq] at hsq

private lemma norm_lctKernel1D_eq {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    ‖MeasureTheory.lctKernel1D A x u‖ = (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹ := by
  have hneg : -(((u * x / A 0 1 : ℝ) : ℂ) * Complex.I) =
      (((-(u * x / A 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← neg_mul, ← Complex.ofReal_neg]
  rw [MeasureTheory.lctKernel1D_def, norm_mul, norm_mul, norm_mul,
    MeasureTheory.norm_lctNormConst hb, Complex.norm_exp_ofReal_mul_I, mul_one,
    hneg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuous_lctKernel1D_snd (A : SL(2, ℝ)) (x : ℝ) :
    Continuous (fun u : ℝ ↦ MeasureTheory.lctKernel1D A x u) := by
  simp_rw [MeasureTheory.lctKernel1D_def]
  fun_prop

private lemma continuous_lctKernel1D_prod (A : SL(2, ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦ MeasureTheory.lctKernel1D A p.1 p.2) := by
  simp_rw [MeasureTheory.lctKernel1D_def]
  fun_prop

private lemma memLp_randomLCT_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f : ℝ → Ω → ℂ}
    (hf_prod : MemLp (Function.uncurry f) 2 (volume.prod P))
    (hf_fib : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ f t η) volume ∧ MemLp (fun t : ℝ ↦ f t η) 2 volume) :
    MemLp (fun p : ℝ × Ω ↦ randomLCT A f p.1 p.2) 2 (volume.prod P) := by
  have hkernel_asm : AEStronglyMeasurable
      (fun z : (ℝ × Ω) × ℝ ↦ MeasureTheory.lctKernel1D A z.2 z.1.1)
      ((volume.prod P).prod volume) :=
    ((continuous_lctKernel1D_prod A).measurable.comp_aemeasurable
      (measurable_snd.aemeasurable.prodMk
        (measurable_fst.comp measurable_fst).aemeasurable)).aestronglyMeasurable
  have hqmp : QuasiMeasurePreserving (fun z : (ℝ × Ω) × ℝ ↦ (z.2, z.1.2))
      ((volume.prod P).prod volume) (volume.prod P) :=
    (Measure.measurePreserving_swap).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id volume))
  have hf_lift : AEStronglyMeasurable (fun z : (ℝ × Ω) × ℝ ↦ f z.2 z.1.2)
      ((volume.prod P).prod volume) :=
    hf_prod.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hasm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ randomLCT A f p.1 p.2) (volume.prod P) := by
    have heq : (fun p : ℝ × Ω ↦ randomLCT A f p.1 p.2) =
        fun p : ℝ × Ω ↦ ∫ x : ℝ, f x p.2 * MeasureTheory.lctKernel1D A x p.1 := by
      ext p
      exact randomLCT_apply_of_ne_zero hb f p.1 p.2
    rw [heq]
    exact (hf_lift.mul hkernel_asm).integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hasm]
  have hf_sq_prod : Integrable (fun p : ℝ × Ω ↦ ‖f p.1 p.2‖ ^ 2) (volume.prod P) :=
    (memLp_two_iff_integrable_sq_norm hf_prod.aestronglyMeasurable).mp hf_prod
  have hf_sq_fib : Integrable (fun η : Ω ↦ ∫ t : ℝ, ‖f t η‖ ^ 2 ∂volume) P :=
    hf_sq_prod.integral_prod_right
  have hL_fib_eq : ∀ᵐ η ∂P,
      (∫ t : ℝ, ‖randomLCT A f t η‖ ^ 2 ∂volume) = ∫ t : ℝ, ‖f t η‖ ^ 2 ∂volume := by
    filter_upwards [hf_fib] with η ⟨hf1, hf2⟩
    have hae := coeFn_lct1DLIE_toLp_of_integrable hb hf1 hf2
    have h1 : (∫ t : ℝ, ‖randomLCT A f t η‖ ^ 2 ∂volume) =
        ∫ t : ℝ, ‖(MeasureTheory.lct1DLIE A (hf2.toLp (fun t ↦ f t η))) t‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [randomLCT_apply_of_ne_zero hb, ht]
    rw [h1, ← norm_lp_two_sq, MeasureTheory.norm_lct1DLIE, norm_toLp_two_sq hf2]
  have hasm_sq : AEStronglyMeasurable (fun p : ℝ × Ω ↦ ‖randomLCT A f p.1 p.2‖ ^ 2)
      (volume.prod P) :=
    hasm.norm.pow 2
  rw [integrable_prod_iff' hasm_sq]
  refine ⟨?_, ?_⟩
  · filter_upwards [hf_fib] with η ⟨hf1, hf2⟩
    have hae := coeFn_lct1DLIE_toLp_of_integrable hb hf1 hf2
    have hmem_L : MemLp (fun t : ℝ ↦ randomLCT A f t η) 2 volume := by
      refine (Lp.memLp (MeasureTheory.lct1DLIE A (hf2.toLp (fun t ↦ f t η)))).ae_eq ?_
      filter_upwards [hae] with t ht
      rw [ht, randomLCT_apply_of_ne_zero hb]
    exact (memLp_two_iff_integrable_sq_norm hmem_L.aestronglyMeasurable).mp hmem_L
  · have habs : (fun y : Ω ↦ ∫ x : ℝ, ‖‖randomLCT A f (x, y).1 (x, y).2‖ ^ 2‖ ∂volume) =
        fun η : Ω ↦ ∫ t : ℝ, ‖randomLCT A f t η‖ ^ 2 ∂volume := by
      ext η
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [habs]
    refine hf_sq_fib.congr ?_
    filter_upwards [hL_fib_eq] with η hη
    exact hη.symm

end Helpers

/-! ### Time-limiting and LCT-frequency-limiting predicates and operators -/

section LimitingOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random signal `f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)` is time-limited to `T ×ˢ B_T`
if it vanishes `(volume.prod P)`-almost everywhere outside `T ×ˢ B_T`. -/
@[expose]
def IsTimeLimited (P : Measure Ω) (B_T : Set Ω) (T : Set ℝ)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) : Prop :=
  ∀ᵐ p : ℝ × Ω ∂(volume.prod P), p ∉ T ×ˢ B_T → f p = 0

/-- A random signal `f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)` is frequency-limited to `U ×ˢ B_U`
in the `A`-LCT domain if `randomLCTLIE P A f` vanishes `(volume.prod P)`-almost everywhere outside
`U ×ˢ B_U`. -/
@[expose]
def IsLCTFreqLimited (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    (B_U : Set Ω) (U : Set ℝ) (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) : Prop :=
  ∀ᵐ p : ℝ × Ω ∂(volume.prod P), p ∉ U ×ˢ B_U → randomLCTLIE P A f p = 0

/-- Time-limiting orthogonal projection operator `\tau_{B_T \times T}` multiplying by the
indicator of `T ×ˢ B_T` on `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`. -/
@[expose]
def timeLimitingOp (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).toLp ((T ×ˢ B_T).indicator (⇑f))
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards
          [((Lp.memLp (f + g)).indicator (hT.prod hB_T).nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add
            (((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).toLp
              ((T ×ˢ B_T).indicator (⇑f)))
            (((Lp.memLp g).indicator (hT.prod hB_T).nullMeasurableSet).toLp
              ((T ×ˢ B_T).indicator (⇑g))),
          ((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g).indicator (hT.prod hB_T).nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add f g] with p hfg hadd hf hg hsum
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        by_cases hp : p ∈ T ×ˢ B_T
        · simp only [hp, Set.indicator_of_mem]
          exact hsum
        · simp [hp]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards
          [((Lp.memLp (c • f)).indicator (hT.prod hB_T).nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c
            (((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).toLp
              ((T ×ˢ B_T).indicator (⇑f))),
          ((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c f] with p hcf hsmul hf hscal
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]
        by_cases hp : p ∈ T ×ˢ B_T
        · simp only [hp, Set.indicator_of_mem]
          exact hscal
        · simp [hp] }
    1
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      have hae : ∀ᵐ p : ℝ × Ω ∂volume.prod P,
          ‖(((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).toLp
            ((T ×ˢ B_T).indicator (⇑f))) p‖ ≤ ‖f p‖ := by
        filter_upwards
          [((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).coeFn_toLp] with p hp
        rw [hp]
        by_cases hp_mem : p ∈ T ×ˢ B_T <;> simp [hp_mem]
      exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)

/-- Almost-everywhere evaluation of `timeLimitingOp P hB_T hT f` as multiplication by
`(T ×ˢ B_T).indicator 1`. -/
theorem timeLimitingOp_apply_ae (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ⇑(timeLimitingOp P hB_T hT f) =ᵐ[volume.prod P]
      fun p : ℝ × Ω ↦ (T ×ˢ B_T).indicator (1 : ℝ × Ω → ℂ) p * f p := by
  have happly : timeLimitingOp P hB_T hT f =
      ((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).toLp
        ((T ×ˢ B_T).indicator (⇑f)) := rfl
  rw [happly]
  filter_upwards
    [((Lp.memLp f).indicator (hT.prod hB_T).nullMeasurableSet).coeFn_toLp] with p hp
  rw [hp]
  by_cases hp_mem : p ∈ T ×ˢ B_T <;> simp [hp_mem]

/-- `timeLimitingOp P hB_T hT` is a contraction (`‖timeLimitingOp P hB_T hT‖ ≤ 1`). -/
theorem norm_timeLimitingOp_le_one (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T) :
    ‖timeLimitingOp P hB_T hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Idempotence of `timeLimitingOp P hB_T hT` on vectors. -/
@[simp]
theorem timeLimitingOp_apply_self (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    timeLimitingOp P hB_T hT (timeLimitingOp P hB_T hT f) = timeLimitingOp P hB_T hT f := by
  apply Lp.ext
  filter_upwards [timeLimitingOp_apply_ae P hB_T hT (timeLimitingOp P hB_T hT f),
    timeLimitingOp_apply_ae P hB_T hT f] with p h1 h2
  rw [h1, h2]
  by_cases hp : p ∈ T ×ˢ B_T <;> simp [hp]

/-- Idempotence of `timeLimitingOp P hB_T hT` as a continuous linear operator. -/
theorem timeLimitingOp_comp_self (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T) :
    (timeLimitingOp P hB_T hT).comp (timeLimitingOp P hB_T hT) = timeLimitingOp P hB_T hT :=
  ContinuousLinearMap.ext fun f ↦ timeLimitingOp_apply_self P hB_T hT f

/-- Self-adjointness of `timeLimitingOp P hB_T hT` on `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`. -/
theorem inner_timeLimitingOp (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (f g : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ⟪timeLimitingOp P hB_T hT f, g⟫_ℂ = ⟪f, timeLimitingOp P hB_T hT g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [timeLimitingOp_apply_ae P hB_T hT f,
    timeLimitingOp_apply_ae P hB_T hT g] with p hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply]
  by_cases hp : p ∈ T ×ˢ B_T <;> simp [hp, mul_comm]

/-- `f` is time-limited to `T ×ˢ B_T` if and only if `timeLimitingOp P hB_T hT f = f`. -/
theorem isTimeLimited_iff_timeLimitingOp_eq (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    IsTimeLimited P B_T T f ↔ timeLimitingOp P hB_T hT f = f := by
  constructor
  · intro hf
    apply Lp.ext
    filter_upwards [timeLimitingOp_apply_ae P hB_T hT f, hf] with p hop hlim
    rw [hop]
    by_cases hp : p ∈ T ×ˢ B_T
    · simp [hp]
    · simp [hp, hlim hp]
  · intro heq
    filter_upwards [Lp.ext_iff.mp heq, timeLimitingOp_apply_ae P hB_T hT f] with p h1 h2 hp
    rw [← h1, h2]
    simp [hp]

/-- LCT-frequency-limiting orthogonal projection operator `\tau_{B_U \times U}` obtained by
conjugating `timeLimitingOp P hB_U hU` by the unitary operator `randomLCTLIE P A`. -/
@[expose]
def lctFreqLimitingOp (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  ((randomLCTLIE P A).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (timeLimitingOp P hB_U hU)).comp
    (randomLCTLIE P A).toContinuousLinearEquiv.toContinuousLinearMap

/-- Pointwise operator unfolding of `lctFreqLimitingOp P A hB_U hU`. -/
theorem lctFreqLimitingOp_apply (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    lctFreqLimitingOp P A hB_U hU f =
      (randomLCTLIE P A).symm (timeLimitingOp P hB_U hU (randomLCTLIE P A f)) :=
  rfl

/-- `lctFreqLimitingOp P A hB_U hU` is a contraction (`‖lctFreqLimitingOp P A hB_U hU‖ ≤ 1`). -/
theorem norm_lctFreqLimitingOp_le_one (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U) :
    ‖lctFreqLimitingOp P A hB_U hU‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, lctFreqLimitingOp_apply, LinearIsometryEquiv.norm_map]
  calc ‖timeLimitingOp P hB_U hU (randomLCTLIE P A f)‖
      ≤ ‖timeLimitingOp P hB_U hU‖ * ‖randomLCTLIE P A f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := by
        rw [norm_randomLCTLIE]
        exact mul_le_mul_of_nonneg_right (norm_timeLimitingOp_le_one P hB_U hU) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- Idempotence of `lctFreqLimitingOp P A hB_U hU` on vectors. -/
@[simp]
theorem lctFreqLimitingOp_apply_self (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    lctFreqLimitingOp P A hB_U hU (lctFreqLimitingOp P A hB_U hU f) =
      lctFreqLimitingOp P A hB_U hU f := by
  simp only [lctFreqLimitingOp_apply, LinearIsometryEquiv.apply_symm_apply,
    timeLimitingOp_apply_self]

/-- Idempotence of `lctFreqLimitingOp P A hB_U hU` as a continuous linear operator. -/
theorem lctFreqLimitingOp_comp_self (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U) :
    (lctFreqLimitingOp P A hB_U hU).comp (lctFreqLimitingOp P A hB_U hU) =
      lctFreqLimitingOp P A hB_U hU :=
  ContinuousLinearMap.ext fun f ↦ lctFreqLimitingOp_apply_self P A hB_U hU f

/-- Self-adjointness of `lctFreqLimitingOp P A hB_U hU` on `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`. -/
theorem inner_lctFreqLimitingOp (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U)
    (f g : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ⟪lctFreqLimitingOp P A hB_U hU f, g⟫_ℂ = ⟪f, lctFreqLimitingOp P A hB_U hU g⟫_ℂ := by
  calc ⟪lctFreqLimitingOp P A hB_U hU f, g⟫_ℂ
      = ⟪(randomLCTLIE P A).symm (timeLimitingOp P hB_U hU (randomLCTLIE P A f)),
          (randomLCTLIE P A).symm (randomLCTLIE P A g)⟫_ℂ := by
        rw [lctFreqLimitingOp_apply, LinearIsometryEquiv.symm_apply_apply]
    _ = ⟪timeLimitingOp P hB_U hU (randomLCTLIE P A f), randomLCTLIE P A g⟫_ℂ :=
        (randomLCTLIE P A).symm.inner_map_map _ _
    _ = ⟪randomLCTLIE P A f, timeLimitingOp P hB_U hU (randomLCTLIE P A g)⟫_ℂ :=
        inner_timeLimitingOp P hB_U hU _ _
    _ = ⟪(randomLCTLIE P A).symm (randomLCTLIE P A f),
          (randomLCTLIE P A).symm (timeLimitingOp P hB_U hU (randomLCTLIE P A g))⟫_ℂ :=
        ((randomLCTLIE P A).symm.inner_map_map _ _).symm
    _ = ⟪f, lctFreqLimitingOp P A hB_U hU g⟫_ℂ := by
        rw [LinearIsometryEquiv.symm_apply_apply, lctFreqLimitingOp_apply]

/-- `f` is LCT-frequency-limited to `U ×ˢ B_U` if and only if
`lctFreqLimitingOp P A hB_U hU f = f`. -/
theorem isLCTFreqLimited_iff_lctFreqLimitingOp_eq (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    IsLCTFreqLimited P A B_U U f ↔ lctFreqLimitingOp P A hB_U hU f = f := by
  rw [show IsLCTFreqLimited P A B_U U f ↔ IsTimeLimited P B_U U (randomLCTLIE P A f) from Iff.rfl,
    isTimeLimited_iff_timeLimitingOp_eq P hB_U hU]
  constructor
  · intro h
    rw [lctFreqLimitingOp_apply, h, LinearIsometryEquiv.symm_apply_apply]
  · intro h
    rw [lctFreqLimitingOp_apply] at h
    exact (randomLCTLIE P A).symm.injective (h.trans ((randomLCTLIE P A).symm_apply_apply f).symm)

/-- Explicit integral representation of `lctFreqLimitingOp P A hB_U hU f` when `A 0 1 ≠ 0` and
`volume U < ⊤` (eq. `\label{fl}`). -/
theorem lctFreqLimitingOp_apply_ae_of_ne_zero (P : Measure Ω) [SigmaFinite P]
    {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {B_U : Set Ω} (hB_U : MeasurableSet B_U)
    {U : Set ℝ} (hU : MeasurableSet U) (hU_fin : volume U < ⊤)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ⇑(lctFreqLimitingOp P A hB_U hU f) =ᵐ[volume.prod P]
      fun p : ℝ × Ω ↦
        B_U.indicator (1 : Ω → ℂ) p.2 *
          ∫ u in U, randomLCTLIE P A f (u, p.2) * MeasureTheory.lctKernel1D A⁻¹ u p.1 := by
  have hb_inv : (A⁻¹) 0 1 ≠ 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hb]
  let g : ℝ → Ω → ℂ := fun u η ↦
    (U ×ˢ B_U).indicator (1 : ℝ × Ω → ℂ) (u, η) * randomLCTLIE P A f (u, η)
  have hg_prod : MemLp (Function.uncurry g) 2 (volume.prod P) := by
    refine (Lp.memLp (timeLimitingOp P hB_U hU (randomLCTLIE P A f))).ae_eq ?_
    filter_upwards [timeLimitingOp_apply_ae P hB_U hU (randomLCTLIE P A f)] with p hp
    exact hp
  have htoLp_eq : hg_prod.toLp (Function.uncurry g) =
      timeLimitingOp P hB_U hU (randomLCTLIE P A f) := by
    apply Lp.ext
    filter_upwards [hg_prod.coeFn_toLp,
      timeLimitingOp_apply_ae P hB_U hU (randomLCTLIE P A f)] with p h1 h2
    exact h1.trans h2.symm
  have hf_sq_fib : ∀ᵐ η ∂P, Integrable (fun u : ℝ ↦ ‖randomLCTLIE P A f (u, η)‖ ^ 2) volume ∧
      AEStronglyMeasurable (fun u : ℝ ↦ randomLCTLIE P A f (u, η)) volume := by
    have hsq : Integrable (fun p : ℝ × Ω ↦ ‖randomLCTLIE P A f p‖ ^ 2) (volume.prod P) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (randomLCTLIE P A f))).mp
        (Lp.memLp (randomLCTLIE P A f))
    filter_upwards [hsq.prod_left_ae,
      aestronglyMeasurable_snd_ae (Lp.aestronglyMeasurable (randomLCTLIE P A f))] with η h1 h2
    exact ⟨h1, h2⟩
  have hg_fib : ∀ᵐ η ∂P,
      Integrable (fun u : ℝ ↦ g u η) volume ∧ MemLp (fun u : ℝ ↦ g u η) 2 volume := by
    filter_upwards [hf_sq_fib] with η ⟨hsq_η, hasm_η⟩
    have hasm_g : AEStronglyMeasurable (fun u : ℝ ↦ g u η) volume :=
      ((Measurable.indicator measurable_const (hU.prod hB_U)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul hasm_η
    have hmem2 : MemLp (fun u : ℝ ↦ g u η) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hasm_g]
      refine hsq_η.mono' (hasm_g.norm.pow 2) (.of_forall fun u ↦ ?_)
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      by_cases hu : (u, η) ∈ U ×ˢ B_U <;> simp [hu]
    have hmem1 : Integrable (fun u : ℝ ↦ g u η) volume := by
      have hind_mem : MemLp (U.indicator (1 : ℝ → ℂ)) 2 volume :=
        memLp_indicator_const 2 hU.nullMeasurableSet (1 : ℂ) (Or.inr hU_fin.ne)
      have hmul := hind_mem.integrable_mul hmem2
      refine hmul.congr (.of_forall fun u ↦ ?_)
      dsimp only [g]
      by_cases huU : u ∈ U <;> by_cases hηB : η ∈ B_U <;>
        simp [Set.mem_prod, huU, hηB]
    exact ⟨hmem1, hmem2⟩
  have hL_prod : MemLp (fun p : ℝ × Ω ↦ randomLCT A⁻¹ g p.1 p.2) 2 (volume.prod P) :=
    memLp_randomLCT_of_ne_zero P hb_inv hg_prod hg_fib
  have hcoe := coeFn_randomLCTLIE_toLp_of_ne_zero P hb_inv hg_prod hg_fib hL_prod
  rw [lctFreqLimitingOp_apply, randomLCTLIE_symm_eq_inv_of_ne_zero P hb, ← htoLp_eq]
  filter_upwards [hcoe] with p hp
  rw [hp, randomLCT_apply_of_ne_zero hb_inv]
  dsimp only [g]
  have hind_eq : ∀ u : ℝ,
      (U ×ˢ B_U).indicator (1 : ℝ × Ω → ℂ) (u, p.2) * randomLCTLIE P A f (u, p.2) *
        MeasureTheory.lctKernel1D A⁻¹ u p.1 =
      B_U.indicator (1 : Ω → ℂ) p.2 *
        U.indicator (fun v : ℝ ↦ randomLCTLIE P A f (v, p.2) *
          MeasureTheory.lctKernel1D A⁻¹ v p.1) u := by
    intro u
    by_cases huU : u ∈ U <;> by_cases hpB : p.2 ∈ B_U <;>
      simp [Set.mem_prod, huU, hpB]
  simp_rw [hind_eq]
  rw [integral_const_mul, integral_indicator hU]

end LimitingOperators

/-! ### Hilbert–Schmidt norm and operator-norm domination (Lemma 2) -/

section HilbertSchmidt

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Squared Hilbert–Schmidt norm `‖Q‖_{HS}^2` of an integral kernel `q : Ω → ℝ → ℝ → ℂ` on
`Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`. -/
@[expose]
def hilbertSchmidtNormSq (P : Measure Ω) (q : Ω → ℝ → ℝ → ℂ) : ℝ :=
  ∫ η : Ω, ∫ t : ℝ, ∫ x : ℝ, Complex.normSq (q η t x) ∂volume ∂volume ∂P

/-- Definitional unfolding of `hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_def (P : Measure Ω) (q : Ω → ℝ → ℝ → ℂ) :
    hilbertSchmidtNormSq P q =
      ∫ η : Ω, ∫ t : ℝ, ∫ x : ℝ, Complex.normSq (q η t x) ∂volume ∂volume ∂P :=
  rfl

/-- `hilbertSchmidtNormSq P q` is always nonnegative. -/
theorem hilbertSchmidtNormSq_nonneg (P : Measure Ω) (q : Ω → ℝ → ℝ → ℂ) :
    0 ≤ hilbertSchmidtNormSq P q :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Complex.normSq_nonneg _

/-- Operator-norm bound `‖Q‖ ≤ √(hilbertSchmidtNormSq P q)` (Lemma 2). -/
theorem opNorm_le_sqrt_hilbertSchmidtNormSq (P : Measure Ω) [SigmaFinite P]
    (Q : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P))
    (q : Ω → ℝ → ℝ → ℂ)
    (hq_meas : AEStronglyMeasurable (fun z : Ω × ℝ × ℝ ↦ q z.1 z.2.1 z.2.2)
      (P.prod (volume.prod volume)))
    (hq_int : Integrable (fun z : Ω × ℝ × ℝ ↦ Complex.normSq (q z.1 z.2.1 z.2.2))
      (P.prod (volume.prod volume)))
    (hQ_rep : ∀ f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P),
      ⇑(Q f) =ᵐ[volume.prod P] fun p : ℝ × Ω ↦ ∫ x : ℝ, q p.2 p.1 x * f (x, p.2))
    (h_essSup : ∀ᵐ η ∂P,
      (∫ t : ℝ, ∫ x : ℝ, Complex.normSq (q η t x) ∂volume ∂volume) ≤ hilbertSchmidtNormSq P q) :
    ‖Q‖ ≤ Real.sqrt (hilbertSchmidtNormSq P q) := by
  refine ContinuousLinearMap.opNorm_le_bound Q (Real.sqrt_nonneg _) fun f ↦ ?_
  have hHS_nonneg : 0 ≤ hilbertSchmidtNormSq P q := hilbertSchmidtNormSq_nonneg P q
  have hQf_sq : ‖Q f‖ ^ 2 ≤ hilbertSchmidtNormSq P q * ‖f‖ ^ 2 := by
    have hf_sq : Integrable (fun p : ℝ × Ω ↦ ‖f p‖ ^ 2) (volume.prod P) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    have hQf_int : Integrable (fun p : ℝ × Ω ↦ ‖Q f p‖ ^ 2) (volume.prod P) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (Q f))).mp (Lp.memLp (Q f))
    have hf_fib : ∀ᵐ η ∂P,
        Integrable (fun x : ℝ ↦ ‖f (x, η)‖ ^ 2) volume ∧
          MemLp (fun x : ℝ ↦ f (x, η)) 2 volume := by
      filter_upwards [hf_sq.prod_left_ae,
        aestronglyMeasurable_snd_ae (Lp.aestronglyMeasurable f)] with η h1 h2
      exact ⟨h1, (memLp_two_iff_integrable_sq_norm h2).mpr h1⟩
    have hq_fib : ∀ᵐ η ∂P,
        Integrable (fun p : ℝ × ℝ ↦ Complex.normSq (q η p.1 p.2)) (volume.prod volume) ∧
          AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q η p.1 p.2) (volume.prod volume) := by
      filter_upwards [hq_int.prod_right_ae, aestronglyMeasurable_fst_ae hq_meas] with η h1 h2
      exact ⟨h1, h2⟩
    have hrep_fib : ∀ᵐ η ∂P, ∀ᵐ t : ℝ ∂volume,
        Q f (t, η) = ∫ x : ℝ, q η t x * f (x, η) ∂volume :=
      ae_ae_swap (hQ_rep f)
    have h_eta_bound : ∀ᵐ η ∂P,
        (∫ t : ℝ, ‖Q f (t, η)‖ ^ 2 ∂volume) ≤
          hilbertSchmidtNormSq P q * ∫ x : ℝ, ‖f (x, η)‖ ^ 2 ∂volume := by
      filter_upwards [hf_fib, hq_fib, hrep_fib, h_essSup,
        hQf_int.prod_left_ae] with η ⟨_, hf2⟩ ⟨hq1, hq2⟩ hrep hsup hQf_η
      have h_t_bound : ∀ᵐ t : ℝ ∂volume,
          ‖Q f (t, η)‖ ^ 2 ≤
            (∫ x : ℝ, Complex.normSq (q η t x) ∂volume) * ∫ x : ℝ, ‖f (x, η)‖ ^ 2 ∂volume := by
        filter_upwards [hrep, hq1.prod_right_ae,
          aestronglyMeasurable_fst_ae hq2] with t ht hqt1 hqt2
        rw [ht]
        have hq_mem : MemLp (fun x : ℝ ↦ q η t x) 2 volume := by
          rw [memLp_two_iff_integrable_sq_norm hqt2]
          simpa only [Complex.normSq_eq_norm_sq] using hqt1
        simpa only [Complex.normSq_eq_norm_sq] using norm_integral_mul_sq_le hq_mem hf2
      have h_rhs_int : Integrable (fun t : ℝ ↦
          (∫ x : ℝ, Complex.normSq (q η t x) ∂volume) *
            ∫ x : ℝ, ‖f (x, η)‖ ^ 2 ∂volume) volume :=
        hq1.integral_prod_left.mul_const _
      calc ∫ t : ℝ, ‖Q f (t, η)‖ ^ 2 ∂volume
          ≤ ∫ t : ℝ, (∫ x : ℝ, Complex.normSq (q η t x) ∂volume) *
              ∫ x : ℝ, ‖f (x, η)‖ ^ 2 ∂volume ∂volume :=
            integral_mono_ae hQf_η h_rhs_int h_t_bound
        _ = (∫ t : ℝ, ∫ x : ℝ, Complex.normSq (q η t x) ∂volume ∂volume) *
              ∫ x : ℝ, ‖f (x, η)‖ ^ 2 ∂volume :=
            integral_mul_const _ _
        _ ≤ hilbertSchmidtNormSq P q * ∫ x : ℝ, ‖f (x, η)‖ ^ 2 ∂volume :=
            mul_le_mul_of_nonneg_right hsup (integral_nonneg fun _ ↦ sq_nonneg _)
    have hQf_fub : ‖Q f‖ ^ 2 = ∫ η : Ω, ∫ t : ℝ, ‖Q f (t, η)‖ ^ 2 ∂volume ∂P := by
      rw [norm_lp_two_sq, integral_prod_symm _ hQf_int]
    have hf_fub : ‖f‖ ^ 2 = ∫ η : Ω, ∫ x : ℝ, ‖f (x, η)‖ ^ 2 ∂volume ∂P := by
      rw [norm_lp_two_sq, integral_prod_symm _ hf_sq]
    rw [hQf_fub, hf_fub, ← integral_const_mul]
    exact integral_mono_ae hQf_int.integral_prod_right
      (hf_sq.integral_prod_right.const_mul (hilbertSchmidtNormSq P q)) h_eta_bound
  have hsqrt := Real.sqrt_le_sqrt hQf_sq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul hHS_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Squared operator-norm bound `‖Q‖ ^ 2 ≤ hilbertSchmidtNormSq P q` (Lemma 2). -/
theorem opNorm_sq_le_hilbertSchmidtNormSq (P : Measure Ω) [SigmaFinite P]
    (Q : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →L[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P))
    (q : Ω → ℝ → ℝ → ℂ)
    (hq_meas : AEStronglyMeasurable (fun z : Ω × ℝ × ℝ ↦ q z.1 z.2.1 z.2.2)
      (P.prod (volume.prod volume)))
    (hq_int : Integrable (fun z : Ω × ℝ × ℝ ↦ Complex.normSq (q z.1 z.2.1 z.2.2))
      (P.prod (volume.prod volume)))
    (hQ_rep : ∀ f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P),
      ⇑(Q f) =ᵐ[volume.prod P] fun p : ℝ × Ω ↦ ∫ x : ℝ, q p.2 p.1 x * f (x, p.2))
    (h_essSup : ∀ᵐ η ∂P,
      (∫ t : ℝ, ∫ x : ℝ, Complex.normSq (q η t x) ∂volume ∂volume) ≤ hilbertSchmidtNormSq P q) :
    ‖Q‖ ^ 2 ≤ hilbertSchmidtNormSq P q := by
  have h := opNorm_le_sqrt_hilbertSchmidtNormSq P Q q hq_meas hq_int hQ_rep h_essSup
  have hsq : ‖Q‖ ^ 2 ≤ Real.sqrt (hilbertSchmidtNormSq P q) ^ 2 := by
    nlinarith [norm_nonneg Q, Real.sqrt_nonneg (hilbertSchmidtNormSq P q)]
  rwa [Real.sq_sqrt (hilbertSchmidtNormSq_nonneg P q)] at hsq

end HilbertSchmidt

/-! ### Hilbert–Schmidt and operator norm of `\tau_{B_U \times U} \tau_{B_T \times T}` (Lemma 3) -/

section CompositionBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integral kernel representing `(lctFreqLimitingOp P A hB_U hU).comp (timeLimitingOp P hB_T hT)`
for `A 0 1 ≠ 0` (eqs. `\label{lem3}`, `(945)`–`(967)`). -/
@[expose]
def lctFreqTimeKernel (A : SL(2, ℝ)) (B_U : Set Ω) (U : Set ℝ) (B_T : Set Ω) (T : Set ℝ)
    (η : Ω) (t x : ℝ) : ℂ :=
  (T ×ˢ B_T).indicator (1 : ℝ × Ω → ℂ) (x, η) *
    B_U.indicator (1 : Ω → ℂ) η *
      ∫ u in U, MeasureTheory.lctKernel1D A x u * MeasureTheory.lctKernel1D A⁻¹ u t

private lemma integral_normSq_lctKernel1D_mul_inv {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {U : Set ℝ} (hU : MeasurableSet U) (hU_fin : volume U < ⊤) (x : ℝ) :
    (∫ t : ℝ, Complex.normSq
        (∫ u in U, MeasureTheory.lctKernel1D A x u * MeasureTheory.lctKernel1D A⁻¹ u t ∂volume)
        ∂volume) =
      volume.real U / (2 * Real.pi * |A 0 1|) := by
  have hb_inv : (A⁻¹) 0 1 ≠ 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hb]
  let ψ : ℝ → ℂ := U.indicator (fun u : ℝ ↦ MeasureTheory.lctKernel1D A x u)
  have hker_cont := continuous_lctKernel1D_snd A x
  have hψ_asm : AEStronglyMeasurable ψ volume :=
    (hker_cont.measurable.indicator hU).aestronglyMeasurable
  let c : ℝ := (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹
  have hψ_bound : ∀ u : ℝ, ‖ψ u‖ ≤ U.indicator (fun _ : ℝ ↦ c) u := fun u ↦ by
    by_cases hu : u ∈ U
    · dsimp only [ψ, c]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, norm_lctKernel1D_eq hb]
    · simp [ψ, hu]
  have hψ_int1 : Integrable ψ volume := by
    have hdom : Integrable (U.indicator (fun _ : ℝ ↦ c)) volume :=
      (integrableOn_const (hs := hU_fin.ne) (C := c)).integrable_indicator hU
    exact hdom.mono' hψ_asm (.of_forall hψ_bound)
  have hψ_mem2 : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_asm]
    have hdom : Integrable (U.indicator (fun _ : ℝ ↦ c ^ 2)) volume :=
      (integrableOn_const (hs := hU_fin.ne) (C := c ^ 2)).integrable_indicator hU
    refine hdom.mono' (hψ_asm.norm.pow 2) (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hu : u ∈ U
    · dsimp only [ψ, c]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, norm_lctKernel1D_eq hb]
    · simp [ψ, hu]
  have hae := coeFn_lct1DLIE_toLp_of_integrable hb_inv hψ_int1 hψ_mem2
  have h_eq : (∫ t : ℝ, Complex.normSq
      (∫ u in U, MeasureTheory.lctKernel1D A x u * MeasureTheory.lctKernel1D A⁻¹ u t ∂volume)
      ∂volume) =
      ∫ t : ℝ, ‖(MeasureTheory.lct1DLIE A⁻¹ (hψ_mem2.toLp ψ)) t‖ ^ 2 ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    have hint_eq : (∫ u in U, MeasureTheory.lctKernel1D A x u *
        MeasureTheory.lctKernel1D A⁻¹ u t ∂volume) =
        ∫ u : ℝ, ψ u * MeasureTheory.lctKernel1D A⁻¹ u t ∂volume := by
      rw [← integral_indicator hU]
      congr 1
      ext u
      by_cases hu : u ∈ U <;> simp [ψ, hu]
    rw [hint_eq, ← ht, Complex.normSq_eq_norm_sq]
  rw [h_eq, ← norm_lp_two_sq, MeasureTheory.norm_lct1DLIE, norm_toLp_two_sq hψ_mem2]
  have hψ_sq : (∫ u : ℝ, ‖ψ u‖ ^ 2 ∂volume) = ∫ u in U, c ^ 2 ∂volume := by
    rw [← integral_indicator hU]
    congr 1
    ext u
    by_cases hu : u ∈ U
    · dsimp only [ψ, c]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, norm_lctKernel1D_eq hb]
    · simp [ψ, hu]
  rw [hψ_sq, integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul,
    div_eq_mul_inv, Measure.real_def]
  congr 1
  have hpos : 0 ≤ 2 * Real.pi * |A 0 1| := by positivity
  simp only [c, inv_pow, Real.sq_sqrt hpos]

private lemma integrable_normSq_lctKernel1D_mul_inv {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {U : Set ℝ} (hU : MeasurableSet U) (hU_fin : volume U < ⊤) (x : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.normSq
        (∫ u in U, MeasureTheory.lctKernel1D A x u * MeasureTheory.lctKernel1D A⁻¹ u t ∂volume))
      volume := by
  have hb_inv : (A⁻¹) 0 1 ≠ 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hb]
  let ψ : ℝ → ℂ := U.indicator (fun u : ℝ ↦ MeasureTheory.lctKernel1D A x u)
  have hker_cont := continuous_lctKernel1D_snd A x
  have hψ_asm : AEStronglyMeasurable ψ volume :=
    (hker_cont.measurable.indicator hU).aestronglyMeasurable
  let c : ℝ := (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹
  have hψ_int1 : Integrable ψ volume := by
    have hdom : Integrable (U.indicator (fun _ : ℝ ↦ c)) volume :=
      (integrableOn_const (hs := hU_fin.ne) (C := c)).integrable_indicator hU
    refine hdom.mono' hψ_asm (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ U
    · dsimp only [ψ, c]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, norm_lctKernel1D_eq hb]
    · simp [ψ, hu]
  have hψ_mem2 : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_asm]
    have hdom : Integrable (U.indicator (fun _ : ℝ ↦ c ^ 2)) volume :=
      (integrableOn_const (hs := hU_fin.ne) (C := c ^ 2)).integrable_indicator hU
    refine hdom.mono' (hψ_asm.norm.pow 2) (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hu : u ∈ U
    · dsimp only [ψ, c]
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, norm_lctKernel1D_eq hb]
    · simp [ψ, hu]
  have hae := coeFn_lct1DLIE_toLp_of_integrable hb_inv hψ_int1 hψ_mem2
  have hmem_L : MemLp (fun t : ℝ ↦
      ∫ u in U, MeasureTheory.lctKernel1D A x u * MeasureTheory.lctKernel1D A⁻¹ u t ∂volume)
      2 volume := by
    refine (Lp.memLp (MeasureTheory.lct1DLIE A⁻¹ (hψ_mem2.toLp ψ))).ae_eq ?_
    filter_upwards [hae] with t ht
    rw [ht]
    dsimp only [ψ]
    rw [← integral_indicator hU]
    congr 1
    ext u
    by_cases hu : u ∈ U <;> simp [hu]
  have hsq := (memLp_two_iff_integrable_sq_norm hmem_L.aestronglyMeasurable).mp hmem_L
  simpa only [Complex.normSq_eq_norm_sq] using hsq

private lemma continuous_integral_lctKernel1D_mul_inv {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {U : Set ℝ} (hU_fin : volume U < ⊤) :
    Continuous (fun p : ℝ × ℝ ↦
      ∫ u in U, MeasureTheory.lctKernel1D A p.2 u *
        MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume) := by
  have hb_inv : (A⁻¹) 0 1 ≠ 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hb]
  have hcont2 : Continuous (fun z : (ℝ × ℝ) × ℝ ↦
      MeasureTheory.lctKernel1D A z.1.2 z.2 * MeasureTheory.lctKernel1D A⁻¹ z.2 z.1.1) :=
    ((continuous_lctKernel1D_prod A).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
      ((continuous_lctKernel1D_prod A⁻¹).comp
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))
  let C : ℝ := (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹ *
    (Real.sqrt (2 * Real.pi * |(A⁻¹) 0 1|))⁻¹
  have hfin_U : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
  refine continuous_of_dominated
    (fun p ↦ (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun p ↦ .of_forall fun u ↦ ?_)
    (integrable_const C)
    (.of_forall fun u ↦ hcont2.comp (continuous_id.prodMk continuous_const))
  rw [norm_mul, norm_lctKernel1D_eq hb, norm_lctKernel1D_eq hb_inv]

private lemma integrable_indicator_normSq_kernel_prod {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {U : Set ℝ} (hU : MeasurableSet U) (hU_fin : volume U < ⊤)
    {T : Set ℝ} (hT : MeasurableSet T) (hT_fin : volume T < ⊤) :
    Integrable (fun p : ℝ × ℝ ↦
      T.indicator (1 : ℝ → ℝ) p.2 *
        Complex.normSq (∫ u in U, MeasureTheory.lctKernel1D A p.2 u *
          MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume)) (volume.prod volume) := by
  let K : ℝ × ℝ → ℂ := fun p ↦
    ∫ u in U, MeasureTheory.lctKernel1D A p.2 u * MeasureTheory.lctKernel1D A⁻¹ u p.1
  have hK_cont : Continuous K := continuous_integral_lctKernel1D_mul_inv hb hU_fin
  have hasm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ T.indicator (1 : ℝ → ℝ) p.2 * Complex.normSq (K p))
      (volume.prod volume) :=
    ((measurable_one.indicator hT).comp measurable_snd).aestronglyMeasurable.mul
      (Complex.continuous_normSq.comp hK_cont).aestronglyMeasurable
  rw [integrable_prod_iff' hasm]
  refine ⟨.of_forall fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ T
    · have hfun : (fun t : ℝ ↦ T.indicator (1 : ℝ → ℝ) x * Complex.normSq (K (t, x))) =
          fun t : ℝ ↦ Complex.normSq
            (∫ u in U, MeasureTheory.lctKernel1D A x u *
              MeasureTheory.lctKernel1D A⁻¹ u t ∂volume) := by
        ext t
        simp [hx, K]
      rw [hfun]
      exact integrable_normSq_lctKernel1D_mul_inv hb hU hU_fin x
    · simp [hx]
  · have hinner_eval :
        (fun x : ℝ ↦ ∫ t : ℝ, T.indicator (1 : ℝ → ℝ) x * Complex.normSq (K (t, x)) ∂volume) =
        T.indicator (fun _ : ℝ ↦ volume.real U / (2 * Real.pi * |A 0 1|)) := by
      ext x
      rw [integral_const_mul]
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
        exact integral_normSq_lctKernel1D_mul_inv hb hU hU_fin x
      · simp [hx]
    have hgoal_fun :
        (fun y : ℝ ↦ ∫ x : ℝ, ‖T.indicator (1 : ℝ → ℝ) (x, y).2 * Complex.normSq (K (x, y))‖
          ∂volume) =
        T.indicator (fun _ : ℝ ↦ volume.real U / (2 * Real.pi * |A 0 1|)) := by
      ext y
      dsimp only
      rw [← hinner_eval]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
      by_cases hy : y ∈ T <;> simp [hy]
    rw [hgoal_fun]
    exact (integrableOn_const (hs := hT_fin.ne)).integrable_indicator hT

omit [MeasurableSpace Ω] in
private lemma fiber_hilbertSchmidtNormSq_lctFreqTimeKernel {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_U : Set Ω} {U : Set ℝ} (hU : MeasurableSet U) (hU_fin : volume U < ⊤)
    {B_T : Set Ω} {T : Set ℝ} (hT : MeasurableSet T) (hT_fin : volume T < ⊤) (η : Ω) :
    (∫ t : ℝ, ∫ x : ℝ, Complex.normSq (lctFreqTimeKernel A B_U U B_T T η t x) ∂volume ∂volume) =
      (B_T ∩ B_U).indicator (1 : Ω → ℝ) η *
        ((volume.real U * volume.real T) / (2 * Real.pi * |A 0 1|)) := by
  let K : ℝ × ℝ → ℂ := fun p ↦
    ∫ u in U, MeasureTheory.lctKernel1D A p.2 u * MeasureTheory.lctKernel1D A⁻¹ u p.1
  have hnorm_fac : ∀ t x : ℝ,
      Complex.normSq (lctFreqTimeKernel A B_U U B_T T η t x) =
        (B_T ∩ B_U).indicator (1 : Ω → ℝ) η *
          (T.indicator (1 : ℝ → ℝ) x * Complex.normSq (K (t, x))) := by
    intro t x
    dsimp only [lctFreqTimeKernel, K]
    rw [Complex.normSq_mul, Complex.normSq_mul]
    by_cases hxT : x ∈ T <;> by_cases hηT : η ∈ B_T <;> by_cases hηU : η ∈ B_U <;>
      simp [Set.mem_prod, Set.mem_inter_iff, hxT, hηT, hηU]
  have hK_sq_int : Integrable
      (Function.uncurry fun t x : ℝ ↦ T.indicator (1 : ℝ → ℝ) x * Complex.normSq (K (t, x)))
      (volume.prod volume) :=
    integrable_indicator_normSq_kernel_prod hb hU hU_fin hT hT_fin
  simp_rw [hnorm_fac, integral_const_mul]
  rw [integral_integral_swap
    (f := fun t x : ℝ ↦ T.indicator (1 : ℝ → ℝ) x * Complex.normSq (K (t, x))) hK_sq_int]
  have hinner_x : ∀ x : ℝ,
      (∫ t : ℝ, T.indicator (1 : ℝ → ℝ) x * Complex.normSq (K (t, x)) ∂volume) =
        T.indicator (fun _ : ℝ ↦ volume.real U / (2 * Real.pi * |A 0 1|)) x := by
    intro x
    rw [integral_const_mul]
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      exact integral_normSq_lctKernel1D_mul_inv hb hU hU_fin x
    · simp [hx]
  simp_rw [hinner_x, integral_indicator hT, integral_const, Measure.real_def,
    Measure.restrict_apply_univ, smul_eq_mul]
  ring

/-- Lemma 3: exact squared Hilbert–Schmidt norm of the composed limiting
operator `\tau_{B_U \times U} \tau_{B_T \times T}` for `A 0 1 ≠ 0`. -/
theorem hilbertSchmidtNormSq_lctFreqLimiting_comp_timeLimiting
    (P : Measure Ω) {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_U : Set Ω} (hB_U : MeasurableSet B_U) {U : Set ℝ} (hU : MeasurableSet U)
    (hU_fin : volume U < ⊤)
    {B_T : Set Ω} (hB_T : MeasurableSet B_T) {T : Set ℝ} (hT : MeasurableSet T)
    (hT_fin : volume T < ⊤) :
    hilbertSchmidtNormSq P (lctFreqTimeKernel A B_U U B_T T) =
      (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|) := by
  rw [hilbertSchmidtNormSq_def]
  simp_rw [fiber_hilbertSchmidtNormSq_lctFreqTimeKernel hb hU hU_fin hT hT_fin]
  rw [integral_mul_const, integral_indicator (hB_T.inter hB_U)]
  simp_rw [Pi.one_apply]
  rw [integral_const, smul_eq_mul]
  simp only [Measure.real_def, Measure.restrict_apply_univ]
  ring

private lemma lctFreqLimiting_comp_timeLimiting_apply_ae (P : Measure Ω) [SigmaFinite P]
    {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_U : Set Ω} (hB_U : MeasurableSet B_U) {U : Set ℝ} (hU : MeasurableSet U)
    (hU_fin : volume U < ⊤)
    {B_T : Set Ω} (hB_T : MeasurableSet B_T) {T : Set ℝ} (hT : MeasurableSet T)
    (hT_fin : volume T < ⊤)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ⇑((lctFreqLimitingOp P A hB_U hU).comp (timeLimitingOp P hB_T hT) f) =ᵐ[volume.prod P]
      fun p : ℝ × Ω ↦ ∫ x : ℝ, lctFreqTimeKernel A B_U U B_T T p.2 p.1 x * f (x, p.2) ∂volume := by
  let g : ℝ → Ω → ℂ := fun x η ↦
    (T ×ˢ B_T).indicator (1 : ℝ × Ω → ℂ) (x, η) * f (x, η)
  have hg_prod : MemLp (Function.uncurry g) 2 (volume.prod P) := by
    refine (Lp.memLp (timeLimitingOp P hB_T hT f)).ae_eq ?_
    filter_upwards [timeLimitingOp_apply_ae P hB_T hT f] with p hp
    exact hp
  have htoLp_eq : hg_prod.toLp (Function.uncurry g) = timeLimitingOp P hB_T hT f := by
    apply Lp.ext
    filter_upwards [hg_prod.coeFn_toLp, timeLimitingOp_apply_ae P hB_T hT f] with p h1 h2
    exact h1.trans h2.symm
  have hf_sq_fib : ∀ᵐ η ∂P, Integrable (fun x : ℝ ↦ ‖f (x, η)‖ ^ 2) volume ∧
      AEStronglyMeasurable (fun x : ℝ ↦ f (x, η)) volume := by
    have hsq : Integrable (fun p : ℝ × Ω ↦ ‖f p‖ ^ 2) (volume.prod P) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    filter_upwards [hsq.prod_left_ae,
      aestronglyMeasurable_snd_ae (Lp.aestronglyMeasurable f)] with η h1 h2
    exact ⟨h1, h2⟩
  have hg_fib : ∀ᵐ η ∂P,
      Integrable (fun x : ℝ ↦ g x η) volume ∧ MemLp (fun x : ℝ ↦ g x η) 2 volume := by
    filter_upwards [hf_sq_fib] with η ⟨hsq_η, hasm_η⟩
    have hasm_g : AEStronglyMeasurable (fun x : ℝ ↦ g x η) volume :=
      ((Measurable.indicator measurable_const (hT.prod hB_T)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul hasm_η
    have hmem2 : MemLp (fun x : ℝ ↦ g x η) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hasm_g]
      refine hsq_η.mono' (hasm_g.norm.pow 2) (.of_forall fun x ↦ ?_)
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      by_cases hx : (x, η) ∈ T ×ˢ B_T <;> simp [hx]
    have hmem1 : Integrable (fun x : ℝ ↦ g x η) volume := by
      have hind_mem : MemLp (T.indicator (1 : ℝ → ℂ)) 2 volume :=
        memLp_indicator_const 2 hT.nullMeasurableSet (1 : ℂ) (Or.inr hT_fin.ne)
      refine (hind_mem.integrable_mul hmem2).congr (.of_forall fun x ↦ ?_)
      dsimp only [g]
      by_cases hxT : x ∈ T <;> by_cases hηB : η ∈ B_T <;>
        simp [Set.mem_prod, hxT, hηB]
    exact ⟨hmem1, hmem2⟩
  have hL_prod : MemLp (fun p : ℝ × Ω ↦ randomLCT A g p.1 p.2) 2 (volume.prod P) :=
    memLp_randomLCT_of_ne_zero P hb hg_prod hg_fib
  have hcoe_L := coeFn_randomLCTLIE_toLp_of_ne_zero P hb hg_prod hg_fib hL_prod
  have h_inner_ae : ∀ᵐ p : ℝ × Ω ∂(volume.prod P),
      (∫ u in U, randomLCTLIE P A (timeLimitingOp P hB_T hT f) (u, p.2) *
        MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume) =
      ∫ x : ℝ, g x p.2 *
        (∫ u in U, MeasureTheory.lctKernel1D A x u * MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume)
        ∂volume := by
    have h_eta : ∀ᵐ η ∂P,
        (∀ᵐ u : ℝ ∂volume,
          randomLCTLIE P A (timeLimitingOp P hB_T hT f) (u, η) = randomLCT A g u η) ∧
        Integrable (fun x : ℝ ↦ g x η) volume := by
      have h1 := ae_ae_swap (hcoe_L.symm.trans (by rw [htoLp_eq]))
      filter_upwards [h1, hg_fib] with η h_ae ⟨h_int, _⟩
      exact ⟨h_ae.mono fun _ h ↦ h.symm, h_int⟩
    have h_prod_eta : ∀ᵐ p : ℝ × Ω ∂(volume.prod P),
        (∀ᵐ u : ℝ ∂volume,
          randomLCTLIE P A (timeLimitingOp P hB_T hT f) (u, p.2) = randomLCT A g u p.2) ∧
        Integrable (fun x : ℝ ↦ g x p.2) volume :=
      Measure.quasiMeasurePreserving_snd.ae h_eta
    filter_upwards [h_prod_eta] with p ⟨hu_ae, hg_int⟩
    have hcongr : (∫ u in U, randomLCTLIE P A (timeLimitingOp P hB_T hT f) (u, p.2) *
        MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume) =
        ∫ u in U, (∫ x : ℝ, g x p.2 * MeasureTheory.lctKernel1D A x u ∂volume) *
          MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume := by
      refine setIntegral_congr_ae hU ?_
      filter_upwards [hu_ae] with u hu _
      rw [hu, randomLCT_apply_of_ne_zero hb]
    rw [hcongr]
    have hswap_int : Integrable (fun z : ℝ × ℝ ↦
        g z.2 p.2 * MeasureTheory.lctKernel1D A z.2 z.1 *
          MeasureTheory.lctKernel1D A⁻¹ z.1 p.1) ((volume.restrict U).prod volume) := by
      have hb_inv : (A⁻¹) 0 1 ≠ 0 := by
        simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hb]
      let C : ℝ := (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹ *
        (Real.sqrt (2 * Real.pi * |(A⁻¹) 0 1|))⁻¹
      have hfin_U : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_fin⟩
      have hker_cont : Continuous (fun z : ℝ × ℝ ↦
          MeasureTheory.lctKernel1D A z.2 z.1 * MeasureTheory.lctKernel1D A⁻¹ z.1 p.1) :=
        ((continuous_lctKernel1D_prod A).comp (continuous_snd.prodMk continuous_fst)).mul
          ((continuous_lctKernel1D_prod A⁻¹).comp (continuous_fst.prodMk continuous_const))
      have hasm_z : AEStronglyMeasurable (fun z : ℝ × ℝ ↦
          g z.2 p.2 * MeasureTheory.lctKernel1D A z.2 z.1 *
            MeasureTheory.lctKernel1D A⁻¹ z.1 p.1) ((volume.restrict U).prod volume) := by
        have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ g z.2 p.2)
            ((volume.restrict U).prod volume) :=
          hg_int.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        refine (h1.mul hker_cont.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)
        rw [Pi.mul_apply]
        ring
      have hdom : Integrable (fun z : ℝ × ℝ ↦ C * ‖g z.2 p.2‖)
          ((volume.restrict U).prod volume) :=
        (integrable_const C).mul_prod hg_int.norm
      refine hdom.mono' hasm_z (.of_forall fun z ↦ ?_)
      rw [norm_mul, norm_mul, norm_lctKernel1D_eq hb, norm_lctKernel1D_eq hb_inv]
      dsimp only [C]
      ring_nf
      exact le_rfl
    have h_push : (∫ u in U, (∫ x : ℝ, g x p.2 * MeasureTheory.lctKernel1D A x u ∂volume) *
        MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume) =
        ∫ u in U, ∫ x : ℝ, g x p.2 * MeasureTheory.lctKernel1D A x u *
          MeasureTheory.lctKernel1D A⁻¹ u p.1 ∂volume ∂volume := by
      congr 1; ext u
      rw [← integral_mul_const]
    rw [h_push, integral_integral_swap hswap_int]
    congr 1; ext x
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [lctFreqLimitingOp_apply_ae_of_ne_zero P hb hB_U hU hU_fin
      (timeLimitingOp P hB_T hT f), h_inner_ae] with p hp1 hp2
  rw [hp1, hp2, ← integral_const_mul]
  congr 1; ext x
  dsimp only [lctFreqTimeKernel, g]
  ring

private lemma lctFreqTimeKernel_integrable {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_U : Set Ω} (hB_U : MeasurableSet B_U) {U : Set ℝ} (hU : MeasurableSet U)
    (hU_fin : volume U < ⊤)
    {B_T : Set Ω} (hB_T : MeasurableSet B_T) {T : Set ℝ} (hT : MeasurableSet T)
    (hT_fin : volume T < ⊤)
    (P : Measure Ω) (hB_fin : P (B_T ∩ B_U) < ⊤) :
    AEStronglyMeasurable (fun z : Ω × ℝ × ℝ ↦ lctFreqTimeKernel A B_U U B_T T z.1 z.2.1 z.2.2)
      (P.prod (volume.prod volume)) ∧
    Integrable (fun z : Ω × ℝ × ℝ ↦
        Complex.normSq (lctFreqTimeKernel A B_U U B_T T z.1 z.2.1 z.2.2))
      (P.prod (volume.prod volume)) := by
  let K : ℝ × ℝ → ℂ := fun p ↦
    ∫ u in U, MeasureTheory.lctKernel1D A p.2 u * MeasureTheory.lctKernel1D A⁻¹ u p.1
  have hK_cont : Continuous K := continuous_integral_lctKernel1D_mul_inv hb hU_fin
  have hasm : AEStronglyMeasurable
      (fun z : Ω × ℝ × ℝ ↦ lctFreqTimeKernel A B_U U B_T T z.1 z.2.1 z.2.2)
      (P.prod (volume.prod volume)) := by
    have h1 : AEStronglyMeasurable
        (fun z : Ω × ℝ × ℝ ↦ (T ×ˢ B_T).indicator (1 : ℝ × Ω → ℂ) (z.2.2, z.1))
        (P.prod (volume.prod volume)) :=
      ((measurable_one.indicator (hT.prod hB_T)).comp
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun z : Ω × ℝ × ℝ ↦ B_U.indicator (1 : Ω → ℂ) z.1)
        (P.prod (volume.prod volume)) :=
      ((measurable_one.indicator hB_U).comp measurable_fst).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun z : Ω × ℝ × ℝ ↦ K z.2)
        (P.prod (volume.prod volume)) :=
      (hK_cont.measurable.comp measurable_snd).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  have hasm_normSq : AEStronglyMeasurable
      (fun z : Ω × ℝ × ℝ ↦ Complex.normSq (lctFreqTimeKernel A B_U U B_T T z.1 z.2.1 z.2.2))
      (P.prod (volume.prod volume)) :=
    (Complex.continuous_normSq.measurable.comp_aemeasurable
      hasm.aemeasurable).aestronglyMeasurable
  have h_eta_int : ∀ η : Ω, Integrable
      (fun p : ℝ × ℝ ↦ Complex.normSq (lctFreqTimeKernel A B_U U B_T T η p.1 p.2))
      (volume.prod volume) := fun η ↦ by
    have hnorm_fac : (fun p : ℝ × ℝ ↦
        Complex.normSq (lctFreqTimeKernel A B_U U B_T T η p.1 p.2)) =
        fun p : ℝ × ℝ ↦ (B_T ∩ B_U).indicator (1 : Ω → ℝ) η *
          (T.indicator (1 : ℝ → ℝ) p.2 * Complex.normSq (K p)) := by
      ext p
      dsimp only [lctFreqTimeKernel, K]
      rw [Complex.normSq_mul, Complex.normSq_mul]
      by_cases hxT : p.2 ∈ T <;> by_cases hηT : η ∈ B_T <;> by_cases hηU : η ∈ B_U <;>
        simp [Set.mem_prod, Set.mem_inter_iff, hxT, hηT, hηU]
    rw [hnorm_fac]
    exact (integrable_indicator_normSq_kernel_prod hb hU hU_fin hT hT_fin).const_mul _
  refine ⟨hasm, ?_⟩
  rw [integrable_prod_iff hasm_normSq]
  refine ⟨.of_forall h_eta_int, ?_⟩
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]
  have h_iter :
      (fun η : Ω ↦ ∫ p : ℝ × ℝ,
        Complex.normSq (lctFreqTimeKernel A B_U U B_T T η p.1 p.2) ∂(volume.prod volume)) =
      fun η : Ω ↦ (B_T ∩ B_U).indicator (1 : Ω → ℝ) η *
        ((volume.real U * volume.real T) / (2 * Real.pi * |A 0 1|)) := by
    ext η
    rw [integral_prod _ (h_eta_int η)]
    exact fiber_hilbertSchmidtNormSq_lctFreqTimeKernel hb hU hU_fin hT hT_fin η
  rw [h_iter]
  exact ((integrableOn_const (hs := hB_fin.ne)).integrable_indicator (hB_T.inter hB_U)).mul_const _

/-- Operator-norm bound
`‖\tau_{B_U \times U} \tau_{B_T \times T}‖ ^ 2 ≤ (|U| |T| P(B_T ∩ B_U)) / (2π |b|)`
(eq. `\label{th3}`). -/
theorem opNorm_sq_lctFreqLimiting_comp_timeLimiting
    (P : Measure Ω) [SigmaFinite P] {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_U : Set Ω} (hB_U : MeasurableSet B_U) {U : Set ℝ} (hU : MeasurableSet U)
    (hU_fin : volume U < ⊤)
    {B_T : Set Ω} (hB_T : MeasurableSet B_T) {T : Set ℝ} (hT : MeasurableSet T)
    (hT_fin : volume T < ⊤)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U)) :
    ‖(lctFreqLimitingOp P A hB_U hU).comp (timeLimitingOp P hB_T hT)‖ ^ 2 ≤
      (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|) := by
  let Q := (lctFreqLimitingOp P A hB_U hU).comp (timeLimitingOp P hB_T hT)
  rcases hB_ge with hB_zero | hB_one
  · have hP_zero : P (B_T ∩ B_U) = 0 := by
      have h := (ENNReal.toReal_eq_zero_iff (P (B_T ∩ B_U))).mp hB_zero
      exact h.resolve_right hB_fin.ne
    have hQ_zero : Q = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
      have hae_B : ∀ᵐ η ∂P, η ∉ B_T ∩ B_U := by
        rw [ae_iff]
        simp only [not_not]
        exact hP_zero
      have hae_p : ∀ᵐ p : ℝ × Ω ∂(volume.prod P), p.2 ∉ B_T ∩ B_U :=
        Measure.quasiMeasurePreserving_snd.ae hae_B
      filter_upwards [lctFreqLimiting_comp_timeLimiting_apply_ae P hb hB_U hU hU_fin
          hB_T hT hT_fin f, hae_p,
        Lp.coeFn_zero (α := ℝ × Ω) ℂ 2 (volume.prod P)] with p hp hη h0
      rw [hp, zero_apply, h0]
      have hint0 :
          (∫ x : ℝ, lctFreqTimeKernel A B_U U B_T T p.2 p.1 x * f (x, p.2) ∂volume) = 0 := by
        have hfun0 : (fun x : ℝ ↦ lctFreqTimeKernel A B_U U B_T T p.2 p.1 x * f (x, p.2)) =
            fun _ ↦ 0 := by
          ext x
          dsimp only [lctFreqTimeKernel]
          by_cases h1 : p.2 ∈ B_T <;> by_cases h2 : p.2 ∈ B_U
          · exact absurd ⟨h1, h2⟩ hη
          · simp [h2]
          · simp [Set.mem_prod, h1]
          · simp [Set.mem_prod, h1]
        rw [hfun0, integral_zero]
      exact hint0
    simp [Q, hQ_zero, hB_zero]
  · obtain ⟨hq_meas, hq_int⟩ :=
      lctFreqTimeKernel_integrable hb hB_U hU hU_fin hB_T hT hT_fin P hB_fin
    have hHS_eq := hilbertSchmidtNormSq_lctFreqLimiting_comp_timeLimiting
      P hb hB_U hU hU_fin hB_T hT hT_fin
    have h_essSup : ∀ᵐ η ∂P,
        (∫ t : ℝ, ∫ x : ℝ,
          Complex.normSq (lctFreqTimeKernel A B_U U B_T T η t x) ∂volume ∂volume) ≤
          hilbertSchmidtNormSq P (lctFreqTimeKernel A B_U U B_T T) := by
      refine .of_forall fun η ↦ ?_
      rw [fiber_hilbertSchmidtNormSq_lctFreqTimeKernel hb hU hU_fin hT hT_fin η, hHS_eq]
      have hnonneg : 0 ≤ (volume.real U * volume.real T) / (2 * Real.pi * |A 0 1|) := by
        positivity
      have hind_le : (B_T ∩ B_U).indicator (1 : Ω → ℝ) η ≤ P.real (B_T ∩ B_U) := by
        by_cases hη : η ∈ B_T ∩ B_U
        · simpa [hη] using hB_one
        · simp [hη, Measure.real]
      calc (B_T ∩ B_U).indicator (1 : Ω → ℝ) η *
              ((volume.real U * volume.real T) / (2 * Real.pi * |A 0 1|))
          ≤ P.real (B_T ∩ B_U) *
              ((volume.real U * volume.real T) / (2 * Real.pi * |A 0 1|)) :=
            mul_le_mul_of_nonneg_right hind_le hnonneg
        _ = (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|) := by
            ring
    calc ‖Q‖ ^ 2
        ≤ hilbertSchmidtNormSq P (lctFreqTimeKernel A B_U U B_T T) :=
          opNorm_sq_le_hilbertSchmidtNormSq P Q (lctFreqTimeKernel A B_U U B_T T)
            hq_meas hq_int
            (lctFreqLimiting_comp_timeLimiting_apply_ae P hb hB_U hU hU_fin hB_T hT hT_fin)
            h_essSup
      _ = (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|) :=
          hHS_eq

end CompositionBound

/-! ### Concentration definitions and Donoho–Stark uncertainty principles (Section 4) -/

section DonohoStark

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random signal `f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)` is `ε_T`-concentrated on `T ×ˢ B_T`
if there exists a time-limited signal `f₁` on `T ×ˢ B_T` within `L²` distance `ε_T` of `f`
(Definition 6). -/
@[expose]
def IsTimeConcentrated (P : Measure Ω) (B_T : Set Ω) (T : Set ℝ) (ε_T : ℝ)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) : Prop :=
  ∃ f₁ : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P), IsTimeLimited P B_T T f₁ ∧ ‖f - f₁‖ ≤ ε_T

/-- A random signal `f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)` is `ε_U`-concentrated on `U ×ˢ B_U`
in the `A`-LCT domain if there exists a signal `f₂` supported on `U ×ˢ B_U` within `L²` distance
`ε_U` of `randomLCTLIE P A f` (Definition 6). -/
@[expose]
def IsLCTFreqConcentrated (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    (B_U : Set Ω) (U : Set ℝ) (ε_U : ℝ)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) : Prop :=
  ∃ f₂ : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P),
    IsTimeLimited P B_U U f₂ ∧ ‖randomLCTLIE P A f - f₂‖ ≤ ε_U

private lemma norm_sub_timeLimitingOp_le_self (P : Measure Ω) {B_T : Set Ω} {T : Set ℝ}
    (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    (g : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ‖g - timeLimitingOp P hB_T hT g‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
  have hae : ∀ᵐ p : ℝ × Ω ∂volume.prod P,
      ‖(g - timeLimitingOp P hB_T hT g) p‖ ≤ ‖g p‖ := by
    filter_upwards [Lp.coeFn_sub g (timeLimitingOp P hB_T hT g),
      timeLimitingOp_apply_ae P hB_T hT g] with p hsub hop
    rw [hsub, Pi.sub_apply, hop]
    by_cases hp : p ∈ T ×ˢ B_T <;> simp [hp]
  exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae

private lemma norm_sub_timeLimitingOp_le_of_isTimeConcentrated (P : Measure Ω)
    {B_T : Set Ω} {T : Set ℝ} (hB_T : MeasurableSet B_T) (hT : MeasurableSet T)
    {ε_T : ℝ} {f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)}
    (hf : IsTimeConcentrated P B_T T ε_T f) :
    ‖f - timeLimitingOp P hB_T hT f‖ ≤ ε_T := by
  obtain ⟨f₁, hf₁_lim, hf₁_norm⟩ := hf
  have hf₁_fix : timeLimitingOp P hB_T hT f₁ = f₁ :=
    (isTimeLimited_iff_timeLimitingOp_eq P hB_T hT f₁).mp hf₁_lim
  have hsplit : f - timeLimitingOp P hB_T hT f =
      (f - f₁) - timeLimitingOp P hB_T hT (f - f₁) := by
    rw [map_sub, hf₁_fix]
    abel
  rw [hsplit]
  exact (norm_sub_timeLimitingOp_le_self P hB_T hT (f - f₁)).trans hf₁_norm

private lemma norm_sub_lctFreqLimitingOp_le_of_isLCTFreqConcentrated (P : Measure Ω) [SigmaFinite P]
    {A : SL(2, ℝ)} {B_U : Set Ω} {U : Set ℝ} (hB_U : MeasurableSet B_U) (hU : MeasurableSet U)
    {ε_U : ℝ} {f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)}
    (hf : IsLCTFreqConcentrated P A B_U U ε_U f) :
    ‖f - lctFreqLimitingOp P A hB_U hU f‖ ≤ ε_U := by
  have hiso : ‖f - lctFreqLimitingOp P A hB_U hU f‖ =
      ‖randomLCTLIE P A f - timeLimitingOp P hB_U hU (randomLCTLIE P A f)‖ := by
    have hrew : f - lctFreqLimitingOp P A hB_U hU f =
        (randomLCTLIE P A).symm
          (randomLCTLIE P A f - timeLimitingOp P hB_U hU (randomLCTLIE P A f)) := by
      rw [map_sub, LinearIsometryEquiv.symm_apply_apply, lctFreqLimitingOp_apply]
    calc ‖f - lctFreqLimitingOp P A hB_U hU f‖
        = ‖(randomLCTLIE P A).symm
            (randomLCTLIE P A f - timeLimitingOp P hB_U hU (randomLCTLIE P A f))‖ :=
          congrArg (‖·‖) hrew
      _ = ‖randomLCTLIE P A f - timeLimitingOp P hB_U hU (randomLCTLIE P A f)‖ :=
          (randomLCTLIE P A).symm.norm_map
            (randomLCTLIE P A f - timeLimitingOp P hB_U hU (randomLCTLIE P A f))
  rw [hiso]
  exact norm_sub_timeLimitingOp_le_of_isTimeConcentrated P hB_U hU hf

/-- Theorem 2: Donoho–Stark uncertainty principle for random signals in the LCT
domain under the repaired regime `ε_T + ε_U ≤ 1`. -/
theorem lct_random_donoho_stark (P : Measure Ω) [SigmaFinite P]
    {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    {ε_T ε_U : ℝ} (hε : ε_T + ε_U ≤ 1)
    {f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)} (hf_norm : ‖f‖ = 1)
    (hf_T : IsTimeConcentrated P B_T T ε_T f)
    (hf_U : IsLCTFreqConcentrated P A B_U U ε_U f) :
    (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |A 0 1|) ≥
      (1 - ε_T - ε_U) ^ 2 := by
  let Q := (lctFreqLimitingOp P A hB_U hU).comp (timeLimitingOp P hB_T hT)
  have h_err : ‖f - Q f‖ ≤ ε_T + ε_U := by
    have hsplit : f - Q f =
        (f - lctFreqLimitingOp P A hB_U hU f) +
          lctFreqLimitingOp P A hB_U hU (f - timeLimitingOp P hB_T hT f) := by
      dsimp only [Q]
      rw [ContinuousLinearMap.comp_apply, map_sub]
      abel
    have h1 := norm_sub_lctFreqLimitingOp_le_of_isLCTFreqConcentrated P hB_U hU hf_U
    have h2 : ‖lctFreqLimitingOp P A hB_U hU (f - timeLimitingOp P hB_T hT f)‖ ≤ ε_T := by
      calc ‖lctFreqLimitingOp P A hB_U hU (f - timeLimitingOp P hB_T hT f)‖
          ≤ ‖lctFreqLimitingOp P A hB_U hU‖ * ‖f - timeLimitingOp P hB_T hT f‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ε_T :=
            mul_le_mul (norm_lctFreqLimitingOp_le_one P A hB_U hU)
              (norm_sub_timeLimitingOp_le_of_isTimeConcentrated P hB_T hT hf_T)
              (norm_nonneg _) zero_le_one
        _ = ε_T := one_mul _
    calc ‖f - Q f‖
        ≤ ‖f - lctFreqLimitingOp P A hB_U hU f‖ +
            ‖lctFreqLimitingOp P A hB_U hU (f - timeLimitingOp P hB_T hT f)‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ ≤ ε_U + ε_T := add_le_add h1 h2
      _ = ε_T + ε_U := add_comm _ _
  have h_rev : 1 - ‖Q f‖ ≤ ‖f - Q f‖ := by
    rw [← hf_norm]
    exact norm_sub_norm_le f (Q f)
  have hQf_le : ‖Q f‖ ≤ ‖Q‖ := by
    calc ‖Q f‖ ≤ ‖Q‖ * ‖f‖ := ContinuousLinearMap.le_opNorm Q f
      _ = ‖Q‖ := by rw [hf_norm, mul_one]
  have h_lower : 1 - ε_T - ε_U ≤ ‖Q‖ := by linarith
  have h_nonneg : 0 ≤ 1 - ε_T - ε_U := by linarith
  have h_sq : (1 - ε_T - ε_U) ^ 2 ≤ ‖Q‖ ^ 2 := by
    nlinarith [norm_nonneg Q]
  exact h_sq.trans
    (opNorm_sq_lctFreqLimiting_comp_timeLimiting
      P hb hB_U hU hU_fin hB_T hT hT_fin hB_fin hB_ge)

/-- Corollary 3: Donoho–Stark uncertainty principle for random signals in the fractional Fourier
transform domain (`A = rotation α`, `sin α ≠ 0`). -/
theorem frft_random_donoho_stark (P : Measure Ω) [SigmaFinite P]
    {α : ℝ} (hα : Real.sin α ≠ 0)
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    {ε_T ε_U : ℝ} (hε : ε_T + ε_U ≤ 1)
    {f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)} (hf_norm : ‖f‖ = 1)
    (hf_T : IsTimeConcentrated P B_T T ε_T f)
    (hf_U : IsLCTFreqConcentrated P (Matrix.SpecialLinearGroup.rotation α) B_U U ε_U f) :
    (volume.real U * volume.real T * P.real (B_T ∩ B_U)) / (2 * Real.pi * |Real.sin α|) ≥
      (1 - ε_T - ε_U) ^ 2 := by
  have hb : (Matrix.SpecialLinearGroup.rotation α) 0 1 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_rotation] using hα
  have h := lct_random_donoho_stark P hb hB_T hB_U hB_fin hB_ge hT hU hT_fin hU_fin hε
    hf_norm hf_T hf_U
  simpa [Matrix.SpecialLinearGroup.coe_rotation] using h

/-- Corollary 4: Donoho–Stark uncertainty principle for random signals in the
Fourier transform domain (`A = fourierMatrix`). -/
theorem fourier_random_donoho_stark (P : Measure Ω) [SigmaFinite P]
    {B_T B_U : Set Ω} (hB_T : MeasurableSet B_T) (hB_U : MeasurableSet B_U)
    (hB_fin : P (B_T ∩ B_U) < ⊤)
    (hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U))
    {T U : Set ℝ} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hT_fin : volume T < ⊤) (hU_fin : volume U < ⊤)
    {ε_T ε_U : ℝ} (hε : ε_T + ε_U ≤ 1)
    {f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)} (hf_norm : ‖f‖ = 1)
    (hf_T : IsTimeConcentrated P B_T T ε_T f)
    (hf_U : IsLCTFreqConcentrated P Matrix.SpecialLinearGroup.fourierMatrix B_U U ε_U f) :
    ((volume.real U * volume.real T) / (2 * Real.pi)) * P.real (B_T ∩ B_U) ≥
      (1 - ε_T - ε_U) ^ 2 := by
  have hb : Matrix.SpecialLinearGroup.fourierMatrix 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have h := lct_random_donoho_stark P hb hB_T hB_U hB_fin hB_ge hT hU hT_fin hU_fin hε
    hf_norm hf_T hf_U
  rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, abs_one, mul_one,
    mul_div_right_comm] at h
  exact h

/-- Counterexample showing that Theorem 2 fails without `ε_T + ε_U ≤ 1`: for
`ε_T = 1`, `ε_U = 1`, `T = ∅`, `U = ∅`, and any unit-norm signal `f`, both concentration bounds
hold while the left-hand side is `0 < 1 = (1 - 1 - 1) ^ 2`. -/
theorem lct_random_donoho_stark_counterexample_of_large_eps
    (P : Measure Ω) [IsProbabilityMeasure P] (A : SL(2, ℝ)) (B_T B_U : Set Ω) :
    ∃ f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P),
      ‖f‖ = 1 ∧
      IsTimeConcentrated P B_T ∅ 1 f ∧
      IsLCTFreqConcentrated P A B_U ∅ 1 f ∧
      (volume.real (∅ : Set ℝ) * volume.real (∅ : Set ℝ) * P.real (B_T ∩ B_U)) /
        (2 * Real.pi * |A 0 1|) < (1 - 1 - 1 : ℝ) ^ 2 := by
  let u : Lp (α := ℝ) ℂ 2 volume :=
    indicatorConstLp (α := ℝ) 2 (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1))
      (by simp) (1 : ℂ)
  let v : Lp (α := Ω) ℂ 2 P :=
    indicatorConstLp (α := Ω) 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℂ)
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [Measure.real]
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [Measure.real]
  have hnorm : ‖prodLp P u v‖ = 1 := by
    have hsq : ‖prodLp P u v‖ ^ 2 = 1 := by
      rw [norm_prodLp_sq, hu_sq, hv_sq, mul_one]
    nlinarith [norm_nonneg (prodLp P u v)]
  refine ⟨prodLp P u v, hnorm, ?_, ?_, ?_⟩
  · refine ⟨0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero (α := ℝ × Ω) ℂ 2 (volume.prod P)] with p hp _
      exact hp
    · rw [sub_zero, hnorm]
  · refine ⟨0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero (α := ℝ × Ω) ℂ 2 (volume.prod P)] with p hp _
      exact hp
    · rw [sub_zero, norm_randomLCTLIE, hnorm]
  · norm_num

end DonohoStark

end Papers.arxiv_2606_06549

end
