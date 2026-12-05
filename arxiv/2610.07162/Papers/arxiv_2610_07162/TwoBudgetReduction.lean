module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2610_07162.Defs
public import Papers.arxiv_2610_07162.DualGeometry
public import Papers.arxiv_2610_07162.TwoBudgetSet

/-!
# Two-Budget OT--$\phi$ Ambiguity Set Properties and Exact Empirical Reduction

Entropy-function calculus, single-budget specializations, and exact empirical outer-reweighting /
inner-transport reduction of `arXiv:2610.07162v1` under standard Lean axioms.
Source discrepancies: None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_07162
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section EntropyFunctionAPI
private def extEntropy (ϕ : ℝ → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ := if 0 ≤ u then ϕ u else ⊤
private lemma lowerSemicontinuous_extEntropy {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ) :
    LowerSemicontinuous (extEntropy ϕ) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y; rw [isOpen_iff_eventually]
  intro u hu; simp only [mem_preimage, mem_Ioi] at hu; have hy : y < ⊤ := hu.trans_le le_top
  by_cases hu0 : 0 ≤ u
  · filter_upwards [eventually_nhdsWithin_iff.mp
      (hϕ.lscOn u hu0 y (by simpa [extEntropy, hu0] using hu))] with v hv
    by_cases hv0 : 0 ≤ v; · simpa [extEntropy, hv0] using hv hv0
    · simpa [extEntropy, hv0] using hy
  · filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds (not_le.mp hu0)] with v hv
    have hv0 : ¬ 0 ≤ v := not_le.mpr hv; simpa [extEntropy, hv0] using hy
private lemma phiDivergence_of_ac {α : Type*} [MeasurableSpace α] (ϕ : ℝ → ℝ≥0∞)
    {π' π : Measure α} (h : π' ≪ π) :
    phiDivergence ϕ π' π = ∫⁻ z, ϕ (π'.rnDeriv π z).toReal ∂π := by
  classical simp [phiDivergence_def, h]
private lemma ac_of_phiDivergence_ne_top {α : Type*} [MeasurableSpace α] {ϕ : ℝ → ℝ≥0∞}
    {π' π : Measure α} (h : phiDivergence ϕ π' π ≠ ⊤) : π' ≪ π := by
  classical by_contra hnac; simp [phiDivergence_def, hnac] at h
/-- Composition of an entropy function $\phi$ with a nonnegative measurable map is measurable. -/
theorem measurable_of_isEntropyFunction {α : Type*} [MeasurableSpace α] {ϕ : ℝ → ℝ≥0∞}
    (hϕ : IsEntropyFunction ϕ) {g : α → ℝ} (hg : Measurable g) (hg_nonneg : ∀ z, 0 ≤ g z) :
    Measurable (fun z ↦ ϕ (g z)) :=
  (funext fun z ↦ by simp [extEntropy, hg_nonneg z] : (fun z ↦ ϕ (g z)) = extEntropy ϕ ∘ g) ▸
    (lowerSemicontinuous_extEntropy hϕ).measurable.comp hg
private lemma measurable_phi_rnDeriv {α : Type*} [MeasurableSpace α] {ϕ : ℝ → ℝ≥0∞}
    (hϕ : IsEntropyFunction ϕ) (π' π : Measure α) :
    Measurable (fun z ↦ ϕ (π'.rnDeriv π z).toReal) :=
  measurable_of_isEntropyFunction hϕ (Measure.measurable_rnDeriv π' π).ennreal_toReal
    fun _ ↦ ENNReal.toReal_nonneg
/-- For any $\sigma$-finite measure $\pi$ and entropy function $\phi$, $D_\phi(\pi \| \pi) = 0$. -/
theorem phiDivergence_self {α : Type*} [MeasurableSpace α] {ϕ : ℝ → ℝ≥0∞}
    (hϕ : IsEntropyFunction ϕ) (π : Measure α) [SigmaFinite π] : phiDivergence ϕ π π = 0 := by
  rw [phiDivergence_of_ac ϕ Measure.AbsolutelyContinuous.rfl, lintegral_congr_ae (g := fun _ ↦ 0)
    ((Measure.rnDeriv_self π).mono fun z hz ↦ by simp [hz, hϕ.map_one]), lintegral_const, zero_mul]
/-- Finite convex-combination Jensen inequality for an entropy function. -/
theorem IsEntropyFunction.map_sum_le {ι : Type*} {ϕ : ℝ → ℝ≥0∞} (hϕ : IsEntropyFunction ϕ)
    (s : Finset ι) {c a : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hsum : ∑ i ∈ s, c i = 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ϕ (∑ i ∈ s, c i * a i) ≤ ∑ i ∈ s, ENNReal.ofReal (c i) * ϕ (a i) := by
  classical induction s using Finset.induction_on generalizing c with
  | empty => simp at hsum
  | @insert i₀ t hi₀ ih =>
    rw [Finset.sum_insert hi₀] at hsum ⊢; rw [Finset.sum_insert hi₀]
    have hct : ∀ i ∈ t, 0 ≤ c i := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rcases eq_or_lt_of_le (Finset.sum_nonneg hct) with hS0 | hS
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [(Finset.sum_eq_zero_iff_of_nonneg hct).mp hS0.symm i hi], add_zero,
        show c i₀ = 1 by linarith, one_mul, ENNReal.ofReal_one, one_mul]; exact le_self_add
    · have hc' : ∀ i ∈ t, 0 ≤ c i / ∑ j ∈ t, c j := fun i hi ↦ div_nonneg (hct i hi) hS.le
      have hs' : ∑ i ∈ t, c i / ∑ j ∈ t, c j = 1 := by rw [← Finset.sum_div, div_self hS.ne']
      rw [show ∑ i ∈ t, c i * a i = (∑ j ∈ t, c j) * ∑ i ∈ t, (c i / ∑ j ∈ t, c j) * a i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← mul_assoc, mul_div_cancel₀ _ hS.ne']]
      refine (hϕ.convexOn (ha i₀ (Finset.mem_insert_self i₀ t))
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc' i hi) (hat i hi))
        (hc i₀ (Finset.mem_insert_self i₀ t)) hS.le hsum).trans
        ((add_le_add le_rfl (mul_le_mul' le_rfl (ih hc' hs' hat))).trans_eq ?_)
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hS.le, mul_div_cancel₀ _ hS.ne']
/-- **Probability Jensen inequality for entropy functions.** -/
theorem IsEntropyFunction.jensen_integral {α : Type*} [MeasurableSpace α] {ϕ : ℝ → ℝ≥0∞}
    (hϕ : IsEntropyFunction ϕ) {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Integrable f ν) (hf_nonneg : ∀ᵐ x ∂ν, 0 ≤ f x) :
    ϕ (∫ x, f x ∂ν) ≤ ∫⁻ x, ϕ (f x) ∂ν := by
  by_cases htop : (∫⁻ x, ϕ (f x) ∂ν) = ⊤; · exact htop ▸ le_top
  let E : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ϕ p.1 ≤ ENNReal.ofReal p.2}
  have hE_conv : Convex ℝ E := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁, hϕ₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂, hϕ₂⟩ a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂),
      add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂),
      (hϕ.convexOn hx₁ hx₂ ha hb hab).trans ((add_le_add (mul_le_mul' le_rfl hϕ₁)
        (mul_le_mul' le_rfl hϕ₂)).trans_eq ?_)⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; rw [← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)]
  have hE_cl : IsClosed E := by
    have hpre := ((lowerSemicontinuousOn_iff_isClosed_epigraph isClosed_Ici).mp hϕ.lscOn).preimage
      (continuous_fst.prodMk (ENNReal.continuous_ofReal.comp continuous_snd))
    convert hpre.inter ((isClosed_Ici (a := (0 : ℝ))).preimage continuous_snd) using 1
    ext ⟨_, _⟩; simp [E]; tauto
  have hϕf_ae : AEMeasurable (fun x ↦ ϕ (f x)) ν :=
    ((lowerSemicontinuous_extEntropy hϕ).measurable.comp_aemeasurable hf.aemeasurable).congr
      (hf_nonneg.mono fun x hx ↦ by simp [extEntropy, hx])
  have hae_lt : ∀ᵐ x ∂ν, ϕ (f x) < ⊤ := ae_lt_top' hϕf_ae htop
  let g : α → ℝ := fun x ↦ (ϕ (f x)).toReal
  have hg_int : Integrable g ν := ⟨hϕf_ae.ennreal_toReal.aestronglyMeasurable, by
    rw [hasFiniteIntegral_def, lintegral_congr_ae (g := fun x ↦ ϕ (f x)) (hae_lt.mono fun _ hx ↦ by
      dsimp [g]; rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne])]
    exact Ne.lt_top htop⟩
  have hmem := hE_conv.integral_mem hE_cl (hf_nonneg.and hae_lt |>.mono fun _ ⟨hfx, hlt⟩ ↦
    ⟨hfx, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hlt.ne).ge⟩) (hf.prodMk hg_int)
  rw [integral_pair hf hg_int] at hmem; refine hmem.2.2.trans_eq ?_
  exact (ofReal_integral_eq_lintegral_ofReal hg_int
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg)).trans
    (lintegral_congr_ae (hae_lt.mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne))
/-- Pointwise-nonnegative specialization of `IsEntropyFunction.jensen_integral`. -/
theorem phi_integral_le_lintegral {α : Type*} [MeasurableSpace α] {ϕ : ℝ → ℝ≥0∞}
    (hϕ : IsEntropyFunction ϕ) {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Integrable f ν) (hf_nonneg : ∀ x, 0 ≤ f x) : ϕ (∫ x, f x ∂ν) ≤ ∫⁻ x, ϕ (f x) ∂ν :=
  hϕ.jensen_integral hf (.of_forall hf_nonneg)
end EntropyFunctionAPI

section LocallyRegularEntropyAPI
variable {ϕ : ℝ → ℝ≥0∞}
/-- Vanishing first derivative at $1$ of the real branch of a locally regular entropy function. -/
theorem deriv_one_of_isLocallyRegularEntropy (hreg : IsLocallyRegularEntropy ϕ) :
    deriv (fun u : ℝ ↦ (ϕ u).toReal) 1 = 0 :=
  IsLocalMin.deriv_eq_zero (.of_forall fun _ ↦ by simp [hreg.isEntropy.map_one])
/-- **Local quadratic sandwich bounds near $1$.** -/
theorem local_quadratic_bounds_of_isLocallyRegularEntropy (hreg : IsLocallyRegularEntropy ϕ)
    {ζ : ℝ} (hζ : 0 < ζ) : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃s : ℝ⦄, |s| ≤ δ → ϕ (1 + s) ≠ ⊤ ∧
      (entropySecondDerivAtOne ϕ / 2 - ζ) * s ^ 2 ≤ (ϕ (1 + s)).toReal ∧
      (ϕ (1 + s)).toReal ≤ (entropySecondDerivAtOne ϕ / 2 + ζ) * s ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ (ϕ u).toReal; let c₂ : ℝ := entropySecondDerivAtOne ϕ
  obtain ⟨U, hU_open, h1U, _, hU_fin, hf_c2⟩ := hreg.c2_near_one
  have hf1 := (contDiffOn_succ_iff_deriv_of_isOpen hU_open).mp
    (show ContDiffOn ℝ (1 + 1) f U from hf_c2)
  have hf2 := (contDiffOn_succ_iff_deriv_of_isOpen hU_open).mp
    (show ContDiffOn ℝ (0 + 1) (deriv f) U from hf1.2.2)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open 1 h1U
  obtain ⟨r₁, hr₁_pos, hr₁_bd⟩ := Metric.continuousAt_iff.mp
    (hf2.2.2.continuousOn.continuousAt (hU_open.mem_nhds h1U)) ζ hζ
  let δ : ℝ := min (1 / 2) (min r₀ r₁ / 2); have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, ⟨hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩, fun s hs ↦ ?_⟩
  have h2δ : 2 * δ ≤ min r₀ r₁ := by linarith [min_le_right (1 / 2) (min r₀ r₁ / 2)]
  let B : Set ℝ := Metric.closedBall 1 |s|
  have h1B : (1 : ℝ) ∈ B := Metric.mem_closedBall_self (abs_nonneg s)
  have hsB : 1 + s ∈ B := by simp [B, Metric.mem_closedBall, dist_eq_norm]
  have hB_U : ∀ u ∈ B, u ∈ U := fun u hu ↦ hr₀_sub (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hu).trans_lt (by linarith [min_le_left r₀ r₁])))
  have hB_ddf : ∀ u ∈ B, ‖deriv (deriv f) u - c₂‖ ≤ ζ := fun u hu ↦
    (hr₁_bd ((Metric.mem_closedBall.mp hu).trans_lt (by linarith [min_le_right r₀ r₁]))).le
  let g : ℝ → ℝ := fun u ↦ f u - (c₂ / 2) * (u - 1) ^ 2; let g' := fun u ↦ deriv f u - c₂ * (u - 1)
  have hg_d : ∀ u ∈ B, HasDerivWithinAt g (g' u) B u := fun u hu ↦
    ((hf1.1.differentiableAt (hU_open.mem_nhds (hB_U u hu))).hasDerivAt.sub
      (by convert (((hasDerivAt_id' u).sub_const 1).pow 2).const_mul (c₂ / 2) using 1
          ring)).hasDerivWithinAt
  have hg'_d : ∀ u ∈ B, HasDerivWithinAt g' (deriv (deriv f) u - c₂) B u := fun u hu ↦
    ((hf2.1.differentiableAt (hU_open.mem_nhds (hB_U u hu))).hasDerivAt.sub
      (by convert ((hasDerivAt_id' u).sub_const 1).const_mul c₂ using 1; ring)).hasDerivWithinAt
  have hg'_bd : ∀ u ∈ B, ‖g' u‖ ≤ ζ * |s| := fun u hu ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg'_d hB_ddf
      (convex_closedBall 1 |s|) h1B hu
    rw [show g' 1 = 0 by simp [g', f, deriv_one_of_isLocallyRegularEntropy hreg], sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa [B, Metric.mem_closedBall, Real.dist_eq] using hu) hζ.le)
  have hrem := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg'_bd
    (convex_closedBall 1 |s|) h1B hsB
  rw [show g 1 = 0 by simp [g, f, hreg.isEntropy.map_one], sub_zero,
    show g (1 + s) = f (1 + s) - (c₂ / 2) * s ^ 2 by simp [g], add_sub_cancel_left,
    Real.norm_eq_abs, Real.norm_eq_abs,
    show ζ * |s| * |s| = ζ * s ^ 2 by rw [mul_assoc, ← sq, sq_abs]] at hrem
  exact ⟨hU_fin _ (hB_U _ hsB), by linarith [(abs_le.mp hrem).1], by linarith [(abs_le.mp hrem).2]⟩
/-- **Uniform positivity away from $1$.** -/
theorem pos_away_from_one_of_isLocallyRegularEntropy (hreg : IsLocallyRegularEntropy ϕ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m > (0 : ℝ), ∀ ⦃u : ℝ⦄, 0 ≤ u → δ ≤ |u - 1| → ENNReal.ofReal m ≤ ϕ u := by
  let c₂ : ℝ := entropySecondDerivAtOne ϕ; have hc₂ : 0 < c₂ := hreg.secondDeriv_pos
  obtain ⟨δ_q, hδ_q, hquad⟩ :=
    local_quadratic_bounds_of_isLocallyRegularEntropy hreg (show 0 < c₂ / 4 by positivity)
  let η : ℝ := min (δ / 2) δ_q; have hη_pos : 0 < η := lt_min (by linarith [hδ.1]) hδ_q.1
  refine ⟨(c₂ / 4) * η ^ 2, by positivity, fun u hu hdu ↦ ?_⟩
  have hdu_pos : 0 < |u - 1| := hδ.1.trans_le hdu
  let θ : ℝ := η / |u - 1|; have hθ_pos : 0 < θ := div_pos hη_pos hdu_pos
  have hθ_le : θ ≤ 1 := (div_le_one hdu_pos).mpr
    (((min_le_left _ _).trans_lt (by linarith [hδ.1])).le.trans hdu)
  let s : ℝ := θ * (u - 1)
  have hs_abs : |s| = η := by rw [abs_mul, abs_of_pos hθ_pos, div_mul_cancel₀ _ hdu_pos.ne']
  obtain ⟨hfin_v, hlow_v, -⟩ := hquad (s := s) (hs_abs.le.trans (min_le_right _ _))
  have hm_le : (c₂ / 4) * η ^ 2 ≤ (ϕ (1 + s)).toReal := by
    simpa [c₂, show c₂ / 2 - c₂ / 4 = c₂ / 4 by ring, show s ^ 2 = η ^ 2 by rw [← sq_abs, hs_abs]]
      using hlow_v
  refine (ENNReal.ofReal_le_ofReal hm_le).trans ((ENNReal.ofReal_toReal hfin_v).trans_le ?_)
  rw [show 1 + s = (1 - θ) * 1 + θ * u by simp [s]; ring]
  simpa [hreg.isEntropy.map_one] using (hreg.isEntropy.convexOn zero_le_one hu
    (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)).trans
      (add_le_add le_rfl (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hθ_le)))
/-- For a locally regular entropy function $\phi$ and $u \ge 0$, $\phi(u) = 0$ implies $u = 1$. -/
theorem eq_one_of_phi_eq_zero (hreg : IsLocallyRegularEntropy ϕ) {u : ℝ} (hu : 0 ≤ u)
    (h0 : ϕ u = 0) : u = 1 := by
  by_contra hne
  obtain ⟨m, hm_pos, hm_bd⟩ := pos_away_from_one_of_isLocallyRegularEntropy hreg
    (δ := min (1 / 2) |u - 1|) ⟨lt_min (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  exact (ENNReal.ofReal_pos.mpr hm_pos).not_ge (h0 ▸ hm_bd hu (min_le_right _ _))
/-- Unique-zero characterization $\phi(u) = 0 \iff u = 1$ on $[0, \infty)$. -/
theorem phi_eq_zero_iff_of_isLocallyRegularEntropy (hreg : IsLocallyRegularEntropy ϕ) {u : ℝ}
    (hu : 0 ≤ u) : ϕ u = 0 ↔ u = 1 :=
  ⟨eq_one_of_phi_eq_zero hreg hu, fun h ↦ h ▸ hreg.isEntropy.map_one⟩
/-- **Pointwise small-budget localization of $Q_\phi(\tau)$.** -/
theorem abs_sub_one_le_of_mem_anchorReweightSet {N : ℕ} {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hreg : IsLocallyRegularEntropy ϕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ τ₀ > (0 : ℝ), ∀ ⦃τ : ℝ⦄, τ < τ₀ →
      ∀ ⦃a : Fin N → ℝ⦄, a ∈ anchorReweightSet ϕ w τ → ∀ n : Fin N, 0 < w n → |a n - 1| ≤ δ := by
  obtain ⟨m, hm_pos, hm_bd⟩ := pos_away_from_one_of_isLocallyRegularEntropy hreg hδ
  let Spos : Finset (Fin N) := Finset.univ.filter (fun n ↦ 0 < w n)
  have ⟨n₀, hn₀⟩ : ∃ n, 0 < w n := by
    by_contra! h; linarith [hw.sum_eq_one,
      Finset.sum_eq_zero (s := Finset.univ) fun n _ ↦ le_antisymm (h n) (hw.nonneg n)]
  have hSpos : Spos.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_univ n₀, hn₀⟩⟩
  let wmin : ℝ := Spos.inf' hSpos w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff hSpos).mpr fun _ hn ↦ (Finset.mem_filter.mp hn).2
  refine ⟨wmin * m, mul_pos hwmin_pos hm_pos, fun τ hτ a ha n hwn ↦ ?_⟩; by_contra hgt
  have hle_τ : ENNReal.ofReal (wmin * m) ≤ ENNReal.ofReal τ :=
    ((ENNReal.ofReal_mul hwmin_pos.le).trans_le (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Finset.inf'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hwn⟩)))
      (hm_bd (ha.1 n) (not_le.mp hgt).le))).trans
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ n)).trans ha.2.2)
  have hτ_pos : 0 < ENNReal.ofReal τ :=
    (ENNReal.ofReal_pos.mpr (mul_pos hwmin_pos hm_pos)).trans_le hle_τ
  exact hτ.not_ge ((ENNReal.ofReal_le_ofReal_iff (ENNReal.ofReal_pos.mp hτ_pos).le).mp hle_τ)
/-- **Small-budget inclusion $Q_\phi(\tau) \subseteq A_\delta$ when $w_n > 0$ for all $n$.** -/
theorem anchorReweightSet_subset_smallReweightSet {N : ℕ} {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hw_pos : ∀ n : Fin N, 0 < w n)
    (hreg : IsLocallyRegularEntropy ϕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ τ₀ > (0 : ℝ), ∀ ⦃τ : ℝ⦄, τ < τ₀ → anchorReweightSet ϕ w τ ⊆ smallReweightSet w δ := by
  obtain ⟨τ₀, hτ₀_pos, hbd⟩ := abs_sub_one_le_of_mem_anchorReweightSet hw hreg hδ
  exact ⟨τ₀, hτ₀_pos, fun τ hτ a ha ↦ ⟨ha.1, ha.2.1, fun n ↦ hbd hτ ha n (hw_pos n)⟩⟩
private lemma lowerSemicontinuousOn_of_eqOn {s : Set ℝ} {f g : ℝ → ℝ≥0∞}
    (hg : Continuous g) (heq : Set.EqOn f g s) : LowerSemicontinuousOn f s := by
  rw [lowerSemicontinuousOn_iff]; intro x hx y hy; rw [heq hx] at hy; rw [eventually_nhdsWithin_iff]
  filter_upwards [(isOpen_lt continuous_const hg).mem_nhds hy] with z hz hzs using heq hzs ▸ hz
private lemma klEntropy_def (u : ℝ) : klEntropy u =
    if u < 0 then ⊤ else if u = 0 then 1 else ENNReal.ofReal (u * Real.log u - u + 1) := rfl
private lemma klEntropy_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    klEntropy u = ENNReal.ofReal (u * Real.log u - u + 1) := by
  rw [klEntropy_def]; split_ifs with hneg h0 <;> [linarith; simp [h0]; rfl]
/-- Kullback--Leibler entropy $\phi_{\mathrm{KL}}(u) = u \log u - u + 1$ is an entropy function. -/
theorem isEntropyFunction_klEntropy : IsEntropyFunction klEntropy where
  proper := ⟨1, zero_le_one, by rw [klEntropy_of_nonneg zero_le_one]; simp⟩
  convexOn x y a b hx hy ha hb hab := by
    rw [klEntropy_of_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)),
      klEntropy_of_nonneg hx, klEntropy_of_nonneg hy, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
        (mul_nonneg ha (by linarith [Real.self_sub_one_le_mul_log hx]))
        (mul_nonneg hb (by linarith [Real.self_sub_one_le_mul_log hy]))]
    have hlog := Real.convexOn_mul_log.2 hx hy ha hb hab
    dsimp only [smul_eq_mul] at hlog; exact ENNReal.ofReal_le_ofReal (by linarith)
  lscOn := lowerSemicontinuousOn_of_eqOn (ENNReal.continuous_ofReal.comp
    ((Real.continuous_mul_log.sub continuous_id).add continuous_const)) fun _ ↦ klEntropy_of_nonneg
  map_one := by rw [klEntropy_of_nonneg zero_le_one]; simp
/-- The second derivative of $\phi_{\mathrm{KL}}$ at $1$ equals $1$. -/
theorem entropySecondDerivAtOne_klEntropy : entropySecondDerivAtOne klEntropy = 1 := by
  let f : ℝ → ℝ := fun u ↦ (klEntropy u).toReal
  have hdf : deriv f =ᶠ[𝓝 1] Real.log :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds zero_lt_one) fun u (hu : 0 < u) ↦ by
      have hev : f =ᶠ[𝓝 u] fun v ↦ v * Real.log v - v + 1 :=
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun v (hv : 0 < v) ↦ by
          dsimp [f]; rw [klEntropy_of_nonneg hv.le, ENNReal.toReal_ofReal
            (by linarith [Real.self_sub_one_le_mul_log hv.le])]
      have hd : HasDerivAt (fun v ↦ v * Real.log v - v + 1) (Real.log u) u := by
        convert ((Real.hasDerivAt_mul_log hu.ne').sub (hasDerivAt_id' u)).add
          (hasDerivAt_const u 1) using 1; ring
      rw [hev.deriv_eq, hd.deriv]
  rw [entropySecondDerivAtOne_def, hdf.deriv_eq, (Real.hasDerivAt_log one_ne_zero).deriv, inv_one]
/-- Kullback--Leibler entropy $\phi_{\mathrm{KL}}$ is a locally regular entropy function. -/
theorem isLocallyRegularEntropy_klEntropy : IsLocallyRegularEntropy klEntropy where
  isEntropy := isEntropyFunction_klEntropy
  c2_near_one := ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, Subset.rfl,
    fun _ hu ↦ by rw [klEntropy_of_nonneg hu.le]; exact ENNReal.ofReal_ne_top,
    (((contDiffOn_id.mul (Real.contDiffOn_log.mono (t := Set.Ioi 0)
      fun _ (hu : 0 < _) ↦ hu.ne')).sub contDiffOn_id).add
        (contDiffOn_const (c := (1 : ℝ)))).congr fun u hu ↦ by
      rw [klEntropy_of_nonneg hu.le, ENNReal.toReal_ofReal
        (by linarith [Real.self_sub_one_le_mul_log hu.le])]; rfl⟩
  secondDeriv_pos := by rw [entropySecondDerivAtOne_klEntropy]; exact zero_lt_one
private lemma chiSqEntropy_def (u : ℝ) :
    chiSqEntropy u = if u < 0 then ⊤ else ENNReal.ofReal ((u - 1) ^ 2) := rfl
private lemma chiSqEntropy_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    chiSqEntropy u = ENNReal.ofReal ((u - 1) ^ 2) := by
  rw [chiSqEntropy_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd hu (not_le.mpr h)
/-- Pearson $\chi^2$ entropy $\phi_{\chi^2}(u) = (u - 1)^2$ is an entropy function. -/
theorem isEntropyFunction_chiSqEntropy : IsEntropyFunction chiSqEntropy where
  proper := ⟨1, zero_le_one, by rw [chiSqEntropy_of_nonneg zero_le_one]; simp⟩
  convexOn x y a b hx hy ha hb hab := by
    rw [chiSqEntropy_of_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)),
      chiSqEntropy_of_nonneg hx, chiSqEntropy_of_nonneg hy, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))]
    obtain rfl : b = 1 - a := by linarith
    exact ENNReal.ofReal_le_ofReal (by
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb,
        show a * (x - 1) ^ 2 + (1 - a) * (y - 1) ^ 2 - (a * x + (1 - a) * y - 1) ^ 2 =
          a * (1 - a) * (x - y) ^ 2 by ring])
  lscOn := lowerSemicontinuousOn_of_eqOn
    (ENNReal.continuous_ofReal.comp ((continuous_id.sub continuous_const).pow 2))
    fun _ ↦ chiSqEntropy_of_nonneg
  map_one := by rw [chiSqEntropy_of_nonneg zero_le_one]; simp
/-- The second derivative of $\phi_{\chi^2}$ at $1$ equals $2$. -/
theorem entropySecondDerivAtOne_chiSqEntropy : entropySecondDerivAtOne chiSqEntropy = 2 := by
  let f : ℝ → ℝ := fun u ↦ (chiSqEntropy u).toReal
  have hdf : deriv f =ᶠ[𝓝 1] (fun u : ℝ ↦ 2 * (u - 1)) :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds zero_lt_one) fun u (hu : 0 < u) ↦ by
      have hev : f =ᶠ[𝓝 u] fun v ↦ (v - 1) ^ 2 :=
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun v (hv : 0 < v) ↦ by
          simp [f, chiSqEntropy_of_nonneg hv.le, ENNReal.toReal_ofReal (sq_nonneg _)]
      have hd : HasDerivAt (fun v ↦ (v - 1) ^ 2) (2 * (u - 1)) u := by
        convert ((hasDerivAt_id' u).sub_const 1).pow 2 using 1; ring
      rw [hev.deriv_eq, hd.deriv]
  have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (u - 1)) 2 1 := by
    convert ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul 2 using 1; ring
  rw [entropySecondDerivAtOne_def, hdf.deriv_eq, hd2.deriv]
/-- Pearson $\chi^2$ entropy $\phi_{\chi^2}$ is a locally regular entropy function. -/
theorem isLocallyRegularEntropy_chiSqEntropy : IsLocallyRegularEntropy chiSqEntropy where
  isEntropy := isEntropyFunction_chiSqEntropy
  c2_near_one := ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, Subset.rfl,
    fun _ hu ↦ by rw [chiSqEntropy_of_nonneg hu.le]; exact ENNReal.ofReal_ne_top,
    ((contDiffOn_id.sub (contDiffOn_const (c := (1 : ℝ)))).pow 2).congr fun _ hu ↦ by
      simp [chiSqEntropy_of_nonneg hu.le, ENNReal.toReal_ofReal (sq_nonneg _)]⟩
  secondDeriv_pos := by rw [entropySecondDerivAtOne_chiSqEntropy]; norm_num
end LocallyRegularEntropyAPI

section CoverageAndZeroTau
variable {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ} {ϕ : ℝ → ℝ≥0∞}
  {Ξ : Set (WeightedTrajectory κ lam p)} {μ : Measure (WeightedTrajectory κ lam p)} {ε τ : ℝ}
/-- **Coverage inheritance:** `wassersteinBall p Ξ μ ε ⊆ twoBudgetBall p ϕ Ξ μ ε τ`. -/
theorem wassersteinBall_subset_twoBudgetBall (hp : 1 < p) (hϕ : IsEntropyFunction ϕ)
    (hμ : IsProbOn Ξ μ) (hε : 0 ≤ ε) :
    wassersteinBall p Ξ μ ε ⊆ twoBudgetBall p ϕ Ξ μ ε τ := by
  intro η ⟨hη, hW⟩; have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have : IsProbabilityMeasure μ := hμ.1; have : IsProbabilityMeasure η := hη.1
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hW
  obtain ⟨π, hπ_coup, heLp⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0
    ENNReal.ofReal_ne_top μ η ⟨μ.prod η, TauCeti.isCoupling_prod μ η⟩
  have hπp := isProbOn_prod_of_isCoupling hμ hη hπ_coup; have : IsProbabilityMeasure π := hπp.1
  refine ⟨hη, π, π, hπp, hπp, hπ_coup.fst_eq, hπ_coup.snd_eq,
    (phiDivergence_self hϕ π).trans_le bot_le, ?_⟩
  have key := TauCeti.eLpNorm_rpow_eq_lintegral (μ := π) hp0 ENNReal.ofReal_ne_top
    measurable_edist.aemeasurable
  rw [ENNReal.toReal_ofReal hp_pos.le] at key
  rw [← key, heLp, ← ENNReal.ofReal_rpow_of_nonneg hε hp_pos.le]
  exact ENNReal.rpow_le_rpow hW hp_pos.le
/-- **Zero-divergence specialization ($\tau = 0$).** -/
theorem twoBudgetBall_zero_tau_eq_wassersteinBall (hp : 1 < p) (hreg : IsLocallyRegularEntropy ϕ)
    (hμ : IsProbOn Ξ μ) (hε : 0 ≤ ε) :
    twoBudgetBall p ϕ Ξ μ ε 0 = wassersteinBall p Ξ μ ε := by
  refine Subset.antisymm ?_ (wassersteinBall_subset_twoBudgetBall hp hreg.isEntropy hμ hε)
  rintro η ⟨hη, π, π', hπ, hπ', hπ_fst, hπ'_snd, hdiv, htrans⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have : IsProbabilityMeasure π := hπ.1; have : IsProbabilityMeasure π' := hπ'.1
  have := Measure.haveLebesgueDecomposition_of_finiteMeasure (μ := π') (ν := π)
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hdiv
  have hac : π' ≪ π := ac_of_phiDivergence_ne_top (hdiv.trans_ne ENNReal.zero_ne_top)
  rw [phiDivergence_of_ac ϕ hac] at hdiv
  have hae_rn1 : π'.rnDeriv π =ᵐ[π] 1 := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_phi_rnDeriv hreg.isEntropy π' π)).mp hdiv,
      Measure.rnDeriv_lt_top π' π] with z hz0 hlt
    rw [← ENNReal.ofReal_toReal hlt.ne, eq_one_of_phi_eq_zero hreg ENNReal.toReal_nonneg hz0,
      ENNReal.ofReal_one, Pi.one_apply]
  have hπ'_eq : π' = π := ((Measure.withDensity_rnDeriv_eq π' π hac).symm.trans
    (withDensity_congr_ae hae_rn1)).trans withDensity_one
  rw [hπ'_eq] at hπ'_snd htrans; refine ⟨hη, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp0 ENNReal.ofReal_ne_top
    (⟨hπ_fst, hπ'_snd⟩ : TauCeti.IsCoupling π μ η)
  rw [ENNReal.toReal_ofReal hp_pos.le] at hle
  simpa only [one_div, ENNReal.rpow_rpow_inv hp_pos.ne'] using ENNReal.rpow_le_rpow
    (hle.trans (htrans.trans_eq (ENNReal.ofReal_rpow_of_nonneg hε hp_pos.le).symm))
    (one_div_nonneg.mpr hp_pos.le)
end CoverageAndZeroTau
section ExactEmpiricalReduction
variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ} {ϕ : ℝ → ℝ≥0∞}
  {Ξ : Set (WeightedTrajectory κ lam p)} {X : Fin N → WeightedTrajectory κ lam p}
  {w a : Fin N → ℝ} {L : WeightedTrajectory κ lam p → ℝ} {ε τ : ℝ}
private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert i r hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply, ih]
private lemma isProbOn_finset_sum {ι α : Type*} [Fintype ι] [MeasurableSpace α] {S : Set α}
    {u : ι → ℝ} {μ : ι → Measure α} (hu : ∀ i, 0 ≤ u i) (hsum : ∑ i, u i = 1)
    (hμS : ∀ i, IsProbOn S (μ i)) : IsProbOn S (∑ i : ι, ENNReal.ofReal (u i) • μ i) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [finset_sum_measure_apply]; simp_rw [show ∀ i, (ENNReal.ofReal (u i) • μ i) Set.univ =
      ENNReal.ofReal (u i) from fun i ↦ by rw [smul_apply, smul_eq_mul, (hμS i).1.measure_univ,
        mul_one], ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hu i, hsum, ENNReal.ofReal_one]
  · rw [finset_sum_measure_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_apply, smul_eq_mul, (hμS i).2, mul_zero]
/-- **Forward slice representation** for $\eta \in \mathcal{B}_{\varepsilon,\tau}(\mu_w)$. -/
theorem exists_slice_of_mem_twoBudgetBall {η : Measure (WeightedTrajectory κ lam p)}
    (hϕ : IsEntropyFunction ϕ) (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ)
    (hη : η ∈ twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) ε τ) :
    ∃ a ∈ anchorReweightSet ϕ w τ, ∃ ν' ∈ innerSliceFeasibleSet p Ξ X w a ε,
      η = ∑ n : Fin N, ENNReal.ofReal (w n * a n) • ν' n := by
  let E := WeightedTrajectory κ lam p; classical
  rcases hη with ⟨_, π, π', hπ, hπ', hπ_fst, hπ'_snd, hdiv, htrans⟩
  have : IsProbabilityMeasure π := hπ.1; have : IsProbabilityMeasure π' := hπ'.1
  have := Measure.haveLebesgueDecomposition_of_finiteMeasure (μ := π') (ν := π)
  have hac : π' ≪ π := ac_of_phiDivergence_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiv)
  rw [phiDivergence_of_ac ϕ hac] at hdiv
  let A : E → Set (E × E) := fun z ↦ {z} ×ˢ Set.univ; let imgX : Finset E := Finset.univ.image X
  have hA_meas : ∀ z, MeasurableSet (A z) := fun z ↦ (measurableSet_singleton z).prod .univ
  let fib : E → Finset (Fin N) := fun z ↦ Finset.univ.filter (fun n ↦ X n = z)
  have hdisjA : PairwiseDisjoint (imgX : Set E) A := fun _ _ _ _ h ↦ by simp [Function.onFun, A, h]
  have hmaps : ∀ n ∈ (Finset.univ : Finset (Fin N)), X n ∈ imgX :=
    fun n _ ↦ Finset.mem_image_of_mem X (Finset.mem_univ n)
  let SX : E → ℝ := fun z ↦ ∑ n ∈ fib z, w n; let S'X : E → ℝ := fun z ↦ (π' (A z)).toReal
  have hSX_nn : ∀ z, 0 ≤ SX z := fun _ ↦ Finset.sum_nonneg fun n _ ↦ hw.nonneg n
  have hw_fib0 : ∀ z, ¬ 0 < SX z → ∀ n ∈ fib z, w n = 0 := fun z hz ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ hw.nonneg n).mp
      (le_antisymm (not_lt.mp hz) (hSX_nn z))
  have hπ_prod : ∀ {S : Set E}, MeasurableSet S →
      π (S ×ˢ Set.univ) = MeasureTheory.finiteProbMeasure X w S := fun {S} hS ↦ by
    rw [show S ×ˢ (Set.univ : Set E) = Prod.fst ⁻¹' S by ext ⟨_, _⟩; simp,
      ← Measure.map_apply measurable_fst hS, ← Measure.fst, hπ_fst]
  have hπ_A : ∀ z : E, π (A z) = ENNReal.ofReal (SX z) := fun z ↦ by
    rw [hπ_prod (measurableSet_singleton z),
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hw.nonneg n, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases h : X n = z <;> simp [h]
  have hπ'_A_eq : ∀ z, ENNReal.ofReal (S'X z) = π' (A z) :=
    fun z ↦ ENNReal.ofReal_toReal (measure_lt_top π' (A z)).ne
  have hS'X0 : ∀ z, ¬ 0 < SX z → S'X z = 0 := fun z hz ↦ by
    simp [S'X, hac (by rw [hπ_A z, le_antisymm (not_lt.mp hz) (hSX_nn z)]; simp)]
  have hπ'_sum : π' = ∑ z ∈ imgX, π'.restrict (A z) := by
    have hπ_c : π ((imgX : Set E)ᶜ ×ˢ (Set.univ : Set E)) = 0 := by
      rw [hπ_prod imgX.measurableSet.compl,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [imgX]
    ext S hS; rw [finset_sum_measure_apply]; simp_rw [Measure.restrict_apply hS]
    rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦
        Disjoint.mono inf_le_right inf_le_right (by simp [A, hne])) fun z _ ↦ hS.inter (hA_meas z),
      show (⋃ z ∈ imgX, S ∩ A z) = S ∩ ((imgX : Set E) ×ˢ Set.univ) by ext ⟨_, _⟩; simp [A]]
    exact (measure_eq_measure_of_null_sdiff inter_subset_left
      (measure_mono_null (fun ⟨_, _⟩ hxy ↦ ⟨fun hx ↦ hxy.2 ⟨hxy.1, hx, trivial⟩, trivial⟩)
        (hac hπ_c))).symm
  let a : Fin N → ℝ := fun n ↦ if 0 < SX (X n) then S'X (X n) / SX (X n) else 1
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by
    dsimp only [a]; split_ifs with h; exacts [div_nonneg ENNReal.toReal_nonneg h.le, zero_le_one]
  have hfib_wa : ∀ z : E, (∑ n ∈ fib z, w n * a n) = S'X z := fun z ↦ by
    by_cases hz : 0 < SX z
    · rw [show (∑ n ∈ fib z, w n * a n) = SX z * (S'X z / SX z) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n hn ↦ by
          simp [a, (Finset.mem_filter.mp hn).2, hz], mul_div_cancel₀ _ hz.ne']
    · rw [hS'X0 z hz]; exact Finset.sum_eq_zero fun n hn ↦ by simp [hw_fib0 z hz n hn]
  have ha_mem : a ∈ anchorReweightSet ϕ w τ := by
    refine ⟨ha_nn, ?_, ?_⟩
    · rw [← Finset.sum_fiberwise_of_maps_to hmaps]; simp_rw [show ∀ z,
        (∑ n ∈ Finset.univ.filter (fun n ↦ X n = z), w n * a n) = S'X z from hfib_wa]
      rw [← ENNReal.toReal_sum fun z _ ↦ (measure_lt_top π' (A z)).ne]
      simpa [finset_sum_measure_apply, Measure.restrict_apply_univ] using
        (congrArg (fun μ : Measure (E × E) ↦ (μ Set.univ).toReal) hπ'_sum).symm
    · rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine (Finset.sum_le_sum (g := fun z ↦ ∫⁻ q in A z, ϕ (π'.rnDeriv π q).toReal ∂π)
        fun z _ ↦ ?_).trans ((lintegral_biUnion_finset hdisjA (fun z _ ↦ hA_meas z) _).symm.trans_le
          ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hdiv))
      change (∑ n ∈ fib z, ENNReal.ofReal (w n) * ϕ (a n)) ≤ _
      by_cases hz : 0 < SX z
      · have hc0 : ENNReal.ofReal (SX z) ≠ 0 := (ENNReal.ofReal_pos.mpr hz).ne'
        let νz : Measure (E × E) := (ENNReal.ofReal (SX z))⁻¹ • π.restrict (A z)
        have : IsProbabilityMeasure νz := ⟨by rw [smul_apply, smul_eq_mul,
          Measure.restrict_apply_univ, hπ_A z, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top]⟩
        have hj := phi_integral_le_lintegral hϕ
          ((Measure.integrableOn_toReal_rnDeriv (ν := π) (measure_ne_top π' (A z))).smul_measure
            (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hz)).ne) fun _ ↦ ENNReal.toReal_nonneg
        rw [integral_smul_measure, Measure.setIntegral_toReal_rnDeriv' hac (hA_meas z),
          measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal hz.le, smul_eq_mul,
          inv_mul_eq_div, lintegral_smul_measure, smul_eq_mul] at hj
        rw [Finset.sum_congr rfl (g := fun n ↦ ENNReal.ofReal (w n) * ϕ (S'X z / SX z))
            (fun n hn ↦ by simp [a, (Finset.mem_filter.mp hn).2, hz]),
          ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hw.nonneg n]
        exact (mul_le_mul' le_rfl hj).trans_eq
          (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul])
      · rw [Finset.sum_eq_zero fun n hn ↦ by simp [hw_fib0 z hz n hn]]; exact bot_le
  let μ'z : E → Measure E := fun z ↦ (π'.restrict (A z)).map Prod.snd
  let ν' : Fin N → Measure E := fun n ↦
    if 0 < S'X (X n) then (π' (A (X n)))⁻¹ • μ'z (X n) else Measure.dirac (X n)
  have hν'_prob : ∀ n, IsProbOn Ξ (ν' n) := fun n ↦ by
    dsimp only [ν']; split_ifs with hpos
    · have hc0 : π' (A (X n)) ≠ 0 := by rw [← hπ'_A_eq]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
      refine ⟨⟨by rw [smul_apply, smul_eq_mul, show μ'z (X n) Set.univ = π' (A (X n)) by
        simp [μ'z, Measure.map_apply measurable_snd .univ],
        ENNReal.inv_mul_cancel hc0 (measure_lt_top π' _).ne]⟩, ?_⟩
      let Sz : Set E := Prod.mk (X n) ⁻¹' toMeasurable π' (Ξ ×ˢ Ξ)ᶜ
      have hSz : MeasurableSet Sz := measurable_prodMk_left (measurableSet_toMeasurable _ _)
      have hμSz : μ'z (X n) Sz = 0 := by
        rw [Measure.map_apply measurable_snd hSz, Measure.restrict_apply (measurable_snd hSz)]
        exact measure_mono_null (t := toMeasurable π' (Ξ ×ˢ Ξ)ᶜ)
          (fun ⟨_, _⟩ ⟨hy, hx, _⟩ ↦ by cases hx; exact hy) (by rw [measure_toMeasurable, hπ'.2])
      exact nonpos_iff_eq_zero.mp ((measure_mono (s := Ξᶜ) (t := Sz) fun _ hy ↦
        subset_toMeasurable π' (Ξ ×ˢ Ξ)ᶜ fun hxy ↦ hy hxy.2).trans_eq (by simp [hμSz]))
    · exact ⟨Measure.dirac.isProbabilityMeasure, by simp [hX n]⟩
  have hfib_ν' : ∀ z : E, (∑ n ∈ fib z, ENNReal.ofReal (w n * a n) • ν' n) = μ'z z := fun z ↦ by
    by_cases hpos : 0 < S'X z
    · have hc0 : π' (A z) ≠ 0 := by rw [← hπ'_A_eq]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
      rw [show (∑ n ∈ fib z, ENNReal.ofReal (w n * a n) • ν' n) =
          (∑ n ∈ fib z, ENNReal.ofReal (w n * a n)) • ((π' (A z))⁻¹ • μ'z z) by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun n hn ↦ by
          rw [show ν' n = (π' (A z))⁻¹ • μ'z z by simp [ν', (Finset.mem_filter.mp hn).2, hpos]],
        ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hw.nonneg n) (ha_nn n), hfib_wa z,
        hπ'_A_eq z, smul_smul, ENNReal.mul_inv_cancel hc0 (measure_lt_top π' _).ne, one_smul]
    · have hS'0 : S'X z = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
      have hwa0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun n _ ↦ mul_nonneg (hw.nonneg n) (ha_nn n)).mp ((hfib_wa z).trans hS'0)
      rw [Finset.sum_eq_zero fun n hn ↦ by simp [hwa0 n hn]]
      simp [μ'z, Measure.restrict_eq_zero.mpr (by rw [← hπ'_A_eq, hS'0, ENNReal.ofReal_zero])]
  refine ⟨a, ha_mem, ν', ⟨hν'_prob, ?_⟩, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl (g := fun z ↦
      ∫⁻ q in A z, edist q.1 q.2 ^ p ∂π') fun z _ ↦ ?_,
      ← lintegral_biUnion_finset hdisjA fun z _ ↦ hA_meas z]
    · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans htrans
    · rw [show (∑ n ∈ fib z, ENNReal.ofReal (w n * a n) * ∫⁻ y, edist (X n) y ^ p ∂(ν' n)) =
          ∫⁻ y, edist z y ^ p ∂(μ'z z) by
        rw [← hfib_ν' z, lintegral_finsetSum_measure]; exact Finset.sum_congr rfl fun n hn ↦ by
          rw [(Finset.mem_filter.mp hn).2, lintegral_smul_measure, smul_eq_mul],
        lintegral_map (f := fun y ↦ edist z y ^ p)
          (((measurable_edist.comp measurable_prodMk_left).pow_const p)) measurable_snd]
      exact setLIntegral_congr_fun (hA_meas z) fun q hq ↦ by simp [A] at hq; simp [hq]
  · rw [← hπ'_snd, Measure.snd, hπ'_sum, Measure.map_finset_sum measurable_snd.aemeasurable,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    exact (Finset.sum_congr rfl fun z _ ↦ hfib_ν' z).symm
/-- **Converse slice feasibility** into $\mathcal{B}_{\varepsilon,\tau}(\mu_w)$. -/
theorem mem_twoBudgetBall_of_mem_innerSliceFeasibleSet
    {ν' : Fin N → Measure (WeightedTrajectory κ lam p)} (hϕ : IsEntropyFunction ϕ)
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) (ha : a ∈ anchorReweightSet ϕ w τ)
    (hν' : ν' ∈ innerSliceFeasibleSet p Ξ X w a ε) :
    (∑ n : Fin N, ENNReal.ofReal (w n * a n) • ν' n) ∈
      twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) ε τ := by
  let E := WeightedTrajectory κ lam p; let c := fun n ↦ (Measure.dirac (X n)).prod (ν' n)
  have : ∀ n, IsProbabilityMeasure (ν' n) := fun n ↦ (hν'.1 n).1
  have hwa_nn : ∀ n, 0 ≤ w n * a n := fun n ↦ mul_nonneg (hw.nonneg n) (ha.1 n)
  let ρ : Fin N → Measure (E × E) := fun n ↦ ENNReal.ofReal (w n) • c n; let π := ∑ n, ρ n
  let π' : Measure (E × E) := ∑ n : Fin N, ENNReal.ofReal (w n * a n) • c n
  have hcell : ∀ n : Fin N, IsProbOn (Ξ ×ˢ Ξ) (c n) := fun n ↦
    isProbOn_prod_of_isCoupling ⟨Measure.dirac.isProbabilityMeasure, by simp [hX n]⟩ (hν'.1 n)
      (TauCeti.isCoupling_prod _ _)
  have hπ_prob := isProbOn_finset_sum hw.nonneg hw.sum_eq_one hcell
  have hπ'_prob := isProbOn_finset_sum hwa_nn ha.2.1 hcell
  have : IsProbabilityMeasure π := hπ_prob.1; have : IsProbabilityMeasure π' := hπ'_prob.1
  have : ∀ n, IsFiniteMeasure (ρ n) := fun n ↦ ⟨by simp [ρ, c]⟩
  have := Measure.haveLebesgueDecomposition_of_finiteMeasure (μ := π') (ν := π)
  have : ∀ n, (ρ n).HaveLebesgueDecomposition π :=
    fun _ ↦ Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hπ_fst : π.fst = MeasureTheory.finiteProbMeasure X w := by
    rw [Measure.fst, Measure.map_finset_sum' measurable_fst.aemeasurable,
      MeasureTheory.finiteProbMeasure_def]; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst,
        (TauCeti.isCoupling_prod _ _).fst_eq]
  have hπ'_snd : π'.snd = ∑ n : Fin N, ENNReal.ofReal (w n * a n) • ν' n := by
    rw [Measure.snd, Measure.map_finset_sum' measurable_snd.aemeasurable]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Measure.map_smul _ measurable_snd.aemeasurable, ← Measure.snd,
        (TauCeti.isCoupling_prod _ _).snd_eq]
  have htrans : (∫⁻ z, edist z.1 z.2 ^ p ∂π') ≤ ENNReal.ofReal (ε ^ p) := by
    refine (?_ : _ = ∑ n, ENNReal.ofReal (w n * a n) * ∫⁻ y, edist (X n) y ^ p ∂(ν' n)).trans_le
      hν'.2; rw [lintegral_finsetSum_measure]; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_prod _ (measurable_edist.pow_const p).aemeasurable,
        lintegral_dirac' _ (measurable_edist.pow_const p).lintegral_prod_right']
  refine ⟨isProbOn_finset_sum hwa_nn ha.2.1 hν'.1, π, π', hπ_prob, hπ'_prob, hπ_fst, hπ'_snd,
    ?_, htrans⟩
  have hρ_ac : ∀ n : Fin N, ρ n ≪ π := fun n ↦
    Measure.absolutelyContinuous_of_le (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ n))
  let r : Fin N → E × E → ℝ≥0∞ := fun n ↦ (ρ n).rnDeriv π
  have hm_r : ∀ n, Measurable (r n) := fun n ↦ Measure.measurable_rnDeriv (ρ n) π
  let g : E × E → ℝ≥0∞ := fun q ↦ ∑ n : Fin N, ENNReal.ofReal (a n) * r n q
  have hg_meas : Measurable g := Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (hm_r n)
  have hπ'_wd : π' = π.withDensity g := by
    ext S hS; rw [withDensity_apply _ hS, lintegral_finsetSum Finset.univ
      (f := fun n q ↦ ENNReal.ofReal (a n) * r n q)
      (fun n _ ↦ measurable_const.mul (hm_r n)), finset_sum_measure_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [lintegral_const_mul _ (hm_r n), Measure.setLIntegral_rnDeriv' (hρ_ac n) hS]
      simp [ρ, ENNReal.ofReal_mul (hw.nonneg n), mul_comm (ENNReal.ofReal (w n)), mul_assoc]
  have hr_sum : (fun q ↦ ∑ n : Fin N, r n q) =ᵐ[π] 1 :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Finset.measurable_sum _ fun n _ ↦ hm_r n)
      measurable_const fun S hS _ ↦ by
      rw [lintegral_finsetSum _ fun n _ ↦ hm_r n, Finset.sum_congr rfl
        fun n _ ↦ Measure.setLIntegral_rnDeriv' (hρ_ac n) hS, ← finset_sum_measure_apply]
      simp [π]
  rw [phiDivergence_of_ac ϕ (hπ'_wd ▸ withDensity_absolutelyContinuous π g),
    lintegral_congr_ae ((hπ'_wd ▸ Measure.rnDeriv_withDensity π hg_meas).mono
      fun _ hq ↦ congrArg (fun x : ℝ≥0∞ ↦ ϕ x.toReal) hq)]
  have hae_j : ∀ᵐ q ∂π, ϕ (g q).toReal ≤ ∑ n : Fin N, r n q * ϕ (a n) := by
    filter_upwards [hr_sum] with q hq; simp only [Pi.one_apply] at hq
    have hr_lt : ∀ n : Fin N, r n q < ⊤ := fun n ↦
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ n)).trans_eq hq).trans_lt
        ENNReal.one_lt_top
    rw [show (g q).toReal = ∑ n : Fin N, (r n q).toReal * a n by
      rw [ENNReal.toReal_sum fun n _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr_lt n).ne]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha.1 n), mul_comm]]
    exact (hϕ.map_sum_le Finset.univ (fun _ _ ↦ ENNReal.toReal_nonneg)
      (by rw [← ENNReal.toReal_sum fun n _ ↦ (hr_lt n).ne, hq, ENNReal.toReal_one])
      fun n _ ↦ ha.1 n).trans_eq
      (Finset.sum_congr rfl fun n _ ↦ by rw [ENNReal.ofReal_toReal (hr_lt n).ne])
  refine (lintegral_mono_ae hae_j).trans ((lintegral_finsetSum _
    fun n _ ↦ (hm_r n).mul_const _).trans_le ((Finset.sum_congr rfl fun n _ ↦ ?_).le.trans ha.2.2))
  rw [lintegral_mul_const _ (hm_r n), Measure.lintegral_rnDeriv (hρ_ac n)]; simp [ρ, c]
/-- Exact set-level characterization of $\mathcal{B}_{\varepsilon,\tau}(\mu_w)$. -/
theorem mem_twoBudgetBall_finiteProbMeasure_iff {η : Measure (WeightedTrajectory κ lam p)}
    (hϕ : IsEntropyFunction ϕ) (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) :
    η ∈ twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) ε τ ↔
      ∃ a ∈ anchorReweightSet ϕ w τ, ∃ ν' ∈ innerSliceFeasibleSet p Ξ X w a ε,
        η = ∑ n : Fin N, ENNReal.ofReal (w n * a n) • ν' n :=
  ⟨exists_slice_of_mem_twoBudgetBall hϕ hw hX,
   fun ⟨_, ha, _, hν', hη⟩ ↦ hη ▸ mem_twoBudgetBall_of_mem_innerSliceFeasibleSet hϕ hw hX ha hν'⟩
/-- **Zero-transport specialization ($\varepsilon = 0$).** -/
theorem twoBudgetBall_zero_eps_eq_reweight (hp : 1 < p) (hϕ : IsEntropyFunction ϕ)
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) :
    twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) 0 τ =
      {MeasureTheory.finiteProbMeasure X (fun n ↦ w n * a n) | a ∈ anchorReweightSet ϕ w τ} := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  ext η; rw [mem_twoBudgetBall_finiteProbMeasure_iff hϕ hw hX]; constructor
  · rintro ⟨a, ha, ν', hν', rfl⟩; refine ⟨a, ha, ?_⟩; rw [MeasureTheory.finiteProbMeasure_def]
    have hcost0 : ∑ n : Fin N, ENNReal.ofReal (w n * a n) * ∫⁻ y, edist (X n) y ^ p ∂(ν' n) = 0 :=
      nonpos_iff_eq_zero.mp (by simpa [Real.zero_rpow hp_pos.ne'] using hν'.2)
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hcost0) n (Finset.mem_univ n)) with h0 | h0
    · simp [h0]
    · congr 1; have : IsProbabilityMeasure (ν' n) := (hν'.1 n).1
      have hcompl0 : (ν' n) {X n}ᶜ = 0 := mem_ae_iff.mp
        (((lintegral_eq_zero_iff ((measurable_edist.comp measurable_prodMk_left).pow_const p)).mp
          h0).mono fun _ hy ↦ (edist_eq_zero.mp
            (((ENNReal.rpow_eq_zero_iff.mp hy).resolve_right fun h ↦ h.2.not_gt hp_pos).1)).symm)
      ext B hB; by_cases hXB : X n ∈ B
      · have hBc : (ν' n) Bᶜ = 0 := measure_mono_null (t := {X n}ᶜ)
          (fun _ hy hyn ↦ hy (hyn.symm ▸ hXB)) hcompl0
        simp [Measure.dirac_apply' _ hB, hXB,
          show (ν' n) B = 1 by simpa [hBc] using prob_add_prob_compl (μ := ν' n) hB]
      · simp [Measure.dirac_apply' _ hB, hXB,
          measure_mono_null (t := {X n}ᶜ) (fun _ hy hyn ↦ hXB (hyn ▸ hy)) hcompl0]
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, fun n ↦ Measure.dirac (X n),
      ⟨fun n ↦ ⟨Measure.dirac.isProbabilityMeasure, by simp [hX n]⟩,
        by simp [ENNReal.zero_rpow_of_pos hp_pos]⟩, rfl⟩
/-- **Pure-reweighting value reduction at $\varepsilon = 0$.** -/
theorem twoBudgetRobustValue_zero_eps_eq_pureReweightValue (hp : 1 < p) (hϕ : IsEntropyFunction ϕ)
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) :
    twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) L 0 τ =
      pureReweightValue ϕ w (fun n ↦ L (X n)) τ := by
  rw [twoBudgetRobustValue_def, twoBudgetBall_zero_eps_eq_reweight hp hϕ hw hX,
    pureReweightValue_def]; congr 1
  change ((fun η ↦ ∫ x, L x ∂η) '' ((fun a ↦ MeasureTheory.finiteProbMeasure X
    fun n ↦ w n * a n) '' anchorReweightSet ϕ w τ)) = _
  rw [Set.image_image]; exact Set.image_congr fun a ha ↦ by
    simp [MeasureTheory.integral_finiteProbMeasure X
      (fun n ↦ mul_nonneg (hw.nonneg n) (ha.1 n)) L, smul_eq_mul]
/-- The uniform multiplier $a = \mathbf{1}$ belongs to $Q_\phi(\tau)$. -/
theorem anchorReweightSet_nonempty (hϕ : IsEntropyFunction ϕ) (hw : MeasureTheory.IsWeightVec w) :
    (anchorReweightSet ϕ w τ).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [hw.sum_eq_one], by simp [hϕ.map_one]⟩
/-- Empirical Dirac slices $\nu'_n = \delta_{X_n}$ belong to `innerSliceFeasibleSet`. -/
theorem innerSliceFeasibleSet_nonempty (hp : 1 < p) (hX : ∀ n, X n ∈ Ξ) :
    (innerSliceFeasibleSet p Ξ X w a ε).Nonempty :=
  ⟨fun n ↦ Measure.dirac (X n), fun n ↦ ⟨Measure.dirac.isProbabilityMeasure, by simp [hX n]⟩,
    by simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]⟩
/-- Nonemptiness of $\mathcal{B}_{\varepsilon,\tau}(\mu_w)$. -/
theorem twoBudgetBall_finiteProbMeasure_nonempty (hp : 1 < p) (hϕ : IsEntropyFunction ϕ)
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) :
    (twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) ε τ).Nonempty :=
  let ⟨a, ha⟩ := anchorReweightSet_nonempty (τ := τ) hϕ hw
  let ⟨_, hν'⟩ := innerSliceFeasibleSet_nonempty (w := w) (a := a) (ε := ε) hp hX
  ⟨_, mem_twoBudgetBall_of_mem_innerSliceFeasibleSet hϕ hw hX ha hν'⟩
private lemma ae_norm_le_of_bdd {E : Type*} [MeasurableSpace E] {Ξ : Set E} {ν : Measure E}
    (hν : IsProbOn Ξ ν) {L : E → ℝ} {B : ℝ} (hB : ∀ x ∈ Ξ, |L x| ≤ B) :
    ∀ᵐ x ∂ν, ‖L x‖ ≤ max B 0 :=
  mem_ae_iff.mpr (measure_mono_null (t := Ξᶜ)
    (fun x hx hxΞ ↦ hx ((Real.norm_eq_abs _).trans_le ((hB x hxΞ).trans (le_max_left B 0)))) hν.2)
/-- Any measurable loss bounded on $\Xi$ is integrable against $\nu \in \mathcal{P}(\Xi)$. -/
theorem IsProbOn.integrable_of_bdd {E : Type*} [MeasurableSpace E] {Ξ : Set E} {ν : Measure E}
    (hν : IsProbOn Ξ ν) {L : E → ℝ} (hL_meas : Measurable L) {B : ℝ}
    (hB : ∀ x ∈ Ξ, |L x| ≤ B) : Integrable L ν := by
  have : IsProbabilityMeasure ν := hν.1
  exact .of_bound hL_meas.aestronglyMeasurable (max B 0) (ae_norm_le_of_bdd hν hB)
/-- Expectation bound $|\int L\,d\nu| \le \max(B, 0)$ for $\nu \in \mathcal{P}(\Xi)$. -/
theorem IsProbOn.abs_integral_le_of_bdd {E : Type*} [MeasurableSpace E] {Ξ : Set E}
    {ν : Measure E} (hν : IsProbOn Ξ ν) {B : ℝ} {L : E → ℝ} (hB : ∀ x ∈ Ξ, |L x| ≤ B) :
    |∫ x, L x ∂ν| ≤ max B 0 := by
  have : IsProbabilityMeasure ν := hν.1
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (ae_norm_le_of_bdd hν hB)
private lemma sum_wa_integral_le_max {ν' : Fin N → Measure (WeightedTrajectory κ lam p)}
    {B : ℝ} (hw : MeasureTheory.IsWeightVec w) (ha : a ∈ anchorReweightSet ϕ w τ)
    (hν' : ∀ n, IsProbOn Ξ (ν' n)) (hB : ∀ x ∈ Ξ, |L x| ≤ B) :
    ∑ n, w n * a n * ∫ y, L y ∂(ν' n) ≤ max B 0 :=
  (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((hν' n).abs_integral_le_of_bdd hB))
    (mul_nonneg (hw.nonneg n) (ha.1 n))).trans_eq (by rw [← Finset.sum_mul, ha.2.1, one_mul])
/-- Boundedness above of the inner conditional transport objective set. -/
theorem bddAbove_innerTransportValue_image (hw : MeasureTheory.IsWeightVec w)
    (ha : a ∈ anchorReweightSet ϕ w τ) (hL_bdd : ∃ B : ℝ, ∀ x ∈ Ξ, |L x| ≤ B) :
    BddAbove ((fun ν' : Fin N → Measure (WeightedTrajectory κ lam p) ↦
      ∑ n, w n * a n * ∫ y, L y ∂(ν' n)) '' innerSliceFeasibleSet p Ξ X w a ε) :=
  let ⟨B, hB⟩ := hL_bdd; ⟨max B 0, fun _ ⟨_, hν', h⟩ ↦ h ▸ sum_wa_integral_le_max hw ha hν'.1 hB⟩
/-- Boundedness above of the two-budget robust value objective set. -/
theorem bddAbove_twoBudgetRobustValue_image {μ : Measure (WeightedTrajectory κ lam p)}
    (hL_bdd : ∃ B : ℝ, ∀ x ∈ Ξ, |L x| ≤ B) :
    BddAbove ((fun η : Measure (WeightedTrajectory κ lam p) ↦ ∫ x, L x ∂η) ''
      twoBudgetBall p ϕ Ξ μ ε τ) :=
  let ⟨B, hB⟩ := hL_bdd
  ⟨max B 0, fun _ ⟨_, hη, h⟩ ↦ h ▸ (le_abs_self _).trans (hη.1.abs_integral_le_of_bdd hB)⟩
/-- Boundedness above of $\sup_{a \in Q_\phi(\tau)} T_a(\varepsilon)$. -/
theorem bddAbove_outerReweight_innerTransportValue_image (hp : 1 < p)
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ)
    (hL_bdd : ∃ B : ℝ, ∀ x ∈ Ξ, |L x| ≤ B) :
    BddAbove ((fun a ↦ innerTransportValue p Ξ X w a L ε) '' anchorReweightSet ϕ w τ) := by
  obtain ⟨B, hB⟩ := hL_bdd; refine ⟨max B 0, ?_⟩
  rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [innerTransportValue_def]
  exact csSup_le ((innerSliceFeasibleSet_nonempty hp hX).image _)
    fun _ ⟨_, hν', h⟩ ↦ h ▸ sum_wa_integral_le_max hw ha hν'.1 hB
/-- Expected loss of a finite slice mixture $\sum_n w_n a_n \nu'_n$. -/
theorem integral_slice_mixture {ν' : Fin N → Measure (WeightedTrajectory κ lam p)}
    (hw : MeasureTheory.IsWeightVec w) (ha_nn : ∀ n, 0 ≤ a n) (hν' : ∀ n, IsProbOn Ξ (ν' n))
    (hL_meas : Measurable L) (hL_bdd : ∃ B : ℝ, ∀ x ∈ Ξ, |L x| ≤ B) :
    ∫ x, L x ∂(∑ n : Fin N, ENNReal.ofReal (w n * a n) • ν' n) =
      ∑ n : Fin N, w n * a n * ∫ y, L y ∂(ν' n) := by
  obtain ⟨B, hB⟩ := hL_bdd; rw [integral_finsetSum_measure fun n _ ↦
    ((hν' n).integrable_of_bdd hL_meas hB).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (hw.nonneg n) (ha_nn n)),
      smul_eq_mul]
/-- **Exact empirical reduction for the two-budget OT--$\phi$ ambiguity set.** -/
theorem two_budget_exact_reduction (hp : 1 < p) (hϕ : IsEntropyFunction ϕ)
    (hw : MeasureTheory.IsWeightVec w) (hX : ∀ n, X n ∈ Ξ) (hL_meas : Measurable L)
    (hL_bdd : ∃ B : ℝ, ∀ x ∈ Ξ, |L x| ≤ B) :
    twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) L ε τ =
      sSup ((fun a ↦ innerTransportValue p Ξ X w a L ε) '' anchorReweightSet ϕ w τ) := by
  rw [twoBudgetRobustValue_def]; refine le_antisymm ?_ ?_
  · refine csSup_le ((twoBudgetBall_finiteProbMeasure_nonempty hp hϕ hw hX).image _) ?_
    rintro _ ⟨η, hη, rfl⟩; dsimp only
    obtain ⟨a, ha, ν', hν', rfl⟩ := exists_slice_of_mem_twoBudgetBall hϕ hw hX hη
    rw [integral_slice_mixture hw ha.1 hν'.1 hL_meas hL_bdd]
    exact (le_csSup (bddAbove_innerTransportValue_image hw ha hL_bdd) ⟨ν', hν', rfl⟩).trans
      (le_csSup (bddAbove_outerReweight_innerTransportValue_image hp hw hX hL_bdd) ⟨a, ha, rfl⟩)
  · refine csSup_le ((anchorReweightSet_nonempty hϕ hw).image _) ?_
    rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [innerTransportValue_def]
    refine csSup_le ((innerSliceFeasibleSet_nonempty hp hX).image _) ?_
    rintro _ ⟨ν', hν', rfl⟩; dsimp only; rw [← integral_slice_mixture hw ha.1 hν'.1 hL_meas hL_bdd]
    exact le_csSup (bddAbove_twoBudgetRobustValue_image hL_bdd)
      ⟨_, mem_twoBudgetBall_of_mem_innerSliceFeasibleSet hϕ hw hX ha hν', rfl⟩
end ExactEmpiricalReduction
end Papers.arxiv_2610_07162
