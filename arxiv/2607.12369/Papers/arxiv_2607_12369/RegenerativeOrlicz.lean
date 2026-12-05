module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2607_12369.HalfIntervalVC
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.MarkovChain.MarkovProperty
/-! # Regenerative Talagrand and DKW Concentration (`arXiv:2607.12369v1`, Sec. 4.1, App. A.2–A.3;
    see `README.md` & `Counterexamples.lean`) -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_12369
open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology
/-- Integrability and `[0, 1]` expectation bounds for `[0, 1]`-valued measurable functions. -/
theorem int_unit_bnds {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    {f : E → ℝ} (hf
    : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f P ∧ 0 ≤ ∫ x, f x ∂P ∧
      ∫ x, f x ∂P
    ≤ 1 := by
  have hi : Integrable f P :=
    (integrable_const 1).mono' (Measurable.aestronglyMeasurable hf)
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (h0 z)]; exact h1 z)
  exact ⟨hi, integral_nonneg h0, (integral_mono hi (integrable_const 1) h1).trans_eq (by
    simp : ∫ _ : E, (1 : ℝ) ∂P = 1)⟩
/-- Cauchy–Schwarz moment bound `(∫ f)^2 ≤ ∫ f^2` on probability spaces. -/
theorem integral_sq_cs {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {f : E → ℝ} (h1
    : Integrable f P) (h2 : Integrable (fun x ↦ f x ^ 2) P) : (∫ x, f x ∂P) ^ 2 ≤ ∫ x, f x ^ 2 ∂P :=
    by
  set μ := ∫ x, f x ∂P; have hn : 0 ≤ ∫ x, ((f x ^ 2 - 2 * μ * f x) + μ ^ 2) ∂P :=
    integral_nonneg fun x ↦ by
      change (0 : ℝ) ≤ (f x ^ 2 - 2 * μ * f x) + μ ^ 2; nlinarith [sq_nonneg (f x - μ)]
  rw [integral_add (f := fun x ↦ f x ^ 2 - 2 * μ * f x) (g := fun _ ↦ μ ^ 2)
    (h2.sub (h1.const_mul (2 * μ))) (integrable_const _), integral_sub (f := fun x ↦ f x ^ 2)
    (g := fun x ↦ 2 * μ * f x) h2 (h1.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
      at hn
  linarith
private lemma exp_sub_one_le (α : ℝ) (h1 : 1 ≤ α) (u : ℝ) : Real.exp (u / α) - 1 ≤
    α⁻¹ * (Real.exp u - 1) := by
  have hvx := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ u) (sub_nonneg.mpr
    (inv_le_one_of_one_le₀ h1)) (inv_nonneg.mpr (zero_lt_one.trans_le h1).le) (sub_add_cancel 1 α⁻¹)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    mul_one] at hvx; rw [div_eq_inv_mul]; linarith
/-! ### 1. Orlicz `ψ₁` Bounds and Stationary Initial Regeneration Moments -/
section OrliczAndStationaryDelay
/-- Finite `exp(c * X)` moment implies `MemOrliczPsi 1 X P` and bound `max M 2 / c`. -/
theorem memOrliczPsi_one_of_integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c M : ℝ} (hc : 0 < c) (hX_meas : AEStronglyMeasurable X P)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hint : Integrable (fun ω ↦ Real.exp (c * X ω)) P) (hle : ∫ ω,
    Real.exp (c * X ω) ∂P ≤ M) : MemOrliczPsi 1 X P ∧ psiOrliczNorm 1 X P ≤ max M 2 / c := by
  set α := max M 2; have h1 : (1 : ℝ) ≤ α := (by linarith [le_max_right M 2]); have h0 : 0 < α :=
    (by linarith)
  set s : ℝ≥0 := ⟨α / c, (div_pos h0 hc).le⟩; have hs : 0 < s := NNReal.coe_pos.mp (div_pos h0 hc)
  let g : Ω → ℝ := fun ω ↦ α⁻¹ * (Real.exp (c * X ω) - 1)
  have hgn : ∀ᵐ ω ∂P, 0 ≤ g ω :=
    hX_nn.mono fun ω hω ↦ mul_nonneg (inv_nonneg.mpr h0.le) (sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg hc.le hω)))
  have hp : ∀ᵐ ω ∂P, ENNReal.ofReal (psiOrlicz 1 (|X ω| / (s : ℝ))) ≤ ENNReal.ofReal (g ω) :=
    hX_nn.mono fun ω hω ↦
    ENNReal.ofReal_le_ofReal <| by
    have hd : |X ω| / (s : ℝ) = (c * X ω) / α := by
      change |X ω| / (α / c) = _; rw [abs_of_nonneg hω, div_div_eq_mul_div, mul_comm]
    have hvx := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (c * X ω)) (sub_nonneg.mpr
      (inv_le_one_of_one_le₀ h1)) (inv_nonneg.mpr h0.le) (sub_add_cancel 1 α⁻¹)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hvx
    rw [psiOrlicz_def, Real.rpow_one, hd, div_eq_inv_mul]; linarith
  have hm : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω| / (s : ℝ))) ∂P ≤ 1 := by
    refine (lintegral_mono_ae hp).trans ((ofReal_integral_eq_lintegral_ofReal
      ((hint.sub (integrable_const 1)).const_mul α⁻¹) hgn).symm.trans_le ?_)
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]; dsimp only [Pi.sub_apply]
    rw [integral_sub (f := fun ω ↦ Real.exp (c * X ω)) (g :=
      fun _ ↦ (1 : ℝ)) hint (integrable_const 1),
      integral_const, probReal_univ, smul_eq_mul, mul_one, inv_mul_le_iff₀ h0, mul_one]
    linarith [le_max_left M 2]
  have he := (eOrliczPsiNorm_le_coe_iff zero_lt_one hX_meas hs).mpr hm
  exact ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he, (ENNReal.toReal_mono ENNReal.coe_ne_top
    he).trans_eq rfl⟩
section RegenSetup
variable {E : Type*} [MeasurableSpace E]
/-- Measurability of `regenCycleReal` on split-chain path space `ℕ → E × Bool`. -/
@[fun_prop] theorem measurable_regenCycleReal : Measurable (regenCycleReal (E := E)) :=
  (measurable_of_countable (f :=
    fun t : WithTop ℕ ↦ (ENat.toENNReal t).toReal)).comp measurable_splitRegenTime
omit [MeasurableSpace E] in
/-- Pointwise nonnegativity of `regenCycleReal`. -/
theorem regenCycleReal_nonneg (ω : ℕ → E × Bool) : 0 ≤ regenCycleReal ω := ENNReal.toReal_nonneg
omit [MeasurableSpace E] in
private lemma srt_coe_rbe {ω : (ℕ →
    E × Bool)} (hf : splitRegenTime ω ≠ ⊤) : splitRegenTime ω = ((regenBlockEnd 1 0 ω : ℕ) :
  WithTop ℕ) ∧ 1
    ≤ regenBlockEnd 1 0 ω ∧ regenCycleReal ω = ((regenBlockEnd 1 0 ω : ℕ) : ℝ) := by
  have he : regenEpoch 1 0 ω = splitRegenTime ω := by
    simp [regenEpoch_one_eq_splitVisit_add_one, splitVisit_def, splitRegenTime_def]
  have hc := he.symm.trans (regenEpoch_eq_coe_regenSum (he ▸ hf)); rw [regenBlockEnd_one]
  refine ⟨hc, regenSum_pos_of_ne_top (he ▸ hf), ?_⟩
  rw [regenCycleReal_def, hc]; change (ENat.toENNReal (regenSum 1 0 ω : ℕ)).toReal = _
  rw [ENat.toENNReal_coe, ENNReal.toReal_natCast]
omit [MeasurableSpace E] in
/-- Whenever `splitRegenTime ω ≠ ⊤`, `1 ≤ regenCycleReal ω`. -/
theorem one_le_regenCycleReal_of_ne_top {ω : ℕ → E × Bool} (hfin : splitRegenTime ω ≠ ⊤) : 1 ≤
    regenCycleReal ω := by obtain ⟨_, h1, hr⟩ := srt_coe_rbe hfin; rw [hr]; exact_mod_cast h1
private lemma ae_one_le_rcr {P : Measure (ℕ →
    E × Bool)} [IsProbabilityMeasure P] (hf : P {ω | splitRegenTime ω ≠ ⊤} = 1) : ∀ᵐ
  ω ∂P, 1
    ≤ regenCycleReal ω :=
  ((ae_iff).mpr ((prob_compl_eq_zero_iff
    ((measurableSet_singleton ⊤).compl.preimage measurable_splitRegenTime)).mpr hf)).mono fun _ ↦
    one_le_regenCycleReal_of_ne_top
/-- Whenever `P {splitRegenTime ≠ ⊤} = 1`, `(Real.log 2)⁻¹ ≤ psiOrliczNorm 1 regenCycleReal P`. -/
theorem inv_log_two_le_psiOrliczNorm_regenCycleReal {P : Measure (ℕ → E × Bool)}
    [IsProbabilityMeasure P] (hfin : P {ω | splitRegenTime ω ≠ ⊤} = 1) (hmem : MemOrliczPsi 1
    regenCycleReal P) : (Real.log 2)⁻¹ ≤ psiOrliczNorm 1 regenCycleReal P ∧ 1 < psiOrliczNorm 1
    regenCycleReal P := by
  have hc := psiOrliczNorm_one_const_one P
  have hm := psiOrliczNorm_mono_ae zero_lt_one hmem ((ae_one_le_rcr hfin).mono fun ω hω ↦ by
    rw [abs_one, abs_of_nonneg (regenCycleReal_nonneg ω)]; exact hω)
  exact ⟨hc.1 ▸ hm, hc.2.trans_le hm⟩
omit [MeasurableSpace E] in
private lemma ha_snd_coe_iff {w : (ℕ →
    E × Bool)} {a m : ℕ} (ham : a ≤ m) : hittingAfter (fun n (u : (ℕ → E
  × Bool)) ↦ (u
    n).2) {true} a w = (m : WithTop ℕ) ↔ (w m).2 = true ∧ ∀ j, a ≤ j → j < m → (w j).2 ≠ true := by
  let hit := hittingAfter (fun n (u : (ℕ → E × Bool)) ↦ (u n).2) {true} a w
  refine ⟨fun h ↦ ?_, fun ⟨ht, hf⟩ ↦ le_antisymm (hittingAfter_le_iff.mpr ⟨m, ⟨ham, le_rfl⟩,
    mem_singleton_iff.mpr ht⟩) ?_⟩
  · have hne : hit ≠ ⊤ := by dsimp only [hit]; rw [h]; exact WithTop.coe_ne_top
    have hu : hit.untopA = m := by dsimp only [hit]; rw [h]; rfl
    refine ⟨mem_singleton_iff.mp (hu ▸ hittingAfter_mem_set_of_ne_top hne), fun j haj hjm hj ↦ ?_⟩
    have hl : hit ≤ (j : WithTop ℕ) := hittingAfter_le_iff.mpr ⟨j, ⟨haj, le_rfl⟩,
      mem_singleton_iff.mpr hj⟩
    dsimp only [hit] at hl; rw [h] at hl; exact absurd (WithTop.coe_le_coe.mp hl) (not_le_of_gt hjm)
  · by_contra hlt; push Not at hlt; cases hh : hit with
    | top => dsimp only [hit] at hh; rw [hh] at hlt; exact absurd hlt not_top_lt
    | coe j =>
      dsimp only [hit] at hh; rw [hh] at hlt
      obtain ⟨j', ⟨haj', hj'j⟩, hj't⟩ := hittingAfter_le_iff.mp hh.le
      exact hf j' (by exact_mod_cast haj')
        (lt_of_le_of_lt (by exact_mod_cast hj'j) (WithTop.coe_lt_coe.mp hlt))
        (mem_singleton_iff.mp hj't)
omit [MeasurableSpace E] in
private lemma srt_shift_lt {ω : (ℕ →
    E × Bool)} {k m : ℕ} (hf : splitRegenTime ω = ((m : ℕ) : WithTop ℕ)) (hk
  : k < m)
    : splitRegenTime ((shift (E × Bool))^[k] ω) = ((m - k : ℕ) : WithTop ℕ) := by
  have hh : hittingAfter (fun r (u : (ℕ →
    E × Bool)) ↦ (u r).2) {true} 0 ω = ((m - 1 : ℕ) : WithTop ℕ) := by
    rw [splitRegenTime_def] at hf; cases h : hittingAfter (fun r (u : (ℕ →
      E × Bool)) ↦ (u r).2) {true} 0 ω
      with
    | top => rw [h] at hf; exact absurd hf WithTop.top_ne_coe
    | coe r =>
      rw [h] at hf; have hr : r + 1 = m :=
        WithTop.coe_inj.mp (by simpa [← WithTop.coe_add] using hf)
      exact congrArg Nat.cast (by omega)
  obtain ⟨ht, hf2⟩ := (ha_snd_coe_iff (Nat.zero_le _)).mp hh
  rw [splitRegenTime_def, (ha_snd_coe_iff (Nat.zero_le _)).mpr
    ⟨by rw [shift_iterate_apply, show m - 1 - k + k = m - 1 by omega]; exact ht,
      fun j _ hjm ↦ by
        rw [shift_iterate_apply]
        exact hf2 (j + k) (Nat.zero_le _) (by omega)⟩]
  exact_mod_cast (by omega : m - 1 - k + 1 = m - k)
/-- Stopping-time measurability of `{k < splitRegenTime}` in `Filtration.piLE`. -/
theorem measurableSet_lt_splitRegenTime_piLE (k : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ :
  ℕ ↦ E × Bool)
    k] {ω : (ℕ → E × Bool) | (k : WithTop ℕ) < splitRegenTime ω} := by
  cases k with
  | zero =>
    suffices {ω : (ℕ → E × Bool) | ((0 : ℕ) : WithTop ℕ) < splitRegenTime ω} = univ by
      rw [this]; exact @MeasurableSet.univ _ (Filtration.piLE (X := fun _ : ℕ ↦ E × Bool) 0)
    ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true, splitRegenTime_def]
    cases hittingAfter (fun n (w : (ℕ → E × Bool)) ↦ (w n).2) {true} 0 ω with
    | top => simp
    | coe m => exact WithTop.coe_lt_coe.mpr (Nat.succ_pos m)
  | succ m =>
    suffices {ω : (ℕ →
      E × Bool) | ((m + 1 : ℕ) : WithTop ℕ) < splitRegenTime ω} =
        {ω | (m : WithTop ℕ) < hittingAfter
      (fun n (w
      : (ℕ → E × Bool)) ↦ (w n).2) {true} 0 ω} by
      rw [this]
      exact Filtration.mono _ (Nat.le_succ m) _ ((adapted_snd_piLE (S :=
        E).isStoppingTime_hittingAfter (n := 0) (measurableSet_singleton true)).measurableSet_gt m)
    ext ω; simp only [mem_ofPred_eq, splitRegenTime_def]
    cases hittingAfter (fun n (w : (ℕ → E × Bool)) ↦ (w n).2) {true} 0 ω with
    | top =>
      simp | coe r => exact ⟨fun h ↦ WithTop.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ
        (WithTop.coe_lt_coe.mp h)), fun h ↦ WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ
        (WithTop.coe_lt_coe.mp h))⟩
/-- `splitAtomLaw` is a probability measure for any Markov kernel `κ` and `δ ≤ 1`. -/
instance instIsProbabilityMeasureSplitAtomLaw (κ : Kernel E E) [IsMarkovKernel κ] {C : Set E} (hC :
    MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E) (hmin : IsSmallSetDoeblinMinorized κ C δ
    Ψ) : IsProbabilityMeasure (splitAtomLaw κ hC δ hδ1 Ψ hmin) := by
  let _ := hmin.isProbabilityMeasure; let _ :=
    isProbabilityMeasure_nummelinLiftMeasure Ψ hC hmin.eps_nonneg hδ1
  let _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1; rw [splitAtomLaw_def]; infer_instance
/-- `splitInitLaw` is a probability measure whenever `μ₀` is a probability measure and `δ ≤ 1`. -/
instance instIsProbabilityMeasureSplitInitLaw (κ : Kernel E E) [IsMarkovKernel κ] {C : Set E} (hC :
    MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E) (hmin : IsSmallSetDoeblinMinorized κ C δ
    Ψ) (μ₀ : Measure E) [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (splitInitLaw κ hC δ hδ1 Ψ
    hmin μ₀) := by
  let _ := isProbabilityMeasure_nummelinLiftMeasure μ₀ hC hmin.eps_nonneg hδ1; let _ :=
    isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1; rw [splitInitLaw_def]
  infer_instance
variable {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤
  1} {Ψ : Measure E}
  {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
/-- First and second moment bounds for `regenCycleReal` under `splitAtomLaw`. -/
theorem integrable_and_moments_regenCycleReal_splitAtomLaw (hreg : IsRegenerativeExpMoment κ hC δ
    hδ1 Ψ hmin lam) : let P := splitAtomLaw κ hC δ hδ1 Ψ hmin
  Integrable regenCycleReal P ∧ Integrable (fun ω ↦ regenCycleReal ω ^ 2) P ∧ 1 ≤ ∫ ω,
    regenCycleReal ω ∂P ∧ 1 ≤ ∫ ω, regenCycleReal ω ^ 2 ∂P ∧ (∫ ω, regenCycleReal ω ∂P) ^ 2 ≤ ∫ ω,
    regenCycleReal ω ^ 2 ∂P ∧ ∫ ω, regenCycleReal ω ∂P ≤ (∫ ω, Real.exp (lam * regenCycleReal ω) ∂P)
    / lam ∧ ∫ ω, regenCycleReal ω ^ 2 ∂P ≤ 2 * (∫ ω, Real.exp (lam * regenCycleReal ω) ∂P) / lam ^ 2
    := by
  intro P; rcases hreg with ⟨_, hl, hf, he, _⟩
  have hp (u : ℝ) (hu : 0 ≤ u) (k : ℕ) : u ^ k ≤
    ((k.factorial : ℝ) / lam ^ k) * Real.exp (lam * u) := by
    have h := Real.pow_div_factorial_le_exp (lam * u) (mul_nonneg hl.le hu) k
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hl k)]; linarith
  have h1 (ω : (ℕ →
    E × Bool)) : regenCycleReal ω ≤ (1 / lam) * Real.exp (lam * regenCycleReal ω) := by
    simpa [Nat.factorial] using hp _ (regenCycleReal_nonneg ω) 1
  have h2 (ω : (ℕ →
    E × Bool)) : regenCycleReal ω ^ 2 ≤ (2 / lam ^ 2) * Real.exp (lam * regenCycleReal ω) := by
    simpa [Nat.factorial] using hp _ (regenCycleReal_nonneg ω) 2
  have i1 := (he.const_mul _).mono' (Measurable.aestronglyMeasurable (measurable_regenCycleReal))
    (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (regenCycleReal_nonneg ω)).trans_le (h1 ω))
  have i2 := (he.const_mul _).mono'
    (Measurable.aestronglyMeasurable ((measurable_regenCycleReal).pow_const 2))
    (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (h2 ω))
  set μ := ∫ ω, regenCycleReal ω ∂P
  have hn : 0 ≤ ∫ ω, ((regenCycleReal ω ^ 2 - 2 * μ * regenCycleReal ω) + μ ^ 2) ∂P :=
    integral_nonneg fun ω ↦ by
    change (0 : ℝ) ≤
      (regenCycleReal ω ^ 2 - 2 * μ * regenCycleReal ω) +
        μ ^ 2; nlinarith [sq_nonneg (regenCycleReal ω - μ)]
  rw [integral_add (f := fun ω ↦ regenCycleReal ω ^ 2 - 2 * μ * regenCycleReal ω) (g :=
    fun _ ↦ μ ^ 2) (i2.sub
    (i1.const_mul (2 * μ))) (integrable_const _),
    integral_sub (f := fun ω ↦ regenCycleReal ω ^ 2) (g :=
      fun ω ↦ 2 * μ * regenCycleReal ω) i2 (i1.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hn
  exact ⟨i1, i2, (by simp : (1 : ℝ) = ∫ _ : (ℕ →
    E × Bool), 1 ∂P) ▸ integral_mono_ae (integrable_const 1) i1
    (ae_one_le_rcr hf),
    (by simp : (1 : ℝ) = ∫ _ : (ℕ →
      E × Bool), 1 ∂P) ▸ integral_mono_ae (integrable_const 1) i2 ((ae_one_le_rcr
      hf).mono
      fun _ hω ↦ by nlinarith), by nlinarith,
    (integral_mono i1 (he.const_mul _) h1).trans_eq (by rw [integral_const_mul,
      one_div_mul_eq_div]),
    (integral_mono i2 (he.const_mul _) h2).trans_eq (by rw [integral_const_mul,
      div_mul_eq_mul_div])⟩
private lemma lint_srt_lt_top (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) : ∫⁻ ω,
    ENat.toENNReal (splitRegenTime ω)
    ∂splitAtomLaw κ hC δ hδ1 Ψ hmin < ⊤ := by
  set P := splitAtomLaw κ hC δ hδ1 Ψ hmin
  have hae : ∀ᵐ ω ∂P, splitRegenTime ω ≠ ⊤ :=
    (ae_iff).mpr ((prob_compl_eq_zero_iff
      ((measurableSet_singleton ⊤).compl.preimage measurable_splitRegenTime)).mpr hreg.2.2.1)
  have heq : ∫⁻ ω, ENat.toENNReal (splitRegenTime ω) ∂P =
    ∫⁻ ω, ENNReal.ofReal (regenCycleReal ω) ∂P := lintegral_congr_ae (hae.mono
    fun ω hω ↦ by
    obtain ⟨hc, _, hr⟩ := srt_coe_rbe hω; dsimp only; rw [hr, ENNReal.ofReal_natCast]
    exact (congrArg ENat.toENNReal hc).trans (ENat.toENNReal_coe _))
  rw [heq]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall regenCycleReal_nonneg)).mp
    (integrable_and_moments_regenCycleReal_splitAtomLaw hreg).1.2
/-- Orlicz `ψ₁` membership and norm bound for `regenCycleReal` under `splitAtomLaw`. -/
theorem memOrliczPsi_regenCycleReal_splitAtomLaw (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin
    lam) : MemOrliczPsi 1 regenCycleReal (splitAtomLaw κ hC δ hδ1 Ψ hmin) ∧ psiOrliczNorm 1
    regenCycleReal (splitAtomLaw κ hC δ hδ1 Ψ hmin) ≤ max (∫ ω, Real.exp (lam * regenCycleReal ω)
    ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) 2 / lam :=
  memOrliczPsi_one_of_integrable_exp_mul hreg.2.1
    (Measurable.aestronglyMeasurable measurable_regenCycleReal)
    (Eventually.of_forall regenCycleReal_nonneg) hreg.2.2.2.1 le_rfl
private lemma sil_le_sum_shifts {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    (hreg : IsRegenerativeExpMoment κ hC δ
    hδ1 Ψ hmin lam) : splitInitLaw κ hC δ hδ1 Ψ hmin π ≤
      Measure.sum fun k : ℕ ↦ ((splitAtomLaw κ hC δ hδ1 Ψ
    hmin).restrict {ω | (k : WithTop ℕ) < splitRegenTime ω}).map (shift (E × Bool))^[k] := by
  let _ := hmin.isProbabilityMeasure; let _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  let _ := isProbabilityMeasure_nummelinLiftMeasure Ψ hC hmin.eps_nonneg hδ1; set K :=
    nummelinSplitKernel κ hC δ Ψ hmin
  have hl : nummelinLiftMeasure π hC δ ≤ nummelinExcursionMeasure κ hC δ Ψ hmin := by
    rw [show hC = hreg.1.measurableSet from rfl, nummelinExcursionMeasure_eq_inv_smul_lift κ hreg.1
      hinv hmin (lint_srt_lt_top hreg)]
    refine Measure.le_iff'.mpr fun A ↦ ?_; rw [_root_.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le <| ENNReal.one_le_inv.mpr ((mul_le_mul
      (ENNReal.ofReal_le_one.mpr hδ1) prob_le_one zero_le zero_le_one).trans_eq (mul_one 1))
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [splitInitLaw_def, Measure.markovChainLaw_eq_comp, Measure.bind_apply hB
    K.markovChainKernel.aemeasurable]
  refine (lintegral_mono' hl le_rfl).trans ?_
  rw [nummelinExcursionMeasure_def, lintegral_sum_measure, Measure.sum_apply _ hB]
  refine le_of_eq <| tsum_congr fun k ↦ ?_; rw [← Measure.bind_apply hB
    K.markovChainKernel.aemeasurable, ← Measure.markovChainLaw_eq_comp]
  have hm := measurableSet_lt_splitRegenTime_piLE (E := E) k; rw [Filtration.piLE_eq_comap_prefix]
    at hm
  obtain ⟨A, hAm, hA⟩ := hm
  rw [← hA, ← Measure.markovChainLaw_restrict_map_shift_iterate (nummelinLiftMeasure Ψ hC δ) K k
    hAm, ← splitAtomLaw_def]
/-- Almost-sure finiteness of `splitRegenTime` under stationary `splitInitLaw ... π`. -/
theorem splitInitLaw_splitRegenTime_ne_top_of_invariant {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) : splitInitLaw κ
    hC δ hδ1 Ψ hmin π {ω | splitRegenTime ω ≠ ⊤} = 1 := by
  have hm : MeasurableSet {ω : (ℕ → E × Bool) | splitRegenTime ω = ⊤} :=
    (measurableSet_singleton ⊤).preimage measurable_splitRegenTime
  have hc : {ω : (ℕ → E × Bool) | splitRegenTime ω ≠ ⊤}ᶜ = {ω | splitRegenTime ω = ⊤} := by
    ext; simp
  have ha : splitAtomLaw κ hC δ hδ1 Ψ hmin {ω | splitRegenTime ω = ⊤} = 0 :=
    hc ▸ (prob_compl_eq_zero_iff hm.compl).mpr hreg.2.2.1
  refine (prob_compl_eq_zero_iff hm.compl).mp <| hc.symm ▸ nonpos_iff_eq_zero.mp
    (((sil_le_sum_shifts hinv hreg) {ω | splitRegenTime ω = ⊤}).trans ?_)
  rw [Measure.sum_apply _ hm]
  have hk0 (k : ℕ) : (((splitAtomLaw κ hC δ hδ1 Ψ hmin).restrict
      {ω | (k : WithTop ℕ) < splitRegenTime ω}).map (shift (E × Bool))^[k])
      {ω | splitRegenTime ω = ⊤} = 0 := by
    rw [Measure.map_apply (measurable_shift_iterate k) hm, Measure.restrict_apply (hm.preimage
      (measurable_shift_iterate k))]
    refine measure_mono_null (fun ω hω ↦ ?_) ha; by_contra hn; obtain ⟨hc2, _, _⟩ := srt_coe_rbe hn
    have hlt : (k : WithTop ℕ) < splitRegenTime ω := hω.2; rw [hc2] at hlt
    exact WithTop.coe_ne_top ((srt_shift_lt hc2 (WithTop.coe_lt_coe.mp hlt)).symm.trans hω.1)
  simp [hk0]
/-- Strong Markov visit finiteness for every `splitVisit k` under `splitInitLaw ... μ₀`. -/
theorem ae_splitVisit_ne_top_of_splitRegenTime_ne_top {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (hatom : splitAtomLaw κ hC δ hδ1 Ψ hmin {ω | splitRegenTime ω ≠ ⊤} = 1) (hinit : splitInitLaw κ
    hC δ hδ1 Ψ hmin μ₀ {ω | splitRegenTime ω ≠ ⊤} = 1) (k : ℕ) : ∀ᵐ ω ∂splitInitLaw κ hC δ hδ1 Ψ
    hmin μ₀, splitVisit k ω ≠ ⊤ := by
  let _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1; let _ :=
    isProbabilityMeasure_nummelinLiftMeasure μ₀ hC hmin.eps_nonneg hδ1
  set P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin μ₀
  induction k with
  | zero =>
    refine ((ae_iff).mpr ((prob_compl_eq_zero_iff
      ((measurableSet_singleton ⊤).compl.preimage measurable_splitRegenTime)).mpr hinit)).mono
      fun ω hω ht ↦ hω (by
      rw [splitRegenTime_def, ← successiveVisit_zero, ← splitVisit_def, ht]; rfl)
  | succ k ih =>
    have hm : MeasurableSet {t : WithTop ℕ | t ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl; have hmc : Measurable (nummelinRegenBlock
      (splitRegenTime (S := E)) k) :=
        (measurable_splitRegenTime).comp (measurable_nummelinPostRegen k)
    have hp : P₀ {ω | nummelinRegenBlock (splitRegenTime (S := E)) k ω ≠ ⊤} = 1 := by
      change markovChainLaw (nummelinLiftMeasure μ₀ hC δ) (nummelinSplitKernel κ hC δ Ψ hmin)
        (nummelinRegenBlock (splitRegenTime (S
        := E)) k ⁻¹' {t | t ≠ ⊤}) = 1
      rw [← Measure.map_apply hmc hm,
        (hasLaw_nummelinRegenTime κ hC hmin (nummelinLiftMeasure μ₀ hC δ) ih).map_eq,
        Measure.map_apply measurable_splitRegenTime hm]
      exact hatom
    filter_upwards [ih,
      (ae_iff).mpr ((prob_compl_eq_zero_iff (hm.preimage hmc)).mpr hp)] with ω hvk hpost
    obtain ⟨j, hj⟩ :=
      WithTop.ne_top_iff_exists.mp hvk; have hpost' : splitRegenTime (nummelinPostRegen k ω) ≠ ⊤ :=
        hpost
    rw [nummelinPostRegen_eq_shift_of_eq hj.symm] at hpost'
    obtain ⟨r, hr⟩ :=
      WithTop.ne_top_iff_exists.mp (show hittingAfter (fun n (w : (ℕ → E × Bool)) ↦ (w n).2)
      {true} 0
      ((shift (E × Bool))^[j + 1] ω) ≠ ⊤ from fun ht ↦ hpost' (by rw [splitRegenTime_def, ht]; rfl))
    have htrue := ((ha_snd_coe_iff (Nat.zero_le r)).mp hr.symm).1; rw [shift_iterate_apply] at htrue
    rw [splitVisit_def, successiveVisit_succ_eq_hittingAfter hj.symm]
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_iff.mpr ⟨r + (j + 1),
      ⟨Nat.le_add_left _ _, le_rfl⟩, mem_singleton_iff.mpr htrue⟩)
/-- Exponential moment bound at half-rate `lam / 2` under stationary `splitInitLaw ... π`. -/
theorem integrable_exp_half_mul_regenCycleReal_splitInitLaw_of_invariant {π : Measure E}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ
    hmin lam) : Integrable (fun ω ↦ Real.exp ((lam / 2) * regenCycleReal ω)) (splitInitLaw κ hC δ
    hδ1 Ψ hmin π) ∧ ∫ ω, Real.exp ((lam / 2) * regenCycleReal ω) ∂splitInitLaw κ hC δ hδ1 Ψ hmin π ≤
    regenKappaLambda κ hC δ hδ1 Ψ hmin lam := by
  set P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin π; set Patom :=
    splitAtomLaw κ hC δ hδ1 Ψ hmin; have hlam := hreg.2.1
  let g : (ℕ → E × Bool) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp ((lam / 2) * regenCycleReal w))
  have hg : Measurable g := (((measurable_const).mul measurable_regenCycleReal).exp).ennreal_ofReal
  have hmlt (k : ℕ) := Filtration.le _ k _ (measurableSet_lt_splitRegenTime_piLE (E := E) k)
  have hae : ∀ᵐ ω ∂Patom, splitRegenTime ω ≠ ⊤ :=
    (ae_iff).mpr ((prob_compl_eq_zero_iff
      ((measurableSet_singleton ⊤).compl.preimage measurable_splitRegenTime)).mpr hreg.2.2.1)
  have hpt : ∀ᵐ ω ∂Patom, (∑' k : ℕ,
    {w | (k : WithTop ℕ) < splitRegenTime w}.indicator (fun w ↦ g ((shift (E ×
    Bool))^[k] w)) ω) ≤ ENNReal.ofReal ((2 / lam) * Real.exp (lam * regenCycleReal ω)) := by
    filter_upwards [hae] with ω hω; obtain ⟨hc, _, hr⟩ := srt_coe_rbe hω; set m :=
      regenBlockEnd 1 0 ω
    rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ indicator_of_notMem (fun hlt ↦ not_lt_of_ge
      (WithTop.coe_le_coe.mpr (not_lt.mp (Finset.mem_range.not.mp hk))) (by
      change (k : WithTop ℕ) < splitRegenTime ω at hlt; rwa [hc] at hlt)) _]
    refine (Finset.sum_le_sum (g :=
      fun _ : ℕ ↦ ENNReal.ofReal (Real.exp ((lam / 2) * (m : ℝ)))) fun k hk ↦ ?_).trans
      ?_
    · rw [indicator_of_mem (by
        change (k : WithTop ℕ) < splitRegenTime ω; rw [hc]
        exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk))]
      refine ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr ?_
      have hcy : regenCycleReal ((shift (E × Bool))^[k] ω) = ((m - k : ℕ) : ℝ) := by
        rw [regenCycleReal_def, srt_shift_lt hc (Finset.mem_range.mp hk)]
        change (ENat.toENNReal (m - k : ℕ)).toReal = _
        rw [ENat.toENNReal_coe, ENNReal.toReal_natCast]
      exact hcy ▸ mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le m k) (by positivity)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul
        (Nat.cast_nonneg m)]; refine ENNReal.ofReal_le_ofReal ?_; rw [hr]
      have hu : (lam / 2) * (m : ℝ) ≤ Real.exp ((lam / 2) * (m : ℝ)) :=
        (by linarith [Real.add_one_le_exp ((lam / 2) *
        (m : ℝ))])
      exact (by
        field_simp [hlam.ne'] : (m : ℝ) * Real.exp ((lam / 2) * (m : ℝ)) =
          (2 / lam) * Real.exp ((lam / 2) * (m : ℝ)) *
        ((lam / 2) * (m : ℝ))).trans_le
        ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq <| by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hl_le : ∫⁻ w, g w ∂P₀ ≤ ENNReal.ofReal (regenKappaLambda κ hC δ hδ1 Ψ hmin lam) := by
    refine (lintegral_mono' (sil_le_sum_shifts hinv hreg) le_rfl).trans ?_
    have ht (k : ℕ) : ∫⁻ w,
      g w ∂((Patom.restrict {ω | (k : WithTop ℕ) < splitRegenTime ω}).map (shift (E ×
      Bool))^[k]) =
        ∫⁻ ω, {w | (k : WithTop ℕ) < splitRegenTime w}.indicator
          (fun w ↦ g ((shift (E × Bool))^[k] w)) ω ∂Patom :=
      (lintegral_map hg (measurable_shift_iterate k)).trans (lintegral_indicator (hmlt k) (fun w ↦ g
        ((shift (E × Bool))^[k] w))).symm
    have hse : (∑' k : ℕ, ∫⁻ w,
      g w ∂((Patom.restrict {ω | (k : WithTop ℕ) < splitRegenTime ω}).map (shift (E ×
      Bool))^[k])) =
        ∫⁻ ω, ∑' k : ℕ, {w | (k : WithTop ℕ) < splitRegenTime w}.indicator (fun w ↦ g ((shift (E ×
      Bool))^[k] w)) ω ∂Patom := by
      simp_rw [ht]
      exact (lintegral_tsum fun k ↦ Measurable.aemeasurable
        ((hg.comp (measurable_shift_iterate k)).indicator (hmlt k))).symm
    rw [lintegral_sum_measure, hse]; refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hreg.2.2.2.1.const_mul (2 / lam))
      (Eventually.of_forall fun _ ↦ (by positivity)),
      integral_const_mul, regenKappaLambda_def, div_mul_eq_mul_div]
  have hi : Integrable (fun ω ↦ Real.exp ((lam / 2) * regenCycleReal ω)) P₀ :=
    ⟨Measurable.aestronglyMeasurable (((measurable_const).mul measurable_regenCycleReal).exp),
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).mpr
      (hl_le.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi, (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    hi.1).trans_le (ENNReal.toReal_le_of_le_ofReal (by linarith [hreg.2.2.2.2]) hl_le)⟩
/-- Stationary initial regeneration Orlicz `ψ₁` membership and norm bound. -/
theorem memOrliczPsi_regenCycleReal_splitInitLaw_of_invariant {π : Measure E} [IsProbabilityMeasure
    π] (hinv : κ.Invariant π) (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) : MemOrliczPsi
    1 regenCycleReal (splitInitLaw κ hC δ hδ1 Ψ hmin π) ∧ psiOrliczNorm 1 regenCycleReal
    (splitInitLaw κ hC δ hδ1 Ψ hmin π) ≤ 2 * max (regenKappaLambda κ hC δ hδ1 Ψ hmin lam) 2 / lam :=
    by
  obtain ⟨hi, hl⟩ := integrable_exp_half_mul_regenCycleReal_splitInitLaw_of_invariant hinv hreg
  have hm := memOrliczPsi_one_of_integrable_exp_mul (half_pos hreg.2.1)
    (Measurable.aestronglyMeasurable (measurable_regenCycleReal))
      (Eventually.of_forall regenCycleReal_nonneg) hi
    hl
  exact ⟨hm.1, hm.2.trans_eq (by ring)⟩
/-- Uniform upper bounds on `regenOrliczMax` and cycle moments depending only on `(lamMin, M)`. -/
theorem uniform_regen_bounds_of_invariant {π : Measure E} [IsProbabilityMeasure π] (hinv :
    κ.Invariant π) {lamMin M : ℝ} (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) (hlam_min :
    0 < lamMin) (hlam_le : lamMin ≤ lam) (hM : ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw
    κ hC δ hδ1 Ψ hmin ≤ M) : let Patom := splitAtomLaw κ hC δ hδ1 Ψ hmin
  let Pπ := splitInitLaw κ hC δ hδ1 Ψ hmin π
  1 ≤ M ∧ regenKappaLambda κ hC δ hδ1 Ψ hmin lam ≤ 2 * M / lamMin ∧ ∫ ω, regenCycleReal ω ∂Patom ≤ M
    / lamMin ∧ ∫ ω, regenCycleReal ω ^ 2 ∂Patom ≤ 2 * M / lamMin ^ 2 ∧ ∫ ω, regenCycleReal ω ∂Pπ ≤ 2
    * max (2 * M / lamMin) 2 / lamMin ∧ regenOrliczMax κ hC δ hδ1 Ψ hmin π ≤ max (2 * max (2 * M /
    lamMin) 2 / lamMin) (max M 2 / lamMin) := by
  intro Patom Pπ; have hl := hreg.2.1
  have hM1 : 1 ≤ M :=
    (((by simp) : ∫ _ : (ℕ → E × Bool), (1 : ℝ) ∂Patom = 1) ▸ integral_mono (integrable_const 1)
    hreg.2.2.2.1 fun ω ↦ Real.one_le_exp (mul_nonneg hl.le (regenCycleReal_nonneg ω))).trans hM
  have hkap : regenKappaLambda κ hC δ hδ1 Ψ hmin lam ≤ 2 * M / lamMin :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM zero_le_two) hl.le).trans
    (div_le_div_of_nonneg_left (by positivity) hlam_min hlam_le)
  obtain ⟨_, _, _, _, _, hτ1, hτ2⟩ := integrable_and_moments_regenCycleReal_splitAtomLaw hreg
  obtain ⟨hmπ, hnπ⟩ := memOrliczPsi_regenCycleReal_splitInitLaw_of_invariant hinv hreg
  obtain ⟨_, hnA⟩ := memOrliczPsi_regenCycleReal_splitAtomLaw hreg
  have hπu : psiOrliczNorm 1 regenCycleReal Pπ ≤ 2 * max (2 * M / lamMin) 2 / lamMin :=
    (hnπ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (max_le_max_right 2 hkap) zero_le_two) hl.le)).trans
    (div_le_div_of_nonneg_left (by positivity) hlam_min hlam_le)
  have hAu : psiOrliczNorm 1 regenCycleReal Patom ≤ max M 2 / lamMin :=
    (hnA.trans (div_le_div_of_nonneg_right (max_le_max_right 2 hM)
    hl.le)).trans (div_le_div_of_nonneg_left (by positivity) hlam_min hlam_le)
  have ha : (fun ω : (ℕ → E × Bool) ↦ |regenCycleReal ω|) = regenCycleReal :=
    funext fun ω ↦ abs_of_nonneg (regenCycleReal_nonneg ω)
  exact ⟨hM1, hkap,
    (hτ1.trans (div_le_div_of_nonneg_right hM hl.le)).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hM1) hlam_min hlam_le),
    (hτ2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM zero_le_two)
      (sq_nonneg lam))).trans (div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos hlam_min) (pow_le_pow_left₀ hlam_min.le hlam_le 2)),
    (ha ▸ integral_abs_le_psiOrliczNorm_one
      (Measurable.aestronglyMeasurable measurable_regenCycleReal) hmπ).trans hπu,
    max_le_max hπu hAu⟩
/-- Uniform upper bound on `regenOrliczMax κ hC δ hδ1 Ψ hmin π` depending only on `(lamMin, M)`. -/
theorem regenOrliczMax_le_of_invariant {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant
    π) {lamMin M : ℝ} (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) (hlam_min : 0 < lamMin)
    (hlam_le : lamMin ≤ lam) (hM : ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ
    hmin ≤ M) : regenOrliczMax κ hC δ hδ1 Ψ hmin π ≤ max (2 * max (2 * M / lamMin) 2 / lamMin) (max
    M 2 / lamMin) := (uniform_regen_bounds_of_invariant hinv hreg hlam_min hlam_le hM).2.2.2.2.2
end RegenSetup
end OrliczAndStationaryDelay
/-! ### 2. Regenerative Empirical Concentration (`lemma_talagrand`) -/
/-- Regenerative Rademacher complexity upper bound (`preprint.tex:1548–1549`). -/
def regenRademacherBound {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ] {C :
    Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E) (hmin :
    IsSmallSetDoeblinMinorized κ C δ Ψ) (μ₀ : Measure E) (lam c : ℝ) (n : ℕ) (κ_ρ : ℝ) : ℝ :=
  let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
  let P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin μ₀
  let E2 := ∫ ω, regenCycleReal ω ^ 2 ∂Pa
  2 * ((∫ ω, regenCycleReal ω ∂Pa) + (∫ ω, regenCycleReal ω ∂P₀)) +
    c * (κ_ρ * Real.log (κ_ρ / √E2) + √((n : ℝ) * E2 * Real.log (κ_ρ /
    √E2))) +
    (n : ℝ) * Real.exp (-κ_ρ * lam / 2) * regenKappaLambda κ hC δ hδ1 Ψ hmin lam
lemma regenRademacherBound_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E) (hmin :
    IsSmallSetDoeblinMinorized κ C δ Ψ) (μ₀ : Measure E) (lam c : ℝ) (n : ℕ) (κ_ρ : ℝ) :
    regenRademacherBound κ hC δ hδ1 Ψ hmin μ₀ lam c n κ_ρ = 2 * ((∫ ω, regenCycleReal ω
    ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) + (∫ ω, regenCycleReal ω ∂splitInitLaw κ hC δ hδ1 Ψ hmin μ₀)) +
    c * (κ_ρ * Real.log (κ_ρ / √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin)) + √((n
    : ℝ) * (∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) * Real.log (κ_ρ / √(∫ ω,
    regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin)))) + (n : ℝ) * Real.exp (-κ_ρ * lam / 2) *
    regenKappaLambda κ hC δ hδ1 Ψ hmin lam := rfl
/-- Unnormalized empirical sum discrepancy over a countable function family `φ : ι → E → ℝ`. -/
def monotoneStepSumDiscrepancy {ι E : Type*} [MeasurableSpace E] (φ : ι → E → ℝ) (n : ℕ) (Y
    : ℕ → E) (π : Measure E) : ℝ := ⨆ q : ι, |∑ i ∈ Finset.range n, (φ q (Y i) - ∫ y, φ q y ∂π)|
/-- Deterministic bound `monotoneStepSumDiscrepancy φ n Y π ≤ n`. -/
theorem monotoneStepSumDiscrepancy_le {ι E : Type*} [Nonempty ι] [MeasurableSpace E] {φ : ι → E →
  ℝ} (hφ : ∀ q, Measurable
    (φ q)) (h0 : ∀ q x, 0 ≤ φ q x) (h1 : ∀ q x, φ q x ≤ 1) (n : ℕ) (Y : ℕ →
      E) (π : Measure E) [IsProbabilityMeasure
    π] : monotoneStepSumDiscrepancy φ n Y π ≤ n :=
 ciSup_le fun q ↦ by
  obtain ⟨_, hμ0, hμ1⟩ := int_unit_bnds π (hφ q) (h0 q) (h1 q)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g :=
    fun _ ↦ (1 : ℝ)) fun i _ ↦ abs_le.mpr ⟨by
    linarith [h0 q (Y i)], by linarith [h1 q (Y i)]⟩).trans_eq (by simp))
/-- Borel measurability of `monotoneStepSumDiscrepancy φ n · π`. -/
theorem measurable_monotoneStepSumDiscrepancy {ι E : Type*} [Countable ι] [MeasurableSpace E] {φ :
  ι → E → ℝ} (hφ : ∀ q,
    Measurable (φ q)) (n : ℕ) (π : Measure E) : Measurable (fun Y : ℕ →
      E ↦ monotoneStepSumDiscrepancy φ n Y π) :=
  Measurable.iSup fun q ↦ continuous_abs.measurable.comp <|
    Finset.measurable_sum _ fun i _ ↦ ((hφ q).comp (measurable_pi_apply i)).sub measurable_const
/-- Truncated split-chain excursion trajectory up to `splitRegenTime`. -/
def excursionPath {E : Type*} (x₀ : E) (w : (ℕ → E × Bool)) (j : ℕ) : E × Bool :=
  if (j : WithTop ℕ) < splitRegenTime w then w j else (x₀, true)
section ExcursionHelpers
variable {E : Type*} [MeasurableSpace E]
/-- Integrability and integral equality under identically distributed `regenCycleReal` blocks. -/
theorem block_map_int {P₀ Pat : Measure (ℕ → E × Bool)} {B : (ℕ → E × Bool) → (ℕ → E × Bool)} (hBm
  : Measurable B) (hTl :
    P₀.map (regenCycleReal ∘ B) = Pat.map regenCycleReal) {g : ℝ →
      ℝ} (hgm : Measurable g) (hAi : Integrable (fun w ↦ g (regenCycleReal w))
    Pat) : Integrable (fun ω ↦ g (regenCycleReal (B ω))) P₀ ∧
      ∫ ω, g (regenCycleReal (B ω)) ∂P₀ = ∫ w, g (regenCycleReal w) ∂Pat :=
    by
  have h1 := (integrable_map_measure (Measurable.aestronglyMeasurable hgm)
    (Measurable.aemeasurable (measurable_regenCycleReal)) (μ := Pat)).mpr hAi; rw [← hTl] at h1
  refine ⟨(integrable_map_measure (Measurable.aestronglyMeasurable hgm)
    (Measurable.aemeasurable ((measurable_regenCycleReal).comp hBm)) (μ := P₀)).mp h1, ?_⟩
  have hm := integral_map (Measurable.aemeasurable ((measurable_regenCycleReal).comp hBm))
    (Measurable.aestronglyMeasurable hgm) (μ := P₀)
  change ∫ y, g y ∂P₀.map (regenCycleReal ∘ B) = _ at hm; rw [hTl] at hm
  exact hm.symm.trans (integral_map (Measurable.aemeasurable measurable_regenCycleReal)
    (Measurable.aestronglyMeasurable hgm) (μ := Pat))
omit [MeasurableSpace E] in
/-- Equality `regenCycleReal ω = regenBlockEnd 1 0 ω`. -/
theorem regenCycleReal_eq_regenBlockEnd_zero (ω : (ℕ →
    E × Bool)) : regenCycleReal ω = ((regenBlockEnd 1 0 ω : ℕ) : ℝ)
  := by
  by_cases hf : splitRegenTime ω = ⊤
  · have he : regenEpoch 1 0 ω = ⊤ := by
      simpa [regenEpoch_one_eq_splitVisit_add_one, splitVisit_def, splitRegenTime_def] using hf
    have hb : regenBlockEnd 1 0 ω = 0 := by rw [regenBlockEnd_one, regenSum_def, he]; rfl
    rw [hb, Nat.cast_zero, regenCycleReal_def, hf]; change (ENat.toENNReal (⊤ : ℕ∞)).toReal = 0
    simp
  · exact (srt_coe_rbe hf).2.2
/-- Borel measurability of `excursionPath x₀`. -/
theorem measurable_excursionPath (x₀ : E) : Measurable (excursionPath x₀) :=
  measurable_pi_iff.mpr fun j ↦ Measurable.ite (Filtration.le _ j _
    (measurableSet_lt_splitRegenTime_piLE j)) (measurable_pi_apply j)
    measurable_const
/-- Stopping-time σ-algebra measurability of preimages under `excursionPath x₀`. -/
theorem measurableSet_excursionPath_stop (x₀ : E) {s : Set (ℕ → E × Bool)} (hs : MeasurableSet s) :
    MeasurableSet[(adapted_snd_piLE (S := E).isStoppingTime_hittingAfter (n :=
      0) (measurableSet_singleton
    true)).measurableSpace] (excursionPath x₀ ⁻¹' s) := by
  classical
  set F := Filtration.piLE (X := fun _ : ℕ ↦ E × Bool)
  set hτ := adapted_snd_piLE (S := E).isStoppingTime_hittingAfter (n :=
    0) (measurableSet_singleton true)
  have hiSup : (⨆ t, F t) = MeasurableSpace.pi :=
    le_antisymm (iSup_le (Filtration.le _)) (iSup_le fun n ↦ MeasurableSpace.comap_le_iff_le_map.mpr
      fun _ hA ↦ le_iSup F n _ (Filtration.adapted_piLE n hA))
  suffices hm : @Measurable _ _ hτ.measurableSpace MeasurableSpace.pi (excursionPath x₀) from hm hs
  rw [@measurable_pi_iff _ _ _ hτ.measurableSpace]; intro j A hA
  rw [IsStoppingTime.measurableSet, hiSup]
  refine ⟨hA.preimage ((measurable_pi_apply j).comp (measurable_excursionPath x₀)),
    fun r ↦ ?_⟩; by_cases hjr : j ≤ r
  · set L : Set (ℕ → E × Bool) := {w | (j : WithTop ℕ) < splitRegenTime w}
    have hS : (fun x ↦ excursionPath x₀ x j) ⁻¹' A =
      (L ∩ (fun x ↦ x j) ⁻¹' A) ∪ (Lᶜ ∩ if (x₀, true) ∈ A then
      univ else ∅) := by
      ext w
      by_cases hw : (j : WithTop ℕ) < splitRegenTime w <;> by_cases hx : (x₀, true) ∈ A <;>
        simp [excursionPath, L, hw, hx]
    have hL := measurableSet_lt_splitRegenTime_piLE (E := E) j
    have hC : MeasurableSet[F j] (if (x₀, true) ∈ A then univ else ∅) := by
      split_ifs; exacts [@MeasurableSet.univ _ (F j), @MeasurableSet.empty _ (F j)]
    exact (Filtration.mono _ hjr _ (hS ▸ (hL.inter (Filtration.adapted_piLE j hA)).union
      (hL.compl.inter hC))).inter (hτ.measurableSet_le r)
  · have hn (w : (ℕ → E × Bool))
        (hle : hittingAfter (fun n (u : (ℕ → E × Bool)) ↦ (u n).2) {true} 0 w ≤ r) :
        ¬ ((j : WithTop ℕ) < splitRegenTime w) := by
      cases hh : hittingAfter (fun n (u : (ℕ → E × Bool)) ↦ (u n).2) {true} 0 w with
      | top => rw [hh] at hle; exact False.elim (by simp at hle)
      | coe m =>
        rw [hh] at hle; have hm : m ≤ r := WithTop.coe_le_coe.mp hle; rw [splitRegenTime_def, hh]
        exact not_lt_of_ge (by
          exact_mod_cast (by omega : m + 1 ≤ j) : (((m + 1 : ℕ) : WithTop ℕ) ≤ (j : WithTop ℕ)))
    by_cases hxA : (x₀, true) ∈ A
    · have heq : ((fun x ↦ excursionPath x₀ x j) ⁻¹' A) ∩
        {ω | hittingAfter (fun n (w : (ℕ → E × Bool)) ↦ (w n).2) ({true} : Set Bool) 0 ω ≤ r}
        = {ω | hittingAfter (fun n (w : (ℕ →
          E × Bool)) ↦ (w n).2) ({true} : Set Bool) 0 ω ≤ r} := by
        ext w; refine ⟨fun h ↦ h.2, fun hle ↦ ⟨?_,
          hle⟩⟩; change excursionPath x₀ w j ∈ A; dsimp only [excursionPath]
        rw [ite_eq_right_iff.mpr fun hlt ↦ (hn w hle hlt).elim]; exact hxA
      exact heq.symm ▸ hτ.measurableSet_le r
    · have heq : ((fun x ↦ excursionPath x₀ x j) ⁻¹' A) ∩
        {ω | hittingAfter (fun n (w : (ℕ → E × Bool)) ↦ (w n).2) ({true} : Set Bool) 0 ω ≤ r}
        = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
          iff_false]
        rintro ⟨hm, hle⟩
        change excursionPath x₀ w j ∈ A at hm; dsimp only [excursionPath] at hm
        rw [ite_eq_right_iff.mpr fun hlt ↦ (hn w hle hlt).elim] at hm; exact hxA hm
      exact heq.symm ▸ @MeasurableSet.empty _ (F r)
omit [MeasurableSpace E] in
/-- Invariance of `splitRegenTime`, `regenBlockEnd 1 0`, `regenCycleReal`, and `regenInitSum 1`
under `excursionPath`. -/
theorem excursionPath_invariants (x₀ : E) (w : (ℕ → E × Bool)) (g : E →
    ℝ) : splitRegenTime (excursionPath x₀ w) = splitRegenTime
  w ∧ regenBlockEnd 1 0 (excursionPath x₀
    w) = regenBlockEnd 1 0 w ∧ regenCycleReal (excursionPath x₀ w) = regenCycleReal w ∧
      regenInitSum 1 g (excursionPath x₀ w) = regenInitSum 1 g w := by
  cases hh : hittingAfter (fun n (u : (ℕ → E × Bool)) ↦ (u n).2) {true} 0 w with
  | top =>
    have hs : splitRegenTime w = ⊤ := by rw [splitRegenTime_def, hh]; rfl
    have he : excursionPath x₀ w = w := funext fun j ↦ by simp [excursionPath, hs]
    simp [he]
  | coe r₀ =>
    have hs : splitRegenTime w = ((r₀ + 1 : ℕ) : WithTop ℕ) := by rw [splitRegenTime_def, hh]; rfl
    have hag (j : ℕ) (hj : j ≤ r₀) : excursionPath x₀ w j = w j := by
      simp only [excursionPath, hs]
      exact ite_eq_left_iff.mpr fun h ↦ (h (WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hj))).elim
    obtain ⟨ht, hf⟩ := (ha_snd_coe_iff (Nat.zero_le r₀)).mp hh
    have hhu := (ha_snd_coe_iff (w := excursionPath x₀ w) (Nat.zero_le r₀)).mpr ⟨by
      rwa [hag r₀ le_rfl], fun j _ hj ↦ by rw [hag j hj.le]; exact hf j (Nat.zero_le _) hj⟩
    have hsu : splitRegenTime (excursionPath x₀ w) = splitRegenTime w := by
      rw [splitRegenTime_def, hhu, hs]; rfl
    have hb : regenBlockEnd 1 0 (excursionPath x₀ w) = regenBlockEnd 1 0 w := by
      simp [regenBlockEnd_one, regenSum_def, regenEpoch_one_eq_splitVisit_add_one, splitVisit_def, ←
        splitRegenTime_def, hsu]
    have hbv : regenBlockEnd 1 0 w = r₀ + 1 := by
      have he : regenEpoch 1 0 w = ((r₀ + 1 : ℕ) : WithTop ℕ) := by
        simpa [regenEpoch_one_eq_splitVisit_add_one, splitVisit_def, splitRegenTime_def] using hs
      rw [regenBlockEnd_one, regenSum_def, he]; rfl
    refine ⟨hsu, hb, by rw [regenCycleReal_def, hsu, ← regenCycleReal_def], ?_⟩
    rw [regenInitSum_def, regenInitSum_def, hb, hbv]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hag j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
omit [MeasurableSpace E] in
/-- Identifications `regenInitSum 1 g (nummelinPostRegen k ω) = regenBlockSum 1 g k ω` and cycle
length difference. -/
theorem nummelinPostRegen_identities {ω : (ℕ →
    E × Bool)} {k : ℕ} (hk0 : splitVisit k ω ≠ ⊤) (hk1 : splitVisit (k
  + 1) ω ≠ ⊤) (g : E
    → ℝ) : regenInitSum 1 g (nummelinPostRegen k ω) = regenBlockSum 1 g k ω ∧
      regenCycleReal (nummelinPostRegen k ω) =
        ((regenBlockEnd 1 (k + 1) ω - regenBlockEnd 1 k ω : ℕ) : ℝ)
    := by
  obtain ⟨j₀, hj₀⟩ := WithTop.ne_top_iff_exists.mp hk0
  obtain ⟨j₁, hj₁⟩ := WithTop.ne_top_iff_exists.mp hk1
  have hjl : j₀ < j₁ := WithTop.coe_lt_coe.mp <| by rw [hj₀, hj₁]; exact successiveVisit_lt_succ hk0
  have hp := nummelinPostRegen_eq_shift_of_eq hj₀.symm
  have hb0 : regenBlockEnd 1 k ω = j₀ + 1 := by
    have he : regenEpoch 1 k ω = ((j₀ + 1 : ℕ) : WithTop ℕ) := by
      rw [regenEpoch_one_eq_splitVisit_add_one, ← hj₀]; rfl
    rw [regenBlockEnd_one, regenSum_def, he]; rfl
  have hb1 : regenBlockEnd 1 (k + 1) ω = j₁ + 1 := by
    have he : regenEpoch 1 (k + 1) ω = ((j₁ + 1 : ℕ) : WithTop ℕ) := by
      rw [regenEpoch_one_eq_splitVisit_add_one, ← hj₁]; rfl
    rw [regenBlockEnd_one, regenSum_def, he]; rfl
  have hsuc : hittingAfter (fun n (w : (ℕ → E × Bool)) ↦ (w n).2) {true} (j₀ + 1) ω = j₁ := by
    rw [← successiveVisit_succ_eq_hittingAfter hj₀.symm, ← splitVisit_def]; exact hj₁.symm
  obtain ⟨ht, hf⟩ := (ha_snd_coe_iff (Nat.succ_le_of_lt hjl)).mp hsuc
  have hhp : hittingAfter (fun n (w : (ℕ →
    E × Bool)) ↦ (w n).2) {true} 0 (nummelinPostRegen k ω) = ((j₁ - (j₀ + 1) : ℕ) :
    WithTop ℕ)
    := by
    rw [hp]
    exact (ha_snd_coe_iff (Nat.zero_le _)).mpr ⟨by
      rw [shift_iterate_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hjl)]; exact ht, fun r _ hr ↦
      by rw [shift_iterate_apply]; exact hf (r + (j₀ + 1)) (Nat.le_add_left _ _) (by omega)⟩
  have hbp : regenBlockEnd 1 0 (nummelinPostRegen k ω) = (j₁ + 1) - (j₀ + 1) := by
    have hs : splitRegenTime (nummelinPostRegen k ω) = (((j₁ + 1) - (j₀ + 1) : ℕ) : WithTop ℕ) := by
      rw [splitRegenTime_def, hhp]; exact_mod_cast (by omega : j₁ - (j₀ + 1) + 1 =
        j₁ + 1 - (j₀ + 1))
    have he : regenEpoch 1 0 (nummelinPostRegen k ω) = (((j₁ + 1) - (j₀ + 1) : ℕ) : WithTop ℕ) := by
      rw [regenEpoch_one_eq_splitVisit_add_one, splitVisit_def, successiveVisit_zero, ←
        splitRegenTime_def, hs]
    rw [regenBlockEnd_one, regenSum_def, he]; rfl
  refine ⟨?_, by rw [regenCycleReal_eq_regenBlockEnd_zero, hbp, hb0, hb1]⟩
  rw [regenInitSum_def, hbp, regenBlockSum_def, hb0, hb1, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hp, shift_iterate_apply, add_comm]
/-- Borel measurability of `regenInitSum 1 g` for measurable `g`. -/
theorem measurable_regenInitSum {g : E →
    ℝ} (hg : Measurable g) : Measurable (regenInitSum 1 g) := by
  have hm : Measurable (fun u : (ℕ → E × Bool) ↦ ((regenBlockEnd 1 0 u : ℕ) : WithTop ℕ)) :=
    (show (fun u : (ℕ → E × Bool) ↦ ((regenBlockEnd 1 0 u : ℕ) : WithTop ℕ)) = (fun t : WithTop ℕ ↦
      ((t.untopD 0 : ℕ)
      : WithTop ℕ)) ∘ splitRegenTime from by
      ext u; simp [regenBlockEnd_one, regenSum_def, regenEpoch_one_eq_splitVisit_add_one,
      splitVisit_def,
        splitRegenTime_def]) ▸ (measurable_of_countable _).comp measurable_splitRegenTime
  exact measurable_stoppedValue_of_countable
    (fun _ ↦ Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_fst.comp
      (measurable_pi_apply i))) hm
/-- Pointwise cycle-length bound `|regenInitSum 1 (f - ∫ f dπ) b| ≤ regenCycleReal b`. -/
theorem abs_regenInitSum_centered_le_regenCycleReal {f : E →
    ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
  (h1 : ∀ x, f x ≤ 1) (π
    : Measure E) [IsProbabilityMeasure π] (b : (ℕ →
      E × Bool)) : |regenInitSum 1 (fun y ↦ f y - ∫ z, f z ∂π) b| ≤ regenCycleReal b := by
  obtain ⟨_, hμ0, hμ1⟩ := int_unit_bnds π hf h0 h1; rw [regenCycleReal_eq_regenBlockEnd_zero,
    regenInitSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g :=
    fun _ ↦ (1 : ℝ)) fun i _ ↦ abs_le.mpr ⟨by
    linarith [h0 (b i).1], by linarith [h1 (b i).1]⟩).trans_eq (by simp))
omit [MeasurableSpace E] in
/-- Strict monotonicity of `k ↦ regenBlockEnd 1 k ω` when all visits are finite. -/
theorem regenBlockEnd_strictMono {ω : (ℕ →
    E × Bool)} (hf : ∀ k, splitVisit k ω ≠ ⊤) : (∀ k, regenEpoch 1
  k ω ≠ ⊤) ∧
    StrictMono (fun k ↦ regenBlockEnd 1 k ω) := by
  have he (k : ℕ) : regenEpoch 1 k ω ≠ ⊤ := regenEpoch_one_eq_splitVisit_add_one k ω ▸
    WithTop.add_ne_top.mpr ⟨hf k, WithTop.one_ne_top⟩
  exact ⟨he, strictMono_nat_of_lt_succ fun k ↦ by
    simpa [regenBlockEnd_one] using regenSum_lt_succ_of_ne_top (he (k + 1))⟩
omit [MeasurableSpace E] in
/-- Endpoint bounds for `regenBlockEnd 1 · ω` up to `regenBlockCount 1 n ω`. -/
theorem regenBlockEnd_bounds {ω : (ℕ →
    E × Bool)} (hf : ∀ k, splitVisit k ω ≠ ⊤) (n : ℕ) : (∀ m, m < regenBlockCount 1
  n ω → regenBlockEnd 1 m
    ω ≤ n) ∧ n < regenBlockEnd 1 (regenBlockCount 1 n ω + 1) ω := by
  obtain ⟨he, hst⟩ := regenBlockEnd_strictMono hf
  set s := (Finset.range n).filter fun k ↦ regenEpoch 1 (k + 1) ω ≠ ⊤ ∧
    regenBlockEnd 1 (k + 1) ω ≤ n
  have hge (k : ℕ) : k + 1 ≤ regenBlockEnd 1 k ω := by induction k with
    | zero => simpa [regenBlockEnd_one] using Nat.succ_le_of_lt (regenSum_pos_of_ne_top (he 0))
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hst (Nat.lt_succ_self k)))
  have hdn (a b : ℕ) (hab : a ≤ b) (hb : b ∈ s) : a ∈ s := by
    rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_of_le_of_lt hab hb.1, he (a + 1), (hst.monotone (Nat.succ_le_succ hab)).trans hb.2.2⟩
  have hfilt : s = Finset.range (regenBlockCount 1 n ω) :=
    Finset.eq_of_subset_of_card_le (fun a ha ↦ by
    rw [Finset.mem_range]; by_contra hnot
    have hc := Finset.card_le_card (s := Finset.range (a + 1)) (t :=
      s) fun b hb ↦ hdn b a (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hb)) ha
    rw [Finset.card_range, ← regenBlockCount_def] at hc; omega) (by rw [Finset.card_range,
      regenBlockCount_def])
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hmp
    · exact (hst.monotone (Nat.zero_le 1)).trans (Finset.mem_filter.mp (hfilt ▸ Finset.mem_range.mpr
        hm)).2.2
    · have hm1 : m - 1 ∈ s :=
      hfilt ▸ Finset.mem_range.mpr (by omega : m - 1 < regenBlockCount 1 n ω)
      simpa [Nat.sub_add_cancel hmp] using (Finset.mem_filter.mp hm1).2.2
  · by_contra hle; push Not at hle
    have hln : regenBlockCount 1 n ω < n := by
      have := hge (regenBlockCount 1 n ω + 1); omega
    have hm : regenBlockCount 1 n ω ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hln, he _, hle⟩
    rw [hfilt, Finset.mem_range] at hm; omega
variable {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤
  1} {Ψ : Measure E}
  {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ}
/-- Kac centering identity: `∫ regenInitSum 1 (f - ∫ f dπ) b = 0` under the excursion law. -/
theorem integral_excursion_regenInitSum_centered_eq_zero (x₀ : E) {π : Measure E}
    [IsProbabilityMeasure π] (hinv :
  κ.Invariant π) (hreg : IsRegenerativeExpMoment
    κ hC δ hδ1 Ψ hmin lam) {f : E →
      ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : ∫ b,
    regenInitSum 1 (fun x ↦ f x -
      ∫ y, f y ∂π) b ∂(splitAtomLaw κ hC δ hδ1 Ψ hmin).map (excursionPath x₀) = 0 := by
  let _ := isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1; set Pa :=
    splitAtomLaw κ hC δ hδ1 Ψ hmin; set μf := ∫ y, f y ∂π
  have hml := lint_srt_lt_top hreg; have hic :=
    (integrable_and_moments_regenCycleReal_splitAtomLaw hreg).1
  rw [integral_map (φ := excursionPath x₀) (f :=
    fun b ↦ regenInitSum 1 (fun x ↦ f x - μf) b) (Measurable.aemeasurable
    (measurable_excursionPath x₀))
    (Measurable.aestronglyMeasurable (measurable_regenInitSum (hf.sub measurable_const))) (μ := Pa)]
  simp_rw [fun w ↦ (excursionPath_invariants x₀ w (fun x ↦ f x - μf)).2.2.2]
  have hs (w : (ℕ →
    E × Bool)) : regenInitSum 1 (fun x ↦ f x - μf) w =
      regenInitSum 1 f w - μf * regenCycleReal w := by
    rw [regenInitSum_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm _
      μf, ← regenInitSum_def, regenCycleReal_eq_regenBlockEnd_zero]
  have hnn (w : (ℕ → E × Bool)) : 0 ≤ regenInitSum 1 f w := Finset.sum_nonneg fun i _ ↦ h0 (w i).1
  have hif : Integrable (regenInitSum 1 f) Pa :=
    hic.mono' (Measurable.aestronglyMeasurable (measurable_regenInitSum hf))
      (Eventually.of_forall fun w ↦ by
    rw [Real.norm_of_nonneg (hnn w), regenCycleReal_eq_regenBlockEnd_zero, regenInitSum_def]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ h1 (w i).1).trans_eq (by simp))
  simp_rw [hs]; rw [integral_sub hif (hic.const_mul μf), integral_const_mul]
  have hae : ∀ᵐ w ∂Pa, splitRegenTime w ≠ ⊤ :=
    (ae_iff).mpr ((prob_compl_eq_zero_iff
      ((measurableSet_singleton ⊤).compl.preimage measurable_splitRegenTime)).mpr hreg.2.2.1)
  have hkl : ∫⁻ w, ENNReal.ofReal (regenInitSum 1 f w) ∂Pa =
    (ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ x, ENNReal.ofReal (f x) ∂π := by
    rw [show Pa = markovChainLaw (nummelinLiftMeasure Ψ hreg.1.measurableSet δ)
      (nummelinSplitKernel κ hreg.1.measurableSet δ Ψ
      hmin) from rfl,
      ← lintegral_nummelinExcursion_eq_inv_mul κ hreg.1 hinv hmin hml hf.ennreal_ofReal]
    refine lintegral_congr_ae (hae.mono fun w hw ↦ ?_); obtain ⟨hc, _, _⟩ := srt_coe_rbe hw
    dsimp only
    rw [regenInitSum_def, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 (w i).1, tsum_eq_sum (s :=
      Finset.range
      (regenBlockEnd 1 0 w))]
    · exact Finset.sum_congr rfl fun i hi ↦ (indicator_of_mem
        (show (i : WithTop ℕ) < splitRegenTime w from hc ▸
          WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hi)) (fun ω : (ℕ →
          E × Bool) ↦ ENNReal.ofReal (f (ω i).1))).symm
    · intro i hi; rw [Finset.mem_range, not_lt] at hi; exact indicator_of_notMem (fun hlt ↦
        not_lt_of_ge (WithTop.coe_le_coe.mpr hi) (by
        change (i : WithTop ℕ) < splitRegenTime w at hlt; rwa [hc] at hlt)) _
  obtain ⟨hip, _, _⟩ := int_unit_bnds π hf h0 h1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hif.1, hkl,
    ← ofReal_integral_eq_lintegral_ofReal
    hip (Eventually.of_forall h0),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      hmin.eps_nonneg, ← measureReal_def, ENNReal.toReal_ofReal (integral_nonneg h0)]
  change (δ * π.real C)⁻¹ * ∫ x, f x ∂π - μf * ∫ ω, regenCycleReal ω ∂Pa =
    0; simp_rw [regenCycleReal_def]
  rw [show Pa = markovChainLaw (nummelinLiftMeasure Ψ hreg.1.measurableSet δ)
    (nummelinSplitKernel κ hreg.1.measurableSet δ Ψ hmin)
    from rfl, integral_nummelinRegenTime_eq_inv κ hreg.1 hinv hmin hml]
  ring
/-- Short-circuit lower bound on `exp(-κ_ρ * lam / 2) * regenKappaLambda` in `(σ', (5/4)σ']`. -/
theorem regenRademacherBound_shortCircuit {κ_ρ : ℝ}
    (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam) (hgt : √(∫
  ω, regenCycleReal ω ^ 2
    ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) < κ_ρ) (hle : κ_ρ ≤
      (5 / 4) * √(∫ ω, regenCycleReal ω ^ 2 ∂splitAtomLaw κ hC δ hδ1 Ψ hmin))
    : (1 / 500 : ℝ) ≤ Real.exp (-κ_ρ * lam / 2) * regenKappaLambda κ hC δ hδ1 Ψ hmin lam := by
  set Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin; set E2 := ∫ ω, regenCycleReal ω ^ 2 ∂Pa; set σ := √E2
  obtain ⟨_, hi2, _, hE2g, _, _, _⟩ :=
    integrable_and_moments_regenCycleReal_splitAtomLaw hreg; have hl := hreg.2.1
  have hs1 : 1 ≤ σ := Real.one_le_sqrt.mpr hE2g; have hsq : σ ^ 2 = E2 := Real.sq_sqrt (by linarith)
  by_cases hsl : σ * lam ≤ 2
  · have ha : -(3 / 2 : ℝ) ≤ -κ_ρ * lam / 2 := by
      have h := (mul_le_mul_of_nonneg_right hle hl.le).trans_eq (mul_assoc _ _ _); linarith
    have he : (1 / 8 : ℝ) ≤ Real.exp (-κ_ρ * lam / 2) := (show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 from
      (by norm_num)).trans_le <|
      (pow_le_pow_left₀ (by norm_num)
        ((by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]) : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)))
        3).trans_eq (by rw [← Real.exp_nat_mul]; norm_num) |>.trans (Real.exp_le_exp.mpr ha)
    nlinarith [hreg.2.2.2.2]
  · push Not at hsl; let A : Set (ℕ → E × Bool) :=
    {ω | (3 / 4 : ℝ) * σ ≤ regenCycleReal ω}; have hAm : MeasurableSet A :=
      measurableSet_Ici.preimage measurable_regenCycleReal
    have hAc : ∫ ω in Aᶜ, regenCycleReal ω ^ 2 ∂Pa ≤ (9 / 16) * E2 := by
      rw [← integral_indicator hAm.compl]
      refine (integral_mono (hi2.indicator hAm.compl)
        (integrable_const ((9 / 16 : ℝ) * E2)) fun ω ↦ ?_).trans_eq
        (by simp)
      by_cases hω : ω ∈ Aᶜ
      · rw [indicator_of_mem hω]; simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hω; have :=
        regenCycleReal_nonneg
          ω; nlinarith [hsq]
      · rw [indicator_of_notMem hω]; positivity
    have hAg : (7 / 16) * E2 ≤ ∫ ω in A, regenCycleReal ω ^ 2 ∂Pa :=
      (by linarith [integral_add_compl hAm hi2])
    have hpt (ω : (ℕ →
      E × Bool)) : A.indicator (fun u ↦ (1 / 216 : ℝ) * (regenCycleReal u ^ 2 / E2)) ω ≤ Real.exp
      (-κ_ρ *
      lam / 2) * ((2 / lam) * Real.exp (lam * regenCycleReal ω)) := by
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]; simp only [A, mem_ofPred_eq] at hω; set τ :=
        regenCycleReal ω; have hτ0 := regenCycleReal_nonneg ω
        have ha : lam * τ / 6 ≤ lam * τ + (-κ_ρ * lam / 2) := by
          have := mul_le_mul_of_nonneg_right hle hl.le; have :=
            mul_le_mul_of_nonneg_right hω hl.le; linarith
        have hp3 := Real.pow_div_factorial_le_exp (lam * τ / 6)
          (by positivity) 3; simp only [Nat.factorial] at hp3
        have hes : (2 / lam) * ((lam * τ / 6) ^ 3 / 6) ≤
          Real.exp (-κ_ρ * lam / 2) * ((2 / lam) * Real.exp (lam *
          τ)) := (mul_le_mul_of_nonneg_left hp3 (div_nonneg zero_le_two hl.le)).trans
            ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha)
              (div_nonneg zero_le_two hl.le)).trans_eq (by rw [Real.exp_add]; ring))
        refine le_trans ?_ hes; have hco : 3 ≤ lam ^ 2 * τ * E2 := by
          have h4 : 4 ≤ (σ * lam) ^ 2 := by nlinarith
          have h3s : 3 * σ ≤ (σ * lam) ^ 2 * τ := by nlinarith
          nlinarith [hsq, hs1]
        rw [show (1 / 216 : ℝ) * (τ ^ 2 / E2) =
          τ ^ 2 / (216 * E2) from (by ring), show (2 / lam) * ((lam *
          τ / 6) ^ 3 / 6) =
            lam ^ 2 * τ ^ 3 / 648 by field_simp [hl.ne']; ring,
              div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_right hco (sq_nonneg τ)]
      · rw [indicator_of_notMem hω]; positivity
    have hil := integral_mono (((hi2.div_const E2).const_mul (1 / 216)).indicator hAm)
      ((hreg.2.2.2.1.const_mul (2 / lam)).const_mul (Real.exp (-κ_ρ * lam / 2))) hpt
    rw [integral_indicator hAm, integral_const_mul, integral_div, (by
      rw [integral_const_mul, integral_const_mul, regenKappaLambda_def]; ring : ∫ ω,
        Real.exp (-κ_ρ * lam / 2) * ((2 / lam) * Real.exp (lam *
      regenCycleReal ω)) ∂Pa =
        Real.exp (-κ_ρ * lam / 2) * regenKappaLambda κ hC δ hδ1 Ψ hmin lam)] at hil
    have hd : (7 / 16 : ℝ) ≤ (∫ ω in A, regenCycleReal ω ^ 2 ∂Pa) / E2 :=
      (le_div_iff₀ (zero_lt_one.trans_le hE2g)).mpr hAg
    linarith [hgt]
private lemma exp_neg_quad {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun x _ ↦ ((by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg :
      HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x)).continuousAt.continuousWithinAt)
    (fun x _ ↦ (by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg :
      HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x).hasDerivWithinAt)
    (by simp) (fun x _ ↦ ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2
      x).div_const 2) |>.continuousAt.continuousWithinAt)
    (fun x _ ↦ ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2
      x).div_const 2) |>.hasDerivWithinAt)
    (fun x _ ↦ by push_cast; linarith [Real.add_one_le_exp (-x)]) (right_mem_Icc.mpr hu)
/-- Exponential tail bound on `{⌈2 n / E₁⌉₊ < regenBlockCount 1 n ω}` under `splitInitLaw`. -/
theorem measureReal_regenBlockCount_gt_le {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (hreg : IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin
  lam) (hinit :
    splitInitLaw κ hC δ hδ1 Ψ hmin μ₀ {ω | splitRegenTime ω ≠ ⊤} = 1) (n : ℕ) :
  let Pa := splitAtomLaw κ hC δ hδ1 Ψ hmin
  let E1 := ∫ ω, regenCycleReal ω ∂Pa
  let E2 := ∫ ω, regenCycleReal ω ^ 2 ∂Pa
  (splitInitLaw κ hC δ hδ1 Ψ hmin μ₀).real {ω | ⌈2 * (n : ℝ) / E1⌉₊ < regenBlockCount 1 n ω} ≤
    Real.exp (-(1 / 4) * E1 * ((n :
    ℝ) / E2)) := by
  intro Pa E1 E2; set m := ⌈2 * (n : ℝ) / E1⌉₊; let _ :=
    isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  let _ := isProbabilityMeasure_nummelinLiftMeasure μ₀ hC hmin.eps_nonneg hδ1
  set P₀ := splitInitLaw κ hC δ hδ1 Ψ hmin μ₀; obtain ⟨hi1, hi2, h1g, h2g, _, _, _⟩ :=
    integrable_and_moments_regenCycleReal_splitAtomLaw hreg
  have h1p := zero_lt_one.trans_le h1g; have h2p := zero_lt_one.trans_le h2g
  rcases Nat.eq_zero_or_pos n with rfl | hnp; · simp [regenBlockCount_def]
  have hmg : 2 * (n : ℝ) / E1 ≤ (m : ℝ) := Nat.le_ceil _
  have haf := ae_splitVisit_ne_top_of_splitRegenTime_ne_top hreg.2.2.1 hinit
  let T : Fin m → (ℕ → E × Bool) → ℝ := fun j ω ↦ regenCycleReal (nummelinPostRegen j.1 ω)
  have hTm (j : Fin m) : Measurable (T j) :=
    (measurable_regenCycleReal).comp (measurable_nummelinPostRegen j.1)
  have hTi : iIndepFun T P₀ :=
    ((iIndepFun_nummelinRegenTime κ hC hmin (nummelinLiftMeasure μ₀ hC δ) haf).precomp
    Fin.val_injective).comp (fun _ (t : WithTop ℕ) ↦ (ENat.toENNReal t).toReal)
    fun _ ↦ measurable_of_countable _
  have hTl (j : Fin m) : P₀.map (T j) = Pa.map regenCycleReal := by
    let toR : WithTop ℕ → ℝ := fun t ↦ (ENat.toENNReal t).toReal; have hm_toR : Measurable toR :=
      measurable_of_countable _
    have hm_blk : Measurable (nummelinRegenBlock (splitRegenTime (S := E)) j.1) :=
      (measurable_splitRegenTime).comp (measurable_nummelinPostRegen j.1)
    dsimp only [P₀, Pa]; rw [splitInitLaw_def, splitAtomLaw_def]
    change (markovChainLaw (nummelinLiftMeasure μ₀ hC δ) (nummelinSplitKernel κ hC δ Ψ hmin)).map
      (toR ∘ nummelinRegenBlock (splitRegenTime (S := E)) j.1) =
      (markovChainLaw (nummelinLiftMeasure Ψ hC δ)
        (nummelinSplitKernel κ hC δ Ψ hmin)).map (toR ∘ splitRegenTime)
    rw [← Measure.map_map hm_toR hm_blk,
      (hasLaw_nummelinRegenTime κ hC hmin (nummelinLiftMeasure μ₀ hC δ)
      (haf j.1)).map_eq, Measure.map_map hm_toR measurable_splitRegenTime]
  set θ := E1 / (2 * E2); have hθ : 0 < θ := (by positivity); let G : Fin m → (ℕ → E × Bool) → ℝ :=
    fun j ω ↦ Real.exp
    (-θ * T j ω)
  have hGm (j : Fin m) : Measurable (G j) := ((hTm j).const_mul (-θ)).exp
  have hGi : iIndepFun G P₀ :=
    hTi.comp (fun _ u ↦ Real.exp (-θ * u)) fun _ ↦ (measurable_id.const_mul
    (-θ)).exp
  have hGj (j : Fin m) : ∫ ω, G j ω ∂P₀ ≤ Real.exp (-(3 / 8) * (E1 ^ 2 / E2)) := by
    have hx : Integrable (fun w ↦ Real.exp (-θ * regenCycleReal w)) Pa :=
      (integrable_const 1).mono'
        (Measurable.aestronglyMeasurable ((measurable_regenCycleReal).const_mul (-θ)).exp)
        (Eventually.of_forall fun w ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le
          (Real.exp_le_one_iff.mpr (by nlinarith [regenCycleReal_nonneg w])))
    have hfm : Measurable (fun u : ℝ ↦ Real.exp (-θ * u)) := ((measurable_id.const_mul (-θ)).exp)
    rw [(block_map_int (measurable_nummelinPostRegen j.1) (hTl j) hfm hx).2]; have hs :=
      (integrable_const (1 : ℝ)).sub (hi1.const_mul θ)
    have hst := integral_mono hx (hs.add (hi2.const_mul (θ ^ 2 / 2))) fun w ↦ by
      have h := exp_neg_quad (mul_nonneg hθ.le (regenCycleReal_nonneg w))
      change Real.exp (-θ * regenCycleReal w) ≤
        (1 - θ * regenCycleReal w) + (θ ^ 2 / 2) * regenCycleReal w ^ 2
      rw [show -θ * regenCycleReal w =
        -(θ * regenCycleReal w) from (by ring)]; exact h.trans_eq (by ring)
    have hrhs : ∫ w, ((1 - θ * regenCycleReal w) + (θ ^ 2 / 2) * regenCycleReal w ^ 2) ∂Pa =
      1 - (3 / 8) * (E1 ^ 2 / E2) :=
      by
      rw [integral_add (f := fun w ↦ 1 - θ * regenCycleReal w) (g :=
        fun w ↦ (θ ^ 2 / 2) * regenCycleReal w ^ 2) hs
        (hi2.const_mul _),
        integral_sub (f := fun _ ↦ (1 : ℝ)) (g :=
          fun w ↦ θ * regenCycleReal w) (integrable_const 1) (hi1.const_mul _), integral_const_mul,
          integral_const_mul, integral_const, probReal_univ, one_smul]
      change (1 - θ * E1) + (θ ^ 2 / 2) * E2 = _; dsimp only [θ]; field_simp [h2p.ne']; ring
    exact (hst.trans_eq hrhs).trans ((by linarith [Real.add_one_le_exp (-(3 / 8) * (E1 ^ 2 / E2))]))
  have hpr : ∫ ω, (∏ j : Fin m, G j ω) ∂P₀ ≤ Real.exp (-(3 / 8) * (m : ℝ) * (E1 ^ 2 / E2)) := by
    rw [hGi.integral_fun_prod_eq_prod_integral fun j ↦ Measurable.aestronglyMeasurable (hGm j)]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
      fun j _ ↦ hGj j).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul]; exact le_of_eq (by
      ring_nf))
  let Ss : (ℕ → E × Bool) → ℝ := fun ω ↦ ∑ j : Fin m, T j ω; have hSm : Measurable Ss :=
    Finset.measurable_sum _ fun j _ ↦ hTm j
  have hpe (ω : (ℕ → E × Bool)) : (∏ j : Fin m, G j ω) = Real.exp (-θ * Ss ω) := by
    dsimp [G, Ss]; rw [← Real.exp_sum, Finset.mul_sum]
  have hae : ∀ᵐ ω ∂P₀, m < regenBlockCount 1 n ω → Ss ω ≤ (n : ℝ) := by
    filter_upwards [ae_all_iff.mpr haf] with ω hω hml; obtain ⟨_, hst⟩ := regenBlockEnd_strictMono
      hω
    have htl (k : ℕ) : (regenBlockEnd 1 0 ω : ℝ) + ∑ j ∈ Finset.range k, ((regenBlockEnd 1 (j +
      1) ω - regenBlockEnd 1 j ω : ℕ) : ℝ) = (regenBlockEnd
      1 k ω : ℝ) := by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih,
        Nat.cast_sub (hst (Nat.lt_succ_self k)).le, add_sub_cancel]
    have hse : Ss ω =
      ∑ j ∈ Finset.range m, ((regenBlockEnd 1 (j + 1) ω - regenBlockEnd 1 j ω : ℕ) : ℝ) :=
      (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ regenCycleReal (nummelinPostRegen k ω)) m).trans
        (Finset.sum_congr rfl fun j _ ↦ (nummelinPostRegen_identities (hω j) (hω (j + 1)) 0).2)
    have hnc : (regenBlockEnd 1 m ω : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (regenBlockEnd_bounds hω n).1 m hml
    linarith [htl m, (Nat.cast_nonneg (regenBlockEnd 1 0 ω) : (0 : ℝ) ≤ _)]
  have hme : MeasurableSet {ω | Ss ω ≤ (n : ℝ)} := measurableSet_Iic.preimage hSm
  have hpl : P₀.real {ω | m < regenBlockCount 1 n ω} ≤ P₀.real {ω | Ss ω ≤ (n : ℝ)} :=
    ENNReal.toReal_mono (measure_ne_top P₀
    _) (measure_mono_ae hae)
  have hmk : Real.exp (-θ * (n : ℝ)) * P₀.real {ω | Ss ω ≤ (n : ℝ)} ≤
    ∫ ω, (∏ j : Fin m, G j ω) ∂P₀ := by
    simp_rw [hpe]
    have hie : Integrable (fun ω ↦ Real.exp (-θ * Ss ω)) P₀ :=
      (integrable_const 1).mono' (Measurable.aestronglyMeasurable (hSm.const_mul (-θ)).exp)
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le)
        (Finset.sum_nonneg fun j _ ↦ regenCycleReal_nonneg (nummelinPostRegen j.1 ω)))))
    have hil := integral_mono ((integrable_const (Real.exp (-θ * (n : ℝ)))).indicator hme) hie
      fun ω ↦ by
      by_cases hω : ω ∈ {ω | Ss ω ≤
        (n : ℝ)}; · rw [indicator_of_mem hω]; exact Real.exp_le_exp.mpr (by
        nlinarith [mem_ofPred.mp hω])
      · rw [indicator_of_notMem hω]; exact Real.exp_nonneg _
    rw [integral_indicator hme, setIntegral_const, smul_eq_mul, mul_comm] at hil
    exact hil.trans_eq rfl
  have hdv := (le_div_iff₀' (Real.exp_pos (-θ * (n : ℝ)))).mpr (hmk.trans hpr)
  rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add] at hdv
  refine hpl.trans (hdv.trans (Real.exp_le_exp.mpr ?_)); have h :=
    mul_le_mul_of_nonneg_right hmg (show 0 ≤ E1 ^ 2 / E2 from (by positivity))
  have hs1 : (2 * (n : ℝ) / E1) * (E1 ^ 2 / E2) = 2 * ((n : ℝ) * E1 / E2) := by
    field_simp [h1p.ne', h2p.ne']
  have hθe : -(-θ * (n : ℝ)) = (1 / 2) * ((n : ℝ) * E1 / E2) := by dsimp only [θ]; ring
  have hge : -(1 / 4) * E1 * ((n : ℝ) / E2) = -(1 / 4) * ((n : ℝ) * E1 / E2) := (by ring); linarith
end ExcursionHelpers

end Papers.arxiv_2607_12369
