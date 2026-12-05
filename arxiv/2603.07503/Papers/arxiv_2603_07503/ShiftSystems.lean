module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cheban, "The Integration of Stepanov
   Remotely Almost Periodic Functions", arXiv:2603.07503, https://arxiv.org/abs/2603.07503.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Stepanov
public import Papers.arxiv_2603_07503.DynamicalComparability

/-!
# Bebutov Shift Flows and Stepanov $S^p$ Remotely Almost Periodic Functions

This module formalizes Sections 2.2 and 2.3 of David Cheban's paper
*The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503`):

1. **Bebutov shift dynamical system on $C(T, X)$ (`Sec2.2`)**:
   - Joint continuity of the shift action $(h, \varphi) \mapsto \varphi^h$ (`lAPF1`) and the
     Bebutov shift flow `continuousMapShiftFlow` (`corAPF1`).
   - Pointwise-on-compacta remote periodicity, remote stationarity, and remote almost periodicity
     for $\varphi \in C(T, E)$ (`defAPF1`).
2. **Stepanov $S^p$ remotely almost periodic functions (`Sec2.3`)**:
   - Functions $S^p$-vanishing at $+\infty$ (`defV1`) and equivalence of unit-interval and local
     box $L^p$ decay (`lS1`).
   - Definitions of $S^p$ remotely $\tau$-periodic, $S^p$ remotely stationary, and $S^p$ remotely
     almost periodic functions (`defSAPF1`), their characterization via `LocLp.shiftFlow` and
     $\omega$-limit equi-almost periodicity (`lAPF3`, `corS1`, `th1SRAP` via
     `LocLp.tendsto_seminorm_iff_forall_tendsto_seminormUnit` and
     `isSpRemotelyPeriodic_iff_flow`), continuous-to-$L^p_{\mathrm{loc}}$ embeddings
     (`ContinuousMap.isSpRemotely*_toLocLp`, used in `corIC1`), and invariance/closedness
     properties (`thRAPS_G`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal omegaLimit Topology

namespace Papers.arxiv_2603_07503

/-! ### Section 2.2: Bebutov Shift Flow on $C(T, X)$ and Continuous Functions -/

section ContinuousShift

variable {T X E : Type*} [TimeAxis T] [TopologicalSpace X] [NormedAddCommGroup E]

/-- Right-translation on `C(T, X)`: $(\sigma_h \varphi)(t) = \varphi(t + h)$. -/
def continuousMapTranslate (h : T) (φ : C(T, X)) : C(T, X) :=
  φ.comp ⟨(· + h), continuous_id.add continuous_const⟩

@[simp]
lemma continuousMapTranslate_apply (h : T) (φ : C(T, X)) (t : T) :
    continuousMapTranslate h φ t = φ (t + h) :=
  rfl

/-- **Lemma `lAPF1` and Corollary `corAPF1`**: the Bebutov shift dynamical system
$(C(T, X), T, \sigma)$ equipped with the compact-open topology. -/
def continuousMapShiftFlow : Flow T C(T, X) where
  toFun := continuousMapTranslate
  cont' := by
    have : LocallyCompactSpace T := TimeAxis.isClosedEmbedding_toReal.locallyCompactSpace
    let F : C((T × C(T, X)) × T, X) :=
      ⟨fun p ↦ p.1.2 (p.2 + p.1.1),
        continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.add (continuous_fst.comp continuous_fst)))⟩
    exact F.curry.continuous
  map_add' h₁ h₂ φ := by
    ext t
    simp [continuousMapTranslate, add_assoc]
  map_zero' φ := by
    ext t
    simp [continuousMapTranslate]

/-- A continuous function $\varphi \in C(T, E)$ is *remotely $\tau$-periodic* ($\tau > 0$) if
$\lim_{t \to +\infty} \|\varphi(t + \tau) - \varphi(t)\| = 0$ (Definition `defAPF1`(ii)). -/
def IsContinuousRemotelyPeriodic (τ : T) (φ : C(T, E)) : Prop :=
  0 < τ ∧ Tendsto (fun t : T ↦ ‖φ (t + τ) - φ t‖) atTop (𝓝 0)

/-- A continuous function $\varphi \in C(T, E)$ is *remotely stationary* if it is remotely
$\tau$-periodic for every $\tau > 0$ in `T` (Definition `defAPF1`(ii)). -/
def IsContinuousRemotelyStationary (φ : C(T, E)) : Prop :=
  ∀ τ : T, 0 < τ → IsContinuousRemotelyPeriodic τ φ

/-- A continuous function $\varphi \in C(T, E)$ is *remotely almost periodic* if for every
$\varepsilon > 0$ there exists a relatively dense subset $P \subseteq T$ such that for every
$\tau \in P$ there exists $L \in T$ with $\|\varphi(t + \tau) - \varphi(t)\| < \varepsilon$ for
all $t \ge L$ (Definition `defAPF1`(iii)). -/
def IsContinuousRemotelyAlmostPeriodic (φ : C(T, E)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {τ : T | ∃ L : T, ∀ t : T, L ≤ t → ‖φ (t + τ) - φ t‖ < ε}.IsRelativelyDense

end ContinuousShift

/-! ### Section 2.3: Stepanov $S^p$ Remotely Almost Periodic Functions -/

section StepanovRemotelyAlmostPeriodic

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

private lemma tendsto_add_left_atTop_timeAxis (s : T) :
    Tendsto (fun h : T ↦ s + h) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨c, hc⟩ := timeAxis_shift_reaches s b
  refine eventually_atTop.mpr ⟨c, fun h hh ↦ hc.trans ?_⟩
  rw [add_comm]
  exact add_le_add_right hh s

/-- A function $\varphi \in L^p_{\mathrm{loc}}(T, E)$ is *$S^p$-vanishing at $+\infty$* if
$\lim_{h \to +\infty} \varphi^h = 0$ in $L^p_{\mathrm{loc}}(T, E)$ (Definition `defV1`). -/
def IsSpVanishingAtTop (φ : LocLp E p T) : Prop :=
  Tendsto (fun h : T ↦ LocLp.translate h φ) atTop (𝓝 0)

/-- **Lemma `lS1`**: $\varphi \in L^p_{\mathrm{loc}}(T, E)$ is $S^p$-vanishing at $+\infty$ iff
$\lim_{t \to +\infty} \left(\int_t^{t+1} \|\varphi(s)\|^p\,ds\right)^{1/p} = 0$. -/
theorem isSpVanishingAtTop_iff_tendsto_seminormUnit (φ : LocLp E p T) :
    IsSpVanishingAtTop φ ↔ Tendsto (LocLp.seminormUnit φ) atTop (𝓝 0) := by
  rw [IsSpVanishingAtTop, LocLp.tendsto_iff_forall_seminorm_tendsto]
  simp only [sub_zero]
  rw [LocLp.tendsto_seminorm_iff_forall_tendsto_seminormUnit (u := fun h : T ↦ LocLp.translate h φ)]
  refine ⟨fun h ↦ ?_, fun h s ↦ ?_⟩
  · simpa [LocLp.seminormUnit_translate] using h 0
  · have hlim : Tendsto (fun h : T ↦ LocLp.seminormUnit φ (s + h)) atTop (𝓝 0) :=
      h.comp (tendsto_add_left_atTop_timeAxis s)
    simpa [LocLp.seminormUnit_translate] using hlim

/-- A function $\varphi \in L^p_{\mathrm{loc}}(T, E)$ is *$S^p$ remotely $\tau$-periodic*
($\tau > 0$) if
$\lim_{t \to +\infty} \left(\int_t^{t+1} \|\varphi(s+\tau) - \varphi(s)\|^p\,ds\right)^{1/p} = 0$
(Definition `defSAPF1`(iii)). -/
def IsSpRemotelyPeriodic (τ : T) (φ : LocLp E p T) : Prop :=
  0 < τ ∧ Tendsto (fun t : T ↦ LocLp.seminormUnit (LocLp.translate τ φ - φ) t) atTop (𝓝 0)

/-- A function $\varphi \in L^p_{\mathrm{loc}}(T, E)$ is *$S^p$ remotely stationary* if it is
$S^p$ remotely $\tau$-periodic for every $\tau > 0$ in `T` (Definition `defSAPF1`(iii)). -/
def IsSpRemotelyStationary (φ : LocLp E p T) : Prop :=
  ∀ τ : T, 0 < τ → IsSpRemotelyPeriodic τ φ

/-- A function $\varphi \in L^p_{\mathrm{loc}}(T, E)$ is *$S^p$ remotely almost periodic* if for
every $\varepsilon > 0$ there exists a relatively dense subset $P \subseteq T$ such that for every
$\tau \in P$ there exists $L \in T$ with
$\left(\int_t^{t+1} \|\varphi(s + \tau) - \varphi(s)\|^p\,ds\right)^{1/p} < \varepsilon$
for all $t \ge L$ (Definition `defSAPF1`(iv)). -/
def IsSpRemotelyAlmostPeriodic (φ : LocLp E p T) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {τ : T | ∃ L : T, ∀ t : T, L ≤ t →
      LocLp.seminormUnit (LocLp.translate τ φ - φ) t < ε}.IsRelativelyDense

/-- Equivalence between $S^p$ remote $\tau$-periodicity of $\varphi$ and remote $\tau$-periodicity
of the motion $\sigma(\cdot, \varphi)$ in `LocLp.shiftFlow` (together with
`LocLp.tendsto_seminorm_iff_forall_tendsto_seminormUnit`, establishing `lAPF3` and `corS1`). -/
theorem isSpRemotelyPeriodic_iff_flow [NormedSpace ℝ E] {τ : T} (φ : LocLp E p T) :
    IsSpRemotelyPeriodic τ φ ↔ LocLp.shiftFlow.IsRemotelyPeriodicPt τ φ := by
  refine ⟨fun ⟨hτ, hlim⟩ ↦ ⟨hτ, ?_⟩, fun ⟨hτ, hlim⟩ ↦ ⟨hτ, ?_⟩⟩
  · have hlim0 : Tendsto (fun t : T ↦ LocLp.translate (t + τ) φ - LocLp.translate t φ) atTop
        (𝓝 0) := by
      rw [LocLp.tendsto_iff_forall_seminorm_tendsto]
      simp only [sub_zero]
      rw [LocLp.tendsto_seminorm_iff_forall_tendsto_seminormUnit
        (u := fun t : T ↦ LocLp.translate (t + τ) φ - LocLp.translate t φ)]
      intro s
      have hunit := hlim.comp (tendsto_add_left_atTop_timeAxis s)
      refine hunit.congr fun t ↦ ?_
      rw [Function.comp_apply, LocLp.translate_add,
        ← LocLp.translate_map_sub, LocLp.seminormUnit_translate]
    rw [Metric.tendsto_atTop] at hlim0 ⊢
    intro ε hε
    obtain ⟨L, hL⟩ := hlim0 ε hε
    refine ⟨L, fun t ht ↦ ?_⟩
    have h := hL t ht
    rw [LocLp.shiftFlow_apply, LocLp.shiftFlow_apply, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg]
    change LocLp.frechetDist _ _ < ε
    rw [← LocLp.frechetDist_sub_zero]
    exact h
  · have hlim0 : Tendsto (fun t : T ↦ LocLp.translate (t + τ) φ - LocLp.translate t φ) atTop
        (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨L, hL⟩ := hlim ε hε
      refine ⟨L, fun t ht ↦ ?_⟩
      have h := hL t ht
      rw [LocLp.shiftFlow_apply, LocLp.shiftFlow_apply, Real.dist_eq, sub_zero,
        abs_of_nonneg dist_nonneg] at h
      change LocLp.frechetDist _ _ < ε
      rw [LocLp.frechetDist_sub_zero]
      exact h
    have hsem := LocLp.tendsto_iff_forall_seminorm_tendsto.mp hlim0
    simp only [sub_zero] at hsem
    have hunit := (LocLp.tendsto_seminorm_iff_forall_tendsto_seminormUnit
      (u := fun t : T ↦ LocLp.translate (t + τ) φ - LocLp.translate t φ)).mp hsem 0
    refine hunit.congr fun t ↦ ?_
    rw [LocLp.translate_add, ← LocLp.translate_map_sub,
      LocLp.seminormUnit_translate, zero_add]

/-- Equivalence between $S^p$ remote stationarity of $\varphi$ and remote stationarity of
$\sigma(\cdot, \varphi)$ in `LocLp.shiftFlow`. -/
theorem isSpRemotelyStationary_iff_flow [NormedSpace ℝ E] (φ : LocLp E p T) :
    IsSpRemotelyStationary φ ↔ LocLp.shiftFlow.IsRemotelyStationaryPt φ :=
  ⟨fun h τ hτ ↦ (isSpRemotelyPeriodic_iff_flow φ).mp (h τ hτ),
    fun h τ hτ ↦ (isSpRemotelyPeriodic_iff_flow φ).mpr (h τ hτ)⟩

/-- Helper: every local seminorm `LocLp.seminorm ℓ hℓ g` is bounded by a finite sum of unit-interval
seminorms `LocLp.seminormUnit g (pts i)`. -/
private lemma exists_fin_pts_seminorm_le (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ (k : ℕ) (pts : Fin k → T), ∀ g : LocLp E p T,
      LocLp.seminorm ℓ hℓ g ≤ ∑ i : Fin k, LocLp.seminormUnit g (pts i) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr Fact.out
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hadd_meas : ∀ (μ₁ μ₂ : Measure T) (f : T → E),
      eLpNorm f (ENNReal.ofReal p) (μ₁ + μ₂) ≤
        eLpNorm f (ENNReal.ofReal p) μ₁ + eLpNorm f (ENNReal.ofReal p) μ₂ := by
    intro μ₁ μ₂ f
    by_cases hadd : AEStronglyMeasurable f (μ₁ + μ₂)
    · have hf₁ : AEStronglyMeasurable f μ₁ := hadd.mono_measure (Measure.le_add_right le_rfl)
      have hf₂ : AEStronglyMeasurable f μ₂ := hadd.mono_measure (Measure.le_add_left le_rfl)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hadd,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf₁,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf₂,
        ENNReal.toReal_ofReal hp_pos.le, lintegral_add_measure]
      exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp_pos).mpr Fact.out)
    · by_cases hf₁ : AEStronglyMeasurable f μ₁
      · have : ¬ AEStronglyMeasurable f μ₂ := fun hf₂ ↦ hadd (hf₁.add_measure hf₂)
        simp [eLpNorm_of_not_aestronglyMeasurable, hadd, this]
      · simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hf₁]
  have hunion_fin : ∀ (m : ℕ) (B : Fin m → Set T) (f : T → E),
      eLpNorm f (ENNReal.ofReal p) ((TimeAxis.measure T).restrict (⋃ i : Fin m, B i)) ≤
        ∑ i : Fin m, eLpNorm f (ENNReal.ofReal p) ((TimeAxis.measure T).restrict (B i)) := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro B f
      have hunion : (⋃ i : Fin (m + 1), B i) = B 0 ∪ ⋃ i : Fin m, B i.succ := by
        ext x; simp [Fin.exists_fin_succ]
      rw [hunion, Fin.sum_univ_succ]
      exact (eLpNorm_mono_measure f (Measure.restrict_union_le _ _)).trans
        ((hadd_meas _ _ f).trans (add_le_add le_rfl (ih (fun i ↦ B i.succ) f)))
  set N : ℕ := ⌈ℓ⌉₊ + 1
  have hℓN : ℓ ≤ (N : ℝ) := (Nat.le_ceil ℓ).trans (by exact_mod_cast Nat.le_succ _)
  suffices hcov_ex : ∃ (k : ℕ) (pts : Fin k → T),
      TimeAxis.box T ℓ ⊆ ⋃ i : Fin k, Icc (pts i) (pts i + TimeAxis.one T) by
    obtain ⟨k, pts, hcov⟩ := hcov_ex
    refine ⟨k, pts, fun g ↦ ?_⟩
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hp1⟩
    have hsem_eq : LocLp.seminorm ℓ hℓ g =
        (eLpNorm (g.1 : T → E) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ))).toReal := by
      calc LocLp.seminorm ℓ hℓ g = ‖LocLp.restrictBox ℓ hℓ g‖ := rfl
        _ = (eLpNorm (LocLp.restrictBox ℓ hℓ g : T → E) (ENNReal.ofReal p)
              ((TimeAxis.measure T).restrict (TimeAxis.box T ℓ))).toReal := Lp.norm_def _
        _ = _ := by rw [eLpNorm_congr_ae (LocLp.coeFn_restrictBox ℓ hℓ g)]
    rw [hsem_eq]
    have hle_enn := (eLpNorm_mono_measure (g.1 : T → E) (Measure.restrict_mono hcov le_rfl)).trans
      (hunion_fin k (fun i ↦ Icc (pts i) (pts i + TimeAxis.one T)) (g.1 : T → E))
    have hfin : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        eLpNorm (g.1 : T → E) (ENNReal.ofReal p)
          ((TimeAxis.measure T).restrict (Icc (pts i) (pts i + TimeAxis.one T))) ≠ ∞ :=
      fun i _ ↦ LocLp.seminormUnit_eLpNorm_ne_top g (pts i)
    exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hle_enn).trans_eq
      (ENNReal.toReal_sum hfin)
  rcases TimeAxis.twoSided_or_nonneg (T := T) with h2 | hpos
  · refine ⟨2 * N + 1, fun i ↦ Classical.choose (h2 ((i.1 : ℝ) - (N : ℝ))), fun t ht ↦ ?_⟩
    rw [TimeAxis.mem_box, abs_le] at ht
    set k : ℤ := ⌊TimeAxis.toReal t⌋
    have hk_le : (k : ℝ) ≤ TimeAxis.toReal t := Int.floor_le _
    have hlt_k1 : TimeAxis.toReal t < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hk_low : -(N : ℤ) ≤ k := by
      have : (-(N : ℤ) : ℝ) < (k : ℝ) + 1 := by push_cast; linarith
      exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
    have hk_high : k ≤ (N : ℤ) := by
      have : (k : ℝ) ≤ (N : ℝ) := hk_le.trans (ht.2.trans hℓN)
      exact_mod_cast this
    set m : ℕ := (k + (N : ℤ)).toNat
    have hm_cast : (m : ℤ) = k + (N : ℤ) := Int.toNat_of_nonneg (by omega)
    have hm_lt : m < 2 * N + 1 := by omega
    refine mem_iUnion.mpr ⟨⟨m, hm_lt⟩, ?_⟩
    have hm_real : ((m : ℝ) - (N : ℝ)) = (k : ℝ) := by
      have : (m : ℝ) = (k : ℝ) + (N : ℝ) := by exact_mod_cast hm_cast
      linarith
    have htk : TimeAxis.toReal
        (Classical.choose (h2 (((⟨m, hm_lt⟩ : Fin (2 * N + 1)).1 : ℝ) - (N : ℝ)))) = (k : ℝ) := by
      rw [Classical.choose_spec (h2 _)]; exact hm_real
    refine ⟨TimeAxis.toReal_le_toReal.mp (by rw [htk]; exact hk_le),
      TimeAxis.toReal_le_toReal.mp ?_⟩
    rw [TimeAxis.toReal_add, htk, TimeAxis.toReal_one]; exact hlt_k1.le
  · refine ⟨N + 1,
      fun i ↦ Classical.choose (TimeAxis.surj_nonneg (T := T) (i.1 : ℝ) (Nat.cast_nonneg i.1)),
      fun t ht ↦ ?_⟩
    rw [TimeAxis.mem_box, abs_le] at ht
    set k : ℕ := ⌊TimeAxis.toReal t⌋₊
    have hk_le : (k : ℝ) ≤ TimeAxis.toReal t := Nat.floor_le (hpos t)
    have hlt_k1 : TimeAxis.toReal t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt : k < N + 1 := by
      have : (k : ℝ) < (N : ℝ) + 1 := by linarith
      exact_mod_cast this
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
    have htk : TimeAxis.toReal
        (Classical.choose (TimeAxis.surj_nonneg (T := T) (((⟨k, hk_lt⟩ : Fin (N + 1)).1 : ℝ))
          (Nat.cast_nonneg _))) = (k : ℝ) :=
      Classical.choose_spec (TimeAxis.surj_nonneg (T := T) (k : ℝ) (Nat.cast_nonneg k))
    refine ⟨TimeAxis.toReal_le_toReal.mp (by rw [htk]; exact hk_le),
      TimeAxis.toReal_le_toReal.mp ?_⟩
    rw [TimeAxis.toReal_add, htk, TimeAxis.toReal_one]; exact hlt_k1.le

/-- Equivalence between $S^p$ remote almost periodicity of $\varphi$ and remote almost periodicity
of $\sigma(\cdot, \varphi)$ in `LocLp.shiftFlow`. -/
theorem isSpRemotelyAlmostPeriodic_iff_flow [NormedSpace ℝ E] (φ : LocLp E p T) :
    IsSpRemotelyAlmostPeriodic φ ↔ LocLp.shiftFlow.IsRemotelyAlmostPeriodicPt φ := by
  refine ⟨fun hrap ε hε ↦ ?_, fun hrap ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε)
    have hN_small : 1 / ((N : ℝ) + 1) < ε / 2 := by
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos zero_lt_two]
      have h2le : 2 ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hN
      nlinarith
    obtain ⟨k, pts, hpts⟩ :=
      exists_fin_pts_seminorm_le (E := E) (p := p) (T := T) ((N : ℝ) + 1) (by positivity)
    let M : ℝ := (k : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    refine (hrap (ε / (2 * M)) (by positivity)).mono fun τ ⟨L₀, hL₀⟩ ↦ ?_
    let B_real : ℝ := max 0 (TimeAxis.toReal L₀ +
      ∑ i : Fin k, |TimeAxis.toReal (pts i)|)
    obtain ⟨L, hL⟩ := TimeAxis.surj_nonneg (T := T) B_real (le_max_left _ _)
    refine ⟨L, fun t ht ↦ ?_⟩
    have hsum_lt : (∑ i : Fin k, LocLp.seminormUnit (LocLp.translate τ φ - φ) (t + pts i)) <
        ε / 2 := by
      have hterm : ∀ i : Fin k,
          LocLp.seminormUnit (LocLp.translate τ φ - φ) (t + pts i) < ε / (2 * M) := by
        intro i
        refine hL₀ (t + pts i) (TimeAxis.toReal_le_toReal.mp ?_)
        rw [TimeAxis.toReal_add]
        have htL : B_real ≤ TimeAxis.toReal t := by
          rw [← hL]
          exact TimeAxis.toReal_le_toReal.mpr ht
        have hB1 : TimeAxis.toReal L₀ + ∑ j : Fin k, |TimeAxis.toReal (pts j)| ≤ B_real :=
          le_max_right _ _
        have habs_i : |TimeAxis.toReal (pts i)| ≤ ∑ j : Fin k, |TimeAxis.toReal (pts j)| :=
          Finset.single_le_sum (f := fun j : Fin k ↦ |TimeAxis.toReal (pts j)|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have hneg_i : -|TimeAxis.toReal (pts i)| ≤ TimeAxis.toReal (pts i) := neg_abs_le _
        linarith
      calc (∑ i : Fin k, LocLp.seminormUnit (LocLp.translate τ φ - φ) (t + pts i))
          ≤ ∑ _i : Fin k, (ε / (2 * M)) := Finset.sum_le_sum fun i _ ↦ (hterm i).le
        _ = (k : ℝ) * (ε / (2 * M)) := by simp
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (by positivity)
        _ = ε / 2 := by field_simp [hM_pos.ne']
    have hsemN : LocLp.seminorm ((N : ℝ) + 1) (by positivity)
        (LocLp.translate (t + τ) φ - LocLp.translate t φ) < ε / 2 := by
      have hrew : LocLp.translate (t + τ) φ - LocLp.translate t φ =
          LocLp.translate t (LocLp.translate τ φ - φ) := by
        rw [LocLp.translate_map_sub, ← LocLp.translate_add, add_comm t τ]
      rw [hrew]
      refine (hpts _).trans_lt ?_
      simpa [LocLp.seminormUnit_translate, add_comm t] using hsum_lt
    have hdist_le : dist (LocLp.shiftFlow (t + τ) φ) (LocLp.shiftFlow t φ) ≤ ε / 2 := by
      rw [LocLp.shiftFlow_apply, LocLp.shiftFlow_apply]
      refine ciSup_le fun n ↦ ?_
      by_cases hn : n ≤ N
      · refine (min_le_left _ _).trans ?_
        have hle : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (LocLp.seminorm_mono (p := p) (T := T) (by positivity) (by positivity) hle _).trans
          hsemN.le
      · refine (min_le_right _ _).trans ?_
        have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : N + 1 ≤ n + 1 := by omega
          exact_mod_cast this
        exact (one_div_le_one_div_of_le (by positivity) hle).trans hN_small.le
    exact hdist_le.trans_lt (half_lt_self hε)
  · refine (hrap (min ε (1 / 2)) (lt_min hε (by positivity))).mono fun τ ⟨L, hL⟩ ↦ ?_
    refine ⟨L, fun t ht ↦ ?_⟩
    have hdist : LocLp.frechetDist (LocLp.translate (t + τ) φ) (LocLp.translate t φ) <
        min ε (1 / 2) :=
      hL t ht
    have h0 := le_ciSup
      (LocLp.frechetDist_bddAbove (LocLp.translate (t + τ) φ) (LocLp.translate t φ)) 0
    simp only [Nat.cast_zero, zero_add, div_one] at h0
    have hlt0 : min (LocLp.seminorm (1 : ℝ) (by positivity)
        (LocLp.translate (t + τ) φ - LocLp.translate t φ)) (1 : ℝ) < min ε (1 / 2) :=
      h0.trans_lt hdist
    have hnot1 : ¬ (1 : ℝ) ≤ LocLp.seminorm (1 : ℝ) (by positivity)
        (LocLp.translate (t + τ) φ - LocLp.translate t φ) := by
      intro hge
      rw [min_eq_right hge] at hlt0
      linarith [min_le_right ε (1 / 2 : ℝ)]
    rw [min_eq_left (le_of_not_ge hnot1)] at hlt0
    have hrew : LocLp.translate (t + τ) φ - LocLp.translate t φ =
        LocLp.translate t (LocLp.translate τ φ - φ) := by
      rw [LocLp.translate_map_sub, ← LocLp.translate_add, add_comm t τ]
    have hunit : LocLp.seminormUnit (LocLp.translate τ φ - φ) t ≤
        LocLp.seminorm (1 : ℝ) (by positivity)
          (LocLp.translate (t + τ) φ - LocLp.translate t φ) := by
      rw [hrew]
      have h := LocLp.seminormUnit_le_seminorm (LocLp.translate t (LocLp.translate τ φ - φ)) 0
      rw [LocLp.seminormUnit_translate, zero_add] at h
      exact h.trans (LocLp.seminorm_mono (p := p) (T := T) (by positivity) (by positivity)
        (by simp [TimeAxis.toReal_zero]) _)
    exact hunit.trans_lt (hlt0.trans_le (min_le_left _ _))

/-- **Theorem `th1SRAP`**: a positively Lagrange stable function
$\varphi \in L^p_{\mathrm{loc}}(T, E)$ is $S^p$ remotely almost periodic if and only if its
$\omega$-limit set $\omega^+(\varphi)$ in `LocLp.shiftFlow` is equi-almost periodic. -/
theorem isSpRemotelyAlmostPeriodic_iff_isEquiAlmostPeriodic_omegaLimit [NormedSpace ℝ E]
    {φ : LocLp E p T} (hlag : LocLp.shiftFlow.IsPosLagrangeStable φ) :
    IsSpRemotelyAlmostPeriodic φ ↔
      LocLp.shiftFlow.IsEquiAlmostPeriodic (ω⁺ LocLp.shiftFlow {φ}) :=
  (isSpRemotelyAlmostPeriodic_iff_flow φ).trans
    (LocLp.shiftFlow.isRemotelyAlmostPeriodicPt_iff_isEquiAlmostPeriodic_omegaLimit hlag
      timeAxis_shift_reaches)

/-- Continuous-to-$S^p$ embedding (periodic case; used in the proof of Corollary `corIC1`): if
$\varphi \in C(T, E)$ is remotely $\tau$-periodic, then its canonical embedding
`ContinuousMap.toLocLp p φ` is $S^p$ remotely $\tau$-periodic. (Note: `lAPF3` and `corS1` are
established by `LocLp.tendsto_seminorm_iff_forall_tendsto_seminormUnit` and
`isSpRemotelyPeriodic_iff_flow`.) -/
theorem ContinuousMap.isSpRemotelyPeriodic_toLocLp {τ : T} {φ : C(T, E)}
    (hper : IsContinuousRemotelyPeriodic τ φ) :
    IsSpRemotelyPeriodic τ (ContinuousMap.toLocLp p φ) := by
  have : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  refine ⟨hper.1, ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hper_lim := Metric.tendsto_atTop.mp hper.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL⟩ := hper_lim (ε / 2) (half_pos hε)
  refine ⟨L, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (LocLp.seminormUnit_nonneg _ _)]
  have hae : ((LocLp.translate τ (ContinuousMap.toLocLp p φ) -
      ContinuousMap.toLocLp p φ).1 : T → E) =ᵐ[
      (TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))]
      fun s : T ↦ φ (s + τ) - φ s := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [LocLp.coeFn_translate τ (ContinuousMap.toLocLp p φ),
      ContinuousMap.coeFn_toLocLp p φ,
      (TimeAxis.quasiMeasurePreserving_add_right τ).ae (ContinuousMap.coeFn_toLocLp p φ),
      AEEqFun.coeFn_sub (LocLp.translate τ (ContinuousMap.toLocLp p φ)).1
        (ContinuousMap.toLocLp p φ).1] with s h1 h2 h3 h4 _
    change ((LocLp.translate τ (ContinuousMap.toLocLp p φ)).1 -
      (ContinuousMap.toLocLp p φ).1 : T →ₘ[TimeAxis.measure T] E) s = φ (s + τ) - φ s
    rw [h4, Pi.sub_apply, h1, h3, h2]
  have hpt : ∀ s ∈ Icc t (t + TimeAxis.one T), ‖φ (s + τ) - φ s‖ ≤ ε / 2 := by
    intro s hs
    have h := hL s (ht.trans hs.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le
  have hle_half : LocLp.seminormUnit
      (LocLp.translate τ (ContinuousMap.toLocLp p φ) - ContinuousMap.toLocLp p φ) t ≤ ε / 2 :=
    LocLp.seminormUnit_le_of_forall_norm_le _ t
      (((φ.continuous.comp (continuous_id.add continuous_const)).sub
        φ.continuous).aestronglyMeasurable.restrict)
      hae (by positivity) hpt
  exact hle_half.trans_lt (half_lt_self hε)

/-- Continuous-to-$S^p$ embedding (stationary case; used in the proof of Corollary `corIC1`): if
$\varphi \in C(T, E)$ is remotely stationary, then `ContinuousMap.toLocLp p φ` is $S^p$ remotely
stationary. -/
theorem ContinuousMap.isSpRemotelyStationary_toLocLp {φ : C(T, E)}
    (hst : IsContinuousRemotelyStationary φ) :
    IsSpRemotelyStationary (ContinuousMap.toLocLp p φ) :=
  fun τ hτ ↦ ContinuousMap.isSpRemotelyPeriodic_toLocLp (hst τ hτ)

/-- Continuous-to-$S^p$ embedding (almost periodic case; used in the proof of Corollary `corIC1`):
if $\varphi \in C(T, E)$ is remotely almost periodic, then `ContinuousMap.toLocLp p φ` is $S^p$
remotely almost periodic. -/
theorem ContinuousMap.isSpRemotelyAlmostPeriodic_toLocLp {φ : C(T, E)}
    (hrap : IsContinuousRemotelyAlmostPeriodic φ) :
    IsSpRemotelyAlmostPeriodic (ContinuousMap.toLocLp p φ) := by
  have : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  intro ε hε
  refine (hrap (ε / 2) (half_pos hε)).mono fun τ ⟨L, hL⟩ ↦ ?_
  refine ⟨L, fun t ht ↦ ?_⟩
  have hae : ((LocLp.translate τ (ContinuousMap.toLocLp p φ) -
      ContinuousMap.toLocLp p φ).1 : T → E) =ᵐ[
      (TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))]
      fun s : T ↦ φ (s + τ) - φ s := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [LocLp.coeFn_translate τ (ContinuousMap.toLocLp p φ),
      ContinuousMap.coeFn_toLocLp p φ,
      (TimeAxis.quasiMeasurePreserving_add_right τ).ae (ContinuousMap.coeFn_toLocLp p φ),
      AEEqFun.coeFn_sub (LocLp.translate τ (ContinuousMap.toLocLp p φ)).1
        (ContinuousMap.toLocLp p φ).1] with s h1 h2 h3 h4 _
    change ((LocLp.translate τ (ContinuousMap.toLocLp p φ)).1 -
      (ContinuousMap.toLocLp p φ).1 : T →ₘ[TimeAxis.measure T] E) s = φ (s + τ) - φ s
    rw [h4, Pi.sub_apply, h1, h3, h2]
  have hle_half : LocLp.seminormUnit
      (LocLp.translate τ (ContinuousMap.toLocLp p φ) - ContinuousMap.toLocLp p φ) t ≤ ε / 2 :=
    LocLp.seminormUnit_le_of_forall_norm_le _ t
      (((φ.continuous.comp (continuous_id.add continuous_const)).sub
        φ.continuous).aestronglyMeasurable.restrict)
      hae (by positivity) fun s hs ↦ (hL s (ht.trans hs.1)).le
  exact hle_half.trans_lt (half_lt_self hε)

omit [Fact (1 ≤ p)] in
/-- **Theorem `thRAPS_G`(1)**: translation preserves $S^p$ remote almost periodicity. -/
theorem IsSpRemotelyAlmostPeriodic.translate (h : T) {φ : LocLp E p T}
    (hrap : IsSpRemotelyAlmostPeriodic φ) :
    IsSpRemotelyAlmostPeriodic (LocLp.translate h φ) := by
  intro ε hε
  refine (hrap ε hε).mono fun τ ⟨L, hL⟩ ↦ ?_
  obtain ⟨c, hc⟩ := timeAxis_shift_reaches h L
  refine ⟨c, fun t ht ↦ ?_⟩
  rw [← LocLp.translate_comm h τ φ, ← LocLp.translate_map_sub, LocLp.seminormUnit_translate]
  exact hL (t + h) (hc.trans (add_le_add_left ht h))

omit [Fact (1 ≤ p)] in
/-- **Theorem `thRAPS_G`(7)**: scalar multiples of $S^p$ remotely almost periodic functions are
$S^p$ remotely almost periodic. -/
theorem IsSpRemotelyAlmostPeriodic.smul [NormedSpace ℝ E] (c : ℝ) {φ : LocLp E p T}
    (hrap : IsSpRemotelyAlmostPeriodic φ) :
    IsSpRemotelyAlmostPeriodic (c • φ) := by
  intro ε hε
  let M : ℝ := |c| + 1
  have hM : 0 < M := by positivity
  refine (hrap (ε / M) (div_pos hε hM)).mono fun τ ⟨L, hL⟩ ↦ ?_
  refine ⟨L, fun t ht ↦ ?_⟩
  have hae : ((LocLp.translate τ (c • φ) - c • φ).1 : T → E) =ᵐ[
      (TimeAxis.measure T).restrict (Icc t (t + TimeAxis.one T))]
      fun s : T ↦ c • ((LocLp.translate τ φ - φ).1 : T → E) s := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [LocLp.coeFn_translate τ (c • φ), LocLp.coeFn_smul c φ,
      (TimeAxis.quasiMeasurePreserving_add_right τ).ae (LocLp.coeFn_smul c φ),
      AEEqFun.coeFn_sub (LocLp.translate τ (c • φ)).1 (c • φ).1,
      AEEqFun.coeFn_sub (LocLp.translate τ φ).1 φ.1,
      LocLp.coeFn_translate τ φ] with s h1 h2 h3 h4 h5 h6 _
    change ((LocLp.translate τ (c • φ)).1 - (c • φ).1 : T →ₘ[TimeAxis.measure T] E) s =
      c • ((LocLp.translate τ φ).1 - φ.1 : T →ₘ[TimeAxis.measure T] E) s
    rw [h4, Pi.sub_apply, h1, h3, h2, h5, Pi.sub_apply, h6, smul_sub]
  have hle_smul : LocLp.seminormUnit (LocLp.translate τ (c • φ) - c • φ) t ≤
      |c| * LocLp.seminormUnit (LocLp.translate τ φ - φ) t := by
    rw [LocLp.seminormUnit_def, LocLp.seminormUnit_def, eLpNorm_congr_ae hae]
    have hsm : (fun s : T ↦ c • ((LocLp.translate τ φ - φ).1 : T → E) s) =
        c • ((LocLp.translate τ φ - φ).1 : T → E) := rfl
    rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg c)]
  calc LocLp.seminormUnit (LocLp.translate τ (c • φ) - c • φ) t
      ≤ |c| * LocLp.seminormUnit (LocLp.translate τ φ - φ) t := hle_smul
    _ ≤ M * LocLp.seminormUnit (LocLp.translate τ φ - φ) t :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (LocLp.seminormUnit_nonneg _ _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hL t ht) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- **Theorem `thRAPS_G`(2)**: the $S^p_b$-limit of a sequence of Stepanov $S^p$ remotely almost
periodic functions is $S^p$ remotely almost periodic. -/
theorem isSpRemotelyAlmostPeriodic_of_tendsto_stepanovNorm {f : StepanovBounded E p T}
    {u : ℕ → StepanovBounded E p T} (hu : ∀ n : ℕ, IsSpRemotelyAlmostPeriodic (u n).1)
    (hlim : Tendsto (fun n : ℕ ↦ ‖u n - f‖) atTop (𝓝 0)) :
    IsSpRemotelyAlmostPeriodic f.1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
  have hdistN : ‖u N - f‖ < ε / 3 := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  refine (hu N (ε / 3) (by positivity)).mono fun τ ⟨L, hL⟩ ↦ ?_
  refine ⟨L, fun t ht ↦ ?_⟩
  have hsplit : LocLp.translate τ f.1 - f.1 =
      LocLp.translate τ (f.1 - (u N).1) +
        ((LocLp.translate τ (u N).1 - (u N).1) + ((u N).1 - f.1)) := by
    rw [LocLp.translate_map_sub]
    abel
  have h1 : LocLp.seminormUnit (LocLp.translate τ (f.1 - (u N).1)) t ≤ ‖u N - f‖ := by
    have hneg : f.1 - (u N).1 = -((u N).1 - f.1) := by abel
    rw [LocLp.seminormUnit_translate, hneg, LocLp.seminormUnit_neg]
    exact StepanovBounded.seminormUnit_le_stepanovNorm (u N - f) (t + τ)
  have h2 : LocLp.seminormUnit (LocLp.translate τ (u N).1 - (u N).1) t < ε / 3 := hL t ht
  have h3 : LocLp.seminormUnit ((u N).1 - f.1) t ≤ ‖u N - f‖ :=
    StepanovBounded.seminormUnit_le_stepanovNorm (u N - f) t
  calc LocLp.seminormUnit (LocLp.translate τ f.1 - f.1) t
      ≤ LocLp.seminormUnit (LocLp.translate τ (f.1 - (u N).1)) t +
          LocLp.seminormUnit ((LocLp.translate τ (u N).1 - (u N).1) + ((u N).1 - f.1)) t := by
            rw [hsplit]
            exact LocLp.seminormUnit_add_le _ _ t
    _ ≤ LocLp.seminormUnit (LocLp.translate τ (f.1 - (u N).1)) t +
          (LocLp.seminormUnit (LocLp.translate τ (u N).1 - (u N).1) t +
            LocLp.seminormUnit ((u N).1 - f.1) t) :=
          add_le_add le_rfl (LocLp.seminormUnit_add_le _ _ t)
    _ < ‖u N - f‖ + (ε / 3 + ‖u N - f‖) := by linarith
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

end StepanovRemotelyAlmostPeriodic

end Papers.arxiv_2603_07503
